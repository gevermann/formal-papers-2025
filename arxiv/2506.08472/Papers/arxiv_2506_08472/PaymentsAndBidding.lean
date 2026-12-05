module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zeenat Hameed and Chresten Træholt, "BESS Participation Planning for Provision of Grid Services in
Energy and Regulation Markets", arXiv:2506.08472 (v1), https://arxiv.org/abs/2506.08472v1. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2506_08472/README.md. -/

public import PaperLib.Optimization.BigM.BilinearProduct
public import Papers.arxiv_2506_08472.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Bidding Logic, Glover Big-$M$ Payment Collapse, and Canonical Payment Lifting (`arXiv:2506.08472`)

Formalization of the market bidding exclusivity, price-threshold acceptance and rejection rules,
Glover Big-$M$ bilinear payment and penalty linearizations, piecewise hourly net-revenue reduction,
and canonical payment lifting for the stochastic BESS participation MILP.

## Main declarations

- **Exclusive hourly bidding and price-threshold acceptance**
  (`Papers.arxiv_2506_08472.BessParams`):
  `IsCoreCommonFeasible.isBinary_sum_xBid`, `IsCoreCommonFeasible.xBid_eq_zero_of_ne`,
  `IsCoreCommonFeasible.xBidAcc_eq_zero_of_xBid_eq_zero`,
  `IsCoreCommonFeasible.sum_xBidAcc_le_sum_xBid`, `IsCoreCommonFeasible.sum_xBidAcc_le_one`,
  `IsCoreCommonFeasible.isBinary_sum_xBidAcc`, `IsCoreCommonFeasible.isBinary_sum_freq_xBidAcc`,
  `IsCoreCommonFeasible.xBidAcc_eq_zero_of_ne`,
  `IsCoreCommonFeasible.xPrice_mem_Icc_of_xBid_eq_one`,
  `IsCoreCommonFeasible.xPrice_mem_Icc_zero_bidMax`,
  `IsCoreCommonFeasible.xBidAcc_eq_one_of_xPrice_lt`,
  `IsCoreCommonFeasible.xBidAcc_eq_zero_of_priceMax_lt`,
  `IsCoreCommonFeasible.xPrice_le_priceMax_of_xBidAcc_eq_one`,
  `IsCoreCommonFeasible.priceMax_le_xPrice_of_xBid_eq_one_of_xBidAcc_eq_zero`.
- **Glover Big-$M$ bridges and exact bilinear equations** (`Papers.arxiv_2506_08472.BessParams`):
  `IsCoreCommonFeasible.isGloverBigM_wAvail`, `IsCoreCommonFeasible.isGloverBigM_wSpotDch`,
  `IsCoreCommonFeasible.isGloverBigM_wSpotCh`, `IsCoreCommonFeasible.isGloverBigM_wWonAvail`,
  `IsCoreCommonFeasible.isComplGloverBigM_wLostAvail`,
  `IsCoreCommonFeasible.isGloverBigM_wWonSpotDch`, `IsFeasible.isGloverBigM_wPaidSpotCh`,
  `IsFeasible.isComplGloverBigM_wLostSpotDch`, `IsFeasible.isComplGloverBigM_wLostSpotCh`,
  `IsLiteralFeasible.isComplGloverBigM_wLostSpotDch`,
  `IsLiteralFeasible.isComplGloverBigM_wLostSpotCh`,
  `IsCoreCommonFeasible.wAvail_eq`, `IsCoreCommonFeasible.wSpotDch_eq`,
  `IsCoreCommonFeasible.wSpotCh_eq`, `IsCoreCommonFeasible.wWonAvail_eq`,
  `IsCoreCommonFeasible.wLostAvail_eq`, `IsCoreCommonFeasible.wWonAvail_add_wLostAvail`,
  `IsCoreCommonFeasible.wWonSpotDch_eq`, `IsFeasible.wPaidSpotCh_eq`,
  `IsFeasible.wLostSpotDch_eq`, `IsFeasible.wLostSpotCh_eq`,
  `IsLiteralFeasible.wLostSpotDch_eq`, `IsLiteralFeasible.wLostSpotCh_eq`.
- **Piecewise hourly net revenue and closed-form objective reduction**
  (`Papers.arxiv_2506_08472.BessParams`): `IsFeasible.hourlyNetRevenue_of_wOk_eq_one`,
  `IsFeasible.hourlyNetRevenue_of_wOk_eq_zero`, `IsFeasible.hourlyNetRevenue_eq_ite`,
  `exactHourlyNetRevenue`, `IsFeasible.hourlyNetRevenue_eq_exact`,
  `IsFeasible.repairedObjective_eq_exact`, `repairedObjective_eq_literalObjective_of_no_spotCh`,
  `repairedObjective_eq_literalObjective_of_no_spotCh_and_wOk_one`,
  `repairedObjective_eq_literalObjective_of_isLiteralFeasible`.
- **Canonical payment lifting and payment uniqueness** (`Papers.arxiv_2506_08472.BessParams`):
  `withCanonicalPayments`, `IsPhysicalScheduleFeasible`,
  `IsFeasible.isPhysicalScheduleFeasible`,
  `IsPhysicalScheduleFeasible.isFeasible_withCanonicalPayments`,
  `IsFeasible.hourlyNetRevenue_eq_withCanonicalPayments`,
  `IsFeasible.repairedObjective_eq_withCanonicalPayments`.

## Source correspondence

Corresponds to `IEEE-conference-template-062824.tex`
(`arXiv:2506.08472v1`):

- Section III.B and Section III.F (bidding and acceptance constraints):
  exclusive hourly bid submission, acceptance dominance, bid-price box bounds, and price-threshold
  acceptance and rejection rules.
- Section III.C (Eqs. (5)–(9)), Section III.D (Eqs. (10)–(19)), and Section III.E: Glover Big-$M$
  linearizations and exact bilinear product collapse for regulation availability, spot market
  revenues and costs, and non-delivery penalties.
- Section III.E and Section III.F (Eq. (20)): piecewise hourly net-revenue structure, closed-form
  expected-profit reduction, and canonical lifting of physical schedules to full MILP solutions.

## Formalization Notes

Contrasts the acceptance-gated spot imbalance penalties `IsFeasible.wLostSpotDch_eq` and
`IsFeasible.wLostSpotCh_eq` (together with `IsFeasible.wPaidSpotCh_eq` and `wEnergy = 0`) against
the unguarded literal spot-penalty equations `IsLiteralFeasible.wLostSpotDch_eq` and
`IsLiteralFeasible.wLostSpotCh_eq` printed in Section III.E of `arXiv:2506.08472v1`, and shows
agreement of the repaired and literal objectives when `wOk = 1` and spot charging is inactive.
-/

@[expose] public section

namespace Papers.arxiv_2506_08472

open Optimization

namespace BessParams

/-! ### Exclusive hourly bidding, binary sum closure, and threshold acceptance -/

section BiddingAndAcceptance

variable {S H : Type*} {nT : ℕ} {P : BessParams S H nT} {v : BessVars S H nT}

/-- For any core-feasible solution, the total hourly bid indicator `∑ m, v.xBid h m` is binary. -/
theorem IsCoreCommonFeasible.isBinary_sum_xBid (hv : P.IsCoreCommonFeasible v) (h : H) :
    IsBinary (∑ m : BessMarket, v.xBid h m) :=
  isBinary_sum_of_le_one (fun m _ ↦ hv.xBid_isBinary h m) (hv.sum_xBid_le_one h)

/-- Mutual exclusivity of hourly bids: if `v.xBid h m₁ = 1` and `m₁ ≠ m₂`, then
`v.xBid h m₂ = 0`. -/
theorem IsCoreCommonFeasible.xBid_eq_zero_of_ne (hv : P.IsCoreCommonFeasible v)
    {h : H} {m₁ m₂ : BessMarket} (h1 : v.xBid h m₁ = 1) (hm : m₁ ≠ m₂) :
    v.xBid h m₂ = 0 :=
  eq_zero_of_ne_of_sum_le_one (fun m _ ↦ hv.xBid_isBinary h m) (hv.sum_xBid_le_one h)
    (Finset.mem_univ m₁) (Finset.mem_univ m₂) hm h1

/-- If `v.xBid h m = 1`, then the total hourly bid sum `∑ m', v.xBid h m'` equals `1`. -/
theorem IsCoreCommonFeasible.sum_xBid_eq_one_of_xBid_eq_one (hv : P.IsCoreCommonFeasible v)
    {h : H} {m : BessMarket} (h1 : v.xBid h m = 1) :
    ∑ m' : BessMarket, v.xBid h m' = 1 := by
  have hle : v.xBid h m ≤ ∑ m' : BessMarket, v.xBid h m' :=
    Finset.single_le_sum (fun m' _ ↦ (hv.xBid_isBinary h m').nonneg) (Finset.mem_univ m)
  linarith [hv.sum_xBid_le_one h]

/-- No bid can be accepted in a market where no bid was submitted: `v.xBid h m = 0` forces
`v.xBidAcc s h m = 0`. -/
theorem IsCoreCommonFeasible.xBidAcc_eq_zero_of_xBid_eq_zero (hv : P.IsCoreCommonFeasible v)
    (s : S) {h : H} {m : BessMarket} (h0 : v.xBid h m = 0) :
    v.xBidAcc s h m = 0 := by
  have hle : v.xBidAcc s h m ≤ v.xBid h m := hv.xBidAcc_le_xBid s h m
  have hnn : 0 ≤ v.xBidAcc s h m := (hv.xBidAcc_isBinary s h m).nonneg
  linarith

/-- Conversely, bid acceptance implies bid submission: `v.xBidAcc s h m = 1` forces
`v.xBid h m = 1`. -/
theorem IsCoreCommonFeasible.xBid_eq_one_of_xBidAcc_eq_one (hv : P.IsCoreCommonFeasible v)
    {s : S} {h : H} {m : BessMarket} (hacc : v.xBidAcc s h m = 1) :
    v.xBid h m = 1 := by
  have hle : v.xBidAcc s h m ≤ v.xBid h m := hv.xBidAcc_le_xBid s h m
  have hub : v.xBid h m ≤ 1 := (hv.xBid_isBinary h m).le_one
  linarith

/-- Total accepted bids in scenario `s` and hour `h` never exceed total submitted bids. -/
theorem IsCoreCommonFeasible.sum_xBidAcc_le_sum_xBid (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) :
    ∑ m : BessMarket, v.xBidAcc s h m ≤ ∑ m : BessMarket, v.xBid h m :=
  Finset.sum_le_sum fun m _ ↦ hv.xBidAcc_le_xBid s h m

/-- At most one market bid is accepted in any scenario `s` and hour `h`. -/
theorem IsCoreCommonFeasible.sum_xBidAcc_le_one (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    ∑ m : BessMarket, v.xBidAcc s h m ≤ 1 :=
  (hv.sum_xBidAcc_le_sum_xBid s h).trans (hv.sum_xBid_le_one h)

/-- The total accepted-bid indicator `∑ m, v.xBidAcc s h m` is binary. -/
theorem IsCoreCommonFeasible.isBinary_sum_xBidAcc (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) :
    IsBinary (∑ m : BessMarket, v.xBidAcc s h m) :=
  isBinary_sum_of_le_one (fun m _ ↦ hv.xBidAcc_isBinary s h m) (hv.sum_xBidAcc_le_one s h)

/-- The regulation-market accepted-bid indicator `∑ m ∈ freqMarkets, v.xBidAcc s h m` is binary. -/
theorem IsCoreCommonFeasible.isBinary_sum_freq_xBidAcc (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) :
    IsBinary (∑ m ∈ freqMarkets, v.xBidAcc s h m) :=
  isBinary_sum_subset_of_le_one (Finset.subset_univ freqMarkets)
    (fun m _ ↦ hv.xBidAcc_isBinary s h m) (hv.sum_xBidAcc_le_one s h)

/-- Mutual exclusivity of accepted bids: if `v.xBidAcc s h m₁ = 1` and `m₁ ≠ m₂`, then
`v.xBidAcc s h m₂ = 0`. -/
theorem IsCoreCommonFeasible.xBidAcc_eq_zero_of_ne (hv : P.IsCoreCommonFeasible v)
    {s : S} {h : H} {m₁ m₂ : BessMarket} (h1 : v.xBidAcc s h m₁ = 1) (hm : m₁ ≠ m₂) :
    v.xBidAcc s h m₂ = 0 :=
  eq_zero_of_ne_of_sum_le_one (fun m _ ↦ hv.xBidAcc_isBinary s h m) (hv.sum_xBidAcc_le_one s h)
    (Finset.mem_univ m₁) (Finset.mem_univ m₂) hm h1

/-- Whenever a bid is submitted in hour `h` (`v.xBid h m = 1`), the hourly bid price `v.xPrice h`
lies in `[P.bidMin, P.bidMax]`. -/
theorem IsCoreCommonFeasible.xPrice_mem_Icc_of_xBid_eq_one (hv : P.IsCoreCommonFeasible v)
    {h : H} {m : BessMarket} (h1 : v.xBid h m = 1) :
    v.xPrice h ∈ Set.Icc P.bidMin P.bidMax := by
  refine ⟨?_, hv.xPrice_le_bidMax h⟩
  have hmin := hv.bidMin_mul_sum_xBid_le_xPrice h
  rw [hv.sum_xBid_eq_one_of_xBid_eq_one h1, mul_one] at hmin
  exact hmin

/-- For every hour `h`, the hourly bid price `v.xPrice h` lies in `[0, P.bidMax]`. -/
theorem IsCoreCommonFeasible.xPrice_mem_Icc_zero_bidMax (hv : P.IsCoreCommonFeasible v) (h : H) :
    v.xPrice h ∈ Set.Icc 0 P.bidMax :=
  ⟨hv.xPrice_nonneg h, hv.xPrice_le_bidMax h⟩

/-- Necessary price condition for bid acceptance: if `v.xBidAcc s h m = 1`, then
`v.xPrice h ≤ P.priceMax s h m`. -/
theorem IsCoreCommonFeasible.xPrice_le_priceMax_of_xBidAcc_eq_one (hv : P.IsCoreCommonFeasible v)
    {s : S} {h : H} {m : BessMarket} (hacc : v.xBidAcc s h m = 1) :
    v.xPrice h ≤ P.priceMax s h m := by
  have hle := hv.xPrice_sub_priceMax_le s h m
  rw [hacc, sub_self, mul_zero] at hle
  linarith

/-- Necessary price condition for bid rejection: if a bid is submitted (`v.xBid h m = 1`) but not
accepted (`v.xBidAcc s h m = 0`), then `P.priceMax s h m ≤ v.xPrice h`. -/
theorem IsCoreCommonFeasible.priceMax_le_xPrice_of_xBid_eq_one_of_xBidAcc_eq_zero
    (hv : P.IsCoreCommonFeasible v) {s : S} {h : H} {m : BessMarket}
    (hbid : v.xBid h m = 1) (hacc : v.xBidAcc s h m = 0) :
    P.priceMax s h m ≤ v.xPrice h := by
  have hsum_price : ∑ m' : BessMarket, P.priceMax s h m' * v.xBid h m' = P.priceMax s h m := by
    rw [Finset.sum_eq_single m]
    · rw [hbid, mul_one]
    · intro m' _ hm'
      rw [hv.xBid_eq_zero_of_ne hbid hm'.symm, mul_zero]
    · intro hm
      exact absurd (Finset.mem_univ m) hm
  have hsum_acc : ∑ m' : BessMarket, v.xBidAcc s h m' = 0 := by
    rw [Finset.sum_eq_single m]
    · exact hacc
    · intro m' _ hm'
      exact hv.xBidAcc_eq_zero_of_xBid_eq_zero s (hv.xBid_eq_zero_of_ne hbid hm'.symm)
    · intro hm
      exact absurd (Finset.mem_univ m) hm
  have hle := hv.price_sub_xPrice_le s h
  rw [hsum_price, hsum_acc, mul_zero] at hle
  linarith

/-- Strict-threshold acceptance exactness: if a bid is submitted (`v.xBid h m = 1`) at a bid price
strictly below the clearing threshold (`v.xPrice h < P.priceMax s h m`), the bid must be accepted
(`v.xBidAcc s h m = 1`). -/
theorem IsCoreCommonFeasible.xBidAcc_eq_one_of_xPrice_lt (hv : P.IsCoreCommonFeasible v)
    {s : S} {h : H} {m : BessMarket} (hbid : v.xBid h m = 1)
    (hlt : v.xPrice h < P.priceMax s h m) :
    v.xBidAcc s h m = 1 := by
  rcases (isBinary_iff (v.xBidAcc s h m)).mp (hv.xBidAcc_isBinary s h m) with h0 | h1
  · exfalso
    linarith [hv.priceMax_le_xPrice_of_xBid_eq_one_of_xBidAcc_eq_zero hbid h0]
  · exact h1

/-- Strict-threshold rejection exactness: if the clearing threshold is strictly below the bid price
(`P.priceMax s h m < v.xPrice h`), the bid cannot be accepted (`v.xBidAcc s h m = 0`). -/
theorem IsCoreCommonFeasible.xBidAcc_eq_zero_of_priceMax_lt (hv : P.IsCoreCommonFeasible v)
    {s : S} {h : H} {m : BessMarket} (hlt : P.priceMax s h m < v.xPrice h) :
    v.xBidAcc s h m = 0 := by
  rcases (isBinary_iff (v.xBidAcc s h m)).mp (hv.xBidAcc_isBinary s h m) with h0 | h1
  · exact h0
  · exfalso
    linarith [hv.xPrice_le_priceMax_of_xBidAcc_eq_one h1]

end BiddingAndAcceptance

/-! ### Glover Big-$M$ bridges and exact bilinear payment collapse -/

section GloverBridgesAndCollapse

variable {S H : Type*} {nT : ℕ} {P : BessParams S H nT} {v : BessVars S H nT}

/-- Regulation availability payment constraints in `IsCoreCommonFeasible` form a Glover Big-$M$
linearization of `(P.pMax * v.xPrice h) * ∑ m ∈ freqMarkets, v.xBidAcc s h m`. -/
theorem IsCoreCommonFeasible.isGloverBigM_wAvail (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    IsGloverBigM (P.pMax * v.xPrice h) P.bigM
      (∑ m ∈ freqMarkets, v.xBidAcc s h m) (v.wAvail s h) :=
  (isGloverBigM_iff _ _ _ _).mpr ⟨hv.wAvail_nonneg s h, hv.wAvail_le_pMax_mul_xPrice s h,
    hv.wAvail_le_bigM_mul_sum_freq s h, hv.pMax_mul_xPrice_sub_bigM_le_wAvail s h⟩

/-- Spot discharge payment constraints in `IsCoreCommonFeasible` form a Glover Big-$M$
linearization of `(P.eSpot * P.priceMax s h .spotDch) * v.xBidAcc s h .spotDch`. -/
theorem IsCoreCommonFeasible.isGloverBigM_wSpotDch (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) :
    IsGloverBigM (P.eSpot * P.priceMax s h .spotDch) P.bigM
      (v.xBidAcc s h .spotDch) (v.wSpotDch s h) :=
  (isGloverBigM_iff _ _ _ _).mpr ⟨hv.wSpotDch_nonneg s h, hv.wSpotDch_le_eSpot_mul_priceMax s h,
    hv.wSpotDch_le_bigM_mul_xBidAcc s h, hv.eSpot_mul_priceMax_sub_bigM_le_wSpotDch s h⟩

/-- Spot charge payment constraints in `IsCoreCommonFeasible` form a Glover Big-$M$ linearization
of `(P.eSpot * P.priceMax s h .spotCh) * v.xBidAcc s h .spotCh`. -/
theorem IsCoreCommonFeasible.isGloverBigM_wSpotCh (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) :
    IsGloverBigM (P.eSpot * P.priceMax s h .spotCh) P.bigM
      (v.xBidAcc s h .spotCh) (v.wSpotCh s h) :=
  (isGloverBigM_iff _ _ _ _).mpr ⟨hv.wSpotCh_nonneg s h, hv.wSpotCh_le_eSpot_mul_priceMax s h,
    hv.wSpotCh_le_bigM_mul_xBidAcc s h, hv.eSpot_mul_priceMax_sub_bigM_le_wSpotCh s h⟩

/-- Realized availability revenue constraints in `IsCoreCommonFeasible` form a Glover Big-$M$
linearization of `v.wAvail s h * v.wOk s h`. -/
theorem IsCoreCommonFeasible.isGloverBigM_wWonAvail (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) :
    IsGloverBigM (v.wAvail s h) P.bigM (v.wOk s h) (v.wWonAvail s h) :=
  (isGloverBigM_iff _ _ _ _).mpr ⟨hv.wWonAvail_nonneg s h, hv.wWonAvail_le_wAvail s h,
    hv.wWonAvail_le_bigM_mul_wOk s h, hv.wAvail_sub_bigM_le_wWonAvail s h⟩

/-- Forfeited availability penalty constraints in `IsCoreCommonFeasible` form a complementary
Glover Big-$M$ linearization of `v.wAvail s h * (1 - v.wOk s h)`. -/
theorem IsCoreCommonFeasible.isComplGloverBigM_wLostAvail (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) :
    IsComplGloverBigM (v.wAvail s h) P.bigM (v.wOk s h) (v.wLostAvail s h) :=
  (isComplGloverBigM_iff _ _ _ _).mpr ⟨hv.wLostAvail_nonneg s h, hv.wLostAvail_le_wAvail s h,
    hv.wLostAvail_le_bigM_mul_one_sub_wOk s h, hv.wAvail_sub_bigM_mul_wOk_le_wLostAvail s h⟩

/-- Realized spot discharge revenue constraints in `IsCoreCommonFeasible` form a Glover Big-$M$
linearization of `v.wSpotDch s h * v.wOk s h`. -/
theorem IsCoreCommonFeasible.isGloverBigM_wWonSpotDch (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) :
    IsGloverBigM (v.wSpotDch s h) P.bigM (v.wOk s h) (v.wWonSpotDch s h) :=
  (isGloverBigM_iff _ _ _ _).mpr ⟨hv.wWonSpotDch_nonneg s h, hv.wWonSpotDch_le_wSpotDch s h,
    hv.wWonSpotDch_le_bigM_mul_wOk s h, hv.wSpotDch_sub_bigM_le_wWonSpotDch s h⟩

/-- Realized spot charge purchase cost constraints in `IsFeasible` form a Glover Big-$M$
linearization of `v.wSpotCh s h * v.wOk s h`. -/
theorem IsFeasible.isGloverBigM_wPaidSpotCh (hv : P.IsFeasible v) (s : S) (h : H) :
    IsGloverBigM (v.wSpotCh s h) P.bigM (v.wOk s h) (v.wPaidSpotCh s h) :=
  (isGloverBigM_iff _ _ _ _).mpr ⟨hv.wPaidSpotCh_nonneg s h, hv.wPaidSpotCh_le_wSpotCh s h,
    hv.wPaidSpotCh_le_bigM s h, hv.wSpotCh_sub_bigM_le_wPaidSpotCh s h⟩

/-- Acceptance-gated spot discharge penalty constraints in `IsFeasible` form a complementary Glover
Big-$M$ linearization of `(P.penUp s h * P.eSpot * v.xBidAcc s h .spotDch) * (1 - v.wOk s h)`. -/
theorem IsFeasible.isComplGloverBigM_wLostSpotDch (hv : P.IsFeasible v) (s : S) (h : H) :
    IsComplGloverBigM (P.penUp s h * P.eSpot * v.xBidAcc s h .spotDch) P.bigM
      (v.wOk s h) (v.wLostSpotDch s h) :=
  (isComplGloverBigM_iff _ _ _ _).mpr ⟨hv.core.wLostSpotDch_nonneg s h,
    hv.wLostSpotDch_le_pen s h, hv.wLostSpotDch_le_bigM s h, hv.pen_sub_bigM_le_wLostSpotDch s h⟩

/-- Acceptance-gated spot charge penalty constraints in `IsFeasible` form a complementary Glover
Big-$M$ linearization of `(P.penDown s h * P.eSpot * v.xBidAcc s h .spotCh) * (1 - v.wOk s h)`. -/
theorem IsFeasible.isComplGloverBigM_wLostSpotCh (hv : P.IsFeasible v) (s : S) (h : H) :
    IsComplGloverBigM (P.penDown s h * P.eSpot * v.xBidAcc s h .spotCh) P.bigM
      (v.wOk s h) (v.wLostSpotCh s h) :=
  (isComplGloverBigM_iff _ _ _ _).mpr ⟨hv.core.wLostSpotCh_nonneg s h,
    hv.wLostSpotCh_le_pen s h, hv.wLostSpotCh_le_bigM s h, hv.pen_sub_bigM_le_wLostSpotCh s h⟩

/-- Literal spot discharge penalty constraints in `IsLiteralFeasible` form a complementary Glover
Big-$M$ linearization of `(P.penUp s h * P.eSpot) * (1 - v.wOk s h)` without an acceptance gate. -/
theorem IsLiteralFeasible.isComplGloverBigM_wLostSpotDch (hv : P.IsLiteralFeasible v)
    (s : S) (h : H) :
    IsComplGloverBigM (P.penUp s h * P.eSpot) P.bigM (v.wOk s h) (v.wLostSpotDch s h) :=
  (isComplGloverBigM_iff _ _ _ _).mpr ⟨hv.core.wLostSpotDch_nonneg s h,
    hv.wLostSpotDch_le_pen s h, hv.wLostSpotDch_le_bigM s h, hv.pen_sub_bigM_le_wLostSpotDch s h⟩

/-- Literal spot charge penalty constraints in `IsLiteralFeasible` form a complementary Glover
Big-$M$ linearization of `(P.penDown s h * P.eSpot) * (1 - v.wOk s h)` without an acceptance
gate. -/
theorem IsLiteralFeasible.isComplGloverBigM_wLostSpotCh (hv : P.IsLiteralFeasible v)
    (s : S) (h : H) :
    IsComplGloverBigM (P.penDown s h * P.eSpot) P.bigM (v.wOk s h) (v.wLostSpotCh s h) :=
  (isComplGloverBigM_iff _ _ _ _).mpr ⟨hv.core.wLostSpotCh_nonneg s h,
    hv.wLostSpotCh_le_pen s h, hv.wLostSpotCh_le_bigM s h, hv.pen_sub_bigM_le_wLostSpotCh s h⟩

/-- Exact bilinear collapse of the regulation availability payment `v.wAvail s h`. -/
theorem IsCoreCommonFeasible.wAvail_eq (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    v.wAvail s h = P.pMax * v.xPrice h * (∑ m ∈ freqMarkets, v.xBidAcc s h m) :=
  (hv.isGloverBigM_wAvail s h).eq_mul (hv.isBinary_sum_freq_xBidAcc s h)

/-- Exact bilinear collapse of the spot discharge payment `v.wSpotDch s h`. -/
theorem IsCoreCommonFeasible.wSpotDch_eq (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    v.wSpotDch s h = P.eSpot * P.priceMax s h .spotDch * v.xBidAcc s h .spotDch :=
  (hv.isGloverBigM_wSpotDch s h).eq_mul (hv.xBidAcc_isBinary s h .spotDch)

/-- Exact bilinear collapse of the spot charge payment `v.wSpotCh s h`. -/
theorem IsCoreCommonFeasible.wSpotCh_eq (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    v.wSpotCh s h = P.eSpot * P.priceMax s h .spotCh * v.xBidAcc s h .spotCh :=
  (hv.isGloverBigM_wSpotCh s h).eq_mul (hv.xBidAcc_isBinary s h .spotCh)

/-- Exact bilinear collapse of realized availability revenue `v.wWonAvail s h`. -/
theorem IsCoreCommonFeasible.wWonAvail_eq (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    v.wWonAvail s h = v.wAvail s h * v.wOk s h :=
  (hv.isGloverBigM_wWonAvail s h).eq_mul (hv.wOk_isBinary s h)

/-- Exact bilinear collapse of forfeited availability penalty `v.wLostAvail s h`. -/
theorem IsCoreCommonFeasible.wLostAvail_eq (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    v.wLostAvail s h = v.wAvail s h * (1 - v.wOk s h) :=
  (hv.isComplGloverBigM_wLostAvail s h).eq_mul_one_sub (hv.wOk_isBinary s h)

/-- Conservation of availability payments across fulfillment outcomes:
`v.wWonAvail s h + v.wLostAvail s h = v.wAvail s h`. -/
theorem IsCoreCommonFeasible.wWonAvail_add_wLostAvail (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) :
    v.wWonAvail s h + v.wLostAvail s h = v.wAvail s h :=
  (hv.isGloverBigM_wWonAvail s h).add_eq_of_compl (hv.wOk_isBinary s h)
    (hv.isComplGloverBigM_wLostAvail s h)

/-- Exact bilinear collapse of realized spot discharge revenue `v.wWonSpotDch s h`. -/
theorem IsCoreCommonFeasible.wWonSpotDch_eq (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    v.wWonSpotDch s h = v.wSpotDch s h * v.wOk s h :=
  (hv.isGloverBigM_wWonSpotDch s h).eq_mul (hv.wOk_isBinary s h)

/-- Exact bilinear collapse of realized spot charge purchase cost `v.wPaidSpotCh s h`. -/
theorem IsFeasible.wPaidSpotCh_eq (hv : P.IsFeasible v) (s : S) (h : H) :
    v.wPaidSpotCh s h = v.wSpotCh s h * v.wOk s h :=
  (hv.isGloverBigM_wPaidSpotCh s h).eq_mul (hv.core.wOk_isBinary s h)

/-- Exact bilinear collapse of the acceptance-gated spot discharge non-delivery penalty
`v.wLostSpotDch s h` under `IsFeasible`. -/
theorem IsFeasible.wLostSpotDch_eq (hv : P.IsFeasible v) (s : S) (h : H) :
    v.wLostSpotDch s h = P.penUp s h * P.eSpot * v.xBidAcc s h .spotDch * (1 - v.wOk s h) :=
  (hv.isComplGloverBigM_wLostSpotDch s h).eq_mul_one_sub (hv.core.wOk_isBinary s h)

/-- Exact bilinear collapse of the acceptance-gated spot charge non-delivery penalty
`v.wLostSpotCh s h` under `IsFeasible`. -/
theorem IsFeasible.wLostSpotCh_eq (hv : P.IsFeasible v) (s : S) (h : H) :
    v.wLostSpotCh s h = P.penDown s h * P.eSpot * v.xBidAcc s h .spotCh * (1 - v.wOk s h) :=
  (hv.isComplGloverBigM_wLostSpotCh s h).eq_mul_one_sub (hv.core.wOk_isBinary s h)

/-- Exact bilinear collapse of the unguarded spot discharge penalty `v.wLostSpotDch s h` under
`IsLiteralFeasible`. -/
theorem IsLiteralFeasible.wLostSpotDch_eq (hv : P.IsLiteralFeasible v) (s : S) (h : H) :
    v.wLostSpotDch s h = P.penUp s h * P.eSpot * (1 - v.wOk s h) :=
  (hv.isComplGloverBigM_wLostSpotDch s h).eq_mul_one_sub (hv.core.wOk_isBinary s h)

/-- Exact bilinear collapse of the unguarded spot charge penalty `v.wLostSpotCh s h` under
`IsLiteralFeasible`. -/
theorem IsLiteralFeasible.wLostSpotCh_eq (hv : P.IsLiteralFeasible v) (s : S) (h : H) :
    v.wLostSpotCh s h = P.penDown s h * P.eSpot * (1 - v.wOk s h) :=
  (hv.isComplGloverBigM_wLostSpotCh s h).eq_mul_one_sub (hv.core.wOk_isBinary s h)

end GloverBridgesAndCollapse

/-! ### Piecewise hourly net revenue and closed-form objective reduction -/

section ObjectiveReduction

variable {S H : Type*} {nT : ℕ}

/-- Closed-form bilinear hourly net revenue expressed purely in terms of `(xPrice, xBidAcc, wOk)`,
combining fulfilled regulation and spot net earnings when `wOk = 1` with forfeited availability
and spot imbalance penalties when `wOk = 0`. -/
noncomputable def exactHourlyNetRevenue (P : BessParams S H nT) (xPrice : H → ℝ)
    (xBidAcc : S → H → BessMarket → ℝ) (wOk : S → H → ℝ) (s : S) (h : H) : ℝ :=
  (P.pMax * xPrice h * (∑ m ∈ freqMarkets, xBidAcc s h m) +
    P.eSpot * P.priceMax s h .spotDch * xBidAcc s h .spotDch -
    P.eSpot * P.priceMax s h .spotCh * xBidAcc s h .spotCh) * wOk s h -
  (P.pMax * xPrice h * (∑ m ∈ freqMarkets, xBidAcc s h m) +
    P.penUp s h * P.eSpot * xBidAcc s h .spotDch +
    P.penDown s h * P.eSpot * xBidAcc s h .spotCh) * (1 - wOk s h)

lemma exactHourlyNetRevenue_def (P : BessParams S H nT) (xPrice : H → ℝ)
    (xBidAcc : S → H → BessMarket → ℝ) (wOk : S → H → ℝ) (s : S) (h : H) :
    P.exactHourlyNetRevenue xPrice xBidAcc wOk s h =
      (P.pMax * xPrice h * (∑ m ∈ freqMarkets, xBidAcc s h m) +
        P.eSpot * P.priceMax s h .spotDch * xBidAcc s h .spotDch -
        P.eSpot * P.priceMax s h .spotCh * xBidAcc s h .spotCh) * wOk s h -
      (P.pMax * xPrice h * (∑ m ∈ freqMarkets, xBidAcc s h m) +
        P.penUp s h * P.eSpot * xBidAcc s h .spotDch +
        P.penDown s h * P.eSpot * xBidAcc s h .spotCh) * (1 - wOk s h) := rfl

@[simp, grind =]
lemma exactHourlyNetRevenue_noDc (P : BessParams S H nT) (xPrice : H → ℝ)
    (xBidAcc : S → H → BessMarket → ℝ) (wOk : S → H → ℝ) (s : S) (h : H) :
    P.noDc.exactHourlyNetRevenue xPrice xBidAcc wOk s h =
      P.exactHourlyNetRevenue xPrice xBidAcc wOk s h := rfl

/-- When the energy promise is fulfilled (`v.wOk s h = 1`), hourly net revenue equals availability
plus spot discharge earnings minus spot charging purchase cost. -/
theorem IsFeasible.hourlyNetRevenue_of_wOk_eq_one {P : BessParams S H nT} {v : BessVars S H nT}
    (hv : P.IsFeasible v) {s : S} {h : H} (hok : v.wOk s h = 1) :
    v.hourlyNetRevenue s h = v.wAvail s h + v.wSpotDch s h - v.wSpotCh s h := by
  rw [BessVars.hourlyNetRevenue_def, hv.core.wWonAvail_eq s h, hv.core.wWonSpotDch_eq s h,
    hv.core.wLostAvail_eq s h, hv.wPaidSpotCh_eq s h, hv.wLostSpotDch_eq s h,
    hv.wLostSpotCh_eq s h, hok]
  ring

/-- When the energy promise fails (`v.wOk s h = 0`), hourly net revenue equals minus the sum of
forfeited availability and acceptance-gated spot imbalance penalties. -/
theorem IsFeasible.hourlyNetRevenue_of_wOk_eq_zero {P : BessParams S H nT} {v : BessVars S H nT}
    (hv : P.IsFeasible v) {s : S} {h : H} (hok : v.wOk s h = 0) :
    v.hourlyNetRevenue s h =
      -(v.wAvail s h + P.penUp s h * P.eSpot * v.xBidAcc s h .spotDch +
        P.penDown s h * P.eSpot * v.xBidAcc s h .spotCh) := by
  rw [BessVars.hourlyNetRevenue_def, hv.core.wWonAvail_eq s h, hv.core.wWonSpotDch_eq s h,
    hv.core.wLostAvail_eq s h, hv.wPaidSpotCh_eq s h, hv.wLostSpotDch_eq s h,
    hv.wLostSpotCh_eq s h, hok]
  ring

/-- Piecewise representation of hourly net revenue for any feasible solution according to whether
`v.wOk s h = 1` or `v.wOk s h = 0`. -/
theorem IsFeasible.hourlyNetRevenue_eq_ite {P : BessParams S H nT} {v : BessVars S H nT}
    (hv : P.IsFeasible v) (s : S) (h : H) :
    v.hourlyNetRevenue s h =
      if v.wOk s h = 1 then
        v.wAvail s h + v.wSpotDch s h - v.wSpotCh s h
      else
        -(v.wAvail s h + P.penUp s h * P.eSpot * v.xBidAcc s h .spotDch +
          P.penDown s h * P.eSpot * v.xBidAcc s h .spotCh) := by
  split_ifs with h1
  · exact hv.hourlyNetRevenue_of_wOk_eq_one h1
  · exact hv.hourlyNetRevenue_of_wOk_eq_zero ((hv.core.wOk_isBinary s h).eq_zero_of_ne_one h1)

/-- For every feasible MILP solution, `v.hourlyNetRevenue s h` collapses to
`P.exactHourlyNetRevenue v.xPrice v.xBidAcc v.wOk s h`. -/
theorem IsFeasible.hourlyNetRevenue_eq_exact {P : BessParams S H nT} {v : BessVars S H nT}
    (hv : P.IsFeasible v) (s : S) (h : H) :
    v.hourlyNetRevenue s h = P.exactHourlyNetRevenue v.xPrice v.xBidAcc v.wOk s h := by
  rw [BessVars.hourlyNetRevenue_def, exactHourlyNetRevenue_def,
    hv.core.wWonAvail_eq s h, hv.core.wWonSpotDch_eq s h,
    hv.core.wLostAvail_eq s h, hv.wPaidSpotCh_eq s h,
    hv.wLostSpotDch_eq s h, hv.wLostSpotCh_eq s h,
    hv.core.wAvail_eq s h, hv.core.wSpotDch_eq s h, hv.core.wSpotCh_eq s h]
  ring

/-- Closed-form reduction of `P.repairedObjective v` for any feasible solution strictly in terms
of `(v.xPrice, v.xBidAcc, v.wOk)` and the exogenous parameters `P`. -/
theorem IsFeasible.repairedObjective_eq_exact [Fintype S] [Fintype H]
    {P : BessParams S H nT} {v : BessVars S H nT} (hv : P.IsFeasible v) :
    P.repairedObjective v =
      ∑ s : S, P.prob s *
        ((∑ h : H, P.exactHourlyNetRevenue v.xPrice v.xBidAcc v.wOk s h) -
         (∑ t : Fin nT, ∑ m : BessMarket, P.degCost s t m * v.xBidAcc s (P.hourOf t) m)) := by
  rw [BessParams.repairedObjective_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsum : ∑ h : H, v.hourlyNetRevenue s h =
      ∑ h : H, P.exactHourlyNetRevenue v.xPrice v.xBidAcc v.wOk s h :=
    Finset.sum_congr rfl fun h _ ↦ hv.hourlyNetRevenue_eq_exact s h
  rw [hsum]

/-- On a single feasible vector `v`, whenever spot charging is never accepted
(`∀ s h, v.xBidAcc s h .spotCh = 0`), `v.wPaidSpotCh` and `v.wEnergy` both vanish, so
`P.repairedObjective v` and `P.literalObjective v` evaluate identically on `v`. -/
theorem repairedObjective_eq_literalObjective_of_no_spotCh [Fintype S] [Fintype H]
    {P : BessParams S H nT} {v : BessVars S H nT} (hv : P.IsFeasible v)
    (hspot : ∀ s h, v.xBidAcc s h .spotCh = 0) :
    P.repairedObjective v = P.literalObjective v := by
  rw [BessParams.repairedObjective_def, BessParams.literalObjective_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hpaid : ∀ h : H, v.wPaidSpotCh s h = 0 := fun h ↦ by
    rw [hv.wPaidSpotCh_eq s h, hv.core.wSpotCh_eq s h, hspot s h]
    ring
  have hrev : ∑ h : H, v.hourlyNetRevenue s h =
      (∑ h : H, (v.wWonAvail s h + v.wWonSpotDch s h)) -
      (∑ h : H, (v.wLostAvail s h + v.wLostSpotDch s h + v.wLostSpotCh s h)) +
      (∑ h : H, v.wEnergy s h) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [BessVars.hourlyNetRevenue_def, hpaid h, hv.wEnergy_eq_zero s h]
    ring
  rw [hrev]

/-- When `P.IsFeasible v`, every hour is fulfilled (`∀ s h, v.wOk s h = 1`), and spot charging is
never accepted (`∀ s h, v.xBidAcc s h .spotCh = 0`), both `P.repairedObjective v` and
`P.literalObjective v` reduce to availability plus spot-discharge revenue minus degradation costs,
hence coincide. -/
theorem repairedObjective_eq_literalObjective_of_no_spotCh_and_wOk_one [Fintype S] [Fintype H]
    {P : BessParams S H nT} {v : BessVars S H nT} (hv : P.IsFeasible v)
    (hok : ∀ s h, v.wOk s h = 1) (hspot : ∀ s h, v.xBidAcc s h .spotCh = 0) :
    P.repairedObjective v = P.literalObjective v := by
  rw [BessParams.repairedObjective_def, BessParams.literalObjective_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hrev : ∑ h : H, v.hourlyNetRevenue s h =
      (∑ h : H, (v.wWonAvail s h + v.wWonSpotDch s h)) -
      (∑ h : H, (v.wLostAvail s h + v.wLostSpotDch s h + v.wLostSpotCh s h)) +
      (∑ h : H, v.wEnergy s h) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [hv.hourlyNetRevenue_of_wOk_eq_one (hok s h), hv.core.wWonAvail_eq s h,
      hv.core.wWonSpotDch_eq s h, hv.core.wLostAvail_eq s h, hv.wLostSpotDch_eq s h,
      hv.wLostSpotCh_eq s h, hv.core.wSpotCh_eq s h, hv.wEnergy_eq_zero s h,
      hok s h, hspot s h]
    ring
  rw [hrev]

/-- Across a repaired-feasible solution `v` and a literal-feasible solution `v'` sharing the same
price, acceptance, and fulfillment decisions `(xPrice, xBidAcc, wOk)` with `v'.wEnergy = 0`, if
`∀ s h, v.wOk s h = 1` and `∀ s h, v.xBidAcc s h .spotCh = 0`, then `P.repairedObjective v` equals
`P.literalObjective v'`. -/
theorem repairedObjective_eq_literalObjective_of_isLiteralFeasible [Fintype S] [Fintype H]
    {P : BessParams S H nT} {v v' : BessVars S H nT}
    (hv : P.IsFeasible v) (hv' : P.IsLiteralFeasible v')
    (hprice : v'.xPrice = v.xPrice) (hacc : v'.xBidAcc = v.xBidAcc) (hwok : v'.wOk = v.wOk)
    (henergy : ∀ s h, v'.wEnergy s h = 0)
    (hok : ∀ s h, v.wOk s h = 1) (hspot : ∀ s h, v.xBidAcc s h .spotCh = 0) :
    P.repairedObjective v = P.literalObjective v' := by
  rw [BessParams.repairedObjective_def, BessParams.literalObjective_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hrev : ∑ h : H, v.hourlyNetRevenue s h =
      (∑ h : H, (v'.wWonAvail s h + v'.wWonSpotDch s h)) -
      (∑ h : H, (v'.wLostAvail s h + v'.wLostSpotDch s h + v'.wLostSpotCh s h)) +
      (∑ h : H, v'.wEnergy s h) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [hv.hourlyNetRevenue_of_wOk_eq_one (hok s h),
      hv.core.wAvail_eq s h, hv.core.wSpotDch_eq s h, hv.core.wSpotCh_eq s h,
      hv'.core.wWonAvail_eq s h, hv'.core.wWonSpotDch_eq s h, hv'.core.wLostAvail_eq s h,
      hv'.wLostSpotDch_eq s h, hv'.wLostSpotCh_eq s h,
      hv'.core.wAvail_eq s h, hv'.core.wSpotDch_eq s h,
      hprice, hacc, hwok, henergy s h, hok s h, hspot s h]
    ring
  rw [hrev, hacc]

end ObjectiveReduction

/-! ### Canonical payment lift constructor and physical-schedule feasibility -/

section CanonicalPaymentLift

variable {S H : Type*} {nT : ℕ}

/-- Canonical lifting of a physical bidding/dispatch/SOC schedule `v` to a full `BessVars` vector
by setting all nine linearized payment and penalty variables to their exact bilinear products and
setting the auxiliary variables `wEnergy`, `sSocTargetPos`, and `sSocTargetNeg` to `0`. -/
noncomputable def withCanonicalPayments (P : BessParams S H nT) (v : BessVars S H nT) :
    BessVars S H nT where
  xBid := v.xBid
  xPrice := v.xPrice
  xBidAcc := v.xBidAcc
  zDch := v.zDch
  zCh := v.zCh
  zNet := v.zNet
  sDch := v.sDch
  sCh := v.sCh
  zSoc := v.zSoc
  wOk := v.wOk
  wAvail s h := P.pMax * v.xPrice h * (∑ m ∈ freqMarkets, v.xBidAcc s h m)
  wSpotDch s h := P.eSpot * P.priceMax s h .spotDch * v.xBidAcc s h .spotDch
  wSpotCh s h := P.eSpot * P.priceMax s h .spotCh * v.xBidAcc s h .spotCh
  wWonAvail s h := P.pMax * v.xPrice h * (∑ m ∈ freqMarkets, v.xBidAcc s h m) * v.wOk s h
  wLostAvail s h := P.pMax * v.xPrice h * (∑ m ∈ freqMarkets, v.xBidAcc s h m) * (1 - v.wOk s h)
  wWonSpotDch s h := P.eSpot * P.priceMax s h .spotDch * v.xBidAcc s h .spotDch * v.wOk s h
  wPaidSpotCh s h := P.eSpot * P.priceMax s h .spotCh * v.xBidAcc s h .spotCh * v.wOk s h
  wLostSpotDch s h := P.penUp s h * P.eSpot * v.xBidAcc s h .spotDch * (1 - v.wOk s h)
  wLostSpotCh s h := P.penDown s h * P.eSpot * v.xBidAcc s h .spotCh * (1 - v.wOk s h)
  wEnergy := 0
  sSocTargetPos := 0
  sSocTargetNeg := 0

lemma withCanonicalPayments_def (P : BessParams S H nT) (v : BessVars S H nT) :
    P.withCanonicalPayments v =
      { xBid := v.xBid, xPrice := v.xPrice, xBidAcc := v.xBidAcc
        zDch := v.zDch, zCh := v.zCh, zNet := v.zNet, sDch := v.sDch, sCh := v.sCh
        zSoc := v.zSoc, wOk := v.wOk
        wAvail := fun s h ↦ P.pMax * v.xPrice h * (∑ m ∈ freqMarkets, v.xBidAcc s h m)
        wSpotDch := fun s h ↦ P.eSpot * P.priceMax s h .spotDch * v.xBidAcc s h .spotDch
        wSpotCh := fun s h ↦ P.eSpot * P.priceMax s h .spotCh * v.xBidAcc s h .spotCh
        wWonAvail := fun s h ↦
          P.pMax * v.xPrice h * (∑ m ∈ freqMarkets, v.xBidAcc s h m) * v.wOk s h
        wLostAvail := fun s h ↦
          P.pMax * v.xPrice h * (∑ m ∈ freqMarkets, v.xBidAcc s h m) * (1 - v.wOk s h)
        wWonSpotDch := fun s h ↦
          P.eSpot * P.priceMax s h .spotDch * v.xBidAcc s h .spotDch * v.wOk s h
        wPaidSpotCh := fun s h ↦
          P.eSpot * P.priceMax s h .spotCh * v.xBidAcc s h .spotCh * v.wOk s h
        wLostSpotDch := fun s h ↦
          P.penUp s h * P.eSpot * v.xBidAcc s h .spotDch * (1 - v.wOk s h)
        wLostSpotCh := fun s h ↦
          P.penDown s h * P.eSpot * v.xBidAcc s h .spotCh * (1 - v.wOk s h)
        wEnergy := 0, sSocTargetPos := 0, sSocTargetNeg := 0 } := rfl

@[simp, grind =] lemma withCanonicalPayments_xBid (P : BessParams S H nT) (v : BessVars S H nT) :
    (P.withCanonicalPayments v).xBid = v.xBid := rfl
@[simp, grind =] lemma withCanonicalPayments_xPrice (P : BessParams S H nT) (v : BessVars S H nT) :
    (P.withCanonicalPayments v).xPrice = v.xPrice := rfl
@[simp, grind =] lemma withCanonicalPayments_xBidAcc (P : BessParams S H nT)
    (v : BessVars S H nT) : (P.withCanonicalPayments v).xBidAcc = v.xBidAcc := rfl
@[simp, grind =] lemma withCanonicalPayments_zDch (P : BessParams S H nT) (v : BessVars S H nT) :
    (P.withCanonicalPayments v).zDch = v.zDch := rfl
@[simp, grind =] lemma withCanonicalPayments_zCh (P : BessParams S H nT) (v : BessVars S H nT) :
    (P.withCanonicalPayments v).zCh = v.zCh := rfl
@[simp, grind =] lemma withCanonicalPayments_zNet (P : BessParams S H nT) (v : BessVars S H nT) :
    (P.withCanonicalPayments v).zNet = v.zNet := rfl
@[simp, grind =] lemma withCanonicalPayments_sDch (P : BessParams S H nT) (v : BessVars S H nT) :
    (P.withCanonicalPayments v).sDch = v.sDch := rfl
@[simp, grind =] lemma withCanonicalPayments_sCh (P : BessParams S H nT) (v : BessVars S H nT) :
    (P.withCanonicalPayments v).sCh = v.sCh := rfl
@[simp, grind =] lemma withCanonicalPayments_zSoc (P : BessParams S H nT) (v : BessVars S H nT) :
    (P.withCanonicalPayments v).zSoc = v.zSoc := rfl
@[simp, grind =] lemma withCanonicalPayments_wOk (P : BessParams S H nT) (v : BessVars S H nT) :
    (P.withCanonicalPayments v).wOk = v.wOk := rfl

@[simp, grind =] lemma withCanonicalPayments_wAvail (P : BessParams S H nT) (v : BessVars S H nT)
    (s : S) (h : H) : (P.withCanonicalPayments v).wAvail s h =
      P.pMax * v.xPrice h * (∑ m ∈ freqMarkets, v.xBidAcc s h m) := rfl
@[simp, grind =] lemma withCanonicalPayments_wSpotDch (P : BessParams S H nT) (v : BessVars S H nT)
    (s : S) (h : H) : (P.withCanonicalPayments v).wSpotDch s h =
      P.eSpot * P.priceMax s h .spotDch * v.xBidAcc s h .spotDch := rfl
@[simp, grind =] lemma withCanonicalPayments_wSpotCh (P : BessParams S H nT) (v : BessVars S H nT)
    (s : S) (h : H) : (P.withCanonicalPayments v).wSpotCh s h =
      P.eSpot * P.priceMax s h .spotCh * v.xBidAcc s h .spotCh := rfl
@[simp, grind =] lemma withCanonicalPayments_wWonAvail (P : BessParams S H nT) (v : BessVars S H nT)
    (s : S) (h : H) : (P.withCanonicalPayments v).wWonAvail s h =
      P.pMax * v.xPrice h * (∑ m ∈ freqMarkets, v.xBidAcc s h m) * v.wOk s h := rfl
@[simp, grind =] lemma withCanonicalPayments_wLostAvail (P : BessParams S H nT)
    (v : BessVars S H nT) (s : S) (h : H) : (P.withCanonicalPayments v).wLostAvail s h =
      P.pMax * v.xPrice h * (∑ m ∈ freqMarkets, v.xBidAcc s h m) * (1 - v.wOk s h) := rfl
@[simp, grind =] lemma withCanonicalPayments_wWonSpotDch (P : BessParams S H nT)
    (v : BessVars S H nT) (s : S) (h : H) : (P.withCanonicalPayments v).wWonSpotDch s h =
      P.eSpot * P.priceMax s h .spotDch * v.xBidAcc s h .spotDch * v.wOk s h := rfl
@[simp, grind =] lemma withCanonicalPayments_wPaidSpotCh (P : BessParams S H nT)
    (v : BessVars S H nT) (s : S) (h : H) : (P.withCanonicalPayments v).wPaidSpotCh s h =
      P.eSpot * P.priceMax s h .spotCh * v.xBidAcc s h .spotCh * v.wOk s h := rfl
@[simp, grind =] lemma withCanonicalPayments_wLostSpotDch (P : BessParams S H nT)
    (v : BessVars S H nT) (s : S) (h : H) : (P.withCanonicalPayments v).wLostSpotDch s h =
      P.penUp s h * P.eSpot * v.xBidAcc s h .spotDch * (1 - v.wOk s h) := rfl
@[simp, grind =] lemma withCanonicalPayments_wLostSpotCh (P : BessParams S H nT)
    (v : BessVars S H nT) (s : S) (h : H) : (P.withCanonicalPayments v).wLostSpotCh s h =
      P.penDown s h * P.eSpot * v.xBidAcc s h .spotCh * (1 - v.wOk s h) := rfl
@[simp, grind =] lemma withCanonicalPayments_wEnergy (P : BessParams S H nT) (v : BessVars S H nT) :
    (P.withCanonicalPayments v).wEnergy = 0 := rfl
@[simp, grind =] lemma withCanonicalPayments_sSocTargetPos (P : BessParams S H nT)
    (v : BessVars S H nT) : (P.withCanonicalPayments v).sSocTargetPos = 0 := rfl
@[simp, grind =] lemma withCanonicalPayments_sSocTargetNeg (P : BessParams S H nT)
    (v : BessVars S H nT) : (P.withCanonicalPayments v).sSocTargetNeg = 0 := rfl
@[simp, grind =] lemma withCanonicalPayments_noDc (P : BessParams S H nT) (v : BessVars S H nT) :
    P.noDc.withCanonicalPayments v = P.withCanonicalPayments v := rfl

@[simp, grind =]
lemma hourlyNetRevenue_withCanonicalPayments (P : BessParams S H nT) (v : BessVars S H nT)
    (s : S) (h : H) :
    (P.withCanonicalPayments v).hourlyNetRevenue s h =
      P.exactHourlyNetRevenue v.xPrice v.xBidAcc v.wOk s h := by
  rw [BessVars.hourlyNetRevenue_def, exactHourlyNetRevenue_def]
  simp only [withCanonicalPayments_wWonAvail, withCanonicalPayments_wWonSpotDch,
    withCanonicalPayments_wLostAvail, withCanonicalPayments_wPaidSpotCh,
    withCanonicalPayments_wLostSpotDch, withCanonicalPayments_wLostSpotCh]
  ring

@[simp] lemma marketBidShare_withCanonicalPayments [Fintype H] (P : BessParams S H nT)
    (v : BessVars S H nT) (m : BessMarket) :
    (P.withCanonicalPayments v).marketBidShare m = v.marketBidShare m := by
  rw [BessVars.marketBidShare_def, BessVars.marketBidShare_def, withCanonicalPayments_xBid]
@[simp] lemma bidSubmissionShare_withCanonicalPayments [Fintype H] (P : BessParams S H nT)
    (v : BessVars S H nT) :
    (P.withCanonicalPayments v).bidSubmissionShare = v.bidSubmissionShare := by
  rw [BessVars.bidSubmissionShare_def, BessVars.bidSubmissionShare_def, withCanonicalPayments_xBid]
@[simp] lemma idleHourShare_withCanonicalPayments [Fintype H] (P : BessParams S H nT)
    (v : BessVars S H nT) :
    (P.withCanonicalPayments v).idleHourShare = v.idleHourShare := by
  rw [BessVars.idleHourShare_def, BessVars.idleHourShare_def, withCanonicalPayments_xBid]
@[simp] lemma bidAcceptanceShare_withCanonicalPayments [Fintype H] (P : BessParams S H nT)
    (v : BessVars S H nT) (s : S) (m : BessMarket) :
    (P.withCanonicalPayments v).bidAcceptanceShare s m = v.bidAcceptanceShare s m := by
  rw [BessVars.bidAcceptanceShare_def, BessVars.bidAcceptanceShare_def,
    withCanonicalPayments_xBidAcc]

/-- Feasibility of the physical bidding, acceptance, dispatch, droop-deadband, SOC, and hourly
fulfillment schedule `(xBid, xPrice, xBidAcc, zDch, zCh, zNet, sDch, sCh, zSoc, wOk)`, decoupled
from all auxiliary payment and slack-target variables. -/
def IsPhysicalScheduleFeasible (P : BessParams S H nT) (v : BessVars S H nT) : Prop :=
  (∀ h m, IsBinary (v.xBid h m)) ∧ (∀ h, 0 ≤ v.xPrice h) ∧
  (∀ s h m, IsBinary (v.xBidAcc s h m)) ∧ (∀ s k, 0 ≤ v.zSoc s k) ∧
  (∀ s t m, 0 ≤ v.zDch s t m ∧ 0 ≤ v.zCh s t m) ∧
  (∀ s t m, 0 ≤ v.sDch s t m ∧ 0 ≤ v.sCh s t m) ∧
  (∀ s h, IsBinary (v.wOk s h)) ∧
  (∀ h, ∑ m : BessMarket, v.xBid h m ≤ 1) ∧ (∀ s h m, v.xBidAcc s h m ≤ v.xBid h m) ∧
  (∀ s h, ∑ m : BessMarket, P.priceMax s h m * v.xBid h m - v.xPrice h ≤
    P.bigM * ∑ m : BessMarket, v.xBidAcc s h m) ∧
  (∀ s h m, v.xPrice h - P.priceMax s h m ≤ P.bigM * (1 - v.xBidAcc s h m)) ∧
  (∀ h, v.xPrice h ≤ P.bidMax) ∧ (∀ h, P.bidMin * ∑ m : BessMarket, v.xBid h m ≤ v.xPrice h) ∧
  (∀ s t m, v.zDch s t m + v.sDch s t m = P.reqDch s t m * v.xBidAcc s (P.hourOf t) m) ∧
  (∀ s t m, v.zCh s t m + v.sCh s t m = P.reqCh s t m * v.xBidAcc s (P.hourOf t) m) ∧
  (∀ s t m, v.zNet s t m = v.zDch s t m - v.zCh s t m) ∧ (∀ s, v.zSoc s 0 = P.socInit) ∧
  (∀ s t, P.eMin ≤ v.zSoc s t.castSucc - ∑ m : BessMarket, v.zNet s t m ∧
    v.zSoc s t.castSucc - ∑ m : BessMarket, v.zNet s t m ≤ P.eMax) ∧
  (∀ s t, v.zSoc s t.succ = v.zSoc s t.castSucc - ∑ m : BessMarket, v.zNet s t m) ∧
  (∀ s h, ∑ m : BessMarket, ∑ t ∈ P.hourMinutes h, (v.sDch s t m + v.sCh s t m) ≤
    P.bigM * (1 - v.wOk s h)) ∧
  (∀ s t, ∀ m ∈ freqMarkets,
    ((P.droop m).p2 < P.freq s t m → v.zDch s t m = 0) ∧
    (P.freq s t m < (P.droop m).p3 → v.zCh s t m = 0) ∧
    ((P.droop m).p2 < P.freq s t m ∧ P.freq s t m < (P.droop m).p3 → v.zNet s t m = 0))

lemma isPhysicalScheduleFeasible_def (P : BessParams S H nT) (v : BessVars S H nT) :
    P.IsPhysicalScheduleFeasible v =
      ((∀ h m, IsBinary (v.xBid h m)) ∧ (∀ h, 0 ≤ v.xPrice h) ∧
      (∀ s h m, IsBinary (v.xBidAcc s h m)) ∧ (∀ s k, 0 ≤ v.zSoc s k) ∧
      (∀ s t m, 0 ≤ v.zDch s t m ∧ 0 ≤ v.zCh s t m) ∧
      (∀ s t m, 0 ≤ v.sDch s t m ∧ 0 ≤ v.sCh s t m) ∧
      (∀ s h, IsBinary (v.wOk s h)) ∧
      (∀ h, ∑ m : BessMarket, v.xBid h m ≤ 1) ∧ (∀ s h m, v.xBidAcc s h m ≤ v.xBid h m) ∧
      (∀ s h, ∑ m : BessMarket, P.priceMax s h m * v.xBid h m - v.xPrice h ≤
        P.bigM * ∑ m : BessMarket, v.xBidAcc s h m) ∧
      (∀ s h m, v.xPrice h - P.priceMax s h m ≤ P.bigM * (1 - v.xBidAcc s h m)) ∧
      (∀ h, v.xPrice h ≤ P.bidMax) ∧ (∀ h, P.bidMin * ∑ m : BessMarket, v.xBid h m ≤ v.xPrice h) ∧
      (∀ s t m, v.zDch s t m + v.sDch s t m = P.reqDch s t m * v.xBidAcc s (P.hourOf t) m) ∧
      (∀ s t m, v.zCh s t m + v.sCh s t m = P.reqCh s t m * v.xBidAcc s (P.hourOf t) m) ∧
      (∀ s t m, v.zNet s t m = v.zDch s t m - v.zCh s t m) ∧ (∀ s, v.zSoc s 0 = P.socInit) ∧
      (∀ s t, P.eMin ≤ v.zSoc s t.castSucc - ∑ m : BessMarket, v.zNet s t m ∧
        v.zSoc s t.castSucc - ∑ m : BessMarket, v.zNet s t m ≤ P.eMax) ∧
      (∀ s t, v.zSoc s t.succ = v.zSoc s t.castSucc - ∑ m : BessMarket, v.zNet s t m) ∧
      (∀ s h, ∑ m : BessMarket, ∑ t ∈ P.hourMinutes h, (v.sDch s t m + v.sCh s t m) ≤
        P.bigM * (1 - v.wOk s h)) ∧
      (∀ s t, ∀ m ∈ freqMarkets,
        ((P.droop m).p2 < P.freq s t m → v.zDch s t m = 0) ∧
        (P.freq s t m < (P.droop m).p3 → v.zCh s t m = 0) ∧
        ((P.droop m).p2 < P.freq s t m ∧ P.freq s t m < (P.droop m).p3 → v.zNet s t m = 0))) := rfl

lemma isPhysicalScheduleFeasible_iff (P : BessParams S H nT) (v : BessVars S H nT) :
    P.IsPhysicalScheduleFeasible v ↔
      (∀ h m, IsBinary (v.xBid h m)) ∧ (∀ h, 0 ≤ v.xPrice h) ∧
      (∀ s h m, IsBinary (v.xBidAcc s h m)) ∧ (∀ s k, 0 ≤ v.zSoc s k) ∧
      (∀ s t m, 0 ≤ v.zDch s t m ∧ 0 ≤ v.zCh s t m) ∧
      (∀ s t m, 0 ≤ v.sDch s t m ∧ 0 ≤ v.sCh s t m) ∧
      (∀ s h, IsBinary (v.wOk s h)) ∧
      (∀ h, ∑ m : BessMarket, v.xBid h m ≤ 1) ∧ (∀ s h m, v.xBidAcc s h m ≤ v.xBid h m) ∧
      (∀ s h, ∑ m : BessMarket, P.priceMax s h m * v.xBid h m - v.xPrice h ≤
        P.bigM * ∑ m : BessMarket, v.xBidAcc s h m) ∧
      (∀ s h m, v.xPrice h - P.priceMax s h m ≤ P.bigM * (1 - v.xBidAcc s h m)) ∧
      (∀ h, v.xPrice h ≤ P.bidMax) ∧ (∀ h, P.bidMin * ∑ m : BessMarket, v.xBid h m ≤ v.xPrice h) ∧
      (∀ s t m, v.zDch s t m + v.sDch s t m = P.reqDch s t m * v.xBidAcc s (P.hourOf t) m) ∧
      (∀ s t m, v.zCh s t m + v.sCh s t m = P.reqCh s t m * v.xBidAcc s (P.hourOf t) m) ∧
      (∀ s t m, v.zNet s t m = v.zDch s t m - v.zCh s t m) ∧ (∀ s, v.zSoc s 0 = P.socInit) ∧
      (∀ s t, P.eMin ≤ v.zSoc s t.castSucc - ∑ m : BessMarket, v.zNet s t m ∧
        v.zSoc s t.castSucc - ∑ m : BessMarket, v.zNet s t m ≤ P.eMax) ∧
      (∀ s t, v.zSoc s t.succ = v.zSoc s t.castSucc - ∑ m : BessMarket, v.zNet s t m) ∧
      (∀ s h, ∑ m : BessMarket, ∑ t ∈ P.hourMinutes h, (v.sDch s t m + v.sCh s t m) ≤
        P.bigM * (1 - v.wOk s h)) ∧
      (∀ s t, ∀ m ∈ freqMarkets,
        ((P.droop m).p2 < P.freq s t m → v.zDch s t m = 0) ∧
        (P.freq s t m < (P.droop m).p3 → v.zCh s t m = 0) ∧
        ((P.droop m).p2 < P.freq s t m ∧ P.freq s t m < (P.droop m).p3 → v.zNet s t m = 0)) :=
  Iff.rfl

@[simp]
lemma isPhysicalScheduleFeasible_noDc_iff (P : BessParams S H nT) (v : BessVars S H nT) :
    P.noDc.IsPhysicalScheduleFeasible v ↔ P.IsPhysicalScheduleFeasible v := by
  rw [isPhysicalScheduleFeasible_iff, isPhysicalScheduleFeasible_iff]
  simp

@[simp]
lemma isPhysicalScheduleFeasible_withCanonicalPayments_iff (P : BessParams S H nT)
    (v : BessVars S H nT) :
    P.IsPhysicalScheduleFeasible (P.withCanonicalPayments v) ↔
      P.IsPhysicalScheduleFeasible v := by
  rw [isPhysicalScheduleFeasible_iff, isPhysicalScheduleFeasible_iff]
  simp

section PhysicalScheduleAccessors

variable {P : BessParams S H nT} {v : BessVars S H nT}

lemma IsPhysicalScheduleFeasible.xBid_isBinary (hv : P.IsPhysicalScheduleFeasible v)
    (h : H) (m : BessMarket) : IsBinary (v.xBid h m) := hv.1 h m
lemma IsPhysicalScheduleFeasible.xPrice_nonneg (hv : P.IsPhysicalScheduleFeasible v) (h : H) :
    0 ≤ v.xPrice h := hv.2.1 h
lemma IsPhysicalScheduleFeasible.xBidAcc_isBinary (hv : P.IsPhysicalScheduleFeasible v)
    (s : S) (h : H) (m : BessMarket) : IsBinary (v.xBidAcc s h m) := hv.2.2.1 s h m
lemma IsPhysicalScheduleFeasible.zSoc_nonneg (hv : P.IsPhysicalScheduleFeasible v)
    (s : S) (k : Fin (nT + 1)) : 0 ≤ v.zSoc s k := hv.2.2.2.1 s k
lemma IsPhysicalScheduleFeasible.zDch_nonneg (hv : P.IsPhysicalScheduleFeasible v)
    (s : S) (t : Fin nT) (m : BessMarket) : 0 ≤ v.zDch s t m := (hv.2.2.2.2.1 s t m).1
lemma IsPhysicalScheduleFeasible.zCh_nonneg (hv : P.IsPhysicalScheduleFeasible v)
    (s : S) (t : Fin nT) (m : BessMarket) : 0 ≤ v.zCh s t m := (hv.2.2.2.2.1 s t m).2
lemma IsPhysicalScheduleFeasible.sDch_nonneg (hv : P.IsPhysicalScheduleFeasible v)
    (s : S) (t : Fin nT) (m : BessMarket) : 0 ≤ v.sDch s t m := (hv.2.2.2.2.2.1 s t m).1
lemma IsPhysicalScheduleFeasible.sCh_nonneg (hv : P.IsPhysicalScheduleFeasible v)
    (s : S) (t : Fin nT) (m : BessMarket) : 0 ≤ v.sCh s t m := (hv.2.2.2.2.2.1 s t m).2
lemma IsPhysicalScheduleFeasible.wOk_isBinary (hv : P.IsPhysicalScheduleFeasible v)
    (s : S) (h : H) : IsBinary (v.wOk s h) := hv.2.2.2.2.2.2.1 s h
lemma IsPhysicalScheduleFeasible.sum_xBid_le_one (hv : P.IsPhysicalScheduleFeasible v) (h : H) :
    ∑ m : BessMarket, v.xBid h m ≤ 1 := hv.2.2.2.2.2.2.2.1 h
lemma IsPhysicalScheduleFeasible.xBidAcc_le_xBid (hv : P.IsPhysicalScheduleFeasible v)
    (s : S) (h : H) (m : BessMarket) : v.xBidAcc s h m ≤ v.xBid h m :=
  hv.2.2.2.2.2.2.2.2.1 s h m
lemma IsPhysicalScheduleFeasible.price_sub_xPrice_le (hv : P.IsPhysicalScheduleFeasible v)
    (s : S) (h : H) :
    ∑ m : BessMarket, P.priceMax s h m * v.xBid h m - v.xPrice h ≤
      P.bigM * ∑ m : BessMarket, v.xBidAcc s h m :=
  hv.2.2.2.2.2.2.2.2.2.1 s h
lemma IsPhysicalScheduleFeasible.xPrice_sub_priceMax_le (hv : P.IsPhysicalScheduleFeasible v)
    (s : S) (h : H) (m : BessMarket) :
    v.xPrice h - P.priceMax s h m ≤ P.bigM * (1 - v.xBidAcc s h m) :=
  hv.2.2.2.2.2.2.2.2.2.2.1 s h m
lemma IsPhysicalScheduleFeasible.xPrice_le_bidMax (hv : P.IsPhysicalScheduleFeasible v) (h : H) :
    v.xPrice h ≤ P.bidMax := hv.2.2.2.2.2.2.2.2.2.2.2.1 h
lemma IsPhysicalScheduleFeasible.bidMin_mul_sum_xBid_le_xPrice
    (hv : P.IsPhysicalScheduleFeasible v) (h : H) :
    P.bidMin * ∑ m : BessMarket, v.xBid h m ≤ v.xPrice h :=
  hv.2.2.2.2.2.2.2.2.2.2.2.2.1 h
lemma IsPhysicalScheduleFeasible.zDch_add_sDch_eq (hv : P.IsPhysicalScheduleFeasible v)
    (s : S) (t : Fin nT) (m : BessMarket) :
    v.zDch s t m + v.sDch s t m = P.reqDch s t m * v.xBidAcc s (P.hourOf t) m :=
  hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s t m
lemma IsPhysicalScheduleFeasible.zCh_add_sCh_eq (hv : P.IsPhysicalScheduleFeasible v)
    (s : S) (t : Fin nT) (m : BessMarket) :
    v.zCh s t m + v.sCh s t m = P.reqCh s t m * v.xBidAcc s (P.hourOf t) m :=
  hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s t m
lemma IsPhysicalScheduleFeasible.zNet_eq (hv : P.IsPhysicalScheduleFeasible v)
    (s : S) (t : Fin nT) (m : BessMarket) : v.zNet s t m = v.zDch s t m - v.zCh s t m :=
  hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s t m
lemma IsPhysicalScheduleFeasible.zSoc_zero (hv : P.IsPhysicalScheduleFeasible v) (s : S) :
    v.zSoc s 0 = P.socInit := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s
lemma IsPhysicalScheduleFeasible.zSoc_bounds (hv : P.IsPhysicalScheduleFeasible v)
    (s : S) (t : Fin nT) :
    P.eMin ≤ v.zSoc s t.castSucc - ∑ m : BessMarket, v.zNet s t m ∧
      v.zSoc s t.castSucc - ∑ m : BessMarket, v.zNet s t m ≤ P.eMax :=
  hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s t
lemma IsPhysicalScheduleFeasible.zSoc_succ (hv : P.IsPhysicalScheduleFeasible v)
    (s : S) (t : Fin nT) :
    v.zSoc s t.succ = v.zSoc s t.castSucc - ∑ m : BessMarket, v.zNet s t m :=
  hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s t
lemma IsPhysicalScheduleFeasible.sum_slack_le (hv : P.IsPhysicalScheduleFeasible v)
    (s : S) (h : H) :
    ∑ m : BessMarket, ∑ t ∈ P.hourMinutes h, (v.sDch s t m + v.sCh s t m) ≤
      P.bigM * (1 - v.wOk s h) :=
  hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s h
lemma IsPhysicalScheduleFeasible.droop_guards (hv : P.IsPhysicalScheduleFeasible v)
    (s : S) (t : Fin nT) {m : BessMarket} (hm : m ∈ freqMarkets) :
    ((P.droop m).p2 < P.freq s t m → v.zDch s t m = 0) ∧
    (P.freq s t m < (P.droop m).p3 → v.zCh s t m = 0) ∧
    ((P.droop m).p2 < P.freq s t m ∧ P.freq s t m < (P.droop m).p3 → v.zNet s t m = 0) :=
  hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s t m hm

end PhysicalScheduleAccessors

/-- Every feasible MILP solution satisfies `IsPhysicalScheduleFeasible`. -/
theorem IsFeasible.isPhysicalScheduleFeasible {P : BessParams S H nT} {v : BessVars S H nT}
    (hv : P.IsFeasible v) : P.IsPhysicalScheduleFeasible v := by
  rw [isPhysicalScheduleFeasible_iff]
  exact ⟨hv.core.xBid_isBinary, hv.core.xPrice_nonneg, hv.core.xBidAcc_isBinary,
    hv.core.zSoc_nonneg, fun s t m ↦ ⟨hv.core.zDch_nonneg s t m, hv.core.zCh_nonneg s t m⟩,
    fun s t m ↦ ⟨hv.core.sDch_nonneg s t m, hv.core.sCh_nonneg s t m⟩,
    hv.core.wOk_isBinary, hv.core.sum_xBid_le_one, hv.core.xBidAcc_le_xBid,
    hv.core.price_sub_xPrice_le, hv.core.xPrice_sub_priceMax_le,
    hv.core.xPrice_le_bidMax, hv.core.bidMin_mul_sum_xBid_le_xPrice,
    hv.core.zDch_add_sDch_eq, hv.core.zCh_add_sCh_eq, hv.core.zNet_eq, hv.core.zSoc_zero,
    fun s t ↦ ⟨hv.core.eMin_le_zSoc_sub_sum_zNet s t, hv.core.zSoc_sub_sum_zNet_le_eMax s t⟩,
    hv.core.zSoc_succ, hv.core.sum_slack_le,
    fun s t m hm ↦ ⟨hv.freq_gt_p2_zDch_eq_zero s t hm, hv.freq_lt_p3_zCh_eq_zero s t hm,
      fun ⟨hf1, hf2⟩ ↦ hv.freq_deadband_zNet_eq_zero s t hm hf1 hf2⟩⟩

/-- Canonical payment lifting theorem: under `P.IsWellPosed` and `P.HasSufficientBigM`, any
physical schedule satisfying `P.IsPhysicalScheduleFeasible v` lifts via `P.withCanonicalPayments v`
to a fully feasible MILP solution satisfying `P.IsFeasible`. -/
theorem IsPhysicalScheduleFeasible.isFeasible_withCanonicalPayments
    {P : BessParams S H nT} {v : BessVars S H nT}
    (hP : P.IsWellPosed) (hM : P.HasSufficientBigM) (hv : P.IsPhysicalScheduleFeasible v) :
    P.IsFeasible (P.withCanonicalPayments v) := by
  have hfreq_bin : ∀ s h, IsBinary (∑ m ∈ freqMarkets, v.xBidAcc s h m) := fun s h ↦ by
    have hacc_le_one : ∑ m : BessMarket, v.xBidAcc s h m ≤ 1 :=
      (Finset.sum_le_sum fun m _ ↦ hv.xBidAcc_le_xBid s h m).trans (hv.sum_xBid_le_one h)
    exact isBinary_sum_subset_of_le_one (Finset.subset_univ freqMarkets)
      (fun m _ ↦ hv.xBidAcc_isBinary s h m) hacc_le_one
  have hg_avail : ∀ s h, IsGloverBigM (P.pMax * v.xPrice h) P.bigM
      (∑ m ∈ freqMarkets, v.xBidAcc s h m) ((P.withCanonicalPayments v).wAvail s h) := fun s h ↦ by
    rw [withCanonicalPayments_wAvail]
    exact isGloverBigM_mul_self (mul_nonneg hP.pMax_nonneg (hv.xPrice_nonneg h))
      ((mul_le_mul_of_nonneg_left (hv.xPrice_le_bidMax h) hP.pMax_nonneg).trans
        hM.pMax_mul_bidMax_le_bigM) (hfreq_bin s h).mem_Icc
  have hg_sdch : ∀ s h, IsGloverBigM (P.eSpot * P.priceMax s h .spotDch) P.bigM
      (v.xBidAcc s h .spotDch) ((P.withCanonicalPayments v).wSpotDch s h) := fun s h ↦ by
    rw [withCanonicalPayments_wSpotDch]
    exact isGloverBigM_mul_self (mul_nonneg hP.eSpot_nonneg (hP.priceMax_nonneg s h .spotDch))
      (hM.eSpot_mul_priceMax_le_bigM s h .spotDch) (hv.xBidAcc_isBinary s h .spotDch).mem_Icc
  have hg_sch : ∀ s h, IsGloverBigM (P.eSpot * P.priceMax s h .spotCh) P.bigM
      (v.xBidAcc s h .spotCh) ((P.withCanonicalPayments v).wSpotCh s h) := fun s h ↦ by
    rw [withCanonicalPayments_wSpotCh]
    exact isGloverBigM_mul_self (mul_nonneg hP.eSpot_nonneg (hP.priceMax_nonneg s h .spotCh))
      (hM.eSpot_mul_priceMax_le_bigM s h .spotCh) (hv.xBidAcc_isBinary s h .spotCh).mem_Icc
  have hg_wonAvail : ∀ s h, IsGloverBigM ((P.withCanonicalPayments v).wAvail s h) P.bigM
      (v.wOk s h) ((P.withCanonicalPayments v).wWonAvail s h) := fun s h ↦ by
    have hga := (isGloverBigM_iff _ _ _ _).mp (hg_avail s h)
    rw [withCanonicalPayments_wWonAvail, ← withCanonicalPayments_wAvail]
    exact isGloverBigM_mul_self hga.1 (hga.2.1.trans (hg_avail s h).le_bigM)
      (hv.wOk_isBinary s h).mem_Icc
  have hg_lostAvail : ∀ s h, IsComplGloverBigM ((P.withCanonicalPayments v).wAvail s h) P.bigM
      (v.wOk s h) ((P.withCanonicalPayments v).wLostAvail s h) := fun s h ↦ by
    have hga := (isGloverBigM_iff _ _ _ _).mp (hg_avail s h)
    rw [withCanonicalPayments_wLostAvail, ← withCanonicalPayments_wAvail]
    exact isComplGloverBigM_mul_one_sub_self hga.1 (hga.2.1.trans (hg_avail s h).le_bigM)
      (hv.wOk_isBinary s h).mem_Icc
  have hg_wonSdch : ∀ s h, IsGloverBigM ((P.withCanonicalPayments v).wSpotDch s h) P.bigM
      (v.wOk s h) ((P.withCanonicalPayments v).wWonSpotDch s h) := fun s h ↦ by
    have hgs := (isGloverBigM_iff _ _ _ _).mp (hg_sdch s h)
    rw [withCanonicalPayments_wWonSpotDch, ← withCanonicalPayments_wSpotDch]
    exact isGloverBigM_mul_self hgs.1 (hgs.2.1.trans (hg_sdch s h).le_bigM)
      (hv.wOk_isBinary s h).mem_Icc
  have hg_paidSch : ∀ s h, IsGloverBigM ((P.withCanonicalPayments v).wSpotCh s h) P.bigM
      (v.wOk s h) ((P.withCanonicalPayments v).wPaidSpotCh s h) := fun s h ↦ by
    have hgs := (isGloverBigM_iff _ _ _ _).mp (hg_sch s h)
    rw [withCanonicalPayments_wPaidSpotCh, ← withCanonicalPayments_wSpotCh]
    exact isGloverBigM_mul_self hgs.1 (hgs.2.1.trans (hg_sch s h).le_bigM)
      (hv.wOk_isBinary s h).mem_Icc
  have hg_lostSdch : ∀ s h, IsComplGloverBigM
      (P.penUp s h * P.eSpot * v.xBidAcc s h .spotDch) P.bigM
      (v.wOk s h) ((P.withCanonicalPayments v).wLostSpotDch s h) := fun s h ↦ by
    have hpen0 : 0 ≤ P.penUp s h * P.eSpot := mul_nonneg (hP.penUp_nonneg s h) hP.eSpot_nonneg
    rw [withCanonicalPayments_wLostSpotDch]
    exact isComplGloverBigM_mul_one_sub_self
      (mul_nonneg hpen0 (hv.xBidAcc_isBinary s h .spotDch).nonneg)
      ((mul_le_of_le_one_right hpen0 (hv.xBidAcc_isBinary s h .spotDch).le_one).trans
        (hM.penUp_mul_eSpot_le_bigM s h))
      (hv.wOk_isBinary s h).mem_Icc
  have hg_lostSch : ∀ s h, IsComplGloverBigM
      (P.penDown s h * P.eSpot * v.xBidAcc s h .spotCh) P.bigM
      (v.wOk s h) ((P.withCanonicalPayments v).wLostSpotCh s h) := fun s h ↦ by
    have hpen0 : 0 ≤ P.penDown s h * P.eSpot := mul_nonneg (hP.penDown_nonneg s h) hP.eSpot_nonneg
    rw [withCanonicalPayments_wLostSpotCh]
    exact isComplGloverBigM_mul_one_sub_self
      (mul_nonneg hpen0 (hv.xBidAcc_isBinary s h .spotCh).nonneg)
      ((mul_le_of_le_one_right hpen0 (hv.xBidAcc_isBinary s h .spotCh).le_one).trans
        (hM.penDown_mul_eSpot_le_bigM s h))
      (hv.wOk_isBinary s h).mem_Icc
  rw [isFeasible_iff, isCoreCommonFeasible_iff]
  refine ⟨⟨hv.xBid_isBinary, hv.xPrice_nonneg, hv.xBidAcc_isBinary, hv.zSoc_nonneg,
    fun s t m ↦ ⟨hv.zDch_nonneg s t m, hv.zCh_nonneg s t m⟩,
    fun s t m ↦ ⟨hv.sDch_nonneg s t m, hv.sCh_nonneg s t m⟩,
    fun s h ↦ ⟨((isGloverBigM_iff _ _ _ _).mp (hg_avail s h)).1,
      ((isGloverBigM_iff _ _ _ _).mp (hg_sdch s h)).1,
      ((isGloverBigM_iff _ _ _ _).mp (hg_sch s h)).1⟩,
    hv.wOk_isBinary,
    fun s h ↦ ⟨((isGloverBigM_iff _ _ _ _).mp (hg_wonAvail s h)).1,
      ((isComplGloverBigM_iff _ _ _ _).mp (hg_lostAvail s h)).1,
      ((isGloverBigM_iff _ _ _ _).mp (hg_wonSdch s h)).1,
      ((isComplGloverBigM_iff _ _ _ _).mp (hg_lostSdch s h)).1,
      ((isComplGloverBigM_iff _ _ _ _).mp (hg_lostSch s h)).1⟩,
    fun _ _ ↦ le_rfl, fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
    hv.sum_xBid_le_one, hv.xBidAcc_le_xBid, hv.price_sub_xPrice_le, hv.xPrice_sub_priceMax_le,
    hv.xPrice_le_bidMax, hv.bidMin_mul_sum_xBid_le_xPrice,
    hv.zDch_add_sDch_eq, hv.zCh_add_sCh_eq, hv.zNet_eq, hv.zSoc_zero, hv.zSoc_bounds,
    hv.zSoc_succ, hv.sum_slack_le,
    fun s h ↦ ((isGloverBigM_iff _ _ _ _).mp (hg_avail s h)).2,
    fun s h ↦ ((isGloverBigM_iff _ _ _ _).mp (hg_sdch s h)).2,
    fun s h ↦ ((isGloverBigM_iff _ _ _ _).mp (hg_sch s h)).2,
    fun s h ↦ ((isGloverBigM_iff _ _ _ _).mp (hg_wonAvail s h)).2,
    fun s h ↦ ((isComplGloverBigM_iff _ _ _ _).mp (hg_lostAvail s h)).2,
    fun s h ↦ ((isGloverBigM_iff _ _ _ _).mp (hg_wonSdch s h)).2⟩,
    fun s t m hm ↦ hv.droop_guards s t hm,
    fun s h ↦ (isGloverBigM_iff _ _ _ _).mp (hg_paidSch s h),
    fun s h ↦ ((isComplGloverBigM_iff _ _ _ _).mp (hg_lostSdch s h)).2,
    fun s h ↦ ((isComplGloverBigM_iff _ _ _ _).mp (hg_lostSch s h)).2,
    fun _ _ ↦ rfl⟩

/-- Canonical payment lifting restricted to an allowed market subset `allowed`. -/
theorem IsPhysicalScheduleFeasible.isRestrictedFeasible_withCanonicalPayments
    {P : BessParams S H nT} {allowed : Finset BessMarket} {v : BessVars S H nT}
    (hP : P.IsWellPosed) (hM : P.HasSufficientBigM) (hv : P.IsPhysicalScheduleFeasible v)
    (hallowed : ∀ h m, m ∉ allowed → v.xBid h m = 0) :
    P.IsRestrictedFeasible allowed (P.withCanonicalPayments v) :=
  (isRestrictedFeasible_iff P allowed _).mpr
    ⟨hv.isFeasible_withCanonicalPayments hP hM, hallowed⟩

/-- Restricted feasibility is preserved under `withCanonicalPayments`. -/
theorem IsRestrictedFeasible.withCanonicalPayments
    {P : BessParams S H nT} {allowed : Finset BessMarket} {v : BessVars S H nT}
    (hP : P.IsWellPosed) (hM : P.HasSufficientBigM) (hv : P.IsRestrictedFeasible allowed v) :
    P.IsRestrictedFeasible allowed (P.withCanonicalPayments v) :=
  hv.isFeasible.isPhysicalScheduleFeasible.isRestrictedFeasible_withCanonicalPayments hP hM
    fun h _ hm ↦ hv.xBid_eq_zero_of_not_mem h hm

/-! ### Uniqueness of payment variables and objective invariance -/

lemma IsFeasible.wAvail_eq_withCanonicalPayments {P : BessParams S H nT} {v : BessVars S H nT}
    (hv : P.IsFeasible v) : v.wAvail = (P.withCanonicalPayments v).wAvail := by
  ext s h
  exact hv.core.wAvail_eq s h
lemma IsFeasible.wSpotDch_eq_withCanonicalPayments {P : BessParams S H nT} {v : BessVars S H nT}
    (hv : P.IsFeasible v) : v.wSpotDch = (P.withCanonicalPayments v).wSpotDch := by
  ext s h
  exact hv.core.wSpotDch_eq s h
lemma IsFeasible.wSpotCh_eq_withCanonicalPayments {P : BessParams S H nT} {v : BessVars S H nT}
    (hv : P.IsFeasible v) : v.wSpotCh = (P.withCanonicalPayments v).wSpotCh := by
  ext s h
  exact hv.core.wSpotCh_eq s h
lemma IsFeasible.wWonAvail_eq_withCanonicalPayments {P : BessParams S H nT} {v : BessVars S H nT}
    (hv : P.IsFeasible v) : v.wWonAvail = (P.withCanonicalPayments v).wWonAvail := by
  ext s h
  rw [hv.core.wWonAvail_eq s h, hv.core.wAvail_eq s h, withCanonicalPayments_wWonAvail]
lemma IsFeasible.wLostAvail_eq_withCanonicalPayments {P : BessParams S H nT} {v : BessVars S H nT}
    (hv : P.IsFeasible v) : v.wLostAvail = (P.withCanonicalPayments v).wLostAvail := by
  ext s h
  rw [hv.core.wLostAvail_eq s h, hv.core.wAvail_eq s h, withCanonicalPayments_wLostAvail]
lemma IsFeasible.wWonSpotDch_eq_withCanonicalPayments {P : BessParams S H nT}
    {v : BessVars S H nT} (hv : P.IsFeasible v) :
    v.wWonSpotDch = (P.withCanonicalPayments v).wWonSpotDch := by
  ext s h
  rw [hv.core.wWonSpotDch_eq s h, hv.core.wSpotDch_eq s h, withCanonicalPayments_wWonSpotDch]
lemma IsFeasible.wPaidSpotCh_eq_withCanonicalPayments {P : BessParams S H nT}
    {v : BessVars S H nT} (hv : P.IsFeasible v) :
    v.wPaidSpotCh = (P.withCanonicalPayments v).wPaidSpotCh := by
  ext s h
  rw [hv.wPaidSpotCh_eq s h, hv.core.wSpotCh_eq s h, withCanonicalPayments_wPaidSpotCh]
lemma IsFeasible.wLostSpotDch_eq_withCanonicalPayments {P : BessParams S H nT}
    {v : BessVars S H nT} (hv : P.IsFeasible v) :
    v.wLostSpotDch = (P.withCanonicalPayments v).wLostSpotDch := by
  ext s h
  exact hv.wLostSpotDch_eq s h
lemma IsFeasible.wLostSpotCh_eq_withCanonicalPayments {P : BessParams S H nT}
    {v : BessVars S H nT} (hv : P.IsFeasible v) :
    v.wLostSpotCh = (P.withCanonicalPayments v).wLostSpotCh := by
  ext s h
  exact hv.wLostSpotCh_eq s h
lemma IsFeasible.wEnergy_eq_withCanonicalPayments {P : BessParams S H nT} {v : BessVars S H nT}
    (hv : P.IsFeasible v) : v.wEnergy = (P.withCanonicalPayments v).wEnergy := by
  ext s h
  exact hv.wEnergy_eq_zero s h

/-- Uniqueness of hourly net revenue across payment variables: for any `P.IsFeasible v`,
`v.hourlyNetRevenue` coincides identically with `(P.withCanonicalPayments v).hourlyNetRevenue`. -/
theorem IsFeasible.hourlyNetRevenue_eq_withCanonicalPayments
    {P : BessParams S H nT} {v : BessVars S H nT} (hv : P.IsFeasible v) :
    v.hourlyNetRevenue = (P.withCanonicalPayments v).hourlyNetRevenue := by
  ext s h
  rw [hv.hourlyNetRevenue_eq_exact s h, hourlyNetRevenue_withCanonicalPayments]

/-- Uniqueness of expected profit across payment variables: for any `P.IsFeasible v`, replacing
all payment and auxiliary variables by `P.withCanonicalPayments v` leaves `P.repairedObjective`
unchanged. -/
theorem IsFeasible.repairedObjective_eq_withCanonicalPayments [Fintype S] [Fintype H]
    {P : BessParams S H nT} {v : BessVars S H nT} (hv : P.IsFeasible v) :
    P.repairedObjective v = P.repairedObjective (P.withCanonicalPayments v) := by
  rw [BessParams.repairedObjective_def, BessParams.repairedObjective_def,
    hv.hourlyNetRevenue_eq_withCanonicalPayments, withCanonicalPayments_xBidAcc]

end CanonicalPaymentLift

end BessParams

end Papers.arxiv_2506_08472
