module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Gloppen Johnsen, Lesia Mitridati, Jalal Kazempour, and Line Roald,
"Electricity Market Bidding for Renewable Electrolyzer Plants: An Opportunity Cost Approach",
arXiv:2501.16844 (2025), https://arxiv.org/abs/2501.16844. Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Renewable Electrolyzer Plant Opportunity-Cost Curve and Marginal Cost

Exact continuous formulation of the hydrogen revenue curve, internal power balance, opportunity-cost
curve, day-ahead bid domain, and marginal opportunity cost of a Renewable Electrolyzer Plant (REP)
from Section III.B of Andrea Gloppen Johnsen, Lesia Mitridati, Jalal Kazempour, and Line Roald,
*Electricity Market Bidding for Renewable Electrolyzer Plants: An Opportunity Cost Approach*
(`arXiv:2501.16844`).

## Main declarations

- **Hydrogen revenue curve**: `Papers.arxiv_2501_16844.hydrogenRevenue`,
  `Papers.arxiv_2501_16844.hydrogenRevenue_def`,
  `Papers.arxiv_2501_16844.hydrogenRevenue_eq_of_le`,
  `Papers.arxiv_2501_16844.hydrogenRevenue_eq_of_gt`,
  `Papers.arxiv_2501_16844.hydrogenRevenue_eq_min`,
  `Papers.arxiv_2501_16844.hydrogenRevenue_cap`,
  `Papers.arxiv_2501_16844.hydrogenRevenue_nonneg`,
  `Papers.arxiv_2501_16844.monotoneOn_hydrogenRevenue`,
  `Papers.arxiv_2501_16844.concaveOn_hydrogenRevenue_Ici`.
- **Internal power balance and day-ahead bid domain**:
  `Papers.arxiv_2501_16844.IsPowerBalanced`,
  `Papers.arxiv_2501_16844.isPowerBalanced_def`,
  `Papers.arxiv_2501_16844.isPowerBalanced_iff`,
  `Papers.arxiv_2501_16844.electrolyzerDispatch`,
  `Papers.arxiv_2501_16844.electrolyzerDispatch_def`,
  `Papers.arxiv_2501_16844.electrolyzerDispatch_le_cap`,
  `Papers.arxiv_2501_16844.electrolyzerDispatch_le_available`,
  `Papers.arxiv_2501_16844.electrolyzerDispatch_nonneg_of_le`,
  `Papers.arxiv_2501_16844.isPowerBalanced_electrolyzerDispatch`,
  `Papers.arxiv_2501_16844.hydrogenRevenue_eq_dispatch`,
  `Papers.arxiv_2501_16844.bidLowerBound`,
  `Papers.arxiv_2501_16844.bidLowerBound_def`,
  `Papers.arxiv_2501_16844.bidLowerBound_of_le`,
  `Papers.arxiv_2501_16844.bidLowerBound_of_gt`,
  `Papers.arxiv_2501_16844.bidDomain`,
  `Papers.arxiv_2501_16844.bidDomain_def`,
  `Papers.arxiv_2501_16844.mem_bidDomain_iff`,
  `Papers.arxiv_2501_16844.electrolyzerDispatch_eq_sub_of_le`,
  `Papers.arxiv_2501_16844.electrolyzerDispatch_mem_Icc_of_mem_bidDomain`.
- **Opportunity-cost curve and shifted-reflection geometry**:
  `Papers.arxiv_2501_16844.opportunityCost`,
  `Papers.arxiv_2501_16844.opportunityCost_def`,
  `Papers.arxiv_2501_16844.opportunityCost_zero`,
  `Papers.arxiv_2501_16844.opportunityCost_eq_zero_of_excess`,
  `Papers.arxiv_2501_16844.opportunityCost_standalone`,
  `Papers.arxiv_2501_16844.opportunityCost_nonneg_of_nonneg`,
  `Papers.arxiv_2501_16844.opportunityCost_nonpos_of_nonpos`,
  `Papers.arxiv_2501_16844.monotoneOn_opportunityCost`,
  `Papers.arxiv_2501_16844.convexOn_opportunityCost`,
  `Papers.arxiv_2501_16844.convexOn_opportunityCost_Iic`,
  `Papers.arxiv_2501_16844.convexOn_opportunityCost_bidDomain`.
- **Marginal opportunity cost**: `Papers.arxiv_2501_16844.marginalOpportunityCost`,
  `Papers.arxiv_2501_16844.marginalOpportunityCost_def`,
  `Papers.arxiv_2501_16844.hasDerivAt_opportunityCost`,
  `Papers.arxiv_2501_16844.marginalOpportunityCost_eq_mul_deriv`,
  `Papers.arxiv_2501_16844.hasDerivAt_opportunityCost_of_excess`,
  `Papers.arxiv_2501_16844.marginalOpportunityCost_eq_zero_of_excess`.
- **Operational profit and market-participation optimality**:
  `Papers.arxiv_2501_16844.operationalProfit`,
  `Papers.arxiv_2501_16844.operationalProfit_def`,
  `Papers.arxiv_2501_16844.operationalProfit_eq_base_add_surplus`,
  `Papers.arxiv_2501_16844.operationalProfit_zero_export`,
  `Papers.arxiv_2501_16844.operationalProfit_le_of_optimal`,
  `Papers.arxiv_2501_16844.operationalProfit_nonneg_of_optimal`,
  `Papers.arxiv_2501_16844.operationalProfit_ge_base_of_optimal`.

## Source correspondence

Corresponds to `2_Methodology.tex` (Section III.B–C) and
`3_Results.tex` (Section IV.E.2):

- Eqs. (2)–(3): `hydrogenRevenue`, `hydrogenRevenue_eq_of_le`, `hydrogenRevenue_eq_of_gt`,
  `hydrogenRevenue_eq_min`.
- Eq. (4) (internal power balance `P^{\mathrm{RES}} \ge p^{\mathrm{DA}} + p^{\mathrm{h}}` and
  `p^{\mathrm{h}} = \min(P^{\mathrm{RES}} - p^{\mathrm{DA}}, \bar{P}^{\mathrm{h}})`):
  `IsPowerBalanced`, `electrolyzerDispatch`, `isPowerBalanced_electrolyzerDispatch`,
  `hydrogenRevenue_eq_dispatch`.
- Eq. (5): `opportunityCost`, `opportunityCost_zero`, `opportunityCost_eq_zero_of_excess`,
  `opportunityCost_standalone`, `convexOn_opportunityCost_bidDomain`.
- Eq. (6): `bidLowerBound`, `bidDomain`, `mem_bidDomain_iff`.
- Eq. (7): `marginalOpportunityCost`, `hasDerivAt_opportunityCost`,
  `marginalOpportunityCost_eq_mul_deriv`, `marginalOpportunityCost_eq_zero_of_excess`.
- Section IV.E.2 operational-profit guarantee: `operationalProfit`,
  `operationalProfit_eq_base_add_surplus`, `operationalProfit_nonneg_of_optimal`,
  `operationalProfit_ge_base_of_optimal`.
-/

@[expose] public section

namespace Papers.arxiv_2501_16844

/-! ### Hydrogen revenue curve -/

section HydrogenRevenue

/-- Hydrogen revenue `r_h(p)` as a function of available power `p` for an electrolyzer with
production curve `h : ℝ → ℝ`, capacity `pCap`, and constant hydrogen price `lamH`. For
`p ≤ pCap`, revenue is `h(p) * lamH`; for `p > pCap`, excess power cannot increase hydrogen output
and revenue saturates at `h(pCap) * lamH`. -/
noncomputable def hydrogenRevenue (h : ℝ → ℝ) (lamH pCap p : ℝ) : ℝ :=
  if p ≤ pCap then h p * lamH else h pCap * lamH

/-- Definitional unfolding of `hydrogenRevenue`. -/
theorem hydrogenRevenue_def (h : ℝ → ℝ) (lamH pCap p : ℝ) :
    hydrogenRevenue h lamH pCap p = if p ≤ pCap then h p * lamH else h pCap * lamH :=
  rfl

/-- Below or at electrolyzer capacity, hydrogen revenue is `h(p) * lamH`. -/
@[simp, grind =]
theorem hydrogenRevenue_eq_of_le {h : ℝ → ℝ} {lamH pCap p : ℝ} (hp : p ≤ pCap) :
    hydrogenRevenue h lamH pCap p = h p * lamH := by
  simp [hydrogenRevenue, hp]

/-- Above electrolyzer capacity, hydrogen revenue saturates at `h(pCap) * lamH`. -/
@[simp, grind =]
theorem hydrogenRevenue_eq_of_gt {h : ℝ → ℝ} {lamH pCap p : ℝ} (hp : pCap < p) :
    hydrogenRevenue h lamH pCap p = h pCap * lamH := by
  simp [hydrogenRevenue, not_le.mpr hp]

/-- Compact `min` representation: `hydrogenRevenue h lamH pCap p = h (min p pCap) * lamH`. -/
theorem hydrogenRevenue_eq_min (h : ℝ → ℝ) (lamH pCap p : ℝ) :
    hydrogenRevenue h lamH pCap p = h (min p pCap) * lamH := by
  by_cases hp : p ≤ pCap
  · simp [hydrogenRevenue, hp]
  · simp [hydrogenRevenue, hp, min_eq_right (le_of_not_ge hp)]

/-- Hydrogen revenue at the electrolyzer capacity equals `h(pCap) * lamH`. -/
theorem hydrogenRevenue_cap (h : ℝ → ℝ) (lamH pCap : ℝ) :
    hydrogenRevenue h lamH pCap pCap = h pCap * lamH :=
  hydrogenRevenue_eq_of_le le_rfl

/-- Hydrogen revenue is nonnegative when hydrogen production is nonnegative on `[0, pCap]` and the
hydrogen price is nonnegative. -/
theorem hydrogenRevenue_nonneg {h : ℝ → ℝ} {lamH pCap p : ℝ}
    (hlam : 0 ≤ lamH) (hp0 : 0 ≤ p) (hcap : 0 ≤ pCap)
    (hh : ∀ x ∈ Set.Icc (0 : ℝ) pCap, 0 ≤ h x) :
    0 ≤ hydrogenRevenue h lamH pCap p := by
  rw [hydrogenRevenue_eq_min]
  exact mul_nonneg (hh _ ⟨le_min hp0 hcap, min_le_right _ _⟩) hlam

/-- Hydrogen revenue is monotone on `[0, ∞)` whenever `h` is monotone on `[0, pCap]` and
`0 ≤ lamH`. -/
theorem monotoneOn_hydrogenRevenue {h : ℝ → ℝ} {lamH pCap : ℝ}
    (hlam : 0 ≤ lamH) (hcap : 0 ≤ pCap)
    (hmono : MonotoneOn h (Set.Icc 0 pCap)) :
    MonotoneOn (hydrogenRevenue h lamH pCap) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [hydrogenRevenue_eq_min, hydrogenRevenue_eq_min]
  have hx' : min x pCap ∈ Set.Icc 0 pCap := ⟨le_min hx hcap, min_le_right _ _⟩
  have hy' : min y pCap ∈ Set.Icc 0 pCap := ⟨le_min hy hcap, min_le_right _ _⟩
  exact mul_le_mul_of_nonneg_right (hmono hx' hy' (min_le_min_right pCap hxy)) hlam

/-- Hydrogen revenue is concave on `[0, ∞)` whenever `h` is monotone and concave on `[0, pCap]` and
`0 ≤ lamH`. -/
theorem concaveOn_hydrogenRevenue_Ici {h : ℝ → ℝ} {lamH pCap : ℝ}
    (hlam : 0 ≤ lamH) (hcap : 0 ≤ pCap)
    (hmono : MonotoneOn h (Set.Icc 0 pCap))
    (hconc : ConcaveOn ℝ (Set.Icc 0 pCap) h) :
    ConcaveOn ℝ (Set.Ici 0) (hydrogenRevenue h lamH pCap) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [hydrogenRevenue_eq_min, hydrogenRevenue_eq_min, hydrogenRevenue_eq_min]
  have hx' : min x pCap ∈ Set.Icc 0 pCap := ⟨le_min hx hcap, min_le_right _ _⟩
  have hy' : min y pCap ∈ Set.Icc 0 pCap := ⟨le_min hy hcap, min_le_right _ _⟩
  have hcomb_mem : a * min x pCap + b * min y pCap ∈ Set.Icc 0 pCap := by
    have hconv := convex_Icc (0 : ℝ) pCap hx' hy' ha hb hab
    simpa [smul_eq_mul] using hconv
  have hcomb_le : a * min x pCap + b * min y pCap ≤ min (a * x + b * y) pCap := by
    refine le_min ?_ hcomb_mem.2
    exact add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left x pCap) ha)
      (mul_le_mul_of_nonneg_left (min_le_left y pCap) hb)
  have htarget_mem : min (a * x + b * y) pCap ∈ Set.Icc 0 pCap := by
    have hxy0 : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    exact ⟨le_min hxy0 hcap, min_le_right _ _⟩
  have hconc_step :
      a * h (min x pCap) + b * h (min y pCap) ≤ h (a * min x pCap + b * min y pCap) := by
    simpa [smul_eq_mul] using hconc.2 hx' hy' ha hb hab
  have hmono_step :
      h (a * min x pCap + b * min y pCap) ≤ h (min (a * x + b * y) pCap) :=
    hmono hcomb_mem htarget_mem hcomb_le
  have hmul := mul_le_mul_of_nonneg_right (hconc_step.trans hmono_step) hlam
  linarith

end HydrogenRevenue

/-! ### Internal power balance and day-ahead bid domain -/

section PowerBalance

/-- Internal REP power balance constraint: `pDA + pH ≤ pRES`, where `pDA` is power sold to the
day-ahead market (negative for net imports) and `pH` is electrolyzer power consumption. -/
def IsPowerBalanced (pRES pDA pH : ℝ) : Prop :=
  pDA + pH ≤ pRES

/-- Definitional unfolding of `IsPowerBalanced`. -/
theorem isPowerBalanced_def (pRES pDA pH : ℝ) :
    IsPowerBalanced pRES pDA pH = (pDA + pH ≤ pRES) :=
  rfl

/-- Characterization of `IsPowerBalanced`. -/
@[simp, grind =]
theorem isPowerBalanced_iff (pRES pDA pH : ℝ) :
    IsPowerBalanced pRES pDA pH ↔ pDA + pH ≤ pRES :=
  Iff.rfl

/-- Electrolyzer power dispatch after day-ahead clearing:
`p^h = min (pRES - pDA, pCap)`. -/
def electrolyzerDispatch (pRES pCap pDA : ℝ) : ℝ :=
  min (pRES - pDA) pCap

/-- Definitional unfolding of `electrolyzerDispatch`. -/
theorem electrolyzerDispatch_def (pRES pCap pDA : ℝ) :
    electrolyzerDispatch pRES pCap pDA = min (pRES - pDA) pCap :=
  rfl

/-- Electrolyzer dispatch never exceeds capacity `pCap`. -/
theorem electrolyzerDispatch_le_cap (pRES pCap pDA : ℝ) :
    electrolyzerDispatch pRES pCap pDA ≤ pCap :=
  min_le_right _ _

/-- Electrolyzer dispatch never exceeds remaining local power `pRES - pDA`. -/
theorem electrolyzerDispatch_le_available (pRES pCap pDA : ℝ) :
    electrolyzerDispatch pRES pCap pDA ≤ pRES - pDA :=
  min_le_left _ _

/-- Electrolyzer dispatch is nonnegative when `pDA ≤ pRES` and `0 ≤ pCap`. -/
theorem electrolyzerDispatch_nonneg_of_le {pRES pCap pDA : ℝ}
    (hpDA : pDA ≤ pRES) (hcap : 0 ≤ pCap) :
    0 ≤ electrolyzerDispatch pRES pCap pDA :=
  le_min (sub_nonneg.mpr hpDA) hcap

/-- Electrolyzer dispatch always satisfies the internal power balance `pDA + pH ≤ pRES`. -/
theorem isPowerBalanced_electrolyzerDispatch (pRES pCap pDA : ℝ) :
    IsPowerBalanced pRES pDA (electrolyzerDispatch pRES pCap pDA) := by
  rw [isPowerBalanced_iff]
  have h := electrolyzerDispatch_le_available pRES pCap pDA
  linarith

/-- Hydrogen revenue at remaining power `pRES - pDA` equals `h(p^h) * lamH` evaluated at the
post-clearing electrolyzer dispatch `p^h = min (pRES - pDA, pCap)`. -/
theorem hydrogenRevenue_eq_dispatch (h : ℝ → ℝ) (lamH pCap pRES pDA : ℝ) :
    hydrogenRevenue h lamH pCap (pRES - pDA) =
      h (electrolyzerDispatch pRES pCap pDA) * lamH :=
  hydrogenRevenue_eq_min h lamH pCap (pRES - pDA)

/-- Lower bound of the day-ahead bid domain `p^DA`: `pRES - pCap` when `pRES ≤ pCap` (imports
allowed up to `pCap - pRES`), and `0` when `pRES > pCap` (export-only regime). -/
noncomputable def bidLowerBound (pRES pCap : ℝ) : ℝ :=
  if pRES ≤ pCap then pRES - pCap else 0

/-- Definitional unfolding of `bidLowerBound`. -/
theorem bidLowerBound_def (pRES pCap : ℝ) :
    bidLowerBound pRES pCap = if pRES ≤ pCap then pRES - pCap else 0 :=
  rfl

/-- In the insufficient/equal renewable regime (`pRES ≤ pCap`), the lower bid bound is
`pRES - pCap`. -/
@[simp, grind =]
theorem bidLowerBound_of_le {pRES pCap : ℝ} (h : pRES ≤ pCap) :
    bidLowerBound pRES pCap = pRES - pCap := by
  simp [bidLowerBound, h]

/-- In the excess renewable regime (`pCap < pRES`), the lower bid bound is `0`. -/
@[simp, grind =]
theorem bidLowerBound_of_gt {pRES pCap : ℝ} (h : pCap < pRES) :
    bidLowerBound pRES pCap = 0 := by
  simp [bidLowerBound, not_le.mpr h]

/-- Compact `min` formula: `bidLowerBound pRES pCap = min (pRES - pCap) 0`. -/
theorem bidLowerBound_eq_min (pRES pCap : ℝ) :
    bidLowerBound pRES pCap = min (pRES - pCap) 0 := by
  by_cases h : pRES ≤ pCap
  · simp [bidLowerBound, h, sub_nonpos.mpr h]
  · have hlt : pCap < pRES := lt_of_not_ge h
    simp [bidLowerBound, h, le_of_lt (sub_pos.mpr hlt)]

/-- Feasible day-ahead bid interval for `p^DA`, equal to `[pRES - pCap, pRES]` when `pRES ≤ pCap`
and `[0, pRES]` when `pRES > pCap`. -/
noncomputable def bidDomain (pRES pCap : ℝ) : Set ℝ :=
  Set.Icc (bidLowerBound pRES pCap) pRES

/-- Definitional unfolding of `bidDomain`. -/
theorem bidDomain_def (pRES pCap : ℝ) :
    bidDomain pRES pCap = Set.Icc (bidLowerBound pRES pCap) pRES :=
  rfl

/-- Membership characterization for `bidDomain`. -/
@[simp, grind =]
theorem mem_bidDomain_iff (pRES pCap pDA : ℝ) :
    pDA ∈ bidDomain pRES pCap ↔ bidLowerBound pRES pCap ≤ pDA ∧ pDA ≤ pRES :=
  Iff.rfl

/-- Zero export (`pDA = 0`) always lies in `bidDomain pRES pCap` when `0 ≤ pRES` and `0 ≤ pCap`. -/
theorem zero_mem_bidDomain {pRES pCap : ℝ} (hRES : 0 ≤ pRES) :
    (0 : ℝ) ∈ bidDomain pRES pCap := by
  rw [mem_bidDomain_iff, bidLowerBound_eq_min]
  exact ⟨min_le_right _ _, hRES⟩

/-- In the `pRES ≤ pCap` regime, any `pDA ∈ bidDomain pRES pCap` satisfies
`electrolyzerDispatch pRES pCap pDA = pRES - pDA` with `pRES - pDA ∈ [0, pCap]`. -/
theorem electrolyzerDispatch_eq_sub_of_le {pRES pCap pDA : ℝ}
    (hregime : pRES ≤ pCap) (hpDA : pDA ∈ bidDomain pRES pCap) :
    electrolyzerDispatch pRES pCap pDA = pRES - pDA := by
  rw [mem_bidDomain_iff, bidLowerBound_of_le hregime] at hpDA
  rw [electrolyzerDispatch, min_eq_left]
  linarith

/-- For every `pDA ∈ bidDomain pRES pCap` with `0 ≤ pCap`, the post-clearing electrolyzer
dispatch lies in `[0, pCap]`. -/
theorem electrolyzerDispatch_mem_Icc_of_mem_bidDomain {pRES pCap pDA : ℝ}
    (hcap : 0 ≤ pCap) (hpDA : pDA ∈ bidDomain pRES pCap) :
    electrolyzerDispatch pRES pCap pDA ∈ Set.Icc 0 pCap :=
  ⟨electrolyzerDispatch_nonneg_of_le hpDA.2 hcap, electrolyzerDispatch_le_cap pRES pCap pDA⟩

end PowerBalance

/-! ### Opportunity-cost curve and shifted-reflection geometry -/

section OpportunityCost

/-- REP opportunity cost `c_el(p^DA) = r_h(pRES) - r_h(pRES - p^DA)` of selling power `p^DA`
to the day-ahead electricity market instead of consuming it for hydrogen production. -/
noncomputable def opportunityCost (h : ℝ → ℝ) (lamH pCap pRES pDA : ℝ) : ℝ :=
  hydrogenRevenue h lamH pCap pRES - hydrogenRevenue h lamH pCap (pRES - pDA)

/-- Definitional unfolding of `opportunityCost`. -/
theorem opportunityCost_def (h : ℝ → ℝ) (lamH pCap pRES pDA : ℝ) :
    opportunityCost h lamH pCap pRES pDA =
      hydrogenRevenue h lamH pCap pRES - hydrogenRevenue h lamH pCap (pRES - pDA) :=
  rfl

/-- Selling zero power incurs zero opportunity cost (`c_el(0) = 0`). -/
@[simp, grind =]
theorem opportunityCost_zero (h : ℝ → ℝ) (lamH pCap pRES : ℝ) :
    opportunityCost h lamH pCap pRES 0 = 0 := by
  simp [opportunityCost]

/-- In the excess-renewable regime (`pCap ≤ pRES`), selling excess power `p^DA ≤ pRES - pCap`
carries zero opportunity cost because the electrolyzer remains at full capacity `pCap`. -/
theorem opportunityCost_eq_zero_of_excess {h : ℝ → ℝ} {lamH pCap pRES pDA : ℝ}
    (hexcess : pCap ≤ pRES) (hpDA : pDA ≤ pRES - pCap) :
    opportunityCost h lamH pCap pRES pDA = 0 := by
  rw [opportunityCost, hydrogenRevenue_eq_min, hydrogenRevenue_eq_min]
  have h1 : min pRES pCap = pCap := min_eq_right hexcess
  have h2 : min (pRES - pDA) pCap = pCap := min_eq_right (by linarith)
  rw [h1, h2, sub_self]

/-- Stand-alone electrolyzer specialization (`pRES = 0`): for `p^DA ∈ [-pCap, 0]`, the
opportunity-cost curve reduces to `h(0) * lamH - h(-p^DA) * lamH`. When `h(0) = 0`, this is
`-h(-p^DA) * lamH`, the negative of hydrogen revenue from importing `-p^DA`. -/
theorem opportunityCost_standalone {h : ℝ → ℝ} {lamH pCap pDA : ℝ}
    (hcap : 0 ≤ pCap) (hpDA : -pCap ≤ pDA) :
    opportunityCost h lamH pCap 0 pDA = (h 0 - h (-pDA)) * lamH := by
  rw [opportunityCost, hydrogenRevenue_eq_of_le hcap, zero_sub,
    hydrogenRevenue_eq_of_le (by linarith)]
  ring

/-- Selling a nonnegative power quantity `0 ≤ p^DA ≤ pRES` has nonnegative opportunity cost
whenever `h` is monotone on `[0, pCap]` and `0 ≤ lamH`. -/
theorem opportunityCost_nonneg_of_nonneg {h : ℝ → ℝ} {lamH pCap pRES pDA : ℝ}
    (hlam : 0 ≤ lamH) (hcap : 0 ≤ pCap) (hmono : MonotoneOn h (Set.Icc 0 pCap))
    (hpDA0 : 0 ≤ pDA) (hpDA_le : pDA ≤ pRES) :
    0 ≤ opportunityCost h lamH pCap pRES pDA := by
  rw [opportunityCost]
  have hmon := monotoneOn_hydrogenRevenue hlam hcap hmono
  have h1 : 0 ≤ pRES - pDA := sub_nonneg.mpr hpDA_le
  have h2 : 0 ≤ pRES := by linarith
  exact sub_nonneg.mpr (hmon h1 h2 (by linarith))

/-- Importing power (`p^DA ≤ 0`) yields a nonpositive opportunity cost (representing positive
willingness-to-pay / revenue from importing electricity) whenever `h` is monotone on `[0, pCap]`
and `0 ≤ lamH`. -/
theorem opportunityCost_nonpos_of_nonpos {h : ℝ → ℝ} {lamH pCap pRES pDA : ℝ}
    (hlam : 0 ≤ lamH) (hcap : 0 ≤ pCap) (hmono : MonotoneOn h (Set.Icc 0 pCap))
    (hRES : 0 ≤ pRES) (hpDA : pDA ≤ 0) :
    opportunityCost h lamH pCap pRES pDA ≤ 0 := by
  rw [opportunityCost]
  have hmon := monotoneOn_hydrogenRevenue hlam hcap hmono
  have h1 : pRES ∈ Set.Ici (0 : ℝ) := hRES
  have h2 : pRES - pDA ∈ Set.Ici (0 : ℝ) := by change 0 ≤ pRES - pDA; linarith
  exact sub_nonpos.mpr (hmon h1 h2 (by linarith))

/-- The opportunity-cost curve is monotone non-decreasing on `(-∞, pRES]` whenever `h` is
monotone on `[0, pCap]` and `0 ≤ lamH`. -/
theorem monotoneOn_opportunityCost {h : ℝ → ℝ} {lamH pCap pRES : ℝ}
    (hlam : 0 ≤ lamH) (hcap : 0 ≤ pCap) (hmono : MonotoneOn h (Set.Icc 0 pCap)) :
    MonotoneOn (opportunityCost h lamH pCap pRES) (Set.Iic pRES) := by
  intro x hx y hy hxy
  rw [opportunityCost, opportunityCost]
  have hmon := monotoneOn_hydrogenRevenue hlam hcap hmono
  have hstep : hydrogenRevenue h lamH pCap (pRES - y) ≤ hydrogenRevenue h lamH pCap (pRES - x) :=
    hmon (sub_nonneg.mpr hy) (sub_nonneg.mpr hx) (by linarith)
  linarith

/-- Shifted-reflection convexity theorem: if `r_h` is concave on a convex set `s`, then
`p^DA ↦ r_h(pRES) - r_h(pRES - p^DA)` is convex on `{p^DA | pRES - p^DA ∈ s}`. -/
theorem convexOn_opportunityCost {h : ℝ → ℝ} {lamH pCap pRES : ℝ} {s : Set ℝ}
    (hconc : ConcaveOn ℝ s (hydrogenRevenue h lamH pCap)) :
    ConvexOn ℝ {pDA | pRES - pDA ∈ s} (opportunityCost h lamH pCap pRES) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    change pRES - (a • x + b • y) ∈ s
    have hEq : pRES - (a • x + b • y) = a • (pRES - x) + b • (pRES - y) := by
      simp only [smul_eq_mul]
      calc pRES - (a * x + b * y) = (a + b) * pRES - (a * x + b * y) := by rw [hab, one_mul]
        _ = a * (pRES - x) + b * (pRES - y) := by ring
    rw [hEq]
    exact hconc.1 hx hy ha hb hab
  · intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul, opportunityCost]
    have hEq : pRES - (a * x + b * y) = a * (pRES - x) + b * (pRES - y) := by
      calc pRES - (a * x + b * y) = (a + b) * pRES - (a * x + b * y) := by rw [hab, one_mul]
        _ = a * (pRES - x) + b * (pRES - y) := by ring
    have hc := hconc.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hc
    rw [hEq]
    have hconst :
        a * hydrogenRevenue h lamH pCap pRES + b * hydrogenRevenue h lamH pCap pRES =
          hydrogenRevenue h lamH pCap pRES := by
      calc a * hydrogenRevenue h lamH pCap pRES + b * hydrogenRevenue h lamH pCap pRES
          = (a + b) * hydrogenRevenue h lamH pCap pRES := by ring
        _ = hydrogenRevenue h lamH pCap pRES := by rw [hab, one_mul]
    linarith

/-- Whenever `h` is monotone and concave on `[0, pCap]` and `0 ≤ lamH`, the opportunity-cost curve
`c_el` is convex on `(-∞, pRES]`. -/
theorem convexOn_opportunityCost_Iic {h : ℝ → ℝ} {lamH pCap pRES : ℝ}
    (hlam : 0 ≤ lamH) (hcap : 0 ≤ pCap)
    (hmono : MonotoneOn h (Set.Icc 0 pCap))
    (hconc : ConcaveOn ℝ (Set.Icc 0 pCap) h) :
    ConvexOn ℝ (Set.Iic pRES) (opportunityCost h lamH pCap pRES) := by
  have hset : {pDA : ℝ | pRES - pDA ∈ Set.Ici 0} = Set.Iic pRES := by
    ext pDA
    simp [sub_nonneg]
  rw [← hset]
  exact convexOn_opportunityCost (concaveOn_hydrogenRevenue_Ici hlam hcap hmono hconc)

/-- Whenever `h` is monotone and concave on `[0, pCap]` and `0 ≤ lamH`, the opportunity-cost curve
`c_el` is convex on the entire day-ahead bid domain `bidDomain pRES pCap`. -/
theorem convexOn_opportunityCost_bidDomain {h : ℝ → ℝ} {lamH pCap pRES : ℝ}
    (hlam : 0 ≤ lamH) (hcap : 0 ≤ pCap)
    (hmono : MonotoneOn h (Set.Icc 0 pCap))
    (hconc : ConcaveOn ℝ (Set.Icc 0 pCap) h) :
    ConvexOn ℝ (bidDomain pRES pCap) (opportunityCost h lamH pCap pRES) :=
  (convexOn_opportunityCost_Iic hlam hcap hmono hconc).subset
    (fun _ hx ↦ hx.2) (convex_Icc _ _)

end OpportunityCost

/-! ### Marginal opportunity cost -/

section MarginalCost

/-- Marginal opportunity cost `mc_el(p^DA) = d c_el(p^DA) / d p^DA` of selling power `p^DA`. -/
noncomputable def marginalOpportunityCost (h : ℝ → ℝ) (lamH pCap pRES pDA : ℝ) : ℝ :=
  deriv (opportunityCost h lamH pCap pRES) pDA

/-- Definitional unfolding of `marginalOpportunityCost`. -/
theorem marginalOpportunityCost_def (h : ℝ → ℝ) (lamH pCap pRES pDA : ℝ) :
    marginalOpportunityCost h lamH pCap pRES pDA =
      deriv (opportunityCost h lamH pCap pRES) pDA :=
  rfl

/-- Chain-rule derivative of the opportunity cost in the active electrolyzer region
`pRES - p^DA < pCap`: if `h` has derivative `h'` at `pRES - p^DA`, then `c_el` has derivative
`h' * lamH` at `p^DA`. -/
theorem hasDerivAt_opportunityCost {h : ℝ → ℝ} {lamH pCap pRES pDA h' : ℝ}
    (hlt : pRES - pDA < pCap) (hh : HasDerivAt h h' (pRES - pDA)) :
    HasDerivAt (opportunityCost h lamH pCap pRES) (h' * lamH) pDA := by
  have hsub : HasDerivAt (fun x : ℝ ↦ pRES - x) (-1) pDA := by
    simpa using (hasDerivAt_id pDA).const_sub pRES
  have hcomp : HasDerivAt (fun x : ℝ ↦ h (pRES - x) * lamH) (h' * (-1) * lamH) pDA :=
    HasDerivAt.mul_const (hh.comp pDA hsub) lamH
  have hdiff : HasDerivAt
      (fun x : ℝ ↦ hydrogenRevenue h lamH pCap pRES - h (pRES - x) * lamH)
      (-(h' * (-1) * lamH)) pDA :=
    hcomp.const_sub (hydrogenRevenue h lamH pCap pRES)
  have hderiv_eq : -(h' * (-1) * lamH) = h' * lamH := by ring
  rw [hderiv_eq] at hdiff
  refine hdiff.congr_of_eventuallyEq ?_
  have hopen : IsOpen {x : ℝ | pRES - x < pCap} :=
    isOpen_lt (continuous_const.sub continuous_id) continuous_const
  filter_upwards [hopen.mem_nhds hlt] with x hx
  simp [opportunityCost, hydrogenRevenue_eq_of_le (le_of_lt hx)]

/-- In the active electrolyzer region `pRES - p^DA < pCap`, the marginal opportunity cost equals
`deriv h (pRES - p^DA) * lamH`. -/
theorem marginalOpportunityCost_eq_mul_deriv {h : ℝ → ℝ} {lamH pCap pRES pDA : ℝ}
    (hlt : pRES - pDA < pCap) (hh : DifferentiableAt ℝ h (pRES - pDA)) :
    marginalOpportunityCost h lamH pCap pRES pDA = deriv h (pRES - pDA) * lamH :=
  (hasDerivAt_opportunityCost hlt hh.hasDerivAt).deriv

/-- In the interior excess-renewable region `pDA < pRES - pCap`, `c_el` is locally constant with
derivative `0`. -/
theorem hasDerivAt_opportunityCost_of_excess {h : ℝ → ℝ} {lamH pCap pRES pDA : ℝ}
    (hexcess : pCap < pRES - pDA) :
    HasDerivAt (opportunityCost h lamH pCap pRES) 0 pDA := by
  have hconst : HasDerivAt (fun _ : ℝ ↦ hydrogenRevenue h lamH pCap pRES - h pCap * lamH) 0 pDA :=
    hasDerivAt_const pDA _
  refine hconst.congr_of_eventuallyEq ?_
  have hopen : IsOpen {x : ℝ | pCap < pRES - x} :=
    isOpen_lt continuous_const (continuous_const.sub continuous_id)
  filter_upwards [hopen.mem_nhds hexcess] with x hx
  simp [opportunityCost, hydrogenRevenue_eq_of_gt hx]

/-- In the interior excess-renewable region `pDA < pRES - pCap`, the marginal opportunity cost is
identically `0`. -/
theorem marginalOpportunityCost_eq_zero_of_excess {h : ℝ → ℝ} {lamH pCap pRES pDA : ℝ}
    (hexcess : pCap < pRES - pDA) :
    marginalOpportunityCost h lamH pCap pRES pDA = 0 :=
  (hasDerivAt_opportunityCost_of_excess hexcess).deriv

end MarginalCost

/-! ### Operational profit and market-participation guarantees -/

section OperationalProfit

/-- Hourly operational profit of a REP receiving locational marginal price `lamDA` for net exports
`pDA` (or paying `lamDA * (-pDA)` for net imports when `pDA < 0`) plus hydrogen revenue from
remaining power `pRES - pDA` up to electrolyzer capacity `pCap`. -/
noncomputable def operationalProfit (h : ℝ → ℝ) (lamH pCap pRES lamDA pDA : ℝ) : ℝ :=
  lamDA * pDA + hydrogenRevenue h lamH pCap (pRES - pDA)

/-- Definitional unfolding of `operationalProfit`. -/
theorem operationalProfit_def (h : ℝ → ℝ) (lamH pCap pRES lamDA pDA : ℝ) :
    operationalProfit h lamH pCap pRES lamDA pDA =
      lamDA * pDA + hydrogenRevenue h lamH pCap (pRES - pDA) :=
  rfl

/-- Fundamental profit-to-opportunity-cost identity: operational profit equals the baseline
hydrogen revenue `r_h(pRES)` (from converting all available renewable power to hydrogen) plus the
market surplus `lamDA * pDA - c_el(pDA)`. Consequently, maximizing operational profit over `pDA`
is equivalent to minimizing `c_el(pDA) - lamDA * pDA`. -/
theorem operationalProfit_eq_base_add_surplus (h : ℝ → ℝ) (lamH pCap pRES lamDA pDA : ℝ) :
    operationalProfit h lamH pCap pRES lamDA pDA =
      hydrogenRevenue h lamH pCap pRES + (lamDA * pDA - opportunityCost h lamH pCap pRES pDA) := by
  rw [operationalProfit, opportunityCost]
  ring

/-- At zero net market exchange (`pDA = 0`), operational profit equals the baseline hydrogen
revenue `r_h(pRES)`. -/
@[simp, grind =]
theorem operationalProfit_zero_export (h : ℝ → ℝ) (lamH pCap pRES lamDA : ℝ) :
    operationalProfit h lamH pCap pRES lamDA 0 = hydrogenRevenue h lamH pCap pRES := by
  simp [operationalProfit]

/-- A day-ahead dispatch `pStar` minimizing `c_el(pDA) - lamDA * pDA` over `bidDomain pRES pCap`
maximizes the REP's operational profit over all feasible day-ahead schedules `pDA` (including any
fixed-consumption schedule yielding a feasible `pDA`). -/
theorem operationalProfit_le_of_optimal {h : ℝ → ℝ} {lamH pCap pRES lamDA pStar pDA : ℝ}
    (hpDA : pDA ∈ bidDomain pRES pCap)
    (hopt : ∀ p ∈ bidDomain pRES pCap,
      opportunityCost h lamH pCap pRES pStar - lamDA * pStar ≤
        opportunityCost h lamH pCap pRES p - lamDA * p) :
    operationalProfit h lamH pCap pRES lamDA pDA ≤
      operationalProfit h lamH pCap pRES lamDA pStar := by
  rw [operationalProfit_eq_base_add_surplus, operationalProfit_eq_base_add_surplus]
  have hle := hopt pDA hpDA
  linarith

/-- Baseline profit floor: under optimal opportunity-cost bidding at price `lamDA`, the REP
achieves at least its baseline hydrogen revenue `r_h(pRES)` (from withholding all local renewable
power for hydrogen production). -/
theorem operationalProfit_ge_base_of_optimal {h : ℝ → ℝ} {lamH pCap pRES lamDA pStar : ℝ}
    (hRES : 0 ≤ pRES)
    (hopt : ∀ p ∈ bidDomain pRES pCap,
      opportunityCost h lamH pCap pRES pStar - lamDA * pStar ≤
        opportunityCost h lamH pCap pRES p - lamDA * p) :
    hydrogenRevenue h lamH pCap pRES ≤ operationalProfit h lamH pCap pRES lamDA pStar := by
  calc hydrogenRevenue h lamH pCap pRES
      = operationalProfit h lamH pCap pRES lamDA 0 :=
        (operationalProfit_zero_export h lamH pCap pRES lamDA).symm
    _ ≤ operationalProfit h lamH pCap pRES lamDA pStar :=
        operationalProfit_le_of_optimal (zero_mem_bidDomain hRES) hopt

/-- Nonnegative operational profit guarantee: an optimally bidding REP always achieves nonnegative
operational profit whenever `0 ≤ lamH`, `0 ≤ pRES`, `0 ≤ pCap`, and `h ≥ 0` on `[0, pCap]`. -/
theorem operationalProfit_nonneg_of_optimal {h : ℝ → ℝ} {lamH pCap pRES lamDA pStar : ℝ}
    (hlam : 0 ≤ lamH) (hRES : 0 ≤ pRES) (hcap : 0 ≤ pCap)
    (hh : ∀ x ∈ Set.Icc (0 : ℝ) pCap, 0 ≤ h x)
    (hopt : ∀ p ∈ bidDomain pRES pCap,
      opportunityCost h lamH pCap pRES pStar - lamDA * pStar ≤
        opportunityCost h lamH pCap pRES p - lamDA * p) :
    0 ≤ operationalProfit h lamH pCap pRES lamDA pStar :=
  (hydrogenRevenue_nonneg hlam hRES hcap hh).trans
    (operationalProfit_ge_base_of_optimal hRES hopt)

end OperationalProfit

end Papers.arxiv_2501_16844
