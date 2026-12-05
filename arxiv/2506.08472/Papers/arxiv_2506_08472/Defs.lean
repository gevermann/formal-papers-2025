module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zeenat Hameed and Chresten Træholt, "BESS Participation Planning for Provision of Grid Services in
Energy and Regulation Markets", arXiv:2506.08472 (v1), https://arxiv.org/abs/2506.08472v1. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2506_08472/README.md. -/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Stochastic BESS Market Participation MILP Definitions (`arXiv:2506.08472`)

Core mathematical definitions, droop control curves, Nordic electricity market configurations,
stochastic MILP parameters and decision variables, literal and repaired feasibility predicates,
objective functionals, and participation-share metrics for battery energy storage system (BESS)
participation planning in energy and regulation markets.

## Main declarations

- **Droop control curves and energy requirements**: `Papers.arxiv_2506_08472.DroopCurve`,
  `Papers.arxiv_2506_08472.DroopCurve.IsOrdered`,
  `Papers.arxiv_2506_08472.DroopCurve.IsNondegenerate`,
  `Papers.arxiv_2506_08472.paperPMax`, `Papers.arxiv_2506_08472.paperESpot`,
  `Papers.arxiv_2506_08472.fcrNDroop`, `Papers.arxiv_2506_08472.fcrDDroop`,
  `Papers.arxiv_2506_08472.DroopCurve.dchEnergy`,
  `Papers.arxiv_2506_08472.DroopCurve.chEnergy`, `Papers.arxiv_2506_08472.spotEnergy`.
- **Nordic market carrier and service subsets**: `Papers.arxiv_2506_08472.BessMarket`,
  `Papers.arxiv_2506_08472.freqMarkets`, `Papers.arxiv_2506_08472.spotMarkets`,
  `Papers.arxiv_2506_08472.singleFcrN`, `Papers.arxiv_2506_08472.singleFcrD`,
  `Papers.arxiv_2506_08472.singleSpot`, `Papers.arxiv_2506_08472.stackedND`,
  `Papers.arxiv_2506_08472.stackedNDS`.
- **Stochastic MILP parameters and decision variables**: `Papers.arxiv_2506_08472.BessParams`,
  `Papers.arxiv_2506_08472.BessParams.hourMinutes`,
  `Papers.arxiv_2506_08472.BessParams.reqDch`, `Papers.arxiv_2506_08472.BessParams.reqCh`,
  `Papers.arxiv_2506_08472.BessParams.noDc`,
  `Papers.arxiv_2506_08472.BessParams.IsWellPosed`,
  `Papers.arxiv_2506_08472.BessParams.HasSufficientBigM`,
  `Papers.arxiv_2506_08472.BessVars`.
- **Feasibility systems, objectives, and participation shares**:
  `Papers.arxiv_2506_08472.BessParams.IsCoreCommonFeasible`,
  `Papers.arxiv_2506_08472.BessParams.IsLiteralFeasible`,
  `Papers.arxiv_2506_08472.BessParams.IsFeasible`,
  `Papers.arxiv_2506_08472.BessParams.IsRestrictedFeasible`,
  `Papers.arxiv_2506_08472.BessParams.literalObjective`,
  `Papers.arxiv_2506_08472.BessVars.hourlyNetRevenue`,
  `Papers.arxiv_2506_08472.BessParams.repairedObjective`,
  `Papers.arxiv_2506_08472.BessParams.optimalExpectedProfit`,
  `Papers.arxiv_2506_08472.BessVars.marketBidShare`,
  `Papers.arxiv_2506_08472.BessVars.bidSubmissionShare`,
  `Papers.arxiv_2506_08472.BessVars.idleHourShare`,
  `Papers.arxiv_2506_08472.BessVars.bidAcceptanceShare`.

## Source correspondence

Corresponds to `IEEE-conference-template-062824.tex`
(`arXiv:2506.08472v1`):

- Section II and Section IV: Nordic market
  carrier `Papers.arxiv_2506_08472.BessMarket` and single/stacked service configurations.
- Section III.A (`Droop Control`, Eqs. (1)–(4)): `Papers.arxiv_2506_08472.DroopCurve`,
  `Papers.arxiv_2506_08472.fcrNDroop`, `Papers.arxiv_2506_08472.fcrDDroop`,
  `Papers.arxiv_2506_08472.DroopCurve.dchEnergy`,
  `Papers.arxiv_2506_08472.DroopCurve.chEnergy`, and `Papers.arxiv_2506_08472.spotEnergy`.
- Section III.B–III.F (`\label{fig:binary}`, Eqs. (5)–(20) and printed MILP constraints):
  `Papers.arxiv_2506_08472.BessParams`, `Papers.arxiv_2506_08472.BessVars`,
  `Papers.arxiv_2506_08472.BessParams.IsCoreCommonFeasible`,
  `Papers.arxiv_2506_08472.BessParams.IsLiteralFeasible`,
  `Papers.arxiv_2506_08472.BessParams.IsFeasible`,
  `Papers.arxiv_2506_08472.BessParams.literalObjective`, and
  `Papers.arxiv_2506_08472.BessParams.repairedObjective`.

## Formalization Notes

Both the literal printed MILP (`Papers.arxiv_2506_08472.BessParams.IsLiteralFeasible`,
`Papers.arxiv_2506_08472.BessParams.literalObjective`) and the physically repaired MILP
(`Papers.arxiv_2506_08472.BessParams.IsFeasible`,
`Papers.arxiv_2506_08472.BessParams.repairedObjective`) are formalized here to capture four
statement discrepancies in the printed formulation of `arXiv:2506.08472v1`:
(1) the printed zero-dispatch guard above `p2` sets both `zDch` and `zCh` to `0`, blocking
downward FCR-N charging above `50.0` Hz; (2) the objective omits the spot-charging purchase cost
`wPaidSpotCh` when `wOk = 1`; (3) the spot-imbalance penalty linearizations omit the acceptance
indicator `xBidAcc`; and (4) the objective includes `wEnergy ≥ 0` without a constraining relation.
-/

@[expose] public section

namespace Papers.arxiv_2506_08472

open Optimization

/-! ### Droop control curves and per-minute energy requirements -/

section DroopControl

/-- Piecewise-linear frequency-droop control curve determined by frequency breakpoints
`(p1, pMax)`, `(p2, 0)`, `(p3, 0)`, `(p4, -pMax)`. -/
@[ext]
structure DroopCurve where
  /-- Lower frequency saturation threshold (Hz) where maximum upward discharge `pMax` applies. -/
  p1 : ℝ
  /-- Upper boundary (Hz) of the upward-regulation discharge droop segment. -/
  p2 : ℝ
  /-- Lower boundary (Hz) of the downward-regulation charge droop segment. -/
  p3 : ℝ
  /-- Upper frequency saturation threshold (Hz) where maximum downward charge `pMax` applies. -/
  p4 : ℝ
  /-- Maximum bid power capacity (MW). -/
  pMax : ℝ

namespace DroopCurve

/-- Ordering and nonnegativity condition for a droop curve: `p1 < p2 ≤ p3 < p4` and `0 ≤ pMax`. -/
def IsOrdered (d : DroopCurve) : Prop :=
  d.p1 < d.p2 ∧ d.p2 ≤ d.p3 ∧ d.p3 < d.p4 ∧ 0 ≤ d.pMax

lemma isOrdered_def (d : DroopCurve) :
    d.IsOrdered = (d.p1 < d.p2 ∧ d.p2 ≤ d.p3 ∧ d.p3 < d.p4 ∧ 0 ≤ d.pMax) := rfl

@[simp, grind =]
lemma isOrdered_iff (d : DroopCurve) :
    d.IsOrdered ↔ d.p1 < d.p2 ∧ d.p2 ≤ d.p3 ∧ d.p3 < d.p4 ∧ 0 ≤ d.pMax := Iff.rfl

/-- Nondegeneracy condition for a droop curve: `p1 < p2 ≤ p3 < p4` and `0 < pMax`. -/
def IsNondegenerate (d : DroopCurve) : Prop :=
  d.p1 < d.p2 ∧ d.p2 ≤ d.p3 ∧ d.p3 < d.p4 ∧ 0 < d.pMax

lemma isNondegenerate_def (d : DroopCurve) :
    d.IsNondegenerate = (d.p1 < d.p2 ∧ d.p2 ≤ d.p3 ∧ d.p3 < d.p4 ∧ 0 < d.pMax) := rfl

@[simp, grind =]
lemma isNondegenerate_iff (d : DroopCurve) :
    d.IsNondegenerate ↔ d.p1 < d.p2 ∧ d.p2 ≤ d.p3 ∧ d.p3 < d.p4 ∧ 0 < d.pMax := Iff.rfl

/-- Every nondegenerate droop curve is ordered. -/
theorem IsNondegenerate.isOrdered {d : DroopCurve} (h : d.IsNondegenerate) : d.IsOrdered :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.le⟩

lemma IsOrdered.p1_lt_p2 {d : DroopCurve} (h : d.IsOrdered) : d.p1 < d.p2 := h.1
lemma IsOrdered.p2_le_p3 {d : DroopCurve} (h : d.IsOrdered) : d.p2 ≤ d.p3 := h.2.1
lemma IsOrdered.p3_lt_p4 {d : DroopCurve} (h : d.IsOrdered) : d.p3 < d.p4 := h.2.2.1
lemma IsOrdered.pMax_nonneg {d : DroopCurve} (h : d.IsOrdered) : 0 ≤ d.pMax := h.2.2.2

/-- Per-minute upward discharge energy requirement (MWh) at grid frequency `f` (Eq. (1)). -/
noncomputable def dchEnergy (d : DroopCurve) (f : ℝ) : ℝ :=
  (1 / 60) * if d.p1 ≤ f ∧ f ≤ d.p2 then d.pMax - (d.pMax / (d.p2 - d.p1)) * (f - d.p1) else 0

lemma dchEnergy_def (d : DroopCurve) (f : ℝ) :
    d.dchEnergy f = (1 / 60) *
      if d.p1 ≤ f ∧ f ≤ d.p2 then d.pMax - (d.pMax / (d.p2 - d.p1)) * (f - d.p1) else 0 := rfl

lemma dchEnergy_of_mem_Icc {d : DroopCurve} {f : ℝ} (hf : f ∈ Set.Icc d.p1 d.p2) :
    d.dchEnergy f = (1 / 60) * (d.pMax - (d.pMax / (d.p2 - d.p1)) * (f - d.p1)) := by
  rw [dchEnergy_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hf.1, hf.2⟩ h

lemma dchEnergy_of_lt_p1 {d : DroopCurve} {f : ℝ} (hf : f < d.p1) : d.dchEnergy f = 0 := by
  rw [dchEnergy_def]
  split_ifs with h
  · exact absurd h.1 (not_le_of_gt hf)
  · rw [mul_zero]

lemma dchEnergy_of_p2_lt {d : DroopCurve} {f : ℝ} (hf : d.p2 < f) : d.dchEnergy f = 0 := by
  rw [dchEnergy_def]
  split_ifs with h
  · exact absurd h.2 (not_le_of_gt hf)
  · rw [mul_zero]

/-- On any ordered droop curve, `dchEnergy` is nonnegative everywhere. -/
theorem dchEnergy_nonneg {d : DroopCurve} (hd : d.IsOrdered) (f : ℝ) : 0 ≤ d.dchEnergy f := by
  rw [dchEnergy_def]
  split_ifs with hf
  · have hpos : 0 < d.p2 - d.p1 := sub_pos.mpr hd.1
    have hfrac : (f - d.p1) / (d.p2 - d.p1) ≤ 1 :=
      (div_le_one hpos).mpr (sub_le_sub_right hf.2 d.p1)
    have hmul : (d.pMax / (d.p2 - d.p1)) * (f - d.p1) ≤ d.pMax := by
      calc
        (d.pMax / (d.p2 - d.p1)) * (f - d.p1)
            = d.pMax * ((f - d.p1) / (d.p2 - d.p1)) := by ring
        _ ≤ d.pMax * 1 := mul_le_mul_of_nonneg_left hfrac hd.2.2.2
        _ = d.pMax := mul_one _
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hmul)
  · norm_num

/-- On any ordered droop curve, `dchEnergy` is bounded above by `d.pMax / 60`. -/
theorem dchEnergy_le {d : DroopCurve} (hd : d.IsOrdered) (f : ℝ) :
    d.dchEnergy f ≤ d.pMax / 60 := by
  rw [dchEnergy_def]
  split_ifs with hf
  · have hpos : 0 < d.p2 - d.p1 := sub_pos.mpr hd.1
    have hterm : 0 ≤ (d.pMax / (d.p2 - d.p1)) * (f - d.p1) :=
      mul_nonneg (div_nonneg hd.2.2.2 hpos.le) (sub_nonneg.mpr hf.1)
    nlinarith
  · rw [mul_zero]
    exact div_nonneg hd.2.2.2 (by norm_num)

/-- Per-minute downward charge energy requirement (MWh) at grid frequency `f` (Eq. (2)). -/
noncomputable def chEnergy (d : DroopCurve) (f : ℝ) : ℝ :=
  (1 / 60) * if d.p3 ≤ f ∧ f ≤ d.p4 then (d.pMax / (d.p4 - d.p3)) * (f - d.p3) else 0

lemma chEnergy_def (d : DroopCurve) (f : ℝ) :
    d.chEnergy f =
      (1 / 60) * if d.p3 ≤ f ∧ f ≤ d.p4 then (d.pMax / (d.p4 - d.p3)) * (f - d.p3) else 0 := rfl

lemma chEnergy_of_mem_Icc {d : DroopCurve} {f : ℝ} (hf : f ∈ Set.Icc d.p3 d.p4) :
    d.chEnergy f = (1 / 60) * ((d.pMax / (d.p4 - d.p3)) * (f - d.p3)) := by
  rw [chEnergy_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hf.1, hf.2⟩ h

lemma chEnergy_of_lt_p3 {d : DroopCurve} {f : ℝ} (hf : f < d.p3) : d.chEnergy f = 0 := by
  rw [chEnergy_def]
  split_ifs with h
  · exact absurd h.1 (not_le_of_gt hf)
  · rw [mul_zero]

lemma chEnergy_of_p4_lt {d : DroopCurve} {f : ℝ} (hf : d.p4 < f) : d.chEnergy f = 0 := by
  rw [chEnergy_def]
  split_ifs with h
  · exact absurd h.2 (not_le_of_gt hf)
  · rw [mul_zero]

/-- On any ordered droop curve, `chEnergy` is nonnegative everywhere. -/
theorem chEnergy_nonneg {d : DroopCurve} (hd : d.IsOrdered) (f : ℝ) : 0 ≤ d.chEnergy f := by
  rw [chEnergy_def]
  split_ifs with hf
  · have hpos : 0 < d.p4 - d.p3 := sub_pos.mpr hd.2.2.1
    exact mul_nonneg (by norm_num)
      (mul_nonneg (div_nonneg hd.2.2.2 hpos.le) (sub_nonneg.mpr hf.1))
  · norm_num

/-- On any ordered droop curve, `chEnergy` is bounded above by `d.pMax / 60`. -/
theorem chEnergy_le {d : DroopCurve} (hd : d.IsOrdered) (f : ℝ) :
    d.chEnergy f ≤ d.pMax / 60 := by
  rw [chEnergy_def]
  split_ifs with hf
  · have hpos : 0 < d.p4 - d.p3 := sub_pos.mpr hd.2.2.1
    have hfrac : (f - d.p3) / (d.p4 - d.p3) ≤ 1 :=
      (div_le_one hpos).mpr (sub_le_sub_right hf.2 d.p3)
    have hmul : (d.pMax / (d.p4 - d.p3)) * (f - d.p3) ≤ d.pMax := by
      calc
        (d.pMax / (d.p4 - d.p3)) * (f - d.p3)
            = d.pMax * ((f - d.p3) / (d.p4 - d.p3)) := by ring
        _ ≤ d.pMax * 1 := mul_le_mul_of_nonneg_left hfrac hd.2.2.2
        _ = d.pMax := mul_one _
    nlinarith
  · rw [mul_zero]
    exact div_nonneg hd.2.2.2 (by norm_num)

end DroopCurve

/-- Paper benchmark bid power capacity `P_max = 0.9` MW for regulation markets. -/
noncomputable def paperPMax : ℝ := 9 / 10

lemma paperPMax_def : paperPMax = 9 / 10 := rfl

/-- The benchmark power capacity `paperPMax` is strictly positive. -/
theorem paperPMax_pos : 0 < paperPMax := by norm_num [paperPMax_def]

/-- The benchmark power capacity `paperPMax` is nonnegative. -/
theorem paperPMax_nonneg : 0 ≤ paperPMax := paperPMax_pos.le

/-- Paper benchmark bid energy `E_spot = 0.4` MWh for spot markets. -/
noncomputable def paperESpot : ℝ := 2 / 5

lemma paperESpot_def : paperESpot = 2 / 5 := rfl

/-- The benchmark spot bid energy `paperESpot` is strictly positive. -/
theorem paperESpot_pos : 0 < paperESpot := by norm_num [paperESpot_def]

/-- The benchmark spot bid energy `paperESpot` is nonnegative. -/
theorem paperESpot_nonneg : 0 ≤ paperESpot := paperESpot_pos.le

/-- Standard Nordic FCR-N droop curve with breakpoints `(49.9, 50.0, 50.0, 50.1)` Hz. -/
noncomputable def fcrNDroop (pMax : ℝ) : DroopCurve := ⟨499 / 10, 50, 50, 501 / 10, pMax⟩

lemma fcrNDroop_def (pMax : ℝ) :
    fcrNDroop pMax = ⟨499 / 10, 50, 50, 501 / 10, pMax⟩ := rfl

@[simp, grind =] lemma fcrNDroop_p1 (pMax : ℝ) : (fcrNDroop pMax).p1 = 499 / 10 := rfl
@[simp, grind =] lemma fcrNDroop_p2 (pMax : ℝ) : (fcrNDroop pMax).p2 = 50 := rfl
@[simp, grind =] lemma fcrNDroop_p3 (pMax : ℝ) : (fcrNDroop pMax).p3 = 50 := rfl
@[simp, grind =] lemma fcrNDroop_p4 (pMax : ℝ) : (fcrNDroop pMax).p4 = 501 / 10 := rfl
@[simp, grind =] lemma fcrNDroop_pMax (pMax : ℝ) : (fcrNDroop pMax).pMax = pMax := rfl

/-- `fcrNDroop pMax` is ordered whenever `0 ≤ pMax`. -/
theorem isOrdered_fcrNDroop {pMax : ℝ} (hp : 0 ≤ pMax) : (fcrNDroop pMax).IsOrdered := by
  rw [DroopCurve.isOrdered_iff]
  exact ⟨by norm_num, by norm_num, by norm_num, hp⟩

/-- `fcrNDroop pMax` is nondegenerate whenever `0 < pMax`. -/
theorem isNondegenerate_fcrNDroop {pMax : ℝ} (hp : 0 < pMax) :
    (fcrNDroop pMax).IsNondegenerate := by
  rw [DroopCurve.isNondegenerate_iff]
  exact ⟨by norm_num, by norm_num, by norm_num, hp⟩

/-- Standard Nordic FCR-D droop curve with breakpoints `(49.5, 49.9, 50.1, 50.5)` Hz. -/
noncomputable def fcrDDroop (pMax : ℝ) : DroopCurve :=
  ⟨495 / 10, 499 / 10, 501 / 10, 505 / 10, pMax⟩

lemma fcrDDroop_def (pMax : ℝ) :
    fcrDDroop pMax = ⟨495 / 10, 499 / 10, 501 / 10, 505 / 10, pMax⟩ := rfl

@[simp, grind =] lemma fcrDDroop_p1 (pMax : ℝ) : (fcrDDroop pMax).p1 = 495 / 10 := rfl
@[simp, grind =] lemma fcrDDroop_p2 (pMax : ℝ) : (fcrDDroop pMax).p2 = 499 / 10 := rfl
@[simp, grind =] lemma fcrDDroop_p3 (pMax : ℝ) : (fcrDDroop pMax).p3 = 501 / 10 := rfl
@[simp, grind =] lemma fcrDDroop_p4 (pMax : ℝ) : (fcrDDroop pMax).p4 = 505 / 10 := rfl
@[simp, grind =] lemma fcrDDroop_pMax (pMax : ℝ) : (fcrDDroop pMax).pMax = pMax := rfl

/-- `fcrDDroop pMax` is ordered whenever `0 ≤ pMax`. -/
theorem isOrdered_fcrDDroop {pMax : ℝ} (hp : 0 ≤ pMax) : (fcrDDroop pMax).IsOrdered := by
  rw [DroopCurve.isOrdered_iff]
  exact ⟨by norm_num, by norm_num, by norm_num, hp⟩

/-- `fcrDDroop pMax` is nondegenerate whenever `0 < pMax`. -/
theorem isNondegenerate_fcrDDroop {pMax : ℝ} (hp : 0 < pMax) :
    (fcrDDroop pMax).IsNondegenerate := by
  rw [DroopCurve.isNondegenerate_iff]
  exact ⟨by norm_num, by norm_num, by norm_num, hp⟩

/-- Per-minute energy requirement (MWh) corresponding to an hourly spot bid `eSpot`
(Eqs. (3)–(4)). -/
noncomputable def spotEnergy (eSpot : ℝ) : ℝ := eSpot / 60

lemma spotEnergy_def (eSpot : ℝ) : spotEnergy eSpot = eSpot / 60 := rfl

/-- `spotEnergy eSpot` is nonnegative whenever `0 ≤ eSpot`. -/
theorem spotEnergy_nonneg {eSpot : ℝ} (he : 0 ≤ eSpot) : 0 ≤ spotEnergy eSpot := by
  rw [spotEnergy_def]
  exact div_nonneg he (by norm_num)

end DroopControl

/-! ### Nordic electricity markets and service configurations -/

section Markets

/-- Electricity market services modeled for BESS participation in the Nordic power system. -/
inductive BessMarket : Type
  /-- Symmetric frequency containment reserve for normal operation (FCR-N). -/
  | fcrN
  /-- Upward frequency containment reserve for disturbances (FCR-D). -/
  | fcrD
  /-- Day-ahead spot market discharge/sell service (S-DCH). -/
  | spotDch
  /-- Day-ahead spot market charge/buy service (S-CH). -/
  | spotCh
  deriving DecidableEq

/-- Finite enumeration of the four BESS electricity markets. -/
instance instFintypeBessMarket : Fintype BessMarket where
  elems := {.fcrN, .fcrD, .spotDch, .spotCh}
  complete m := by
    cases m
    · simp
    · simp
    · simp
    · simp

@[simp]
lemma card_bessMarket : Fintype.card BessMarket = 4 := rfl

/-- Regulation frequency markets `M_freq = {FCR-N, FCR-D}`. -/
def freqMarkets : Finset BessMarket := {.fcrN, .fcrD}
lemma freqMarkets_def : freqMarkets = {.fcrN, .fcrD} := rfl
@[simp, grind =] lemma mem_freqMarkets (m : BessMarket) :
    m ∈ freqMarkets ↔ m = .fcrN ∨ m = .fcrD := by simp [freqMarkets_def]

/-- Day-ahead spot markets `{S-DCH, S-CH}`. -/
def spotMarkets : Finset BessMarket := {.spotDch, .spotCh}
lemma spotMarkets_def : spotMarkets = {.spotDch, .spotCh} := rfl
@[simp, grind =] lemma mem_spotMarkets (m : BessMarket) :
    m ∈ spotMarkets ↔ m = .spotDch ∨ m = .spotCh := by simp [spotMarkets_def]

/-- Single-market configuration targeting only FCR-N (`m = N`). -/
def singleFcrN : Finset BessMarket := {.fcrN}
lemma singleFcrN_def : singleFcrN = {.fcrN} := rfl
@[simp, grind =] lemma mem_singleFcrN (m : BessMarket) :
    m ∈ singleFcrN ↔ m = .fcrN := by simp [singleFcrN_def]

/-- Single-market configuration targeting only FCR-D (`m = D`). -/
def singleFcrD : Finset BessMarket := {.fcrD}
lemma singleFcrD_def : singleFcrD = {.fcrD} := rfl
@[simp, grind =] lemma mem_singleFcrD (m : BessMarket) :
    m ∈ singleFcrD ↔ m = .fcrD := by simp [singleFcrD_def]

/-- Single-market spot configuration targeting `S-DCH + S-CH`. -/
def singleSpot : Finset BessMarket := {.spotDch, .spotCh}
lemma singleSpot_def : singleSpot = {.spotDch, .spotCh} := rfl
@[simp, grind =] lemma mem_singleSpot (m : BessMarket) :
    m ∈ singleSpot ↔ m = .spotDch ∨ m = .spotCh := by simp [singleSpot_def]

/-- Stacked regulation-only service configuration `m = ND` (`{FCR-N, FCR-D}`). -/
def stackedND : Finset BessMarket := {.fcrN, .fcrD}
lemma stackedND_def : stackedND = {.fcrN, .fcrD} := rfl
@[simp, grind =] lemma mem_stackedND (m : BessMarket) :
    m ∈ stackedND ↔ m = .fcrN ∨ m = .fcrD := by simp [stackedND_def]

/-- Stacked multi-market configuration `m = NDS` allowing all four services. -/
def stackedNDS : Finset BessMarket := Finset.univ
lemma stackedNDS_def : stackedNDS = Finset.univ := rfl
@[simp, grind ←] lemma mem_stackedNDS (m : BessMarket) :
    m ∈ stackedNDS := by simp [stackedNDS_def]

/-- FCR-N single-market participation is contained in the stacked ND configuration. -/
theorem singleFcrN_subset_stackedND : singleFcrN ⊆ stackedND := by
  intro m hm
  rw [mem_singleFcrN] at hm
  simp [hm]

/-- FCR-D single-market participation is contained in the stacked ND configuration. -/
theorem singleFcrD_subset_stackedND : singleFcrD ⊆ stackedND := by
  intro m hm
  rw [mem_singleFcrD] at hm
  simp [hm]

/-- Stacked ND participation is contained in the full stacked NDS configuration. -/
theorem stackedND_subset_stackedNDS : stackedND ⊆ stackedNDS := by
  intro m _
  exact mem_stackedNDS m

/-- Single-market spot participation is contained in the full stacked NDS configuration. -/
theorem singleSpot_subset_stackedNDS : singleSpot ⊆ stackedNDS := by
  intro m _
  exact mem_stackedNDS m

/-- The frequency markets `freqMarkets` and spot markets `spotMarkets` are disjoint. -/
theorem disjoint_freqMarkets_spotMarkets : Disjoint freqMarkets spotMarkets := by
  rw [Finset.disjoint_left]
  intro m hm1 hm2
  cases m
  · simp at hm2
  · simp at hm2
  · simp at hm1
  · simp at hm1

/-- Together `freqMarkets` and `spotMarkets` partition all four BESS markets. -/
theorem freqMarkets_union_spotMarkets : freqMarkets ∪ spotMarkets = Finset.univ := by
  ext m
  cases m
  · simp
  · simp
  · simp
  · simp

/-- Expansion of a sum over all four BESS markets. -/
theorem sum_bessMarket (f : BessMarket → ℝ) :
    ∑ m : BessMarket, f m = f .fcrN + f .fcrD + f .spotDch + f .spotCh := by
  change ∑ m ∈ ({.fcrN, .fcrD, .spotDch, .spotCh} : Finset BessMarket), f m = _
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  ring

/-- Expansion of a sum over the frequency markets `freqMarkets`. -/
theorem sum_freqMarkets (f : BessMarket → ℝ) :
    ∑ m ∈ freqMarkets, f m = f .fcrN + f .fcrD := by
  rw [freqMarkets_def, Finset.sum_insert (by simp), Finset.sum_singleton]

/-- Expansion of a sum over the spot markets `spotMarkets`. -/
theorem sum_spotMarkets (f : BessMarket → ℝ) :
    ∑ m ∈ spotMarkets, f m = f .spotDch + f .spotCh := by
  rw [spotMarkets_def, Finset.sum_insert (by simp), Finset.sum_singleton]

end Markets

/-! ### Stochastic MILP parameters and decision variables -/

section ParamsAndVars

/-- Exogenous parameters of the stochastic BESS participation MILP over scenarios `S`, hours `H`,
and minute periods `Fin nT`. -/
@[ext]
structure BessParams (S H : Type*) (nT : ℕ) where
  /-- Scenario probability `p_s`. -/
  prob : S → ℝ
  /-- Hour index `h_t` associated with minute `t : Fin nT`. -/
  hourOf : Fin nT → H
  /-- Bid power capacity `P_max` (MW) for frequency regulation markets. -/
  pMax : ℝ
  /-- Bid energy capacity `E_spot` (MWh) for spot markets. -/
  eSpot : ℝ
  /-- Droop control curve associated with each market. -/
  droop : BessMarket → DroopCurve
  /-- Sampled grid frequency `f_{st}^m` (Hz) for scenario `s`, minute `t`, and market `m`. -/
  freq : S → Fin nT → BessMarket → ℝ
  /-- Scenario-dependent clearing or acceptance price threshold `P_{shm}^{max}`. -/
  priceMax : S → H → BessMarket → ℝ
  /-- Up-regulation imbalance penalty rate `C_{sh}^{up}` for spot discharge non-delivery. -/
  penUp : S → H → ℝ
  /-- Down-regulation imbalance penalty rate `C_{sh}^{down}` for spot charge non-delivery. -/
  penDown : S → H → ℝ
  /-- Per-minute degradation cost `C_{shtm}^{degradation}` incurred when participating in `m`. -/
  degCost : S → Fin nT → BessMarket → ℝ
  /-- Minimum allowed bid price `Bid_min`. -/
  bidMin : ℝ
  /-- Maximum allowed bid price `Bid_max`. -/
  bidMax : ℝ
  /-- Initial state of charge `M_0` (MWh). -/
  socInit : ℝ
  /-- Minimum allowed state of charge `E_min` (MWh). -/
  eMin : ℝ
  /-- Maximum allowed state of charge `E_max` (MWh). -/
  eMax : ℝ
  /-- Big-`M` linearization constant `M`. -/
  bigM : ℝ

namespace BessParams

variable {S H : Type*} {nT : ℕ}

/-- Set of minute indices belonging to hour `h`, defined without a `[DecidableEq H]` binder. -/
noncomputable def hourMinutes (P : BessParams S H nT) (h : H) : Finset (Fin nT) :=
  @Finset.filter (Fin nT) (fun t ↦ P.hourOf t = h) (Classical.decPred _) Finset.univ

lemma hourMinutes_def (P : BessParams S H nT) (h : H) :
    P.hourMinutes h =
      @Finset.filter (Fin nT) (fun t ↦ P.hourOf t = h) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_hourMinutes_iff (P : BessParams S H nT) (h : H) (t : Fin nT) :
    t ∈ P.hourMinutes h ↔ P.hourOf t = h := by
  classical
  rw [hourMinutes_def, Finset.mem_filter]
  simp

/-- Per-minute required upward discharge energy `E_{stm}^{dch}` (Eqs. (1), (3), (4)). -/
noncomputable def reqDch (P : BessParams S H nT) (s : S) (t : Fin nT) : BessMarket → ℝ
  | .fcrN => (P.droop .fcrN).dchEnergy (P.freq s t .fcrN)
  | .fcrD => (P.droop .fcrD).dchEnergy (P.freq s t .fcrD)
  | .spotDch => spotEnergy P.eSpot
  | .spotCh => 0

lemma reqDch_def (P : BessParams S H nT) (s : S) (t : Fin nT) (m : BessMarket) :
    P.reqDch s t m = match m with
      | .fcrN => (P.droop .fcrN).dchEnergy (P.freq s t .fcrN)
      | .fcrD => (P.droop .fcrD).dchEnergy (P.freq s t .fcrD)
      | .spotDch => spotEnergy P.eSpot
      | .spotCh => 0 := by
  cases m
  · rfl
  · rfl
  · rfl
  · rfl

@[simp, grind =] lemma reqDch_fcrN (P : BessParams S H nT) (s : S) (t : Fin nT) :
    P.reqDch s t .fcrN = (P.droop .fcrN).dchEnergy (P.freq s t .fcrN) := rfl
@[simp, grind =] lemma reqDch_fcrD (P : BessParams S H nT) (s : S) (t : Fin nT) :
    P.reqDch s t .fcrD = (P.droop .fcrD).dchEnergy (P.freq s t .fcrD) := rfl
@[simp, grind =] lemma reqDch_spotDch (P : BessParams S H nT) (s : S) (t : Fin nT) :
    P.reqDch s t .spotDch = spotEnergy P.eSpot := rfl
@[simp, grind =] lemma reqDch_spotCh (P : BessParams S H nT) (s : S) (t : Fin nT) :
    P.reqDch s t .spotCh = 0 := rfl

/-- Per-minute required downward charge energy `E_{stm}^{ch}` (Eqs. (2)–(4); `0` for upward
FCR-D). -/
noncomputable def reqCh (P : BessParams S H nT) (s : S) (t : Fin nT) : BessMarket → ℝ
  | .fcrN => (P.droop .fcrN).chEnergy (P.freq s t .fcrN)
  | .fcrD => 0
  | .spotDch => 0
  | .spotCh => spotEnergy P.eSpot

lemma reqCh_def (P : BessParams S H nT) (s : S) (t : Fin nT) (m : BessMarket) :
    P.reqCh s t m = match m with
      | .fcrN => (P.droop .fcrN).chEnergy (P.freq s t .fcrN)
      | .fcrD => 0
      | .spotDch => 0
      | .spotCh => spotEnergy P.eSpot := by
  cases m
  · rfl
  · rfl
  · rfl
  · rfl

@[simp, grind =] lemma reqCh_fcrN (P : BessParams S H nT) (s : S) (t : Fin nT) :
    P.reqCh s t .fcrN = (P.droop .fcrN).chEnergy (P.freq s t .fcrN) := rfl
@[simp, grind =] lemma reqCh_fcrD (P : BessParams S H nT) (s : S) (t : Fin nT) :
    P.reqCh s t .fcrD = 0 := rfl
@[simp, grind =] lemma reqCh_spotDch (P : BessParams S H nT) (s : S) (t : Fin nT) :
    P.reqCh s t .spotDch = 0 := rfl
@[simp, grind =] lemma reqCh_spotCh (P : BessParams S H nT) (s : S) (t : Fin nT) :
    P.reqCh s t .spotCh = spotEnergy P.eSpot := rfl

/-- Degradation-cost-free configuration (`no-DC`), obtained by setting `degCost := 0`. -/
def noDc (P : BessParams S H nT) : BessParams S H nT := { P with degCost := 0 }

lemma noDc_def (P : BessParams S H nT) : P.noDc = { P with degCost := 0 } := rfl

@[simp, grind =] lemma noDc_prob (P : BessParams S H nT) : P.noDc.prob = P.prob := rfl
@[simp, grind =] lemma noDc_hourOf (P : BessParams S H nT) : P.noDc.hourOf = P.hourOf := rfl
@[simp, grind =] lemma noDc_pMax (P : BessParams S H nT) : P.noDc.pMax = P.pMax := rfl
@[simp, grind =] lemma noDc_eSpot (P : BessParams S H nT) : P.noDc.eSpot = P.eSpot := rfl
@[simp, grind =] lemma noDc_droop (P : BessParams S H nT) : P.noDc.droop = P.droop := rfl
@[simp, grind =] lemma noDc_freq (P : BessParams S H nT) : P.noDc.freq = P.freq := rfl
@[simp, grind =] lemma noDc_priceMax (P : BessParams S H nT) : P.noDc.priceMax = P.priceMax := rfl
@[simp, grind =] lemma noDc_penUp (P : BessParams S H nT) : P.noDc.penUp = P.penUp := rfl
@[simp, grind =] lemma noDc_penDown (P : BessParams S H nT) : P.noDc.penDown = P.penDown := rfl
@[simp, grind =] lemma noDc_degCost (P : BessParams S H nT) : P.noDc.degCost = 0 := rfl
@[simp, grind =] lemma noDc_bidMin (P : BessParams S H nT) : P.noDc.bidMin = P.bidMin := rfl
@[simp, grind =] lemma noDc_bidMax (P : BessParams S H nT) : P.noDc.bidMax = P.bidMax := rfl
@[simp, grind =] lemma noDc_socInit (P : BessParams S H nT) : P.noDc.socInit = P.socInit := rfl
@[simp, grind =] lemma noDc_eMin (P : BessParams S H nT) : P.noDc.eMin = P.eMin := rfl
@[simp, grind =] lemma noDc_eMax (P : BessParams S H nT) : P.noDc.eMax = P.eMax := rfl
@[simp, grind =] lemma noDc_bigM (P : BessParams S H nT) : P.noDc.bigM = P.bigM := rfl

@[simp, grind =] lemma noDc_hourMinutes (P : BessParams S H nT) (h : H) :
    P.noDc.hourMinutes h = P.hourMinutes h := rfl
@[simp, grind =] lemma noDc_reqDch (P : BessParams S H nT) (s : S) (t : Fin nT)
    (m : BessMarket) : P.noDc.reqDch s t m = P.reqDch s t m := by
  cases m
  · rfl
  · rfl
  · rfl
  · rfl
@[simp, grind =] lemma noDc_reqCh (P : BessParams S H nT) (s : S) (t : Fin nT)
    (m : BessMarket) : P.noDc.reqCh s t m = P.reqCh s t m := by
  cases m
  · rfl
  · rfl
  · rfl
  · rfl

/-- Standing physical and economic well-posedness conditions on `BessParams`. -/
def IsWellPosed (P : BessParams S H nT) : Prop :=
  (∀ s, 0 ≤ P.prob s) ∧ 0 ≤ P.pMax ∧ 0 ≤ P.eSpot ∧ 0 ≤ P.bidMin ∧ P.bidMin ≤ P.bidMax ∧
  0 ≤ P.eMin ∧ P.eMin ≤ P.socInit ∧ P.socInit ≤ P.eMax ∧ (∀ s h m, 0 ≤ P.priceMax s h m) ∧
  (∀ s h, 0 ≤ P.penUp s h ∧ 0 ≤ P.penDown s h) ∧
  (P.droop .fcrN).IsOrdered ∧ (P.droop .fcrN).pMax = P.pMax ∧
  (P.droop .fcrD).IsOrdered ∧ (P.droop .fcrD).pMax = P.pMax

lemma isWellPosed_def (P : BessParams S H nT) :
    P.IsWellPosed =
      ((∀ s, 0 ≤ P.prob s) ∧ 0 ≤ P.pMax ∧ 0 ≤ P.eSpot ∧ 0 ≤ P.bidMin ∧ P.bidMin ≤ P.bidMax ∧
      0 ≤ P.eMin ∧ P.eMin ≤ P.socInit ∧ P.socInit ≤ P.eMax ∧ (∀ s h m, 0 ≤ P.priceMax s h m) ∧
      (∀ s h, 0 ≤ P.penUp s h ∧ 0 ≤ P.penDown s h) ∧
      (P.droop .fcrN).IsOrdered ∧ (P.droop .fcrN).pMax = P.pMax ∧
      (P.droop .fcrD).IsOrdered ∧ (P.droop .fcrD).pMax = P.pMax) := rfl

lemma isWellPosed_iff (P : BessParams S H nT) :
    P.IsWellPosed ↔
      (∀ s, 0 ≤ P.prob s) ∧ 0 ≤ P.pMax ∧ 0 ≤ P.eSpot ∧ 0 ≤ P.bidMin ∧ P.bidMin ≤ P.bidMax ∧
      0 ≤ P.eMin ∧ P.eMin ≤ P.socInit ∧ P.socInit ≤ P.eMax ∧ (∀ s h m, 0 ≤ P.priceMax s h m) ∧
      (∀ s h, 0 ≤ P.penUp s h ∧ 0 ≤ P.penDown s h) ∧
      (P.droop .fcrN).IsOrdered ∧ (P.droop .fcrN).pMax = P.pMax ∧
      (P.droop .fcrD).IsOrdered ∧ (P.droop .fcrD).pMax = P.pMax := Iff.rfl

@[simp]
lemma isWellPosed_noDc_iff (P : BessParams S H nT) : P.noDc.IsWellPosed ↔ P.IsWellPosed := by
  simp [isWellPosed_iff]

section WellPosedAccessors

variable {P : BessParams S H nT}

lemma IsWellPosed.prob_nonneg (hP : P.IsWellPosed) (s : S) : 0 ≤ P.prob s := hP.1 s
lemma IsWellPosed.pMax_nonneg (hP : P.IsWellPosed) : 0 ≤ P.pMax := hP.2.1
lemma IsWellPosed.eSpot_nonneg (hP : P.IsWellPosed) : 0 ≤ P.eSpot := hP.2.2.1
lemma IsWellPosed.bidMin_nonneg (hP : P.IsWellPosed) : 0 ≤ P.bidMin := hP.2.2.2.1
lemma IsWellPosed.bidMin_le_bidMax (hP : P.IsWellPosed) : P.bidMin ≤ P.bidMax := hP.2.2.2.2.1
lemma IsWellPosed.eMin_nonneg (hP : P.IsWellPosed) : 0 ≤ P.eMin := hP.2.2.2.2.2.1
lemma IsWellPosed.eMin_le_socInit (hP : P.IsWellPosed) : P.eMin ≤ P.socInit := hP.2.2.2.2.2.2.1
lemma IsWellPosed.socInit_le_eMax (hP : P.IsWellPosed) : P.socInit ≤ P.eMax :=
  hP.2.2.2.2.2.2.2.1
lemma IsWellPosed.priceMax_nonneg (hP : P.IsWellPosed) (s : S) (h : H) (m : BessMarket) :
    0 ≤ P.priceMax s h m := hP.2.2.2.2.2.2.2.2.1 s h m
lemma IsWellPosed.penUp_nonneg (hP : P.IsWellPosed) (s : S) (h : H) : 0 ≤ P.penUp s h :=
  (hP.2.2.2.2.2.2.2.2.2.1 s h).1
lemma IsWellPosed.penDown_nonneg (hP : P.IsWellPosed) (s : S) (h : H) : 0 ≤ P.penDown s h :=
  (hP.2.2.2.2.2.2.2.2.2.1 s h).2
lemma IsWellPosed.droop_fcrN_isOrdered (hP : P.IsWellPosed) : (P.droop .fcrN).IsOrdered :=
  hP.2.2.2.2.2.2.2.2.2.2.1
lemma IsWellPosed.droop_fcrN_pMax (hP : P.IsWellPosed) : (P.droop .fcrN).pMax = P.pMax :=
  hP.2.2.2.2.2.2.2.2.2.2.2.1
lemma IsWellPosed.droop_fcrD_isOrdered (hP : P.IsWellPosed) : (P.droop .fcrD).IsOrdered :=
  hP.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma IsWellPosed.droop_fcrD_pMax (hP : P.IsWellPosed) : (P.droop .fcrD).pMax = P.pMax :=
  hP.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Under `IsWellPosed`, every per-minute discharge requirement `P.reqDch s t m` is nonnegative. -/
theorem IsWellPosed.reqDch_nonneg (hP : P.IsWellPosed) (s : S) (t : Fin nT) (m : BessMarket) :
    0 ≤ P.reqDch s t m := by
  cases m
  · exact DroopCurve.dchEnergy_nonneg hP.droop_fcrN_isOrdered _
  · exact DroopCurve.dchEnergy_nonneg hP.droop_fcrD_isOrdered _
  · exact spotEnergy_nonneg hP.eSpot_nonneg
  · simp

/-- Under `IsWellPosed`, every per-minute charge requirement `P.reqCh s t m` is nonnegative. -/
theorem IsWellPosed.reqCh_nonneg (hP : P.IsWellPosed) (s : S) (t : Fin nT) (m : BessMarket) :
    0 ≤ P.reqCh s t m := by
  cases m
  · exact DroopCurve.chEnergy_nonneg hP.droop_fcrN_isOrdered _
  · simp
  · simp
  · exact spotEnergy_nonneg hP.eSpot_nonneg

end WellPosedAccessors

/-- Sufficiency condition ensuring the Big-`M` constant dominates all price, payment, penalty, and
hourly energy-slack bounds in the MILP. -/
def HasSufficientBigM (P : BessParams S H nT) : Prop :=
  0 ≤ P.bigM ∧ P.bidMax ≤ P.bigM ∧ P.pMax * P.bidMax ≤ P.bigM ∧
  (∀ s h m, P.priceMax s h m ≤ P.bigM) ∧ (∀ s h m, P.eSpot * P.priceMax s h m ≤ P.bigM) ∧
  (∀ s h, P.penUp s h * P.eSpot ≤ P.bigM ∧ P.penDown s h * P.eSpot ≤ P.bigM) ∧
  (∀ s h, (∑ m : BessMarket, ∑ t ∈ P.hourMinutes h, (P.reqDch s t m + P.reqCh s t m)) ≤ P.bigM)

lemma hasSufficientBigM_def (P : BessParams S H nT) :
    P.HasSufficientBigM =
      (0 ≤ P.bigM ∧ P.bidMax ≤ P.bigM ∧ P.pMax * P.bidMax ≤ P.bigM ∧
      (∀ s h m, P.priceMax s h m ≤ P.bigM) ∧ (∀ s h m, P.eSpot * P.priceMax s h m ≤ P.bigM) ∧
      (∀ s h, P.penUp s h * P.eSpot ≤ P.bigM ∧ P.penDown s h * P.eSpot ≤ P.bigM) ∧
      (∀ s h,
        (∑ m : BessMarket, ∑ t ∈ P.hourMinutes h, (P.reqDch s t m + P.reqCh s t m)) ≤ P.bigM)) :=
  rfl

lemma hasSufficientBigM_iff (P : BessParams S H nT) :
    P.HasSufficientBigM ↔
      0 ≤ P.bigM ∧ P.bidMax ≤ P.bigM ∧ P.pMax * P.bidMax ≤ P.bigM ∧
      (∀ s h m, P.priceMax s h m ≤ P.bigM) ∧ (∀ s h m, P.eSpot * P.priceMax s h m ≤ P.bigM) ∧
      (∀ s h, P.penUp s h * P.eSpot ≤ P.bigM ∧ P.penDown s h * P.eSpot ≤ P.bigM) ∧
      (∀ s h,
        (∑ m : BessMarket, ∑ t ∈ P.hourMinutes h, (P.reqDch s t m + P.reqCh s t m)) ≤ P.bigM) :=
  Iff.rfl

@[simp]
lemma hasSufficientBigM_noDc_iff (P : BessParams S H nT) :
    P.noDc.HasSufficientBigM ↔ P.HasSufficientBigM := by
  simp [hasSufficientBigM_iff]

section BigMAccessors

variable {P : BessParams S H nT}

lemma HasSufficientBigM.bigM_nonneg (hM : P.HasSufficientBigM) : 0 ≤ P.bigM := hM.1
lemma HasSufficientBigM.bidMax_le_bigM (hM : P.HasSufficientBigM) : P.bidMax ≤ P.bigM := hM.2.1
lemma HasSufficientBigM.pMax_mul_bidMax_le_bigM (hM : P.HasSufficientBigM) :
    P.pMax * P.bidMax ≤ P.bigM := hM.2.2.1
lemma HasSufficientBigM.priceMax_le_bigM (hM : P.HasSufficientBigM)
    (s : S) (h : H) (m : BessMarket) : P.priceMax s h m ≤ P.bigM := hM.2.2.2.1 s h m
lemma HasSufficientBigM.eSpot_mul_priceMax_le_bigM (hM : P.HasSufficientBigM)
    (s : S) (h : H) (m : BessMarket) : P.eSpot * P.priceMax s h m ≤ P.bigM := hM.2.2.2.2.1 s h m
lemma HasSufficientBigM.penUp_mul_eSpot_le_bigM (hM : P.HasSufficientBigM) (s : S) (h : H) :
    P.penUp s h * P.eSpot ≤ P.bigM := (hM.2.2.2.2.2.1 s h).1
lemma HasSufficientBigM.penDown_mul_eSpot_le_bigM (hM : P.HasSufficientBigM) (s : S) (h : H) :
    P.penDown s h * P.eSpot ≤ P.bigM := (hM.2.2.2.2.2.1 s h).2
lemma HasSufficientBigM.sum_req_le_bigM (hM : P.HasSufficientBigM) (s : S) (h : H) :
    (∑ m : BessMarket, ∑ t ∈ P.hourMinutes h, (P.reqDch s t m + P.reqCh s t m)) ≤ P.bigM :=
  hM.2.2.2.2.2.2 s h

end BigMAccessors

end BessParams

/-- Decision variables of the stochastic BESS participation MILP over scenarios `S`, hours `H`,
and minute periods `Fin nT`. -/
@[ext]
structure BessVars (S H : Type*) (nT : ℕ) where
  /-- Binary bid-submission indicator `x_{hm}^{bid}` for hour `h` and market `m`. -/
  xBid : H → BessMarket → ℝ
  /-- Hourly bid price `x_h^{price}`. -/
  xPrice : H → ℝ
  /-- Binary bid-acceptance indicator `x_{shm}^{bid,acc}` for scenario `s`, hour `h`, market `m`. -/
  xBidAcc : S → H → BessMarket → ℝ
  /-- Dispatched discharge energy `z_{stm}^{dch}` (MWh) in scenario `s`, minute `t`, market `m`. -/
  zDch : S → Fin nT → BessMarket → ℝ
  /-- Dispatched charge energy `z_{stm}^{ch}` (MWh) in scenario `s`, minute `t`, market `m`. -/
  zCh : S → Fin nT → BessMarket → ℝ
  /-- Net dispatch `z_{stm}^{±} = z_{stm}^{dch} - z_{stm}^{ch}`. -/
  zNet : S → Fin nT → BessMarket → ℝ
  /-- Undelivered discharge slack `s_{stm}^{dch}` (MWh). -/
  sDch : S → Fin nT → BessMarket → ℝ
  /-- Undelivered charge slack `s_{stm}^{ch}` (MWh). -/
  sCh : S → Fin nT → BessMarket → ℝ
  /-- State-of-charge trajectory `z_{sk}^{SOC}` (MWh) at minute boundary `k : Fin (nT + 1)`. -/
  zSoc : S → Fin (nT + 1) → ℝ
  /-- Binary hourly fulfillment indicator `w_{sh}^{ok}`. -/
  wOk : S → H → ℝ
  /-- Linearized regulation availability payment `w_{sh}^{avail}`. -/
  wAvail : S → H → ℝ
  /-- Linearized spot discharge revenue `w_{sh}^{spot,dch}`. -/
  wSpotDch : S → H → ℝ
  /-- Linearized spot charge payment `w_{sh}^{spot,ch}`. -/
  wSpotCh : S → H → ℝ
  /-- Linearized realized availability revenue `w_{sh}^{won,avail}` when `wOk = 1`. -/
  wWonAvail : S → H → ℝ
  /-- Linearized forfeited availability penalty `w_{sh}^{lost,avail}` when `wOk = 0`. -/
  wLostAvail : S → H → ℝ
  /-- Linearized realized spot discharge revenue `w_{sh}^{won,spot,dch}` when `wOk = 1`. -/
  wWonSpotDch : S → H → ℝ
  /-- Linearized realized spot charge purchase cost `w_{sh}^{paid,spot,ch}` when `wOk = 1`. -/
  wPaidSpotCh : S → H → ℝ
  /-- Linearized spot discharge imbalance penalty `w_{sh}^{lost,spot,dch}` when `wOk = 0`. -/
  wLostSpotDch : S → H → ℝ
  /-- Linearized spot charge imbalance penalty `w_{sh}^{lost,spot,ch}` when `wOk = 0`. -/
  wLostSpotCh : S → H → ℝ
  /-- Unconstrained auxiliary energy revenue term `w_{sh}^{energy}` appearing in Eq. (20). -/
  wEnergy : S → H → ℝ
  /-- Positive SOC-target deviation slack `s_{st}^{SOC-target,+}`. -/
  sSocTargetPos : S → Fin nT → ℝ
  /-- Negative SOC-target deviation slack `s_{st}^{SOC-target,-}`. -/
  sSocTargetNeg : S → Fin nT → ℝ

end ParamsAndVars

/-! ### Core common, literal, repaired, and restricted MILP feasibility -/

section Feasibility

namespace BessParams

variable {S H : Type*} {nT : ℕ}

/-- Core MILP constraints shared between both the literal printed formulation and the physically
repaired formulation: variable domains, bidding/acceptance logic, slack-augmented dispatch and SOC
dynamics, and common payment Big-`M` linearizations. -/
def IsCoreCommonFeasible (P : BessParams S H nT) (v : BessVars S H nT) : Prop :=
  (∀ h m, IsBinary (v.xBid h m)) ∧ (∀ h, 0 ≤ v.xPrice h) ∧
  (∀ s h m, IsBinary (v.xBidAcc s h m)) ∧ (∀ s k, 0 ≤ v.zSoc s k) ∧
  (∀ s t m, 0 ≤ v.zDch s t m ∧ 0 ≤ v.zCh s t m) ∧
  (∀ s t m, 0 ≤ v.sDch s t m ∧ 0 ≤ v.sCh s t m) ∧
  (∀ s h, 0 ≤ v.wAvail s h ∧ 0 ≤ v.wSpotDch s h ∧ 0 ≤ v.wSpotCh s h) ∧
  (∀ s h, IsBinary (v.wOk s h)) ∧
  (∀ s h, 0 ≤ v.wWonAvail s h ∧ 0 ≤ v.wLostAvail s h ∧ 0 ≤ v.wWonSpotDch s h ∧
    0 ≤ v.wLostSpotDch s h ∧ 0 ≤ v.wLostSpotCh s h) ∧
  (∀ s h, 0 ≤ v.wEnergy s h) ∧ (∀ s t, 0 ≤ v.sSocTargetPos s t ∧ 0 ≤ v.sSocTargetNeg s t) ∧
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
  (∀ s h, v.wAvail s h ≤ P.pMax * v.xPrice h ∧
    v.wAvail s h ≤ P.bigM * ∑ m ∈ freqMarkets, v.xBidAcc s h m ∧
    P.pMax * v.xPrice h - P.bigM * (1 - ∑ m ∈ freqMarkets, v.xBidAcc s h m) ≤ v.wAvail s h) ∧
  (∀ s h, v.wSpotDch s h ≤ P.eSpot * P.priceMax s h .spotDch ∧
    v.wSpotDch s h ≤ P.bigM * v.xBidAcc s h .spotDch ∧
    P.eSpot * P.priceMax s h .spotDch - P.bigM * (1 - v.xBidAcc s h .spotDch) ≤
      v.wSpotDch s h) ∧
  (∀ s h, v.wSpotCh s h ≤ P.eSpot * P.priceMax s h .spotCh ∧
    v.wSpotCh s h ≤ P.bigM * v.xBidAcc s h .spotCh ∧
    P.eSpot * P.priceMax s h .spotCh - P.bigM * (1 - v.xBidAcc s h .spotCh) ≤
      v.wSpotCh s h) ∧
  (∀ s h, v.wWonAvail s h ≤ v.wAvail s h ∧ v.wWonAvail s h ≤ P.bigM * v.wOk s h ∧
    v.wAvail s h - P.bigM * (1 - v.wOk s h) ≤ v.wWonAvail s h) ∧
  (∀ s h, v.wLostAvail s h ≤ v.wAvail s h ∧ v.wLostAvail s h ≤ P.bigM * (1 - v.wOk s h) ∧
    v.wAvail s h - P.bigM * v.wOk s h ≤ v.wLostAvail s h) ∧
  (∀ s h, v.wWonSpotDch s h ≤ v.wSpotDch s h ∧ v.wWonSpotDch s h ≤ P.bigM * v.wOk s h ∧
    v.wSpotDch s h - P.bigM * (1 - v.wOk s h) ≤ v.wWonSpotDch s h)

lemma isCoreCommonFeasible_def (P : BessParams S H nT) (v : BessVars S H nT) :
    P.IsCoreCommonFeasible v =
      ((∀ h m, IsBinary (v.xBid h m)) ∧ (∀ h, 0 ≤ v.xPrice h) ∧
      (∀ s h m, IsBinary (v.xBidAcc s h m)) ∧ (∀ s k, 0 ≤ v.zSoc s k) ∧
      (∀ s t m, 0 ≤ v.zDch s t m ∧ 0 ≤ v.zCh s t m) ∧
      (∀ s t m, 0 ≤ v.sDch s t m ∧ 0 ≤ v.sCh s t m) ∧
      (∀ s h, 0 ≤ v.wAvail s h ∧ 0 ≤ v.wSpotDch s h ∧ 0 ≤ v.wSpotCh s h) ∧
      (∀ s h, IsBinary (v.wOk s h)) ∧
      (∀ s h, 0 ≤ v.wWonAvail s h ∧ 0 ≤ v.wLostAvail s h ∧ 0 ≤ v.wWonSpotDch s h ∧
        0 ≤ v.wLostSpotDch s h ∧ 0 ≤ v.wLostSpotCh s h) ∧
      (∀ s h, 0 ≤ v.wEnergy s h) ∧ (∀ s t, 0 ≤ v.sSocTargetPos s t ∧ 0 ≤ v.sSocTargetNeg s t) ∧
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
      (∀ s h, v.wAvail s h ≤ P.pMax * v.xPrice h ∧
        v.wAvail s h ≤ P.bigM * ∑ m ∈ freqMarkets, v.xBidAcc s h m ∧
        P.pMax * v.xPrice h - P.bigM * (1 - ∑ m ∈ freqMarkets, v.xBidAcc s h m) ≤ v.wAvail s h) ∧
      (∀ s h, v.wSpotDch s h ≤ P.eSpot * P.priceMax s h .spotDch ∧
        v.wSpotDch s h ≤ P.bigM * v.xBidAcc s h .spotDch ∧
        P.eSpot * P.priceMax s h .spotDch - P.bigM * (1 - v.xBidAcc s h .spotDch) ≤
          v.wSpotDch s h) ∧
      (∀ s h, v.wSpotCh s h ≤ P.eSpot * P.priceMax s h .spotCh ∧
        v.wSpotCh s h ≤ P.bigM * v.xBidAcc s h .spotCh ∧
        P.eSpot * P.priceMax s h .spotCh - P.bigM * (1 - v.xBidAcc s h .spotCh) ≤
          v.wSpotCh s h) ∧
      (∀ s h, v.wWonAvail s h ≤ v.wAvail s h ∧ v.wWonAvail s h ≤ P.bigM * v.wOk s h ∧
        v.wAvail s h - P.bigM * (1 - v.wOk s h) ≤ v.wWonAvail s h) ∧
      (∀ s h, v.wLostAvail s h ≤ v.wAvail s h ∧ v.wLostAvail s h ≤ P.bigM * (1 - v.wOk s h) ∧
        v.wAvail s h - P.bigM * v.wOk s h ≤ v.wLostAvail s h) ∧
      (∀ s h, v.wWonSpotDch s h ≤ v.wSpotDch s h ∧ v.wWonSpotDch s h ≤ P.bigM * v.wOk s h ∧
        v.wSpotDch s h - P.bigM * (1 - v.wOk s h) ≤ v.wWonSpotDch s h)) := rfl

lemma isCoreCommonFeasible_iff (P : BessParams S H nT) (v : BessVars S H nT) :
    P.IsCoreCommonFeasible v ↔
      (∀ h m, IsBinary (v.xBid h m)) ∧ (∀ h, 0 ≤ v.xPrice h) ∧
      (∀ s h m, IsBinary (v.xBidAcc s h m)) ∧ (∀ s k, 0 ≤ v.zSoc s k) ∧
      (∀ s t m, 0 ≤ v.zDch s t m ∧ 0 ≤ v.zCh s t m) ∧
      (∀ s t m, 0 ≤ v.sDch s t m ∧ 0 ≤ v.sCh s t m) ∧
      (∀ s h, 0 ≤ v.wAvail s h ∧ 0 ≤ v.wSpotDch s h ∧ 0 ≤ v.wSpotCh s h) ∧
      (∀ s h, IsBinary (v.wOk s h)) ∧
      (∀ s h, 0 ≤ v.wWonAvail s h ∧ 0 ≤ v.wLostAvail s h ∧ 0 ≤ v.wWonSpotDch s h ∧
        0 ≤ v.wLostSpotDch s h ∧ 0 ≤ v.wLostSpotCh s h) ∧
      (∀ s h, 0 ≤ v.wEnergy s h) ∧ (∀ s t, 0 ≤ v.sSocTargetPos s t ∧ 0 ≤ v.sSocTargetNeg s t) ∧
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
      (∀ s h, v.wAvail s h ≤ P.pMax * v.xPrice h ∧
        v.wAvail s h ≤ P.bigM * ∑ m ∈ freqMarkets, v.xBidAcc s h m ∧
        P.pMax * v.xPrice h - P.bigM * (1 - ∑ m ∈ freqMarkets, v.xBidAcc s h m) ≤ v.wAvail s h) ∧
      (∀ s h, v.wSpotDch s h ≤ P.eSpot * P.priceMax s h .spotDch ∧
        v.wSpotDch s h ≤ P.bigM * v.xBidAcc s h .spotDch ∧
        P.eSpot * P.priceMax s h .spotDch - P.bigM * (1 - v.xBidAcc s h .spotDch) ≤
          v.wSpotDch s h) ∧
      (∀ s h, v.wSpotCh s h ≤ P.eSpot * P.priceMax s h .spotCh ∧
        v.wSpotCh s h ≤ P.bigM * v.xBidAcc s h .spotCh ∧
        P.eSpot * P.priceMax s h .spotCh - P.bigM * (1 - v.xBidAcc s h .spotCh) ≤
          v.wSpotCh s h) ∧
      (∀ s h, v.wWonAvail s h ≤ v.wAvail s h ∧ v.wWonAvail s h ≤ P.bigM * v.wOk s h ∧
        v.wAvail s h - P.bigM * (1 - v.wOk s h) ≤ v.wWonAvail s h) ∧
      (∀ s h, v.wLostAvail s h ≤ v.wAvail s h ∧ v.wLostAvail s h ≤ P.bigM * (1 - v.wOk s h) ∧
        v.wAvail s h - P.bigM * v.wOk s h ≤ v.wLostAvail s h) ∧
      (∀ s h, v.wWonSpotDch s h ≤ v.wSpotDch s h ∧ v.wWonSpotDch s h ≤ P.bigM * v.wOk s h ∧
        v.wSpotDch s h - P.bigM * (1 - v.wOk s h) ≤ v.wWonSpotDch s h) := Iff.rfl

@[simp]
lemma isCoreCommonFeasible_noDc_iff (P : BessParams S H nT) (v : BessVars S H nT) :
    P.noDc.IsCoreCommonFeasible v ↔ P.IsCoreCommonFeasible v := by
  simp [isCoreCommonFeasible_iff]

section CoreAccessors

variable {P : BessParams S H nT} {v : BessVars S H nT}

lemma IsCoreCommonFeasible.xBid_isBinary (hv : P.IsCoreCommonFeasible v)
    (h : H) (m : BessMarket) : IsBinary (v.xBid h m) := hv.1 h m
lemma IsCoreCommonFeasible.xPrice_nonneg (hv : P.IsCoreCommonFeasible v) (h : H) :
    0 ≤ v.xPrice h := hv.2.1 h
lemma IsCoreCommonFeasible.xBidAcc_isBinary (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) (m : BessMarket) : IsBinary (v.xBidAcc s h m) := hv.2.2.1 s h m
lemma IsCoreCommonFeasible.zSoc_nonneg (hv : P.IsCoreCommonFeasible v)
    (s : S) (k : Fin (nT + 1)) : 0 ≤ v.zSoc s k := hv.2.2.2.1 s k
lemma IsCoreCommonFeasible.zDch_nonneg (hv : P.IsCoreCommonFeasible v)
    (s : S) (t : Fin nT) (m : BessMarket) : 0 ≤ v.zDch s t m := (hv.2.2.2.2.1 s t m).1
lemma IsCoreCommonFeasible.zCh_nonneg (hv : P.IsCoreCommonFeasible v)
    (s : S) (t : Fin nT) (m : BessMarket) : 0 ≤ v.zCh s t m := (hv.2.2.2.2.1 s t m).2
lemma IsCoreCommonFeasible.sDch_nonneg (hv : P.IsCoreCommonFeasible v)
    (s : S) (t : Fin nT) (m : BessMarket) : 0 ≤ v.sDch s t m := (hv.2.2.2.2.2.1 s t m).1
lemma IsCoreCommonFeasible.sCh_nonneg (hv : P.IsCoreCommonFeasible v)
    (s : S) (t : Fin nT) (m : BessMarket) : 0 ≤ v.sCh s t m := (hv.2.2.2.2.2.1 s t m).2
lemma IsCoreCommonFeasible.wAvail_nonneg (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    0 ≤ v.wAvail s h := (hv.2.2.2.2.2.2.1 s h).1
lemma IsCoreCommonFeasible.wSpotDch_nonneg (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    0 ≤ v.wSpotDch s h := (hv.2.2.2.2.2.2.1 s h).2.1
lemma IsCoreCommonFeasible.wSpotCh_nonneg (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    0 ≤ v.wSpotCh s h := (hv.2.2.2.2.2.2.1 s h).2.2
lemma IsCoreCommonFeasible.wOk_isBinary (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    IsBinary (v.wOk s h) := hv.2.2.2.2.2.2.2.1 s h
lemma IsCoreCommonFeasible.wWonAvail_nonneg (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    0 ≤ v.wWonAvail s h := (hv.2.2.2.2.2.2.2.2.1 s h).1
lemma IsCoreCommonFeasible.wLostAvail_nonneg (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    0 ≤ v.wLostAvail s h := (hv.2.2.2.2.2.2.2.2.1 s h).2.1
lemma IsCoreCommonFeasible.wWonSpotDch_nonneg (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    0 ≤ v.wWonSpotDch s h := (hv.2.2.2.2.2.2.2.2.1 s h).2.2.1
lemma IsCoreCommonFeasible.wLostSpotDch_nonneg (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    0 ≤ v.wLostSpotDch s h := (hv.2.2.2.2.2.2.2.2.1 s h).2.2.2.1
lemma IsCoreCommonFeasible.wLostSpotCh_nonneg (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    0 ≤ v.wLostSpotCh s h := (hv.2.2.2.2.2.2.2.2.1 s h).2.2.2.2
lemma IsCoreCommonFeasible.wEnergy_nonneg (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    0 ≤ v.wEnergy s h := hv.2.2.2.2.2.2.2.2.2.1 s h
lemma IsCoreCommonFeasible.sSocTargetPos_nonneg (hv : P.IsCoreCommonFeasible v)
    (s : S) (t : Fin nT) : 0 ≤ v.sSocTargetPos s t := (hv.2.2.2.2.2.2.2.2.2.2.1 s t).1
lemma IsCoreCommonFeasible.sSocTargetNeg_nonneg (hv : P.IsCoreCommonFeasible v)
    (s : S) (t : Fin nT) : 0 ≤ v.sSocTargetNeg s t := (hv.2.2.2.2.2.2.2.2.2.2.1 s t).2

lemma IsCoreCommonFeasible.sum_xBid_le_one (hv : P.IsCoreCommonFeasible v) (h : H) :
    ∑ m : BessMarket, v.xBid h m ≤ 1 := hv.2.2.2.2.2.2.2.2.2.2.2.1 h
lemma IsCoreCommonFeasible.xBidAcc_le_xBid (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) (m : BessMarket) : v.xBidAcc s h m ≤ v.xBid h m :=
  hv.2.2.2.2.2.2.2.2.2.2.2.2.1 s h m
lemma IsCoreCommonFeasible.price_sub_xPrice_le (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    ∑ m : BessMarket, P.priceMax s h m * v.xBid h m - v.xPrice h ≤
      P.bigM * ∑ m : BessMarket, v.xBidAcc s h m :=
  hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s h
lemma IsCoreCommonFeasible.xPrice_sub_priceMax_le (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) (m : BessMarket) :
    v.xPrice h - P.priceMax s h m ≤ P.bigM * (1 - v.xBidAcc s h m) :=
  hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s h m
lemma IsCoreCommonFeasible.xPrice_le_bidMax (hv : P.IsCoreCommonFeasible v) (h : H) :
    v.xPrice h ≤ P.bidMax := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
lemma IsCoreCommonFeasible.bidMin_mul_sum_xBid_le_xPrice (hv : P.IsCoreCommonFeasible v)
    (h : H) : P.bidMin * ∑ m : BessMarket, v.xBid h m ≤ v.xPrice h :=
  hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h

lemma IsCoreCommonFeasible.zDch_add_sDch_eq (hv : P.IsCoreCommonFeasible v)
    (s : S) (t : Fin nT) (m : BessMarket) :
    v.zDch s t m + v.sDch s t m = P.reqDch s t m * v.xBidAcc s (P.hourOf t) m :=
  hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s t m
lemma IsCoreCommonFeasible.zCh_add_sCh_eq (hv : P.IsCoreCommonFeasible v)
    (s : S) (t : Fin nT) (m : BessMarket) :
    v.zCh s t m + v.sCh s t m = P.reqCh s t m * v.xBidAcc s (P.hourOf t) m :=
  hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s t m
lemma IsCoreCommonFeasible.zNet_eq (hv : P.IsCoreCommonFeasible v)
    (s : S) (t : Fin nT) (m : BessMarket) : v.zNet s t m = v.zDch s t m - v.zCh s t m :=
  hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s t m
lemma IsCoreCommonFeasible.zSoc_zero (hv : P.IsCoreCommonFeasible v) (s : S) :
    v.zSoc s 0 = P.socInit := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s
lemma IsCoreCommonFeasible.eMin_le_zSoc_sub_sum_zNet (hv : P.IsCoreCommonFeasible v)
    (s : S) (t : Fin nT) : P.eMin ≤ v.zSoc s t.castSucc - ∑ m : BessMarket, v.zNet s t m :=
  (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s t).1
lemma IsCoreCommonFeasible.zSoc_sub_sum_zNet_le_eMax (hv : P.IsCoreCommonFeasible v)
    (s : S) (t : Fin nT) : v.zSoc s t.castSucc - ∑ m : BessMarket, v.zNet s t m ≤ P.eMax :=
  (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s t).2
lemma IsCoreCommonFeasible.zSoc_succ (hv : P.IsCoreCommonFeasible v) (s : S) (t : Fin nT) :
    v.zSoc s t.succ = v.zSoc s t.castSucc - ∑ m : BessMarket, v.zNet s t m :=
  hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s t
lemma IsCoreCommonFeasible.sum_slack_le (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    ∑ m : BessMarket, ∑ t ∈ P.hourMinutes h, (v.sDch s t m + v.sCh s t m) ≤
      P.bigM * (1 - v.wOk s h) :=
  hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s h

lemma IsCoreCommonFeasible.wAvail_le_pMax_mul_xPrice (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) : v.wAvail s h ≤ P.pMax * v.xPrice h :=
  (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s h).1
lemma IsCoreCommonFeasible.wAvail_le_bigM_mul_sum_freq (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) : v.wAvail s h ≤ P.bigM * ∑ m ∈ freqMarkets, v.xBidAcc s h m :=
  (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s h).2.1
lemma IsCoreCommonFeasible.pMax_mul_xPrice_sub_bigM_le_wAvail
    (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    P.pMax * v.xPrice h - P.bigM * (1 - ∑ m ∈ freqMarkets, v.xBidAcc s h m) ≤ v.wAvail s h :=
  (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s h).2.2
lemma IsCoreCommonFeasible.wSpotDch_le_eSpot_mul_priceMax (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) : v.wSpotDch s h ≤ P.eSpot * P.priceMax s h .spotDch :=
  (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s h).1
lemma IsCoreCommonFeasible.wSpotDch_le_bigM_mul_xBidAcc (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) : v.wSpotDch s h ≤ P.bigM * v.xBidAcc s h .spotDch :=
  (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s h).2.1
lemma IsCoreCommonFeasible.eSpot_mul_priceMax_sub_bigM_le_wSpotDch
    (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    P.eSpot * P.priceMax s h .spotDch - P.bigM * (1 - v.xBidAcc s h .spotDch) ≤
      v.wSpotDch s h :=
  (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s h).2.2
lemma IsCoreCommonFeasible.wSpotCh_le_eSpot_mul_priceMax (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) : v.wSpotCh s h ≤ P.eSpot * P.priceMax s h .spotCh :=
  (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s h).1
lemma IsCoreCommonFeasible.wSpotCh_le_bigM_mul_xBidAcc (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) : v.wSpotCh s h ≤ P.bigM * v.xBidAcc s h .spotCh :=
  (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s h).2.1
lemma IsCoreCommonFeasible.eSpot_mul_priceMax_sub_bigM_le_wSpotCh
    (hv : P.IsCoreCommonFeasible v) (s : S) (h : H) :
    P.eSpot * P.priceMax s h .spotCh - P.bigM * (1 - v.xBidAcc s h .spotCh) ≤
      v.wSpotCh s h :=
  (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s h).2.2
lemma IsCoreCommonFeasible.wWonAvail_le_wAvail (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) : v.wWonAvail s h ≤ v.wAvail s h :=
  (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s h).1
lemma IsCoreCommonFeasible.wWonAvail_le_bigM_mul_wOk (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) : v.wWonAvail s h ≤ P.bigM * v.wOk s h :=
  (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s h).2.1
lemma IsCoreCommonFeasible.wAvail_sub_bigM_le_wWonAvail (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) : v.wAvail s h - P.bigM * (1 - v.wOk s h) ≤ v.wWonAvail s h :=
  (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s h).2.2
lemma IsCoreCommonFeasible.wLostAvail_le_wAvail (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) : v.wLostAvail s h ≤ v.wAvail s h :=
  (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s h).1
lemma IsCoreCommonFeasible.wLostAvail_le_bigM_mul_one_sub_wOk (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) : v.wLostAvail s h ≤ P.bigM * (1 - v.wOk s h) :=
  (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s h).2.1
lemma IsCoreCommonFeasible.wAvail_sub_bigM_mul_wOk_le_wLostAvail (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) : v.wAvail s h - P.bigM * v.wOk s h ≤ v.wLostAvail s h :=
  (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s h).2.2
lemma IsCoreCommonFeasible.wWonSpotDch_le_wSpotDch (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) : v.wWonSpotDch s h ≤ v.wSpotDch s h :=
  (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s h).1
lemma IsCoreCommonFeasible.wWonSpotDch_le_bigM_mul_wOk (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) : v.wWonSpotDch s h ≤ P.bigM * v.wOk s h :=
  (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s h).2.1
lemma IsCoreCommonFeasible.wSpotDch_sub_bigM_le_wWonSpotDch (hv : P.IsCoreCommonFeasible v)
    (s : S) (h : H) : v.wSpotDch s h - P.bigM * (1 - v.wOk s h) ≤ v.wWonSpotDch s h :=
  (hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s h).2.2

end CoreAccessors

/-- Literal printed MILP feasibility combining `IsCoreCommonFeasible` with the unguarded
spot-penalty linearizations and `p2 < freq` zero-dispatch guard printed in `arXiv:2506.08472v1`. -/
def IsLiteralFeasible (P : BessParams S H nT) (v : BessVars S H nT) : Prop :=
  P.IsCoreCommonFeasible v ∧
  (∀ s t, ∀ m ∈ freqMarkets, (P.droop m).p2 < P.freq s t m →
    v.zDch s t m = 0 ∧ v.zCh s t m = 0 ∧ v.zNet s t m = 0) ∧
  (∀ s h, v.wLostSpotDch s h ≤ P.penUp s h * P.eSpot ∧
    v.wLostSpotDch s h ≤ P.bigM * (1 - v.wOk s h) ∧
    P.penUp s h * P.eSpot - P.bigM * v.wOk s h ≤ v.wLostSpotDch s h) ∧
  (∀ s h, v.wLostSpotCh s h ≤ P.penDown s h * P.eSpot ∧
    v.wLostSpotCh s h ≤ P.bigM * (1 - v.wOk s h) ∧
    P.penDown s h * P.eSpot - P.bigM * v.wOk s h ≤ v.wLostSpotCh s h)

lemma isLiteralFeasible_def (P : BessParams S H nT) (v : BessVars S H nT) :
    P.IsLiteralFeasible v =
      (P.IsCoreCommonFeasible v ∧
      (∀ s t, ∀ m ∈ freqMarkets, (P.droop m).p2 < P.freq s t m →
        v.zDch s t m = 0 ∧ v.zCh s t m = 0 ∧ v.zNet s t m = 0) ∧
      (∀ s h, v.wLostSpotDch s h ≤ P.penUp s h * P.eSpot ∧
        v.wLostSpotDch s h ≤ P.bigM * (1 - v.wOk s h) ∧
        P.penUp s h * P.eSpot - P.bigM * v.wOk s h ≤ v.wLostSpotDch s h) ∧
      (∀ s h, v.wLostSpotCh s h ≤ P.penDown s h * P.eSpot ∧
        v.wLostSpotCh s h ≤ P.bigM * (1 - v.wOk s h) ∧
        P.penDown s h * P.eSpot - P.bigM * v.wOk s h ≤ v.wLostSpotCh s h)) := rfl

lemma isLiteralFeasible_iff (P : BessParams S H nT) (v : BessVars S H nT) :
    P.IsLiteralFeasible v ↔
      P.IsCoreCommonFeasible v ∧
      (∀ s t, ∀ m ∈ freqMarkets, (P.droop m).p2 < P.freq s t m →
        v.zDch s t m = 0 ∧ v.zCh s t m = 0 ∧ v.zNet s t m = 0) ∧
      (∀ s h, v.wLostSpotDch s h ≤ P.penUp s h * P.eSpot ∧
        v.wLostSpotDch s h ≤ P.bigM * (1 - v.wOk s h) ∧
        P.penUp s h * P.eSpot - P.bigM * v.wOk s h ≤ v.wLostSpotDch s h) ∧
      (∀ s h, v.wLostSpotCh s h ≤ P.penDown s h * P.eSpot ∧
        v.wLostSpotCh s h ≤ P.bigM * (1 - v.wOk s h) ∧
        P.penDown s h * P.eSpot - P.bigM * v.wOk s h ≤ v.wLostSpotCh s h) := Iff.rfl

@[simp]
lemma isLiteralFeasible_noDc_iff (P : BessParams S H nT) (v : BessVars S H nT) :
    P.noDc.IsLiteralFeasible v ↔ P.IsLiteralFeasible v := by
  simp [isLiteralFeasible_iff]

section LiteralAccessors

variable {P : BessParams S H nT} {v : BessVars S H nT}

lemma IsLiteralFeasible.core (hv : P.IsLiteralFeasible v) : P.IsCoreCommonFeasible v := hv.1
lemma IsLiteralFeasible.freq_gt_p2_zDch_eq_zero (hv : P.IsLiteralFeasible v)
    (s : S) (t : Fin nT) {m : BessMarket} (hm : m ∈ freqMarkets)
    (hf : (P.droop m).p2 < P.freq s t m) : v.zDch s t m = 0 := (hv.2.1 s t m hm hf).1
lemma IsLiteralFeasible.freq_gt_p2_zCh_eq_zero (hv : P.IsLiteralFeasible v)
    (s : S) (t : Fin nT) {m : BessMarket} (hm : m ∈ freqMarkets)
    (hf : (P.droop m).p2 < P.freq s t m) : v.zCh s t m = 0 := (hv.2.1 s t m hm hf).2.1
lemma IsLiteralFeasible.freq_gt_p2_zNet_eq_zero (hv : P.IsLiteralFeasible v)
    (s : S) (t : Fin nT) {m : BessMarket} (hm : m ∈ freqMarkets)
    (hf : (P.droop m).p2 < P.freq s t m) : v.zNet s t m = 0 := (hv.2.1 s t m hm hf).2.2
lemma IsLiteralFeasible.wLostSpotDch_le_pen (hv : P.IsLiteralFeasible v) (s : S) (h : H) :
    v.wLostSpotDch s h ≤ P.penUp s h * P.eSpot := (hv.2.2.1 s h).1
lemma IsLiteralFeasible.wLostSpotDch_le_bigM (hv : P.IsLiteralFeasible v) (s : S) (h : H) :
    v.wLostSpotDch s h ≤ P.bigM * (1 - v.wOk s h) := (hv.2.2.1 s h).2.1
lemma IsLiteralFeasible.pen_sub_bigM_le_wLostSpotDch (hv : P.IsLiteralFeasible v)
    (s : S) (h : H) : P.penUp s h * P.eSpot - P.bigM * v.wOk s h ≤ v.wLostSpotDch s h :=
  (hv.2.2.1 s h).2.2
lemma IsLiteralFeasible.wLostSpotCh_le_pen (hv : P.IsLiteralFeasible v) (s : S) (h : H) :
    v.wLostSpotCh s h ≤ P.penDown s h * P.eSpot := (hv.2.2.2 s h).1
lemma IsLiteralFeasible.wLostSpotCh_le_bigM (hv : P.IsLiteralFeasible v) (s : S) (h : H) :
    v.wLostSpotCh s h ≤ P.bigM * (1 - v.wOk s h) := (hv.2.2.2 s h).2.1
lemma IsLiteralFeasible.pen_sub_bigM_le_wLostSpotCh (hv : P.IsLiteralFeasible v)
    (s : S) (h : H) : P.penDown s h * P.eSpot - P.bigM * v.wOk s h ≤ v.wLostSpotCh s h :=
  (hv.2.2.2 s h).2.2

end LiteralAccessors

/-- Physically repaired stochastic MILP feasibility: `IsCoreCommonFeasible` together with
separated discharge/charge droop guards, realized spot-charge payment linearization `wPaidSpotCh`,
acceptance-gated spot penalty linearizations, and `wEnergy = 0`. -/
def IsFeasible (P : BessParams S H nT) (v : BessVars S H nT) : Prop :=
  P.IsCoreCommonFeasible v ∧
  (∀ s t, ∀ m ∈ freqMarkets,
    ((P.droop m).p2 < P.freq s t m → v.zDch s t m = 0) ∧
    (P.freq s t m < (P.droop m).p3 → v.zCh s t m = 0) ∧
    ((P.droop m).p2 < P.freq s t m ∧ P.freq s t m < (P.droop m).p3 → v.zNet s t m = 0)) ∧
  (∀ s h, 0 ≤ v.wPaidSpotCh s h ∧ v.wPaidSpotCh s h ≤ v.wSpotCh s h ∧
    v.wPaidSpotCh s h ≤ P.bigM * v.wOk s h ∧
    v.wSpotCh s h - P.bigM * (1 - v.wOk s h) ≤ v.wPaidSpotCh s h) ∧
  (∀ s h, v.wLostSpotDch s h ≤ P.penUp s h * P.eSpot * v.xBidAcc s h .spotDch ∧
    v.wLostSpotDch s h ≤ P.bigM * (1 - v.wOk s h) ∧
    P.penUp s h * P.eSpot * v.xBidAcc s h .spotDch - P.bigM * v.wOk s h ≤ v.wLostSpotDch s h) ∧
  (∀ s h, v.wLostSpotCh s h ≤ P.penDown s h * P.eSpot * v.xBidAcc s h .spotCh ∧
    v.wLostSpotCh s h ≤ P.bigM * (1 - v.wOk s h) ∧
    P.penDown s h * P.eSpot * v.xBidAcc s h .spotCh - P.bigM * v.wOk s h ≤ v.wLostSpotCh s h) ∧
  (∀ s h, v.wEnergy s h = 0)

lemma isFeasible_def (P : BessParams S H nT) (v : BessVars S H nT) :
    P.IsFeasible v =
      (P.IsCoreCommonFeasible v ∧
      (∀ s t, ∀ m ∈ freqMarkets,
        ((P.droop m).p2 < P.freq s t m → v.zDch s t m = 0) ∧
        (P.freq s t m < (P.droop m).p3 → v.zCh s t m = 0) ∧
        ((P.droop m).p2 < P.freq s t m ∧ P.freq s t m < (P.droop m).p3 → v.zNet s t m = 0)) ∧
      (∀ s h, 0 ≤ v.wPaidSpotCh s h ∧ v.wPaidSpotCh s h ≤ v.wSpotCh s h ∧
        v.wPaidSpotCh s h ≤ P.bigM * v.wOk s h ∧
        v.wSpotCh s h - P.bigM * (1 - v.wOk s h) ≤ v.wPaidSpotCh s h) ∧
      (∀ s h, v.wLostSpotDch s h ≤ P.penUp s h * P.eSpot * v.xBidAcc s h .spotDch ∧
        v.wLostSpotDch s h ≤ P.bigM * (1 - v.wOk s h) ∧
        P.penUp s h * P.eSpot * v.xBidAcc s h .spotDch - P.bigM * v.wOk s h ≤
          v.wLostSpotDch s h) ∧
      (∀ s h, v.wLostSpotCh s h ≤ P.penDown s h * P.eSpot * v.xBidAcc s h .spotCh ∧
        v.wLostSpotCh s h ≤ P.bigM * (1 - v.wOk s h) ∧
        P.penDown s h * P.eSpot * v.xBidAcc s h .spotCh - P.bigM * v.wOk s h ≤
          v.wLostSpotCh s h) ∧
      (∀ s h, v.wEnergy s h = 0)) := rfl

lemma isFeasible_iff (P : BessParams S H nT) (v : BessVars S H nT) :
    P.IsFeasible v ↔
      P.IsCoreCommonFeasible v ∧
      (∀ s t, ∀ m ∈ freqMarkets,
        ((P.droop m).p2 < P.freq s t m → v.zDch s t m = 0) ∧
        (P.freq s t m < (P.droop m).p3 → v.zCh s t m = 0) ∧
        ((P.droop m).p2 < P.freq s t m ∧ P.freq s t m < (P.droop m).p3 → v.zNet s t m = 0)) ∧
      (∀ s h, 0 ≤ v.wPaidSpotCh s h ∧ v.wPaidSpotCh s h ≤ v.wSpotCh s h ∧
        v.wPaidSpotCh s h ≤ P.bigM * v.wOk s h ∧
        v.wSpotCh s h - P.bigM * (1 - v.wOk s h) ≤ v.wPaidSpotCh s h) ∧
      (∀ s h, v.wLostSpotDch s h ≤ P.penUp s h * P.eSpot * v.xBidAcc s h .spotDch ∧
        v.wLostSpotDch s h ≤ P.bigM * (1 - v.wOk s h) ∧
        P.penUp s h * P.eSpot * v.xBidAcc s h .spotDch - P.bigM * v.wOk s h ≤
          v.wLostSpotDch s h) ∧
      (∀ s h, v.wLostSpotCh s h ≤ P.penDown s h * P.eSpot * v.xBidAcc s h .spotCh ∧
        v.wLostSpotCh s h ≤ P.bigM * (1 - v.wOk s h) ∧
        P.penDown s h * P.eSpot * v.xBidAcc s h .spotCh - P.bigM * v.wOk s h ≤
          v.wLostSpotCh s h) ∧
      (∀ s h, v.wEnergy s h = 0) := Iff.rfl

@[simp]
lemma isFeasible_noDc_iff (P : BessParams S H nT) (v : BessVars S H nT) :
    P.noDc.IsFeasible v ↔ P.IsFeasible v := by
  simp [isFeasible_iff]

section RepairedAccessors

variable {P : BessParams S H nT} {v : BessVars S H nT}

lemma IsFeasible.core (hv : P.IsFeasible v) : P.IsCoreCommonFeasible v := hv.1
lemma IsFeasible.freq_gt_p2_zDch_eq_zero (hv : P.IsFeasible v)
    (s : S) (t : Fin nT) {m : BessMarket} (hm : m ∈ freqMarkets)
    (hf : (P.droop m).p2 < P.freq s t m) : v.zDch s t m = 0 := (hv.2.1 s t m hm).1 hf
lemma IsFeasible.freq_lt_p3_zCh_eq_zero (hv : P.IsFeasible v)
    (s : S) (t : Fin nT) {m : BessMarket} (hm : m ∈ freqMarkets)
    (hf : P.freq s t m < (P.droop m).p3) : v.zCh s t m = 0 := (hv.2.1 s t m hm).2.1 hf
lemma IsFeasible.freq_deadband_zNet_eq_zero (hv : P.IsFeasible v)
    (s : S) (t : Fin nT) {m : BessMarket} (hm : m ∈ freqMarkets)
    (hf1 : (P.droop m).p2 < P.freq s t m) (hf2 : P.freq s t m < (P.droop m).p3) :
    v.zNet s t m = 0 := (hv.2.1 s t m hm).2.2 ⟨hf1, hf2⟩
lemma IsFeasible.wPaidSpotCh_nonneg (hv : P.IsFeasible v) (s : S) (h : H) :
    0 ≤ v.wPaidSpotCh s h := (hv.2.2.1 s h).1
lemma IsFeasible.wPaidSpotCh_le_wSpotCh (hv : P.IsFeasible v) (s : S) (h : H) :
    v.wPaidSpotCh s h ≤ v.wSpotCh s h := (hv.2.2.1 s h).2.1
lemma IsFeasible.wPaidSpotCh_le_bigM (hv : P.IsFeasible v) (s : S) (h : H) :
    v.wPaidSpotCh s h ≤ P.bigM * v.wOk s h := (hv.2.2.1 s h).2.2.1
lemma IsFeasible.wSpotCh_sub_bigM_le_wPaidSpotCh (hv : P.IsFeasible v) (s : S) (h : H) :
    v.wSpotCh s h - P.bigM * (1 - v.wOk s h) ≤ v.wPaidSpotCh s h := (hv.2.2.1 s h).2.2.2
lemma IsFeasible.wLostSpotDch_le_pen (hv : P.IsFeasible v) (s : S) (h : H) :
    v.wLostSpotDch s h ≤ P.penUp s h * P.eSpot * v.xBidAcc s h .spotDch := (hv.2.2.2.1 s h).1
lemma IsFeasible.wLostSpotDch_le_bigM (hv : P.IsFeasible v) (s : S) (h : H) :
    v.wLostSpotDch s h ≤ P.bigM * (1 - v.wOk s h) := (hv.2.2.2.1 s h).2.1
lemma IsFeasible.pen_sub_bigM_le_wLostSpotDch (hv : P.IsFeasible v) (s : S) (h : H) :
    P.penUp s h * P.eSpot * v.xBidAcc s h .spotDch - P.bigM * v.wOk s h ≤ v.wLostSpotDch s h :=
  (hv.2.2.2.1 s h).2.2
lemma IsFeasible.wLostSpotCh_le_pen (hv : P.IsFeasible v) (s : S) (h : H) :
    v.wLostSpotCh s h ≤ P.penDown s h * P.eSpot * v.xBidAcc s h .spotCh := (hv.2.2.2.2.1 s h).1
lemma IsFeasible.wLostSpotCh_le_bigM (hv : P.IsFeasible v) (s : S) (h : H) :
    v.wLostSpotCh s h ≤ P.bigM * (1 - v.wOk s h) := (hv.2.2.2.2.1 s h).2.1
lemma IsFeasible.pen_sub_bigM_le_wLostSpotCh (hv : P.IsFeasible v) (s : S) (h : H) :
    P.penDown s h * P.eSpot * v.xBidAcc s h .spotCh - P.bigM * v.wOk s h ≤ v.wLostSpotCh s h :=
  (hv.2.2.2.2.1 s h).2.2
lemma IsFeasible.wEnergy_eq_zero (hv : P.IsFeasible v) (s : S) (h : H) :
    v.wEnergy s h = 0 := hv.2.2.2.2.2 s h

end RepairedAccessors

/-- Feasibility restricted to an allowed market subset `allowed : Finset BessMarket`: `v` is
feasible and submits zero bids outside `allowed`. -/
def IsRestrictedFeasible (P : BessParams S H nT) (allowed : Finset BessMarket)
    (v : BessVars S H nT) : Prop :=
  P.IsFeasible v ∧ ∀ h m, m ∉ allowed → v.xBid h m = 0

lemma isRestrictedFeasible_def (P : BessParams S H nT) (allowed : Finset BessMarket)
    (v : BessVars S H nT) :
    P.IsRestrictedFeasible allowed v = (P.IsFeasible v ∧ ∀ h m, m ∉ allowed → v.xBid h m = 0) :=
  rfl

lemma isRestrictedFeasible_iff (P : BessParams S H nT) (allowed : Finset BessMarket)
    (v : BessVars S H nT) :
    P.IsRestrictedFeasible allowed v ↔ P.IsFeasible v ∧ ∀ h m, m ∉ allowed → v.xBid h m = 0 :=
  Iff.rfl

@[simp]
lemma isRestrictedFeasible_stackedNDS_iff (P : BessParams S H nT) (v : BessVars S H nT) :
    P.IsRestrictedFeasible stackedNDS v ↔ P.IsFeasible v := by
  simp [isRestrictedFeasible_iff]

@[simp]
lemma isRestrictedFeasible_noDc_iff (P : BessParams S H nT) (allowed : Finset BessMarket)
    (v : BessVars S H nT) :
    P.noDc.IsRestrictedFeasible allowed v ↔ P.IsRestrictedFeasible allowed v := by
  simp [isRestrictedFeasible_iff]

lemma IsRestrictedFeasible.isFeasible {P : BessParams S H nT} {allowed : Finset BessMarket}
    {v : BessVars S H nT} (hv : P.IsRestrictedFeasible allowed v) : P.IsFeasible v := hv.1

lemma IsRestrictedFeasible.xBid_eq_zero_of_not_mem {P : BessParams S H nT}
    {allowed : Finset BessMarket} {v : BessVars S H nT} (hv : P.IsRestrictedFeasible allowed v)
    (h : H) {m : BessMarket} (hm : m ∉ allowed) : v.xBid h m = 0 := hv.2 h m hm

/-- Monotonicity of restricted feasibility under enlargement of the allowed market subset. -/
theorem IsRestrictedFeasible.mono {P : BessParams S H nT}
    {allowed₁ allowed₂ : Finset BessMarket} (hsub : allowed₁ ⊆ allowed₂)
    {v : BessVars S H nT} (hv : P.IsRestrictedFeasible allowed₁ v) :
    P.IsRestrictedFeasible allowed₂ v :=
  ⟨hv.1, fun h m hm ↦ hv.2 h m (fun hm1 ↦ hm (hsub hm1))⟩

end BessParams

end Feasibility

/-! ### Objective functionals, optimal expected profit, and participation shares -/

section ObjectivesAndShares

variable {S H : Type*} {nT : ℕ}

/-- Literal expected-profit objective functional printed in Eq. (20) of `arXiv:2506.08472v1`. -/
noncomputable def BessParams.literalObjective [Fintype S] [Fintype H]
    (P : BessParams S H nT) (v : BessVars S H nT) : ℝ :=
  ∑ s : S, P.prob s *
    ((∑ h : H, (v.wWonAvail s h + v.wWonSpotDch s h)) -
     (∑ h : H, (v.wLostAvail s h + v.wLostSpotDch s h + v.wLostSpotCh s h)) +
     (∑ h : H, v.wEnergy s h) -
     (∑ t : Fin nT, ∑ m : BessMarket, P.degCost s t m * v.xBidAcc s (P.hourOf t) m))

lemma BessParams.literalObjective_def [Fintype S] [Fintype H]
    (P : BessParams S H nT) (v : BessVars S H nT) :
    P.literalObjective v =
      ∑ s : S, P.prob s *
        ((∑ h : H, (v.wWonAvail s h + v.wWonSpotDch s h)) -
         (∑ h : H, (v.wLostAvail s h + v.wLostSpotDch s h + v.wLostSpotCh s h)) +
         (∑ h : H, v.wEnergy s h) -
         (∑ t : Fin nT, ∑ m : BessMarket, P.degCost s t m * v.xBidAcc s (P.hourOf t) m)) := rfl

/-- Repaired net revenue in scenario `s` and hour `h`, including spot charging purchase cost
`wPaidSpotCh` when `wOk = 1`. -/
noncomputable def BessVars.hourlyNetRevenue (v : BessVars S H nT) (s : S) (h : H) : ℝ :=
  (v.wWonAvail s h + v.wWonSpotDch s h) -
    (v.wLostAvail s h + v.wPaidSpotCh s h + v.wLostSpotDch s h + v.wLostSpotCh s h)

lemma BessVars.hourlyNetRevenue_def (v : BessVars S H nT) (s : S) (h : H) :
    v.hourlyNetRevenue s h =
      (v.wWonAvail s h + v.wWonSpotDch s h) -
        (v.wLostAvail s h + v.wPaidSpotCh s h + v.wLostSpotDch s h + v.wLostSpotCh s h) := rfl

/-- Repaired expected-profit objective functional summing hourly net revenues minus degradation
costs across scenarios. -/
noncomputable def BessParams.repairedObjective [Fintype S] [Fintype H]
    (P : BessParams S H nT) (v : BessVars S H nT) : ℝ :=
  ∑ s : S, P.prob s *
    ((∑ h : H, v.hourlyNetRevenue s h) -
     (∑ t : Fin nT, ∑ m : BessMarket, P.degCost s t m * v.xBidAcc s (P.hourOf t) m))

lemma BessParams.repairedObjective_def [Fintype S] [Fintype H]
    (P : BessParams S H nT) (v : BessVars S H nT) :
    P.repairedObjective v =
      ∑ s : S, P.prob s *
        ((∑ h : H, v.hourlyNetRevenue s h) -
         (∑ t : Fin nT, ∑ m : BessMarket, P.degCost s t m * v.xBidAcc s (P.hourOf t) m)) := rfl

@[simp]
lemma BessParams.repairedObjective_noDc [Fintype S] [Fintype H]
    (P : BessParams S H nT) (v : BessVars S H nT) :
    P.noDc.repairedObjective v = ∑ s : S, P.prob s * (∑ h : H, v.hourlyNetRevenue s h) := by
  simp [BessParams.repairedObjective_def]

/-- Optimal expected profit achievable over `allowed : Finset BessMarket` under the repaired
MILP formulation. -/
noncomputable def BessParams.optimalExpectedProfit [Fintype S] [Fintype H]
    (P : BessParams S H nT) (allowed : Finset BessMarket) : ℝ :=
  sSup (P.repairedObjective '' {v | P.IsRestrictedFeasible allowed v})

lemma BessParams.optimalExpectedProfit_def [Fintype S] [Fintype H]
    (P : BessParams S H nT) (allowed : Finset BessMarket) :
    P.optimalExpectedProfit allowed =
      sSup (P.repairedObjective '' {v | P.IsRestrictedFeasible allowed v}) := rfl

/-- Fraction of hours in which bids are submitted to market `m`. -/
noncomputable def BessVars.marketBidShare [Fintype H]
    (v : BessVars S H nT) (m : BessMarket) : ℝ :=
  (∑ h : H, v.xBid h m) / (Fintype.card H : ℝ)

lemma BessVars.marketBidShare_def [Fintype H] (v : BessVars S H nT) (m : BessMarket) :
    v.marketBidShare m = (∑ h : H, v.xBid h m) / (Fintype.card H : ℝ) := rfl

/-- Fraction of hours in which a bid is submitted to any market. -/
noncomputable def BessVars.bidSubmissionShare [Fintype H] (v : BessVars S H nT) : ℝ :=
  (∑ h : H, ∑ m : BessMarket, v.xBid h m) / (Fintype.card H : ℝ)

lemma BessVars.bidSubmissionShare_def [Fintype H] (v : BessVars S H nT) :
    v.bidSubmissionShare = (∑ h : H, ∑ m : BessMarket, v.xBid h m) / (Fintype.card H : ℝ) := rfl

/-- Fraction of idle hours in which no bid is submitted to any market. -/
noncomputable def BessVars.idleHourShare [Fintype H] (v : BessVars S H nT) : ℝ :=
  (∑ h : H, (1 - ∑ m : BessMarket, v.xBid h m)) / (Fintype.card H : ℝ)

lemma BessVars.idleHourShare_def [Fintype H] (v : BessVars S H nT) :
    v.idleHourShare =
      (∑ h : H, (1 - ∑ m : BessMarket, v.xBid h m)) / (Fintype.card H : ℝ) := rfl

/-- Fraction of hours in scenario `s` in which a bid in market `m` is accepted. -/
noncomputable def BessVars.bidAcceptanceShare [Fintype H]
    (v : BessVars S H nT) (s : S) (m : BessMarket) : ℝ :=
  (∑ h : H, v.xBidAcc s h m) / (Fintype.card H : ℝ)

lemma BessVars.bidAcceptanceShare_def [Fintype H]
    (v : BessVars S H nT) (s : S) (m : BessMarket) :
    v.bidAcceptanceShare s m = (∑ h : H, v.xBidAcc s h m) / (Fintype.card H : ℝ) := rfl

end ObjectivesAndShares

end Papers.arxiv_2506_08472
