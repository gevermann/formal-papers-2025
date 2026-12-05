module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Junke Yang, Soren L. Larsen,
   Pamela P. Martinez, Gokce Dayanikli, "Incorporating Authority Perception, Economic Status,
   and Behavioral Response in Infectious Disease Control", arXiv:2512.23188,
   https://arxiv.org/abs/2512.23188. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23188.EpidemicTypes

/-!
# Survey Calibration, Calibrated Contact Matrix, and Parameter Regimes

Empirical survey counts, group proportions, vaccination-barrier and behavioral tables, calibrated
contact matrix, baseline admissible parameters, policy guidelines, and sensitivity regimes from the
Main text (lines 348--420), Supporting Information Section 4 (`table:groups`, `table:params`,
`table:costVac`, `table:behav`, `table:behsick`, `table:connection_matrix`, lines 700--844), and
SI Section 5 (lines 846--892) of Huaning Liu, Junke Yang, Soren L. Larsen, Pamela P. Martinez, and
Gökçe Dayanıklı, *Incorporating Authority Perception, Economic Status, and Behavioral Response in
Infectious Disease Control* (`arXiv:2512.23188`).

## Main declarations

* `surveyGroupCount`, `surveyTotalCount`, `surveyGroupWeight`: respondent counts (`5444`),
  weights, unit sum, ~52% indifferent.
* `costVacTotal`, `distrustPharmaCount`, `distrustGovCount`, `worriedAdverseCount`,
  `dontBelieveCount`, `lackMoneyCount`, `lackTimeCount`, `lackTransportCount`,
  `behavChangeYesCount`, `behavSickYesCount`: raw survey counts, positivity, boundedness by
  group/subgroup totals, per-tier and pooled `behavChangeYesCount` comparisons (the sick-contact
  percentages printed in the source use unprinted sick-subsample denominators).
* `calibratedContactMatrix`: symmetric contact matrix (`1`, `0.95`, `0.9`) with
  `calibratedContactMatrix_symm` and `calibratedContactMatrix_mem_Icc`.
* `calibratedSIRParams`, `isAdmissibleParams_calibratedSIRParams`: baseline calibrated parameters,
  admissibility, and monotonicity of `beta`, `cI`, and `cNu`.
* `permissivePolicy`, `adaptivePolicy`, `strictPolicy`: continuous social-distancing policies and
  pointwise ordering.
* `lowVaccCostParams`, `lowTreatmentCostParams`, `lowXiIParams`, `highKappaParams`,
  `highEtaParams`, `allFollowerParams`: admissible sensitivity-analysis and all-follower regimes.

## Source correspondence

* SI Section 4 Table `table:groups` (lines 710--728) & Main text line 406 of `arXiv:2512.23188`:
  `surveyGroupCount`, `surveyTotalCount`, `surveyGroupWeight`, `surveyTotalCount_eq`,
  `sum_surveyGroupWeight_eq_one`, `surveyIndifferentShare_eq`, `surveyIndifferentShare_bounds`.
* SI Section 4 Tables `table:costVac`, `table:behav`, `table:behsick` & behavioral prose
  (lines 765--823): `costVacTotal`, reason counts, `behavChangeYesCount`, `behavSickYesCount`,
  `behavSickYesCount_pos`, rate inequalities, and `behavChangeYes_pooled_comparison`.
* SI Section 4 Table `table:connection_matrix` (lines 826--843): `calibratedContactMatrix`,
  `calibratedContactMatrix_symm`, `calibratedContactMatrix_mem_Icc`.
* SI Section 4 Table `table:params` (lines 732--762), Main text (lines 349--420), & SI Section 5
  (lines 846--892): `calibratedSIRParams`, `isAdmissibleParams_calibratedSIRParams`, monotonicity,
  policies, regimes.

## Formalization Notes

In SI Section 4 (line 708), the prose states that 8,991 respondents remained for analysis after
ideology exclusions, whereas the six group counts reported in Table `table:groups` (lines 717--722)
sum to `5444` (`5444 ≠ 8991`), which is the denominator matching the printed group percentages.
-/

@[expose] public section

open Set
open scoped BigOperators

namespace Papers.arxiv_2512_23188

private lemma sum_populationGroup_nat (f : PopulationGroup → ℕ) :
    ∑ k : PopulationGroup, f k = f .LF + f .LI + f .MF + f .MI + f .HF + f .HI := by
  have huniv : (Finset.univ : Finset PopulationGroup) = {.LF, .LI, .MF, .MI, .HF, .HI} := by
    ext k; cases k <;> simp
  rw [huniv]
  simp only [Finset.mem_insert, Finset.mem_singleton, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, reduceCtorEq]
  ring

private lemma ofPair_low_follower : PopulationGroup.ofPair .low .follower = .LF := rfl
private lemma ofPair_low_indifferent : PopulationGroup.ofPair .low .indifferent = .LI := rfl
private lemma ofPair_mid_follower : PopulationGroup.ofPair .mid .follower = .MF := rfl
private lemma ofPair_mid_indifferent : PopulationGroup.ofPair .mid .indifferent = .MI := rfl
private lemma ofPair_high_follower : PopulationGroup.ofPair .high .follower = .HF := rfl
private lemma ofPair_high_indifferent : PopulationGroup.ofPair .high .indifferent = .HI := rfl

/-! ### 1. Survey Respondent Counts and Group Proportions (SI Table `table:groups`) -/

/-- Empirical survey respondent count per population group (`802, 953, 822, 901, 1012, 954`). -/
def surveyGroupCount : PopulationGroup → ℕ
  | .LF => 802 | .LI => 953 | .MF => 822 | .MI => 901 | .HF => 1012 | .HI => 954

lemma surveyGroupCount_def :
    surveyGroupCount = fun
      | .LF => 802 | .LI => 953 | .MF => 822 | .MI => 901 | .HF => 1012 | .HI => 954 := rfl

@[simp, grind =] theorem surveyGroupCount_LF : surveyGroupCount .LF = 802 := rfl
@[simp, grind =] theorem surveyGroupCount_LI : surveyGroupCount .LI = 953 := rfl
@[simp, grind =] theorem surveyGroupCount_MF : surveyGroupCount .MF = 822 := rfl
@[simp, grind =] theorem surveyGroupCount_MI : surveyGroupCount .MI = 901 := rfl
@[simp, grind =] theorem surveyGroupCount_HF : surveyGroupCount .HF = 1012 := rfl
@[simp, grind =] theorem surveyGroupCount_HI : surveyGroupCount .HI = 954 := rfl

/-- Every population group has strictly positive survey respondent count. -/
theorem surveyGroupCount_pos (k : PopulationGroup) : 0 < surveyGroupCount k := by
  cases k <;> decide

/-- Total empirical survey respondent count summed across the six population groups. -/
def surveyTotalCount : ℕ := ∑ k : PopulationGroup, surveyGroupCount k

lemma surveyTotalCount_def : surveyTotalCount = ∑ k : PopulationGroup, surveyGroupCount k := rfl

/-- The six group survey respondent counts sum to `5444`. -/
theorem sum_surveyGroupCount_eq : ∑ k : PopulationGroup, surveyGroupCount k = 5444 := by
  rw [sum_populationGroup_nat]; decide

/-- The total survey respondent count `surveyTotalCount` equals `5444`. -/
theorem surveyTotalCount_eq : surveyTotalCount = 5444 := sum_surveyGroupCount_eq

/-- The total survey respondent count `surveyTotalCount` (`5444`) differs from `8991`. -/
theorem surveyTotalCount_ne_textTotal : surveyTotalCount ≠ 8991 := by
  rw [surveyTotalCount_eq]; decide

/-- Empirical group proportions `m^k = surveyGroupCount k / 5444` across the six groups. -/
noncomputable def surveyGroupWeight (k : PopulationGroup) : ℝ :=
  (surveyGroupCount k : ℝ) / 5444

lemma surveyGroupWeight_def (k : PopulationGroup) :
    surveyGroupWeight k = (surveyGroupCount k : ℝ) / 5444 := rfl

@[simp, grind =] theorem surveyGroupWeight_apply (k : PopulationGroup) :
    surveyGroupWeight k = (surveyGroupCount k : ℝ) / 5444 := rfl

/-- Every calibrated group proportion `surveyGroupWeight k` is strictly positive. -/
theorem surveyGroupWeight_pos (k : PopulationGroup) : 0 < surveyGroupWeight k := by
  cases k <;> norm_num

/-- The calibrated group proportions sum to `1` across the six population groups. -/
theorem sum_surveyGroupWeight_eq_one : ∑ k : PopulationGroup, surveyGroupWeight k = 1 := by
  rw [sum_populationGroup]
  simp only [surveyGroupWeight_apply, surveyGroupCount_LF, surveyGroupCount_LI,
    surveyGroupCount_MF, surveyGroupCount_MI, surveyGroupCount_HF, surveyGroupCount_HI]
  norm_num

/-- The combined survey share of authority-indifferent respondents equals `2808 / 5444`. -/
theorem surveyIndifferentShare_eq :
    surveyGroupWeight .LI + surveyGroupWeight .MI + surveyGroupWeight .HI = 2808 / 5444 := by
  simp only [surveyGroupWeight_apply, surveyGroupCount_LI, surveyGroupCount_MI,
    surveyGroupCount_HI]
  norm_num

/-- The indifferent respondent share `2808 / 5444` lies strictly in `(0.51, 0.525)` (about `52%`).
-/
theorem surveyIndifferentShare_bounds :
    (0.51 : ℝ) < surveyGroupWeight .LI + surveyGroupWeight .MI + surveyGroupWeight .HI ∧
      surveyGroupWeight .LI + surveyGroupWeight .MI + surveyGroupWeight .HI < 0.525 := by
  rw [surveyIndifferentShare_eq]; constructor <;> norm_num

/-- The combined survey share of authority-follower respondents equals `2636 / 5444`. -/
theorem surveyFollowerShare_eq :
    surveyGroupWeight .LF + surveyGroupWeight .MF + surveyGroupWeight .HF = 2636 / 5444 := by
  simp only [surveyGroupWeight_apply, surveyGroupCount_LF, surveyGroupCount_MF,
    surveyGroupCount_HF]
  norm_num

/-! ### 2. Survey Item Tables (SI Tables `table:costVac`, `table:behav`, `table:behsick`) -/

/-- Total non-vaccinated or non-boosted survey respondents per population group. -/
def costVacTotal : PopulationGroup → ℕ
  | .LF => 298 | .LI => 501 | .MF => 218 | .MI => 415 | .HF => 131 | .HI => 403
/-- Survey counts reporting "Distrust of pharmaceutical companies" as a vaccination barrier. -/
def distrustPharmaCount : PopulationGroup → ℕ
  | .LF => 31 | .LI => 98 | .MF => 26 | .MI => 104 | .HF => 13 | .HI => 93
/-- Survey counts reporting "Distrust of the government" as a vaccination barrier. -/
def distrustGovCount : PopulationGroup → ℕ
  | .LF => 37 | .LI => 102 | .MF => 23 | .MI => 106 | .HF => 10 | .HI => 87
/-- Survey counts reporting "I am worried about adverse effects" as a vaccination barrier. -/
def worriedAdverseCount : PopulationGroup → ℕ
  | .LF => 77 | .LI => 133 | .MF => 62 | .MI => 138 | .HF => 41 | .HI => 145
/-- Survey counts reporting "I don't believe in vaccines" as a vaccination barrier. -/
def dontBelieveCount : PopulationGroup → ℕ
  | .LF => 19 | .LI => 58 | .MF => 12 | .MI => 29 | .HF => 5 | .HI => 29
/-- Survey counts reporting "Lack of money" as a vaccination barrier. -/
def lackMoneyCount : PopulationGroup → ℕ
  | .LF => 23 | .LI => 24 | .MF => 15 | .MI => 21 | .HF => 4 | .HI => 18
/-- Survey counts reporting "Lack of time" as a vaccination barrier. -/
def lackTimeCount : PopulationGroup → ℕ
  | .LF => 39 | .LI => 25 | .MF => 35 | .MI => 23 | .HF => 16 | .HI => 23
/-- Survey counts reporting "Lack of transportation" as a vaccination barrier. -/
def lackTransportCount : PopulationGroup → ℕ
  | .LF => 22 | .LI => 22 | .MF => 7 | .MI => 9 | .HF => 4 | .HI => 10
/-- Survey counts answering "Yes" to COVID-19 concern behavioral change. -/
def behavChangeYesCount : PopulationGroup → ℕ
  | .LF => 406 | .LI => 341 | .MF => 434 | .MI => 307 | .HF => 528 | .HI => 308
/-- Survey counts answering "Yes" to reducing social contact while sick. -/
def behavSickYesCount : PopulationGroup → ℕ
  | .LF => 265 | .LI => 241 | .MF => 322 | .MI => 264 | .HF => 441 | .HI => 333

lemma costVacTotal_def : costVacTotal = fun
    | .LF => 298 | .LI => 501 | .MF => 218 | .MI => 415 | .HF => 131 | .HI => 403 := rfl
lemma distrustPharmaCount_def : distrustPharmaCount = fun
    | .LF => 31 | .LI => 98 | .MF => 26 | .MI => 104 | .HF => 13 | .HI => 93 := rfl
lemma distrustGovCount_def : distrustGovCount = fun
    | .LF => 37 | .LI => 102 | .MF => 23 | .MI => 106 | .HF => 10 | .HI => 87 := rfl
lemma worriedAdverseCount_def : worriedAdverseCount = fun
    | .LF => 77 | .LI => 133 | .MF => 62 | .MI => 138 | .HF => 41 | .HI => 145 := rfl
lemma dontBelieveCount_def : dontBelieveCount = fun
    | .LF => 19 | .LI => 58 | .MF => 12 | .MI => 29 | .HF => 5 | .HI => 29 := rfl
lemma lackMoneyCount_def : lackMoneyCount = fun
    | .LF => 23 | .LI => 24 | .MF => 15 | .MI => 21 | .HF => 4 | .HI => 18 := rfl
lemma lackTimeCount_def : lackTimeCount = fun
    | .LF => 39 | .LI => 25 | .MF => 35 | .MI => 23 | .HF => 16 | .HI => 23 := rfl
lemma lackTransportCount_def : lackTransportCount = fun
    | .LF => 22 | .LI => 22 | .MF => 7 | .MI => 9 | .HF => 4 | .HI => 10 := rfl
lemma behavChangeYesCount_def : behavChangeYesCount = fun
    | .LF => 406 | .LI => 341 | .MF => 434 | .MI => 307 | .HF => 528 | .HI => 308 := rfl
lemma behavSickYesCount_def : behavSickYesCount = fun
    | .LF => 265 | .LI => 241 | .MF => 322 | .MI => 264 | .HF => 441 | .HI => 333 := rfl

/-- Every population group has a positive non-vaccinated/non-boosted count `costVacTotal k`. -/
theorem costVacTotal_pos (k : PopulationGroup) : 0 < costVacTotal k := by cases k <;> decide

/-- Each vaccination-barrier reason count is bounded above by `costVacTotal k`. -/
theorem costVac_counts_le_total (k : PopulationGroup) :
    distrustPharmaCount k ≤ costVacTotal k ∧ distrustGovCount k ≤ costVacTotal k ∧
      worriedAdverseCount k ≤ costVacTotal k ∧ dontBelieveCount k ≤ costVacTotal k ∧
      lackMoneyCount k ≤ costVacTotal k ∧ lackTimeCount k ≤ costVacTotal k ∧
      lackTransportCount k ≤ costVacTotal k := by
  cases k <;> decide

/-- Within every income tier, authority indifferents report a strictly higher rate of
pharmaceutical-company distrust than authority followers. -/
theorem distrustPharma_rate_follower_lt_indifferent (t : IncomeTier) :
    (distrustPharmaCount (.ofPair t .follower) : ℝ) / costVacTotal (.ofPair t .follower) <
      (distrustPharmaCount (.ofPair t .indifferent) : ℝ) /
        costVacTotal (.ofPair t .indifferent) := by
  cases t <;> simp only [ofPair_low_follower, ofPair_low_indifferent, ofPair_mid_follower,
    ofPair_mid_indifferent, ofPair_high_follower, ofPair_high_indifferent,
    distrustPharmaCount, costVacTotal] <;> norm_num

/-- Within every income tier, authority indifferents report a strictly higher rate of government
distrust than authority followers. -/
theorem distrustGov_rate_follower_lt_indifferent (t : IncomeTier) :
    (distrustGovCount (.ofPair t .follower) : ℝ) / costVacTotal (.ofPair t .follower) <
      (distrustGovCount (.ofPair t .indifferent) : ℝ) /
        costVacTotal (.ofPair t .indifferent) := by
  cases t <;> simp only [ofPair_low_follower, ofPair_low_indifferent, ofPair_mid_follower,
    ofPair_mid_indifferent, ofPair_high_follower, ofPair_high_indifferent,
    distrustGovCount, costVacTotal] <;> norm_num

/-- Within every income tier, indifferents report strictly higher rates of adverse-effect worry
and vaccine disbelief than followers. -/
theorem adverse_and_disbelief_rates_follower_lt_indifferent (t : IncomeTier) :
    (worriedAdverseCount (.ofPair t .follower) : ℝ) / costVacTotal (.ofPair t .follower) <
        (worriedAdverseCount (.ofPair t .indifferent) : ℝ) /
          costVacTotal (.ofPair t .indifferent) ∧
      (dontBelieveCount (.ofPair t .follower) : ℝ) / costVacTotal (.ofPair t .follower) <
        (dontBelieveCount (.ofPair t .indifferent) : ℝ) /
          costVacTotal (.ofPair t .indifferent) := by
  cases t <;> simp only [ofPair_low_follower, ofPair_low_indifferent, ofPair_mid_follower,
    ofPair_mid_indifferent, ofPair_high_follower, ofPair_high_indifferent,
    worriedAdverseCount, dontBelieveCount, costVacTotal] <;> constructor <;> norm_num

/-- Within both authority classes, combined resource-barrier mentions (`lackMoney` + `lackTime` +
`lackTransport` per `costVacTotal`) decrease monotonically from low to middle to high income. -/
theorem resourceBarrier_rate_mono (a : AuthorityPerception) :
    ((lackMoneyCount (.ofPair .high a) + lackTimeCount (.ofPair .high a) +
        lackTransportCount (.ofPair .high a) : ℕ) : ℝ) / costVacTotal (.ofPair .high a) <
      ((lackMoneyCount (.ofPair .mid a) + lackTimeCount (.ofPair .mid a) +
          lackTransportCount (.ofPair .mid a) : ℕ) : ℝ) / costVacTotal (.ofPair .mid a) ∧
    ((lackMoneyCount (.ofPair .mid a) + lackTimeCount (.ofPair .mid a) +
        lackTransportCount (.ofPair .mid a) : ℕ) : ℝ) / costVacTotal (.ofPair .mid a) <
      ((lackMoneyCount (.ofPair .low a) + lackTimeCount (.ofPair .low a) +
          lackTransportCount (.ofPair .low a) : ℕ) : ℝ) / costVacTotal (.ofPair .low a) := by
  cases a <;> simp only [ofPair_low_follower, ofPair_low_indifferent, ofPair_mid_follower,
    ofPair_mid_indifferent, ofPair_high_follower, ofPair_high_indifferent,
    lackMoneyCount, lackTimeCount, lackTransportCount, costVacTotal] <;>
    constructor <;> norm_num

/-- Behavioral change and sick-contact reduction "Yes" counts do not exceed
`surveyGroupCount k`. -/
theorem behav_counts_le_surveyGroupCount (k : PopulationGroup) :
    behavChangeYesCount k ≤ surveyGroupCount k ∧ behavSickYesCount k ≤ surveyGroupCount k := by
  cases k <;> decide

/-- Every population group has a positive sick-contact reduction respondent count. -/
theorem behavSickYesCount_pos (k : PopulationGroup) : 0 < behavSickYesCount k := by
  cases k <;> decide

/-- Within every income tier, followers report behavioral change strictly more often than
indifferents, in raw count and relative to `surveyGroupCount`. -/
theorem behavChangeYes_indiff_lt_follower (t : IncomeTier) :
    behavChangeYesCount (.ofPair t .indifferent) < behavChangeYesCount (.ofPair t .follower) ∧
      (behavChangeYesCount (.ofPair t .indifferent) : ℝ) /
          surveyGroupCount (.ofPair t .indifferent) <
        (behavChangeYesCount (.ofPair t .follower) : ℝ) /
          surveyGroupCount (.ofPair t .follower) := by
  cases t <;> simp only [ofPair_low_follower, ofPair_low_indifferent, ofPair_mid_follower,
    ofPair_mid_indifferent, ofPair_high_follower, ofPair_high_indifferent, behavChangeYesCount,
    surveyGroupCount_LF, surveyGroupCount_LI, surveyGroupCount_MF, surveyGroupCount_MI,
    surveyGroupCount_HF, surveyGroupCount_HI] <;> constructor <;> norm_num

/-- Pooled across income tiers, authority followers report COVID-19 concern behavioral change
strictly more often than authority indifferents, both in raw counts (`1368` vs. `956`) and in
pooled shares relative to total group respondent counts (`51.9%` vs. `34.0%`). -/
theorem behavChangeYes_pooled_comparison :
    behavChangeYesCount .LF + behavChangeYesCount .MF + behavChangeYesCount .HF = 1368 ∧
      behavChangeYesCount .LI + behavChangeYesCount .MI + behavChangeYesCount .HI = 956 ∧
      956 < 1368 ∧
      (0.51 : ℝ) < (behavChangeYesCount .LF + behavChangeYesCount .MF +
          behavChangeYesCount .HF : ℕ) /
          (surveyGroupCount .LF + surveyGroupCount .MF + surveyGroupCount .HF : ℕ) ∧
      ((behavChangeYesCount .LF + behavChangeYesCount .MF + behavChangeYesCount .HF : ℕ) : ℝ) /
          (surveyGroupCount .LF + surveyGroupCount .MF + surveyGroupCount .HF : ℕ) < 0.525 ∧
      (0.33 : ℝ) < (behavChangeYesCount .LI + behavChangeYesCount .MI +
          behavChangeYesCount .HI : ℕ) /
          (surveyGroupCount .LI + surveyGroupCount .MI + surveyGroupCount .HI : ℕ) ∧
      ((behavChangeYesCount .LI + behavChangeYesCount .MI + behavChangeYesCount .HI : ℕ) : ℝ) /
          (surveyGroupCount .LI + surveyGroupCount .MI + surveyGroupCount .HI : ℕ) < 0.355 ∧
      ((behavChangeYesCount .LI + behavChangeYesCount .MI + behavChangeYesCount .HI : ℕ) : ℝ) /
          (surveyGroupCount .LI + surveyGroupCount .MI + surveyGroupCount .HI : ℕ) <
        ((behavChangeYesCount .LF + behavChangeYesCount .MF +
            behavChangeYesCount .HF : ℕ) : ℝ) /
          (surveyGroupCount .LF + surveyGroupCount .MF + surveyGroupCount .HF : ℕ) := by
  simp only [behavChangeYesCount, surveyGroupCount_LF, surveyGroupCount_LI, surveyGroupCount_MF,
    surveyGroupCount_MI, surveyGroupCount_HF, surveyGroupCount_HI]
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### 3. Calibrated Contact Matrix (SI Table `table:connection_matrix`) -/

/-- Calibrated pairwise contact weight `w(k, l)`: `1` on the diagonal, `0.95` when `k ≠ l` share
income tier or authority perception, and `0.9` when both differ. -/
def calibratedContactMatrix (k l : PopulationGroup) : ℝ :=
  if k = l then 1
  else if k.tier = l.tier ∨ k.authority = l.authority then 0.95
  else 0.9

lemma calibratedContactMatrix_def (k l : PopulationGroup) :
    calibratedContactMatrix k l =
      if k = l then 1
      else if k.tier = l.tier ∨ k.authority = l.authority then 0.95
      else 0.9 := rfl

@[simp, grind =] theorem calibratedContactMatrix_diag (k : PopulationGroup) :
    calibratedContactMatrix k k = 1 := by simp [calibratedContactMatrix]

@[simp, grind =]
theorem calibratedContactMatrix_same_tier_or_authority {k l : PopulationGroup} (hne : k ≠ l)
    (h : k.tier = l.tier ∨ k.authority = l.authority) :
    calibratedContactMatrix k l = 0.95 := by simp [calibratedContactMatrix, hne, h]

@[simp, grind =]
theorem calibratedContactMatrix_diff_both {k l : PopulationGroup}
    (ht : ¬ k.tier = l.tier) (ha : ¬ k.authority = l.authority) :
    calibratedContactMatrix k l = 0.9 := by
  have hne : k ≠ l := fun h ↦ ht (congrArg PopulationGroup.tier h)
  simp [calibratedContactMatrix, hne, ht, ha]

/-- The calibrated contact matrix `calibratedContactMatrix` is symmetric. -/
theorem calibratedContactMatrix_symm (k l : PopulationGroup) :
    calibratedContactMatrix k l = calibratedContactMatrix l k := by
  simp only [calibratedContactMatrix, eq_comm]

/-- Every entry of `calibratedContactMatrix` lies in `[0, 1]`. -/
theorem calibratedContactMatrix_mem_Icc (k l : PopulationGroup) :
    calibratedContactMatrix k l ∈ Icc (0 : ℝ) 1 := by
  simp only [calibratedContactMatrix]; split_ifs <;> norm_num

/-- Every entry of `calibratedContactMatrix` is strictly positive. -/
theorem calibratedContactMatrix_pos (k l : PopulationGroup) :
    0 < calibratedContactMatrix k l := by
  simp only [calibratedContactMatrix]; split_ifs <;> norm_num

/-! ### 4. Calibrated SIR Parameters and Monotonicity (SI Table `table:params`) -/

/-- Calibrated baseline `EpidemicParams` with empirical group weights, symmetric contact matrix,
`beta` = 0.4/0.35/0.3, `gamma` = 0.143, `eta` = 0.004, `kappa` = 0.03, `cLam` = 1,
`cNu` = 1.4/1.6/1.2/1.4/0.8/1.0, `cI` = 1.05/1/0.8, `xiI` = 0.97, and initial state
`(0.99, 0.01, 0)`. -/
noncomputable def calibratedSIRParams : EpidemicParams where
  m := surveyGroupWeight
  w := calibratedContactMatrix
  beta | .LF | .LI => 0.4 | .MF | .MI => 0.35 | .HF | .HI => 0.3
  gamma := fun _ ↦ 0.143
  eta := fun _ ↦ 0.004
  kappa := fun _ ↦ 0.03
  cLam := fun _ ↦ 1
  cNu | .LF => 1.4 | .LI => 1.6 | .MF => 1.2 | .MI => 1.4 | .HF => 0.8 | .HI => 1.0
  cI | .LF | .LI => 1.05 | .MF | .MI => 1 | .HF | .HI => 0.8
  xiI := 0.97
  p0 := fun _ ↦ WithLp.toLp 2 (fun e ↦ match e with | .S => 0.99 | .I => 0.01 | .R => 0)

@[simp, grind =] theorem calibratedSIRParams_m (k : PopulationGroup) :
    calibratedSIRParams.m k = surveyGroupWeight k := rfl
@[simp, grind =] theorem calibratedSIRParams_w (k l : PopulationGroup) :
    calibratedSIRParams.w k l = calibratedContactMatrix k l := rfl
@[simp, grind =] theorem calibratedSIRParams_beta_LF : calibratedSIRParams.beta .LF = 0.4 := rfl
@[simp, grind =] theorem calibratedSIRParams_beta_LI : calibratedSIRParams.beta .LI = 0.4 := rfl
@[simp, grind =] theorem calibratedSIRParams_beta_MF : calibratedSIRParams.beta .MF = 0.35 := rfl
@[simp, grind =] theorem calibratedSIRParams_beta_MI : calibratedSIRParams.beta .MI = 0.35 := rfl
@[simp, grind =] theorem calibratedSIRParams_beta_HF : calibratedSIRParams.beta .HF = 0.3 := rfl
@[simp, grind =] theorem calibratedSIRParams_beta_HI : calibratedSIRParams.beta .HI = 0.3 := rfl
@[simp, grind =] theorem calibratedSIRParams_gamma (k : PopulationGroup) :
    calibratedSIRParams.gamma k = 0.143 := rfl
@[simp, grind =] theorem calibratedSIRParams_eta (k : PopulationGroup) :
    calibratedSIRParams.eta k = 0.004 := rfl
@[simp, grind =] theorem calibratedSIRParams_kappa (k : PopulationGroup) :
    calibratedSIRParams.kappa k = 0.03 := rfl
@[simp, grind =] theorem calibratedSIRParams_cLam (k : PopulationGroup) :
    calibratedSIRParams.cLam k = 1 := rfl
@[simp, grind =] theorem calibratedSIRParams_cNu_LF : calibratedSIRParams.cNu .LF = 1.4 := rfl
@[simp, grind =] theorem calibratedSIRParams_cNu_LI : calibratedSIRParams.cNu .LI = 1.6 := rfl
@[simp, grind =] theorem calibratedSIRParams_cNu_MF : calibratedSIRParams.cNu .MF = 1.2 := rfl
@[simp, grind =] theorem calibratedSIRParams_cNu_MI : calibratedSIRParams.cNu .MI = 1.4 := rfl
@[simp, grind =] theorem calibratedSIRParams_cNu_HF : calibratedSIRParams.cNu .HF = 0.8 := rfl
@[simp, grind =] theorem calibratedSIRParams_cNu_HI : calibratedSIRParams.cNu .HI = 1.0 := rfl
@[simp, grind =] theorem calibratedSIRParams_cI_LF : calibratedSIRParams.cI .LF = 1.05 := rfl
@[simp, grind =] theorem calibratedSIRParams_cI_LI : calibratedSIRParams.cI .LI = 1.05 := rfl
@[simp, grind =] theorem calibratedSIRParams_cI_MF : calibratedSIRParams.cI .MF = 1 := rfl
@[simp, grind =] theorem calibratedSIRParams_cI_MI : calibratedSIRParams.cI .MI = 1 := rfl
@[simp, grind =] theorem calibratedSIRParams_cI_HF : calibratedSIRParams.cI .HF = 0.8 := rfl
@[simp, grind =] theorem calibratedSIRParams_cI_HI : calibratedSIRParams.cI .HI = 0.8 := rfl
@[simp, grind =] theorem calibratedSIRParams_xiI : calibratedSIRParams.xiI = 0.97 := rfl
@[simp, grind =] theorem calibratedSIRParams_p0_S (k : PopulationGroup) :
    calibratedSIRParams.p0 k .S = 0.99 := rfl
@[simp, grind =] theorem calibratedSIRParams_p0_I (k : PopulationGroup) :
    calibratedSIRParams.p0 k .I = 0.01 := rfl
@[simp, grind =] theorem calibratedSIRParams_p0_R (k : PopulationGroup) :
    calibratedSIRParams.p0 k .R = 0 := rfl

private lemma beta_ofPair (t : IncomeTier) (a : AuthorityPerception) :
    calibratedSIRParams.beta (.ofPair t a) =
      match t with | .low => 0.4 | .mid => 0.35 | .high => 0.3 := by
  cases t <;> cases a <;> rfl

private lemma cI_ofPair (t : IncomeTier) (a : AuthorityPerception) :
    calibratedSIRParams.cI (.ofPair t a) =
      match t with | .low => 1.05 | .mid => 1 | .high => 0.8 := by
  cases t <;> cases a <;> rfl

private lemma cNu_ofPair (t : IncomeTier) (a : AuthorityPerception) :
    calibratedSIRParams.cNu (.ofPair t a) =
      match t, a with
      | .low, .follower => 1.4 | .low, .indifferent => 1.6
      | .mid, .follower => 1.2 | .mid, .indifferent => 1.4
      | .high, .follower => 0.8 | .high, .indifferent => 1.0 := by
  cases t <;> cases a <;> rfl

/-- The baseline calibrated parameter set `calibratedSIRParams` satisfies `IsAdmissibleParams`. -/
theorem isAdmissibleParams_calibratedSIRParams : IsAdmissibleParams calibratedSIRParams := by
  rw [isAdmissibleParams_def]
  refine ⟨surveyGroupWeight_pos, sum_surveyGroupWeight_eq_one,
    calibratedContactMatrix_mem_Icc, fun k ↦ by cases k <;> norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun k ↦ by cases k <;> norm_num, fun k ↦ by cases k <;> norm_num, ⟨by norm_num, by norm_num⟩,
    fun k ↦ ?_⟩
  rw [ODE.mem_massSimplex_iff]
  refine ⟨fun e ↦ by cases e <;> norm_num, ?_⟩
  rw [sum_SIRState]; norm_num

/-- Within each tier, calibrated transmission rate `beta` is independent of authority
perception. -/
theorem calibratedSIRParams_beta_eq_of_tier (t : IncomeTier) :
    calibratedSIRParams.beta (.ofPair t .follower) =
      calibratedSIRParams.beta (.ofPair t .indifferent) := by
  simp only [beta_ofPair]

/-- Calibrated transmission rate `beta` decreases strictly from low to middle to high income. -/
theorem calibratedSIRParams_beta_mono (a₁ a₂ : AuthorityPerception) :
    calibratedSIRParams.beta (.ofPair .high a₁) < calibratedSIRParams.beta (.ofPair .mid a₂) ∧
      calibratedSIRParams.beta (.ofPair .mid a₁) < calibratedSIRParams.beta (.ofPair .low a₂) := by
  simp only [beta_ofPair]; constructor <;> norm_num

/-- Within each tier, `cI` is authority-independent and scales by `1.05` / `0.8` vs middle. -/
theorem calibratedSIRParams_cI_properties (t : IncomeTier) (a : AuthorityPerception) :
    calibratedSIRParams.cI (.ofPair t .follower) =
        calibratedSIRParams.cI (.ofPair t .indifferent) ∧
      calibratedSIRParams.cI (.ofPair .low a) = 1.05 * calibratedSIRParams.cI (.ofPair .mid a) ∧
      calibratedSIRParams.cI (.ofPair .high a) = 0.8 * calibratedSIRParams.cI (.ofPair .mid a) := by
  simp only [cI_ofPair]; exact ⟨trivial, by norm_num, by norm_num⟩

/-- Calibrated treatment cost `cI` decreases strictly from low to middle to high income. -/
theorem calibratedSIRParams_cI_mono (a₁ a₂ : AuthorityPerception) :
    calibratedSIRParams.cI (.ofPair .high a₁) < calibratedSIRParams.cI (.ofPair .mid a₂) ∧
      calibratedSIRParams.cI (.ofPair .mid a₁) < calibratedSIRParams.cI (.ofPair .low a₂) := by
  simp only [cI_ofPair]; constructor <;> norm_num

/-- Calibrated vaccination cost `cNu` is strictly higher for indifferents than followers within
each tier, and decreases strictly from low to middle to high income within each authority class. -/
theorem calibratedSIRParams_cNu_mono (t : IncomeTier) (a : AuthorityPerception) :
    calibratedSIRParams.cNu (.ofPair t .follower) <
        calibratedSIRParams.cNu (.ofPair t .indifferent) ∧
      calibratedSIRParams.cNu (.ofPair .high a) < calibratedSIRParams.cNu (.ofPair .mid a) ∧
      calibratedSIRParams.cNu (.ofPair .mid a) < calibratedSIRParams.cNu (.ofPair .low a) := by
  refine ⟨?_, ?_, ?_⟩
  · cases t <;> simp only [cNu_ofPair] <;> norm_num
  · cases a <;> simp only [cNu_ofPair] <;> norm_num
  · cases a <;> simp only [cNu_ofPair] <;> norm_num

/-! ### 5. Social-Distancing Policies and Sensitivity Regimes -/

/-- Baseline permissive social-distancing policy `λ = 0.9`. -/
def permissivePolicy (_ : PopulationGroup) (_ : SIRState) (_ : ℝ) : ℝ := 0.9

/-- Adaptive social-distancing policy: `0.9` in `S, R` and `0.6` in `I`. -/
def adaptivePolicy (_ : PopulationGroup) (e : SIRState) (_ : ℝ) : ℝ :=
  match e with | .S => 0.9 | .I => 0.6 | .R => 0.9

/-- Strict social-distancing policy `λ = 0.6`. -/
def strictPolicy (_ : PopulationGroup) (_ : SIRState) (_ : ℝ) : ℝ := 0.6

lemma permissivePolicy_def (k : PopulationGroup) (e : SIRState) (t : ℝ) :
    permissivePolicy k e t = 0.9 := rfl
lemma adaptivePolicy_def (k : PopulationGroup) (e : SIRState) (t : ℝ) :
    adaptivePolicy k e t = match e with | .S => 0.9 | .I => 0.6 | .R => 0.9 := rfl
lemma strictPolicy_def (k : PopulationGroup) (e : SIRState) (t : ℝ) :
    strictPolicy k e t = 0.6 := rfl

@[simp, grind =] theorem permissivePolicy_apply (k : PopulationGroup) (e : SIRState) (t : ℝ) :
    permissivePolicy k e t = 0.9 := rfl
@[simp, grind =] theorem adaptivePolicy_S (k : PopulationGroup) (t : ℝ) :
    adaptivePolicy k .S t = 0.9 := rfl
@[simp, grind =] theorem adaptivePolicy_I (k : PopulationGroup) (t : ℝ) :
    adaptivePolicy k .I t = 0.6 := rfl
@[simp, grind =] theorem adaptivePolicy_R (k : PopulationGroup) (t : ℝ) :
    adaptivePolicy k .R t = 0.9 := rfl
@[simp, grind =] theorem strictPolicy_apply (k : PopulationGroup) (e : SIRState) (t : ℝ) :
    strictPolicy k e t = 0.6 := rfl

private lemma isContinuousPolicy_of_const_state (f : SIRState → ℝ) (hf : ∀ e, f e ∈ Icc (0 : ℝ) 1)
    (T : ℝ) : IsContinuousPolicy (fun _ e _ ↦ f e) T :=
  ⟨fun _ _ ↦ continuousOn_const, fun _ e _ _ ↦ hf e⟩

/-- The permissive social-distancing policy satisfies `IsContinuousPolicy` on every `[0, T]`. -/
theorem isContinuousPolicy_permissivePolicy (T : ℝ) : IsContinuousPolicy permissivePolicy T :=
  isContinuousPolicy_of_const_state (fun _ ↦ 0.9) (fun _ ↦ ⟨by norm_num, by norm_num⟩) T

/-- The adaptive social-distancing policy satisfies `IsContinuousPolicy` on every `[0, T]`. -/
theorem isContinuousPolicy_adaptivePolicy (T : ℝ) : IsContinuousPolicy adaptivePolicy T :=
  isContinuousPolicy_of_const_state (fun e ↦ match e with | .S => 0.9 | .I => 0.6 | .R => 0.9)
    (fun e ↦ by cases e <;> constructor <;> norm_num) T

/-- The strict social-distancing policy satisfies `IsContinuousPolicy` on every `[0, T]`. -/
theorem isContinuousPolicy_strictPolicy (T : ℝ) : IsContinuousPolicy strictPolicy T :=
  isContinuousPolicy_of_const_state (fun _ ↦ 0.6) (fun _ ↦ ⟨by norm_num, by norm_num⟩) T

/-- Pointwise ordering `strictPolicy ≤ adaptivePolicy ≤ permissivePolicy` for all `k, e, t`. -/
theorem strictPolicy_le_adaptivePolicy_le_permissivePolicy
    (k : PopulationGroup) (e : SIRState) (t : ℝ) :
    strictPolicy k e t ≤ adaptivePolicy k e t ∧ adaptivePolicy k e t ≤ permissivePolicy k e t := by
  cases e <;> simp only [strictPolicy_apply, adaptivePolicy_S, adaptivePolicy_I, adaptivePolicy_R,
    permissivePolicy_apply] <;> constructor <;> norm_num

/-- Uniformly low vaccination cost regime (`c_nu^k = 0.8` for all groups). -/
noncomputable def lowVaccCostParams : EpidemicParams :=
  { calibratedSIRParams with cNu := fun _ ↦ 0.8 }
/-- Uniformly low treatment cost regime (`c_I^k = 0.8` for all groups). -/
noncomputable def lowTreatmentCostParams : EpidemicParams :=
  { calibratedSIRParams with cI := fun _ ↦ 0.8 }
/-- Lower sick-intrinsic socialization sensitivity regime (`xi_I = 0.9`). -/
noncomputable def lowXiIParams : EpidemicParams :=
  { calibratedSIRParams with xiI := 0.9 }
/-- Higher vaccine efficacy sensitivity regime (`kappa^k = 0.1` for all groups). -/
noncomputable def highKappaParams : EpidemicParams :=
  { calibratedSIRParams with kappa := fun _ ↦ 0.1 }
/-- Higher waning immunity sensitivity regime (`eta^k = 0.01` for all groups). -/
noncomputable def highEtaParams : EpidemicParams :=
  { calibratedSIRParams with eta := fun _ ↦ 0.01 }
/-- Total survey population proportion in each income tier (`low`, `mid`, `high`). -/
noncomputable def tierGroupWeight (t : IncomeTier) : ℝ :=
  surveyGroupWeight (.ofPair t .follower) + surveyGroupWeight (.ofPair t .indifferent)
/-- Authority-averaged contact matrix for the all-follower regime. -/
noncomputable def allFollowerContactMatrix (k l : PopulationGroup) : ℝ :=
  (calibratedContactMatrix (.ofPair k.tier .follower) (.ofPair l.tier .follower) +
    calibratedContactMatrix (.ofPair k.tier .follower) (.ofPair l.tier .indifferent) +
    calibratedContactMatrix (.ofPair k.tier .indifferent) (.ofPair l.tier .follower) +
    calibratedContactMatrix (.ofPair k.tier .indifferent) (.ofPair l.tier .indifferent)) / 4
/-- Authority-averaged vaccination cost for the all-follower regime. -/
noncomputable def allFollowerVaccCost (k : PopulationGroup) : ℝ :=
  (calibratedSIRParams.cNu (.ofPair k.tier .follower) +
    calibratedSIRParams.cNu (.ofPair k.tier .indifferent)) / 2
/-- All-follower parameterization embedded into `EpidemicParams` with authority-averaged `w` and
`cNu` and tier-symmetric weights `tierGroupWeight k.tier / 2`. -/
noncomputable def allFollowerParams : EpidemicParams :=
  { calibratedSIRParams with
    m := fun k ↦ tierGroupWeight k.tier / 2, w := allFollowerContactMatrix,
    cNu := allFollowerVaccCost }

lemma lowVaccCostParams_def :
    lowVaccCostParams = { calibratedSIRParams with cNu := fun _ ↦ 0.8 } := rfl
lemma lowTreatmentCostParams_def :
    lowTreatmentCostParams = { calibratedSIRParams with cI := fun _ ↦ 0.8 } := rfl
lemma lowXiIParams_def : lowXiIParams = { calibratedSIRParams with xiI := 0.9 } := rfl
lemma highKappaParams_def :
    highKappaParams = { calibratedSIRParams with kappa := fun _ ↦ 0.1 } := rfl
lemma highEtaParams_def :
    highEtaParams = { calibratedSIRParams with eta := fun _ ↦ 0.01 } := rfl
lemma allFollowerParams_def :
    allFollowerParams = { calibratedSIRParams with
      m := fun k ↦ tierGroupWeight k.tier / 2, w := allFollowerContactMatrix,
      cNu := allFollowerVaccCost } := rfl

@[simp, grind =] theorem lowVaccCostParams_cNu (k : PopulationGroup) :
    lowVaccCostParams.cNu k = 0.8 := rfl
@[simp, grind =] theorem lowTreatmentCostParams_cI (k : PopulationGroup) :
    lowTreatmentCostParams.cI k = 0.8 := rfl
@[simp, grind =] theorem lowXiIParams_xiI : lowXiIParams.xiI = 0.9 := rfl
@[simp, grind =] theorem highKappaParams_kappa (k : PopulationGroup) :
    highKappaParams.kappa k = 0.1 := rfl
@[simp, grind =] theorem highEtaParams_eta (k : PopulationGroup) :
    highEtaParams.eta k = 0.01 := rfl
@[simp, grind =] theorem allFollowerParams_m (k : PopulationGroup) :
    allFollowerParams.m k = tierGroupWeight k.tier / 2 := rfl
@[simp, grind =] theorem allFollowerParams_w (k l : PopulationGroup) :
    allFollowerParams.w k l = allFollowerContactMatrix k l := rfl
@[simp, grind =] theorem allFollowerParams_cNu (k : PopulationGroup) :
    allFollowerParams.cNu k = allFollowerVaccCost k := rfl

@[simp, grind =]
theorem allFollowerContactMatrix_same_tier {k l : PopulationGroup} (ht : k.tier = l.tier) :
    allFollowerContactMatrix k l = 0.975 := by
  simp only [allFollowerContactMatrix, ht]
  cases l.tier <;> simp only [ofPair_low_follower, ofPair_low_indifferent, ofPair_mid_follower,
    ofPair_mid_indifferent, ofPair_high_follower, ofPair_high_indifferent]
  all_goals simp; norm_num

@[simp, grind =]
theorem allFollowerContactMatrix_diff_tier {k l : PopulationGroup} (ht : k.tier ≠ l.tier) :
    allFollowerContactMatrix k l = 0.925 := by
  simp only [allFollowerContactMatrix]
  cases hkt : k.tier <;> cases hlt : l.tier
  all_goals try exact absurd (hkt.trans hlt.symm) ht
  all_goals
    simp only [ofPair_low_follower, ofPair_low_indifferent, ofPair_mid_follower,
      ofPair_mid_indifferent, ofPair_high_follower, ofPair_high_indifferent]
    simp; norm_num

@[simp, grind =]
theorem allFollowerVaccCost_apply (k : PopulationGroup) :
    allFollowerVaccCost k =
      match k.tier with | .low => 1.5 | .mid => 1.3 | .high => 0.9 := by
  simp only [allFollowerVaccCost, cNu_ofPair]; cases k.tier <;> norm_num

/-- The uniformly low vaccination cost parameter set `lowVaccCostParams` is admissible. -/
theorem isAdmissibleParams_lowVaccCostParams : IsAdmissibleParams lowVaccCostParams := by
  have h := (isAdmissibleParams_def _).mp isAdmissibleParams_calibratedSIRParams
  exact (isAdmissibleParams_def _).mpr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, fun _ ↦ by norm_num, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

/-- The uniformly low treatment cost parameter set `lowTreatmentCostParams` is admissible. -/
theorem isAdmissibleParams_lowTreatmentCostParams : IsAdmissibleParams lowTreatmentCostParams := by
  have h := (isAdmissibleParams_def _).mp isAdmissibleParams_calibratedSIRParams
  exact (isAdmissibleParams_def _).mpr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, fun _ ↦ by norm_num,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

/-- The lower sick-socialization sensitivity parameter set `lowXiIParams` is admissible. -/
theorem isAdmissibleParams_lowXiIParams : IsAdmissibleParams lowXiIParams := by
  have h := (isAdmissibleParams_def _).mp isAdmissibleParams_calibratedSIRParams
  exact (isAdmissibleParams_def _).mpr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    ⟨by norm_num, by norm_num⟩, h.2.2.2.2.2.2.2.2.2.2.2⟩

/-- The higher vaccine-efficacy sensitivity parameter set `highKappaParams` is admissible. -/
theorem isAdmissibleParams_highKappaParams : IsAdmissibleParams highKappaParams := by
  have h := (isAdmissibleParams_def _).mp isAdmissibleParams_calibratedSIRParams
  exact (isAdmissibleParams_def _).mpr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    fun _ ↦ by norm_num, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

/-- The higher immunity-waning sensitivity parameter set `highEtaParams` is admissible. -/
theorem isAdmissibleParams_highEtaParams : IsAdmissibleParams highEtaParams := by
  have h := (isAdmissibleParams_def _).mp isAdmissibleParams_calibratedSIRParams
  exact (isAdmissibleParams_def _).mpr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    fun _ ↦ by norm_num, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

/-- The all-follower parameter set `allFollowerParams` is admissible. -/
theorem isAdmissibleParams_allFollowerParams : IsAdmissibleParams allFollowerParams := by
  have h := (isAdmissibleParams_def _).mp isAdmissibleParams_calibratedSIRParams
  rw [isAdmissibleParams_def]
  refine ⟨fun k ↦ div_pos (add_pos (surveyGroupWeight_pos _) (surveyGroupWeight_pos _)) two_pos,
    ?_, ?_, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    fun k ↦ by rw [allFollowerParams_cNu, allFollowerVaccCost_apply]; cases k.tier <;> norm_num,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩
  · rw [sum_populationGroup]
    simp only [allFollowerParams_m, PopulationGroup.tier_LF, PopulationGroup.tier_LI,
      PopulationGroup.tier_MF, PopulationGroup.tier_MI, PopulationGroup.tier_HF,
      PopulationGroup.tier_HI, tierGroupWeight, ofPair_low_follower, ofPair_low_indifferent,
      ofPair_mid_follower, ofPair_mid_indifferent, ofPair_high_follower, ofPair_high_indifferent]
    linarith [sum_populationGroup surveyGroupWeight, sum_surveyGroupWeight_eq_one]
  · intro k l
    by_cases ht : k.tier = l.tier
    · simp only [allFollowerParams_w, allFollowerContactMatrix_same_tier ht]
      constructor <;> norm_num
    · simp only [allFollowerParams_w, allFollowerContactMatrix_diff_tier ht]
      constructor <;> norm_num

/-- Sensitivity comparisons between `calibratedSIRParams` and the six alternative regimes. -/
theorem sensitivity_param_comparisons (k : PopulationGroup) :
    lowVaccCostParams.cNu k ≤ calibratedSIRParams.cNu k ∧
      lowTreatmentCostParams.cI k ≤ calibratedSIRParams.cI k ∧
      lowXiIParams.xiI < calibratedSIRParams.xiI ∧
      calibratedSIRParams.kappa k < highKappaParams.kappa k ∧
      calibratedSIRParams.eta k < highEtaParams.eta k ∧
      allFollowerParams.m (.ofPair k.tier .follower) +
          allFollowerParams.m (.ofPair k.tier .indifferent) =
        tierGroupWeight k.tier := by
  refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · cases k <;> simp only [lowVaccCostParams_cNu, calibratedSIRParams_cNu_LF,
      calibratedSIRParams_cNu_LI, calibratedSIRParams_cNu_MF, calibratedSIRParams_cNu_MI,
      calibratedSIRParams_cNu_HF, calibratedSIRParams_cNu_HI] <;> norm_num
  · cases k <;> simp only [lowTreatmentCostParams_cI, calibratedSIRParams_cI_LF,
      calibratedSIRParams_cI_LI, calibratedSIRParams_cI_MF, calibratedSIRParams_cI_MI,
      calibratedSIRParams_cI_HF, calibratedSIRParams_cI_HI] <;> norm_num
  · simp only [allFollowerParams_m, PopulationGroup.tier_ofPair]; ring

end Papers.arxiv_2512_23188
