module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Mastrianni, Rucha Deshpande, Frank
   W. Samuelson, Yee Lam Elim Thompson, "A Quantitative Framework to Predict Wait-Time Impacts
   Due to AI-Triage Devices in a Multi-AI, Multi-Disease Workflow", arXiv:2510.27104 (v1),
   https://arxiv.org/abs/2510.27104. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.GaussianTail.TaylorBounds
public import PaperLib.Statistics.Classification.BinormalRoc
public import Papers.arxiv_2510_27104.PreemptiveQueue

/-!
# Clinical Brain CT/CTA Parameters, OpenFDA Binormal ROC Curves, and Gaussian Bounds (§4)

Formalization under standard Lean axioms of the clinical brain-imaging parameters (§4.2, Table 1),
12-device OpenFDA CADt operating points and calibrated binormal ROC curves (Fig. 4, §4.2 lines
291–300), and elementary rigorous bounds on the calibrated OpenFDA AI-SDH binormal ROC curve via
`PaperLib.Probability.GaussianTail.{MillsRatio,TaylorBounds}` of Michelle Mastrianni, Rucha
Deshpande, Frank W. Samuelson, and Yee Lam Elim Thompson, *A Quantitative Framework to Predict
Wait-Time Impacts Due to AI-Triage Devices in a Multi-AI, Multi-Disease Workflow*
(`arXiv:2510.27104v1`).

## Main declarations

- `BrainGroup`, `brainGroupEquiv`, `ctaProb`, `ncctProb`, `brainGroupProb`, `lvoPrev`,
  `sahPrev`, `sdhPrev`, `brainReadTime`, `defaultTraffic`, `defaultArrivalRate`: clinical brain
  CTA/NCCT workflow parameters (§4.2, Table 1).
- `fdaLvoSens`, `fdaLvoSpec`, `fdaSdhSens`, `fdaSdhSpec`, `lvoBinormalSep`, `sdhBinormalSep`,
  `lvoRocCurve`, `sdhRocCurve`, `fda_binormal_calibration`: 12-device OpenFDA CADt mean operating
  points, calibrated binormal separations, distributional AUC $> 1 / 2$, and interior ROC dominance.
- `sdhRocCurve_point_gt`: rigorous lower bound `987 / 1000 < sdhRocCurve (215 / 1000)` at
  FPR $= 0.215$ along the calibrated OpenFDA AI-SDH binormal ROC curve.
- `lvoRocCurve_one_fifth_gt`: rigorous lower bound `97 / 100 < lvoRocCurve (1 / 5)` at
  FPR $= 0.2$ along the calibrated OpenFDA AI-LVO binormal ROC curve.

## Source correspondence

Anchored to `main.tex` (`arXiv:2510.27104v1`):
- §4.1–§4.2 (`\label{sec:workflows}`, lines 239–300):
  CTA/NCCT group proportions (`0.3`, `0.7`), LVO/SAH/SDH prevalences (`0.125`, `0.053`, `0.21`),
  uniform 30-min read-time, OpenFDA CADt averages, and calibrated binormal ROC curves at
  $\rho = 0.8$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2510_27104

/-! ### 1. Brain CTA/NCCT image groups and clinical parameters (§4.2, Table 1) -/

/-- Brain CT imaging modality groups in Experiments 1–3 (§4.1, §4.2 line 270). -/
inductive BrainGroup : Type
  /-- Computed Tomography Angiography (`CTA`, diagnosing LVO). -/
  | cta : BrainGroup
  /-- Non-Contrast Computed Tomography (`NCCT`, diagnosing SAH and SDH). -/
  | ncct : BrainGroup
  deriving DecidableEq

/-- Canonical equivalence `BrainGroup ≃ Bool` (`cta ↦ true`, `ncct ↦ false`). -/
def brainGroupEquiv : BrainGroup ≃ Bool where
  toFun
    | .cta => true
    | .ncct => false
  invFun
    | true => .cta
    | false => .ncct
  left_inv g := by cases g <;> rfl
  right_inv b := by cases b <;> rfl

/-- Finite-type instance on `BrainGroup`. -/
instance instFintypeBrainGroup : Fintype BrainGroup :=
  Fintype.ofEquiv Bool brainGroupEquiv.symm

@[simp]
theorem sum_brainGroup (f : BrainGroup → ℝ) :
    (∑ g : BrainGroup, f g) = f .cta + f .ncct := by
  rw [← brainGroupEquiv.symm.sum_comp]
  simp [brainGroupEquiv]

/-- Proportion of arriving brain scans in the CTA image group (`0.3`, §4.2 line 270). -/
noncomputable def ctaProb : ℝ := 3 / 10

theorem ctaProb_def : ctaProb = 3 / 10 := by rfl

/-- Proportion of arriving brain scans in the NCCT image group (`0.7`, §4.2 line 270). -/
noncomputable def ncctProb : ℝ := 7 / 10

theorem ncctProb_def : ncctProb = 7 / 10 := by rfl

/-- Group probability distribution on `BrainGroup` (`0.3` CTA, `0.7` NCCT). -/
noncomputable def brainGroupProb : BrainGroup → ℝ
  | .cta => ctaProb
  | .ncct => ncctProb

@[simp]
theorem brainGroupProb_cta : brainGroupProb .cta = 3 / 10 := by rfl

@[simp]
theorem brainGroupProb_ncct : brainGroupProb .ncct = 7 / 10 := by rfl

/-- `brainGroupProb` is a valid probability distribution on `BrainGroup`. -/
theorem isProbDist_brainGroupProb : IsProbDist brainGroupProb := by
  rw [isProbDist_iff]
  refine ⟨fun g ↦ ?_, ?_⟩
  · cases g <;> norm_num [brainGroupProb, ctaProb, ncctProb]
  · simp; norm_num

/-- Within-CTA prevalence of LVO (`0.125 = (48 + 47) / (439 + 321)`, Table 1 line 280). -/
noncomputable def lvoPrev : ℝ := 125 / 1000

theorem lvoPrev_def : lvoPrev = 125 / 1000 := by rfl

/-- Within-NCCT prevalence of SAH (`0.053`, Table 1 line 280). -/
noncomputable def sahPrev : ℝ := 53 / 1000

theorem sahPrev_def : sahPrev = 53 / 1000 := by rfl

/-- Within-NCCT prevalence of SDH (`0.21`, Table 1 line 280). -/
noncomputable def sdhPrev : ℝ := 21 / 100

theorem sdhPrev_def : sdhPrev = 21 / 100 := by rfl

/-- Uniform radiologist mean reading time across brain subgroups (`30` minutes, §4.2 line 272). -/
noncomputable def brainReadTime : ℝ := 30

theorem brainReadTime_def : brainReadTime = 30 := by rfl

/-- Default moderate-congestion traffic intensity (`0.8`, §4.2 line 299). -/
noncomputable def defaultTraffic : ℝ := 4 / 5

theorem defaultTraffic_def : defaultTraffic = 4 / 5 := by rfl

/-- Default total scan arrival rate $\lambda = 0.8 / 30 = 2 / 75$ scans/minute at $\rho = 0.8$. -/
noncomputable def defaultArrivalRate : ℝ := 2 / 75

theorem defaultArrivalRate_def : defaultArrivalRate = 2 / 75 := by rfl

/-- Table 1 LVO prevalence fraction `(48 + 47) / (439 + 321)` equals `0.125`. -/
theorem tab1_lvoPrev_eq : ((48 + 47 : ℝ) / (439 + 321)) = lvoPrev := by
  norm_num [lvoPrev]

/-! ### 2. OpenFDA 12-device operating points and binormal ROC curves (§4.2, Fig. 4) -/

/-- OpenFDA 12-device mean AI-LVO sensitivity (`0.9236`, §4.2 line 291). -/
noncomputable def fdaLvoSens : ℝ := 9236 / 10000

theorem fdaLvoSens_def : fdaLvoSens = 9236 / 10000 := by rfl

theorem fdaLvoSens_mem_Icc : fdaLvoSens ∈ Set.Icc 0 1 := by norm_num [fdaLvoSens]

/-- OpenFDA 12-device mean AI-LVO specificity (`0.9143`, §4.2 line 291). -/
noncomputable def fdaLvoSpec : ℝ := 9143 / 10000

theorem fdaLvoSpec_def : fdaLvoSpec = 9143 / 10000 := by rfl

theorem fdaLvoSpec_mem_Icc : fdaLvoSpec ∈ Set.Icc 0 1 := by norm_num [fdaLvoSpec]

/-- OpenFDA 12-device mean AI-ICH/SDH sensitivity (`0.9362`, §4.2 line 291). -/
noncomputable def fdaSdhSens : ℝ := 9362 / 10000

theorem fdaSdhSens_def : fdaSdhSens = 9362 / 10000 := by rfl

theorem fdaSdhSens_mem_Icc : fdaSdhSens ∈ Set.Icc 0 1 := by norm_num [fdaSdhSens]

/-- OpenFDA 12-device mean AI-ICH/SDH specificity (`0.9343`, §4.2 line 291). -/
noncomputable def fdaSdhSpec : ℝ := 9343 / 10000

theorem fdaSdhSpec_def : fdaSdhSpec = 9343 / 10000 := by rfl

theorem fdaSdhSpec_mem_Icc : fdaSdhSpec ∈ Set.Icc 0 1 := by norm_num [fdaSdhSpec]

/-- Calibrated unit-variance binormal separation $d_{\mathrm{LVO}}$ fitted to
`(fdaLvoSens, fdaLvoSpec)`. -/
noncomputable def lvoBinormalSep : ℝ := binormalCalibSep fdaLvoSens fdaLvoSpec

/-- Calibrated unit-variance binormal separation $d_{\mathrm{SDH}}$ fitted to
`(fdaSdhSens, fdaSdhSpec)`. -/
noncomputable def sdhBinormalSep : ℝ := binormalCalibSep fdaSdhSens fdaSdhSpec

/-- Binormal ROC curve $\mathrm{TPR}_{\mathrm{LVO}}(u)$ parameterized by
$\mathrm{FPR} = u \in [0, 1]$. -/
noncomputable def lvoRocCurve (u : ℝ) : ℝ := binormalRocCurve lvoBinormalSep u

/-- Binormal ROC curve $\mathrm{TPR}_{\mathrm{SDH}}(u)$ parameterized by
$\mathrm{FPR} = u \in [0, 1]$. -/
noncomputable def sdhRocCurve (u : ℝ) : ℝ := binormalRocCurve sdhBinormalSep u

theorem lvoRocCurve_def (u : ℝ) : lvoRocCurve u = binormalRocCurve lvoBinormalSep u := by rfl

theorem sdhRocCurve_def (u : ℝ) : sdhRocCurve u = binormalRocCurve sdhBinormalSep u := by rfl

/-- Exact calibration, positive separation, above-chance Mann–Whitney–Wilcoxon AUC, and strict
interior above-diagonal dominance of the OpenFDA AI-LVO and AI-SDH binormal ROC curves (§4.2,
Fig. 4). -/
theorem fda_binormal_calibration :
    0 < lvoBinormalSep ∧ 0 < sdhBinormalSep ∧
      lvoRocCurve (1 - fdaLvoSpec) = fdaLvoSens ∧
      sdhRocCurve (1 - fdaSdhSpec) = fdaSdhSens ∧
      1 / 2 < distributionalAuc (gaussianReal lvoBinormalSep 1) (gaussianReal 0 1) ∧
      1 / 2 < distributionalAuc (gaussianReal sdhBinormalSep 1) (gaussianReal 0 1) ∧
      ∀ u ∈ Set.Ioo (0 : ℝ) 1, u < lvoRocCurve u ∧ u < sdhRocCurve u := by
  have hlvo_se : fdaLvoSens ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [fdaLvoSens]
  have hlvo_sp : fdaLvoSpec ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [fdaLvoSpec]
  have hsdh_se : fdaSdhSens ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [fdaSdhSens]
  have hsdh_sp : fdaSdhSpec ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [fdaSdhSpec]
  have hlvo_pos : 0 < lvoBinormalSep :=
    (binormalCalibSep_pos_iff hlvo_se hlvo_sp).mpr (by norm_num [fdaLvoSens, fdaLvoSpec])
  have hsdh_pos : 0 < sdhBinormalSep :=
    (binormalCalibSep_pos_iff hsdh_se hsdh_sp).mpr (by norm_num [fdaSdhSens, fdaSdhSpec])
  refine ⟨hlvo_pos, hsdh_pos,
    binormalRocCurve_binormalCalibSep_one_sub hlvo_se hlvo_sp,
    binormalRocCurve_binormalCalibSep_one_sub hsdh_se hsdh_sp,
    one_half_lt_distributionalAuc_gaussianReal_iff.mpr hlvo_pos,
    one_half_lt_distributionalAuc_gaussianReal_iff.mpr hsdh_pos,
    fun u hu ↦ ⟨lt_binormalRocCurve_of_pos hlvo_pos hu,
      lt_binormalRocCurve_of_pos hsdh_pos hu⟩⟩

/-! ### 3. Gaussian Taylor bounds on `sdhRocCurve` via `GaussianTail.TaylorBounds` -/

private lemma binormalSpec_ge_taylor_even (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 / 2 + Real.gaussianTailTaylorPoly (2 * m) x / Real.sqrt (2 * Real.pi) ≤
      binormalSpec x := by
  have h1 : binormalSpec x = 1 - gaussianQ x := by
    rw [gaussianQ_eq_one_sub_cdf, binormalSpec_def]; ring
  have h2 : gaussianQ x = 1 / 2 - (Real.sqrt (2 * Real.pi))⁻¹ *
      ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) := gaussianQ_eq_half_sub_intervalIntegral x
  have h3 := Real.gaussianTailTaylorPoly_even_le_integral m hx
  rw [h1, h2]
  have hsqrt : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left h3 hsqrt
  have hdiv : Real.gaussianTailTaylorPoly (2 * m) x / Real.sqrt (2 * Real.pi) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.gaussianTailTaylorPoly (2 * m) x := by ring
  linarith

private lemma binormalSpec_le_taylor_odd (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    binormalSpec x ≤
      1 / 2 + Real.gaussianTailTaylorPoly (2 * m + 1) x / Real.sqrt (2 * Real.pi) := by
  have h1 : binormalSpec x = 1 - gaussianQ x := by
    rw [gaussianQ_eq_one_sub_cdf, binormalSpec_def]; ring
  have h2 : gaussianQ x = 1 / 2 - (Real.sqrt (2 * Real.pi))⁻¹ *
      ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) := gaussianQ_eq_half_sub_intervalIntegral x
  have h3 := Real.integral_le_gaussianTailTaylorPoly_odd m hx
  rw [h1, h2]
  have hsqrt : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left h3 hsqrt
  have hdiv : Real.gaussianTailTaylorPoly (2 * m + 1) x / Real.sqrt (2 * Real.pi) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.gaussianTailTaylorPoly (2 * m + 1) x := by ring
  linarith

/-- Rigorous lower bound `987 / 1000 < sdhRocCurve (215 / 1000)` at FPR $= 0.215$ along the
calibrated OpenFDA AI-SDH binormal ROC curve. -/
theorem sdhRocCurve_point_gt : (987 / 1000 : ℝ) < sdhRocCurve (215 / 1000) := by
  have hsqrt_lo : (25066 / 10000 : ℝ) < Real.sqrt (2 * Real.pi) := by
    linarith [Real.sqrt_two_pi_gt]
  have hsqrt_hi : Real.sqrt (2 * Real.pi) < 25067 / 10000 := by
    linarith [Real.sqrt_two_pi_lt]
  have hpoly4 : Real.gaussianTailTaylorPoly 4 (79 / 100) =
      (79 / 100 : ℝ) - (79 / 100) ^ 3 / 6 + (79 / 100) ^ 5 / 40 -
        (79 / 100) ^ 7 / 336 := by
    simp only [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty]
    norm_num
  have h079_pos : (0 : ℝ) ≤ Real.gaussianTailTaylorPoly 4 (79 / 100) := by
    rw [hpoly4]; norm_num
  have h079_cdf : (785 / 1000 : ℝ) < binormalSpec (79 / 100) := by
    have hlow := binormalSpec_ge_taylor_even 2 (x := 79 / 100) (by norm_num)
    have hnum : (785 / 1000 : ℝ) <
        1 / 2 + Real.gaussianTailTaylorPoly 4 (79 / 100) / (25067 / 10000) := by
      rw [hpoly4]; norm_num
    have hdiv : Real.gaussianTailTaylorPoly 4 (79 / 100) / (25067 / 10000) ≤
        Real.gaussianTailTaylorPoly 4 (79 / 100) / Real.sqrt (2 * Real.pi) :=
      div_le_div_of_nonneg_left h079_pos (by positivity) hsqrt_hi.le
    linarith
  have hpoly7_150 : Real.gaussianTailTaylorPoly 7 (3 / 2) =
      ∑ k ∈ Finset.range 7, (-1 : ℝ) ^ k * (3 / 2 : ℝ) ^ (2 * k + 1) /
        ((2 ^ k * k.factorial * (2 * k + 1) : ℕ) : ℝ) :=
    Real.gaussianTailTaylorPoly_def 7 (3 / 2)
  have h150_nonneg : (0 : ℝ) ≤ Real.gaussianTailTaylorPoly 7 (3 / 2) := by
    rw [hpoly7_150, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty]
    norm_num
  have h150_cdf : binormalSpec (3 / 2) < 9343 / 10000 := by
    have hup := binormalSpec_le_taylor_odd 3 (x := 3 / 2) (by norm_num)
    have hnum : 1 / 2 + Real.gaussianTailTaylorPoly 7 (3 / 2) / (25066 / 10000) <
        9343 / 10000 := by
      rw [hpoly7_150, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num
    have hdiv : Real.gaussianTailTaylorPoly 7 (3 / 2) / Real.sqrt (2 * Real.pi) ≤
        Real.gaussianTailTaylorPoly 7 (3 / 2) / (25066 / 10000) :=
      div_le_div_of_nonneg_left h150_nonneg (by norm_num) hsqrt_lo.le
    linarith
  have hpoly7_152 : Real.gaussianTailTaylorPoly 7 (152 / 100) =
      ∑ k ∈ Finset.range 7, (-1 : ℝ) ^ k * (152 / 100 : ℝ) ^ (2 * k + 1) /
        ((2 ^ k * k.factorial * (2 * k + 1) : ℕ) : ℝ) :=
    Real.gaussianTailTaylorPoly_def 7 (152 / 100)
  have h152_nonneg : (0 : ℝ) ≤ Real.gaussianTailTaylorPoly 7 (152 / 100) := by
    rw [hpoly7_152, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty]
    norm_num
  have h152_cdf : binormalSpec (152 / 100) < 9362 / 10000 := by
    have hup := binormalSpec_le_taylor_odd 3 (x := 152 / 100) (by norm_num)
    have hnum : 1 / 2 + Real.gaussianTailTaylorPoly 7 (152 / 100) / (25066 / 10000) <
        9362 / 10000 := by
      rw [hpoly7_152, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num
    have hdiv : Real.gaussianTailTaylorPoly 7 (152 / 100) / Real.sqrt (2 * Real.pi) ≤
        Real.gaussianTailTaylorPoly 7 (152 / 100) / (25066 / 10000) :=
      div_le_div_of_nonneg_left h152_nonneg (by norm_num) hsqrt_lo.le
    linarith
  have hpoly10_223 : Real.gaussianTailTaylorPoly 10 (223 / 100) =
      ∑ k ∈ Finset.range 10, (-1 : ℝ) ^ k * (223 / 100 : ℝ) ^ (2 * k + 1) /
        ((2 ^ k * k.factorial * (2 * k + 1) : ℕ) : ℝ) :=
    Real.gaussianTailTaylorPoly_def 10 (223 / 100)
  have h223_nonneg : (0 : ℝ) ≤ Real.gaussianTailTaylorPoly 10 (223 / 100) := by
    rw [hpoly10_223, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty]
    norm_num
  have h223_cdf : (987 / 1000 : ℝ) < binormalSpec (223 / 100) := by
    have hlow := binormalSpec_ge_taylor_even 5 (x := 223 / 100) (by norm_num)
    have hnum : (987 / 1000 : ℝ) <
        1 / 2 + Real.gaussianTailTaylorPoly 10 (223 / 100) / (25067 / 10000) := by
      rw [hpoly10_223, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty]
      norm_num
    have hdiv : Real.gaussianTailTaylorPoly 10 (223 / 100) / (25067 / 10000) ≤
        Real.gaussianTailTaylorPoly 10 (223 / 100) / Real.sqrt (2 * Real.pi) :=
      div_le_div_of_nonneg_left h223_nonneg (by positivity) hsqrt_hi.le
    linarith
  have ht1 : (3 / 2 : ℝ) < binormalCalibThresh fdaSdhSpec := by
    have hsp : fdaSdhSpec ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [fdaSdhSpec]
    have hlt : binormalSpec (3 / 2) < binormalSpec (binormalCalibThresh fdaSdhSpec) := by
      rw [binormalSpec_binormalCalibThresh hsp, fdaSdhSpec_def]
      exact h150_cdf
    exact strictMono_binormalSpec.lt_iff_lt.mp hlt
  have ht2 : (152 / 100 : ℝ) < binormalCalibThresh fdaSdhSens := by
    have hse : fdaSdhSens ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [fdaSdhSens]
    have hlt : binormalSpec (152 / 100) < binormalSpec (binormalCalibThresh fdaSdhSens) := by
      rw [binormalSpec_binormalCalibThresh hse, fdaSdhSens_def]
      exact h152_cdf
    exact strictMono_binormalSpec.lt_iff_lt.mp hlt
  have hτ : -(79 / 100 : ℝ) < (gaussianReal 0 1).quantile (215 / 1000) := by
    have hu : (215 / 1000 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    have hfpr : binormalFpr (79 / 100) < 215 / 1000 := by
      rw [binormalFpr_eq_one_sub_binormalSpec]; linarith
    have hfpr_eq :
        (215 / 1000 : ℝ) = binormalFpr (-(gaussianReal 0 1).quantile (215 / 1000)) := by
      rw [binormalFpr_eq_one_sub_binormalSpec, binormalSpec_def,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
      have hcdf : binormalSpec (binormalCalibThresh (215 / 1000)) = 215 / 1000 :=
        binormalSpec_binormalCalibThresh hu
      rw [binormalSpec_def, binormalCalibThresh_def] at hcdf
      linarith
    rw [hfpr_eq] at hfpr
    have hlt : -(gaussianReal 0 1).quantile (215 / 1000) < 79 / 100 := by
      by_contra hle
      push Not at hle
      exact not_lt_of_ge (strictAnti_binormalFpr.antitone hle) hfpr
    linarith
  have harg : (223 / 100 : ℝ) < sdhBinormalSep + (gaussianReal 0 1).quantile (215 / 1000) := by
    rw [sdhBinormalSep, binormalCalibSep_def, ← binormalCalibThresh_def, ← binormalCalibThresh_def]
    linarith
  have hroc : sdhRocCurve (215 / 1000) =
      binormalSpec (sdhBinormalSep + (gaussianReal 0 1).quantile (215 / 1000)) := by
    rw [sdhRocCurve_def, binormalRocCurve_of_mem_Ioo sdhBinormalSep (by norm_num),
      binormalSpec_def]
  rw [hroc]
  exact h223_cdf.trans (strictMono_binormalSpec harg)

/-- Rigorous lower bound `97 / 100 < lvoRocCurve (1 / 5)` at FPR $= 0.2$ along the calibrated
OpenFDA AI-LVO binormal ROC curve. -/
theorem lvoRocCurve_one_fifth_gt : (97 / 100 : ℝ) < lvoRocCurve (1 / 5) := by
  have hsqrt_lo : (25066 / 10000 : ℝ) < Real.sqrt (2 * Real.pi) := by
    linarith [Real.sqrt_two_pi_gt]
  have hsqrt_hi : Real.sqrt (2 * Real.pi) < 25067 / 10000 := by
    linarith [Real.sqrt_two_pi_lt]
  have hpoly4_085 : Real.gaussianTailTaylorPoly 4 (85 / 100) =
      ∑ k ∈ Finset.range 4, (-1 : ℝ) ^ k * (85 / 100 : ℝ) ^ (2 * k + 1) /
        ((2 ^ k * k.factorial * (2 * k + 1) : ℕ) : ℝ) :=
    Real.gaussianTailTaylorPoly_def 4 (85 / 100)
  have h085_nonneg : (0 : ℝ) ≤ Real.gaussianTailTaylorPoly 4 (85 / 100) := by
    rw [hpoly4_085, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have h085_cdf : (4 / 5 : ℝ) < binormalSpec (85 / 100) := by
    have hlow := binormalSpec_ge_taylor_even 2 (x := 85 / 100) (by norm_num)
    have hnum : (4 / 5 : ℝ) <
        1 / 2 + Real.gaussianTailTaylorPoly 4 (85 / 100) / (25067 / 10000) := by
      rw [hpoly4_085, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num
    have hdiv : Real.gaussianTailTaylorPoly 4 (85 / 100) / (25067 / 10000) ≤
        Real.gaussianTailTaylorPoly 4 (85 / 100) / Real.sqrt (2 * Real.pi) :=
      div_le_div_of_nonneg_left h085_nonneg (by positivity) hsqrt_hi.le
    linarith
  have hpoly5_136 : Real.gaussianTailTaylorPoly 5 (136 / 100) =
      ∑ k ∈ Finset.range 5, (-1 : ℝ) ^ k * (136 / 100 : ℝ) ^ (2 * k + 1) /
        ((2 ^ k * k.factorial * (2 * k + 1) : ℕ) : ℝ) :=
    Real.gaussianTailTaylorPoly_def 5 (136 / 100)
  have h136_nonneg : (0 : ℝ) ≤ Real.gaussianTailTaylorPoly 5 (136 / 100) := by
    rw [hpoly5_136, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have h136_cdf : binormalSpec (136 / 100) < 9143 / 10000 := by
    have hup := binormalSpec_le_taylor_odd 2 (x := 136 / 100) (by norm_num)
    have hnum : 1 / 2 + Real.gaussianTailTaylorPoly 5 (136 / 100) / (25066 / 10000) <
        9143 / 10000 := by
      rw [hpoly5_136, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num
    have hdiv : Real.gaussianTailTaylorPoly 5 (136 / 100) / Real.sqrt (2 * Real.pi) ≤
        Real.gaussianTailTaylorPoly 5 (136 / 100) / (25066 / 10000) :=
      div_le_div_of_nonneg_left h136_nonneg (by norm_num) hsqrt_lo.le
    linarith
  have hpoly5_142 : Real.gaussianTailTaylorPoly 5 (142 / 100) =
      ∑ k ∈ Finset.range 5, (-1 : ℝ) ^ k * (142 / 100 : ℝ) ^ (2 * k + 1) /
        ((2 ^ k * k.factorial * (2 * k + 1) : ℕ) : ℝ) :=
    Real.gaussianTailTaylorPoly_def 5 (142 / 100)
  have h142_nonneg : (0 : ℝ) ≤ Real.gaussianTailTaylorPoly 5 (142 / 100) := by
    rw [hpoly5_142, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have h142_cdf : binormalSpec (142 / 100) < 9236 / 10000 := by
    have hup := binormalSpec_le_taylor_odd 2 (x := 142 / 100) (by norm_num)
    have hnum : 1 / 2 + Real.gaussianTailTaylorPoly 5 (142 / 100) / (25066 / 10000) <
        9236 / 10000 := by
      rw [hpoly5_142, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num
    have hdiv : Real.gaussianTailTaylorPoly 5 (142 / 100) / Real.sqrt (2 * Real.pi) ≤
        Real.gaussianTailTaylorPoly 5 (142 / 100) / (25066 / 10000) :=
      div_le_div_of_nonneg_left h142_nonneg (by norm_num) hsqrt_lo.le
    linarith
  have hpoly6_193 : Real.gaussianTailTaylorPoly 6 (193 / 100) =
      ∑ k ∈ Finset.range 6, (-1 : ℝ) ^ k * (193 / 100 : ℝ) ^ (2 * k + 1) /
        ((2 ^ k * k.factorial * (2 * k + 1) : ℕ) : ℝ) :=
    Real.gaussianTailTaylorPoly_def 6 (193 / 100)
  have h193_nonneg : (0 : ℝ) ≤ Real.gaussianTailTaylorPoly 6 (193 / 100) := by
    rw [hpoly6_193, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty]
    norm_num
  have h193_cdf : (97 / 100 : ℝ) < binormalSpec (193 / 100) := by
    have hlow := binormalSpec_ge_taylor_even 3 (x := 193 / 100) (by norm_num)
    have hnum : (97 / 100 : ℝ) <
        1 / 2 + Real.gaussianTailTaylorPoly 6 (193 / 100) / (25067 / 10000) := by
      rw [hpoly6_193, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty]
      norm_num
    have hdiv : Real.gaussianTailTaylorPoly 6 (193 / 100) / (25067 / 10000) ≤
        Real.gaussianTailTaylorPoly 6 (193 / 100) / Real.sqrt (2 * Real.pi) :=
      div_le_div_of_nonneg_left h193_nonneg (by positivity) hsqrt_hi.le
    linarith
  have ht1 : (136 / 100 : ℝ) < binormalCalibThresh fdaLvoSpec := by
    have hsp : fdaLvoSpec ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [fdaLvoSpec]
    have hlt : binormalSpec (136 / 100) < binormalSpec (binormalCalibThresh fdaLvoSpec) := by
      rw [binormalSpec_binormalCalibThresh hsp, fdaLvoSpec_def]
      exact h136_cdf
    exact strictMono_binormalSpec.lt_iff_lt.mp hlt
  have ht2 : (142 / 100 : ℝ) < binormalCalibThresh fdaLvoSens := by
    have hse : fdaLvoSens ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [fdaLvoSens]
    have hlt : binormalSpec (142 / 100) < binormalSpec (binormalCalibThresh fdaLvoSens) := by
      rw [binormalSpec_binormalCalibThresh hse, fdaLvoSens_def]
      exact h142_cdf
    exact strictMono_binormalSpec.lt_iff_lt.mp hlt
  have hτ : -(85 / 100 : ℝ) < (gaussianReal 0 1).quantile (1 / 5) := by
    have hu : (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    have hfpr : binormalFpr (85 / 100) < 1 / 5 := by
      rw [binormalFpr_eq_one_sub_binormalSpec]; linarith
    have hfpr_eq : (1 / 5 : ℝ) = binormalFpr (-(gaussianReal 0 1).quantile (1 / 5)) := by
      rw [binormalFpr_eq_one_sub_binormalSpec, binormalSpec_def,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
      have hcdf : binormalSpec (binormalCalibThresh (1 / 5)) = 1 / 5 :=
        binormalSpec_binormalCalibThresh hu
      rw [binormalSpec_def, binormalCalibThresh_def] at hcdf
      linarith
    rw [hfpr_eq] at hfpr
    have hlt : -(gaussianReal 0 1).quantile (1 / 5) < 85 / 100 := by
      by_contra hle
      push Not at hle
      exact not_lt_of_ge (strictAnti_binormalFpr.antitone hle) hfpr
    linarith
  have harg : (193 / 100 : ℝ) < lvoBinormalSep + (gaussianReal 0 1).quantile (1 / 5) := by
    rw [lvoBinormalSep, binormalCalibSep_def, ← binormalCalibThresh_def, ← binormalCalibThresh_def]
    linarith
  have hroc : lvoRocCurve (1 / 5) =
      binormalSpec (lvoBinormalSep + (gaussianReal 0 1).quantile (1 / 5)) := by
    rw [lvoRocCurve_def, binormalRocCurve_of_mem_Ioo lvoBinormalSep (by norm_num),
      binormalSpec_def]
  rw [hroc]
  exact h193_cdf.trans (strictMono_binormalSpec harg)

end Papers.arxiv_2510_27104
