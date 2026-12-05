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

public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2510_27104.Exp2Brain

/-!
# Experiment 2 ROC Curve Trade-Offs and Zero-FPR Delay (§5.2)

Formalization under standard Lean axioms of the calibrated binormal ROC parameterizations in
Experiment 2 (§5.2 lines 360–363, Fig. 8) of Michelle Mastrianni, Rucha Deshpande, Frank W.
Samuelson, and Yee Lam Elim Thompson, *A Quantitative Framework to Predict Wait-Time Impacts Due to
AI-Triage Devices in a Multi-AI, Multi-Disease Workflow* (`arXiv:2510.27104v1`).

## Main declarations

- `exp2_sdh_roc_prio_flip_and_crossover`: along the calibrated AI-SDH binormal ROC curve at
  default AI-LVO and $\rho = 0.8$, priority protocol flips from greater LVO savings at $u = 0$ to
  greater SDH savings at default $u_0 = 1 - \mathrm{fdaSdhSpec}$ and $u = 1$, with an interior
  IVT crossover $u^* \in (0, u_0)$ where $\Delta W_{\mathrm{LVO}} = \Delta W_{\mathrm{SDH}}$
  (§5.2 line 362, Fig. 8 top-right).
- `exp2_lvo_roc_sdh_savings_diminish_and_zero_fpr_lvo_delayed`: along the calibrated AI-LVO
  binormal ROC curve at default AI-SDH, SDH wait-time savings diminish strictly as AI-LVO FPR
  increases ($\Delta W_{\mathrm{SDH}}$ strictly increasing in $u \in [0, 1]$ across all four
  regimes), and at $u = 0$ LVO incurs strict net delay ($\Delta W_{\mathrm{LVO}} > 0$) while SDH
  achieves strict net savings ($\Delta W_{\mathrm{SDH}} < 0$) (§5.2 line 360, Fig. 8 left).
- `exp2_zero_fpr_lvo_delayed`: direct zero-FPR endpoint corollary on `exp2Workflow`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2510.27104v1`):
- §5.2 (`\label{results:subsubsec:exp2}`, lines 360–363, Fig. 8): AI-LVO zero-FPR delay, SDH savings
  diminishing in AI-LVO FPR, and AI-SDH priority-protocol flip between LVO and SDH.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2510_27104

/-! ### 1. AI-SDH ROC priority-protocol flip and IVT crossover (§5.2 line 362) -/

/-- Experiment 2 priority-protocol flip and IVT crossover along the calibrated OpenFDA AI-SDH
binormal ROC curve at default AI-LVO and $\rho = 0.8$ (`defaultArrivalRate`, §5.2 line 362,
Fig. 8 top-right): at $u = 0$, LVO saves strictly more time than SDH
($\Delta W_{\mathrm{LVO}} < 0 < \Delta W_{\mathrm{SDH}}$); at the default FDA operating point
$u_0 = 1 - \mathrm{fdaSdhSpec}$ and at $u = 1$, SDH saves strictly more time than LVO
($\Delta W_{\mathrm{SDH}} < \Delta W_{\mathrm{LVO}}$); and by continuity there exists an interior
crossover point $u^* \in (0, u_0)$ where $\Delta W_{\mathrm{LVO}} = \Delta W_{\mathrm{SDH}}$. -/
theorem exp2_sdh_roc_prio_flip_and_crossover :
    let u₀ := 1 - fdaSdhSpec
    (exp2SdhRoc 0).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        defaultArrivalRate 0 < 0 ∧
      0 < (exp2SdhRoc 0).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        defaultArrivalRate 1 ∧
      (exp2SdhRoc u₀).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        defaultArrivalRate 1 <
        (exp2SdhRoc u₀).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          defaultArrivalRate 0 ∧
      (exp2SdhRoc 1).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        defaultArrivalRate 1 <
        (exp2SdhRoc 1).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          defaultArrivalRate 0 ∧
      (∃ uStar ∈ Set.Ioo 0 u₀,
        (exp2SdhRoc uStar).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          defaultArrivalRate 0 =
          (exp2SdhRoc uStar).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
            defaultArrivalRate 1) := by
  dsimp only
  set u₀ : ℝ := 1 - fdaSdhSpec
  have hu₀_Icc : u₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr fdaSdhSpec_mem_Icc.2, sub_le_self 1 fdaSdhSpec_mem_Icc.1⟩
  have hu₀_pos : 0 < u₀ := by dsimp [u₀]; rw [fdaSdhSpec_def]; norm_num
  have hu₀_lt1 : u₀ < 1 := by dsimp [u₀]; rw [fdaSdhSpec_def]; norm_num
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hlam : (0 : ℝ) < defaultArrivalRate := by rw [defaultArrivalRate_def]; norm_num
  have hρ_eq : defaultArrivalRate * brainReadTime = 4 / 5 := by
    rw [defaultArrivalRate_def, brainReadTime_def]; norm_num
  have hρ : defaultArrivalRate * brainReadTime < 1 := by linarith
  have hρpos : 0 < defaultArrivalRate * brainReadTime := mul_pos hlam hS
  let pallFun : ℝ → ℝ := fun u ↦
    228525 / 4000000 + (7 / 10) * ((21 / 100) * sdhRocCurve u + (79 / 100) * u)
  let waitDiff0 : ℝ → ℝ := fun u ↦
    -(brainReadTime * (4 / 5) * (fdaLvoSens - pallFun u)) /
      ((1 - pallFun u * (4 / 5)) * (1 - 4 / 5))
  let waitDiff1 : ℝ → ℝ := fun u ↦
    -(brainReadTime * (4 / 5) * (sdhRocCurve u - pallFun u)) /
      ((1 - pallFun u * (4 / 5)) * (1 - 4 / 5))
  have hpall_lt1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, pallFun u < 1 := by
    intro u hu
    have hroc_le : sdhRocCurve u ≤ 1 :=
      (sdhRocCurve_def u).trans_le (binormalRocCurve_mem_Icc sdhBinormalSep u).2
    dsimp only [pallFun]
    linarith [hu.2]
  have hpall_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < pallFun u := by
    intro u hu
    have hroc_nn : 0 ≤ sdhRocCurve u :=
      (sdhRocCurve_def u) ▸ (binormalRocCurve_mem_Icc sdhBinormalSep u).1
    dsimp only [pallFun]
    linarith [hu.1]
  have heq_on : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (exp2SdhRoc u).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          defaultArrivalRate 0 = waitDiff0 u ∧
        (exp2SdhRoc u).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          defaultArrivalRate 1 = waitDiff1 u := by
    intro u hu
    rw [exp2SdhRoc_eq hu]
    have hseS : sdhRocCurve u ∈ Set.Icc 0 1 :=
      sdhRocCurve_def u ▸ binormalRocCurve_mem_Icc sdhBinormalSep u
    have hspS : 1 - u ∈ Set.Icc 0 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    set W := exp2SdhRocWorkflow u hu
    have hW : exp2Workflow fdaLvoSens fdaLvoSpec (sdhRocCurve u) (1 - u)
        fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc hseS hspS = W :=
      (exp2SdhRocWorkflow_eq u hu).symm
    obtain ⟨hp0_eq, hp1_eq, hc00, hc01, hc0n, hc10, hc11, hc1n⟩ :=
      exp2_probs_and_routing fdaLvoSens fdaLvoSpec (sdhRocCurve u) (1 - u)
        fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc hseS hspS
    rw [hW] at hp0_eq hp1_eq hc00 hc01 hc0n hc10 hc11 hc1n
    have hp0_val : W.triagePosProb 0 = 228525 / 4000000 := by
      rw [hp0_eq, fdaLvoSens_def, fdaLvoSpec_def]; norm_num
    have hp1_eq' : W.triagePosProb 1 =
        (7 / 10) * ((21 / 100) * sdhRocCurve u + (79 / 100) * u) := by
      rw [hp1_eq]; ring
    have hall_eq : W.allPosProb = pallFun u := by
      rw [TriageWorkflow.allPosProb_def, Fin.sum_univ_two, hp0_val, hp1_eq']
    have hall_pos : 0 < W.allPosProb := hall_eq ▸ hpall_pos u hu
    have hall_lt1 : W.allPosProb < 1 := hall_eq ▸ hpall_lt1 u hu
    have hprio_pos := preempPrioPosWait_const W hS defaultArrivalRate hall_pos
    have hprio_neg := preempPrioNegWait_const W hS defaultArrivalRate hall_lt1
    have hfifo := (W.fifoMeanWait_const hS defaultArrivalRate).2
    obtain ⟨hg0, hπ0⟩ := exp2_pos_params fdaLvoSens fdaLvoSpec (sdhRocCurve u) (1 - u)
      fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc hseS hspS 0
    obtain ⟨hg1, hπ1⟩ := exp2_pos_params fdaLvoSens fdaLvoSpec (sdhRocCurve u) (1 - u)
      fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc hseS hspS 1
    rw [hW] at hg0 hπ0 hg1 hπ1
    have h1ρ : 1 - (4 / 5 : ℝ) ≠ 0 := by norm_num
    have h1pall : 1 - pallFun u * (4 / 5) ≠ 0 := by
      have := hpall_pos u hu; have := hpall_lt1 u hu; nlinarith
    have halg : ∀ se ρ pall : ℝ, 1 - ρ ≠ 0 → 1 - pall * ρ ≠ 0 →
        (brainReadTime * (pall * ρ) / (1 - pall * ρ) - brainReadTime * ρ / (1 - ρ)) * se +
          ((brainReadTime * (pall * ρ) / (1 - pall * ρ) + brainReadTime * ρ) / (1 - ρ) -
            brainReadTime * ρ / (1 - ρ)) * (1 - se) =
          -(brainReadTime * ρ * (se - pall)) / ((1 - pall * ρ) * (1 - ρ)) := by
      intro se ρ pall ha hb; field_simp [ha, hb]; ring
    constructor
    · rw [TriageWorkflow.preempPrioWaitDiff_def, TriageWorkflow.preempPrioDiseasedWait_def,
        W.diseasedMeanWait_sub_const _ _ _ hg0 hπ0, Fin.sum_univ_two, hc00, hc01, hc0n, mul_zero,
        add_zero, hprio_pos, hprio_neg, TriageWorkflow.preempHierNegWait_def,
        preempModel1PosWait_def, hfifo, hall_eq, hρ_eq]
      exact halg fdaLvoSens (4 / 5) (pallFun u) h1ρ h1pall
    · rw [TriageWorkflow.preempPrioWaitDiff_def, TriageWorkflow.preempPrioDiseasedWait_def,
        W.diseasedMeanWait_sub_const _ _ _ hg1 hπ1, Fin.sum_univ_two, hc10, hc11, hc1n, mul_zero,
        zero_add, hprio_pos, hprio_neg, TriageWorkflow.preempHierNegWait_def,
        preempModel1PosWait_def, hfifo, hall_eq, hρ_eq]
      exact halg (sdhRocCurve u) (4 / 5) (pallFun u) h1ρ h1pall
  have hroc0 : sdhRocCurve 0 = 0 := (sdhRocCurve_def 0).trans (binormalRocCurve_zero sdhBinormalSep)
  have hroc1 : sdhRocCurve 1 = 1 :=
    (sdhRocCurve_def 1).trans (binormalRocCurve_one sdhBinormalSep)
  have hroc_u₀ : sdhRocCurve u₀ = fdaSdhSens := fda_binormal_calibration.2.2.2.1
  have hpall0 : pallFun 0 = 228525 / 4000000 := by dsimp [pallFun]; rw [hroc0]; norm_num
  have hpall1 : pallFun 1 = 3028525 / 4000000 := by dsimp [pallFun]; rw [hroc1]; norm_num
  have hpall_u₀ : pallFun u₀ = 924339 / 4000000 := by
    dsimp [pallFun, u₀]; rw [hroc_u₀, fdaSdhSens_def, fdaSdhSpec_def]; norm_num
  have h0_neg : (exp2SdhRoc 0).preempPrioWaitDiff (fun _ ↦ brainReadTime)
      (fun _ ↦ brainReadTime) defaultArrivalRate 0 < 0 := by
    rw [(heq_on 0 ⟨le_rfl, zero_le_one⟩).1]
    dsimp [waitDiff0]
    rw [hpall0, fdaLvoSens_def, brainReadTime_def]; norm_num
  have h0_pos : 0 < (exp2SdhRoc 0).preempPrioWaitDiff (fun _ ↦ brainReadTime)
      (fun _ ↦ brainReadTime) defaultArrivalRate 1 := by
    rw [(heq_on 0 ⟨le_rfl, zero_le_one⟩).2]
    dsimp [waitDiff1]
    rw [hroc0, hpall0, brainReadTime_def]; norm_num
  have hu₀_flip : (exp2SdhRoc u₀).preempPrioWaitDiff (fun _ ↦ brainReadTime)
      (fun _ ↦ brainReadTime) defaultArrivalRate 1 <
      (exp2SdhRoc u₀).preempPrioWaitDiff (fun _ ↦ brainReadTime)
        (fun _ ↦ brainReadTime) defaultArrivalRate 0 := by
    rw [(heq_on u₀ hu₀_Icc).1, (heq_on u₀ hu₀_Icc).2]
    dsimp [waitDiff0, waitDiff1]
    rw [hroc_u₀, hpall_u₀, fdaLvoSens_def, fdaSdhSens_def, brainReadTime_def]; norm_num
  have h1_flip : (exp2SdhRoc 1).preempPrioWaitDiff (fun _ ↦ brainReadTime)
      (fun _ ↦ brainReadTime) defaultArrivalRate 1 <
      (exp2SdhRoc 1).preempPrioWaitDiff (fun _ ↦ brainReadTime)
        (fun _ ↦ brainReadTime) defaultArrivalRate 0 := by
    rw [(heq_on 1 ⟨zero_le_one, le_rfl⟩).1, (heq_on 1 ⟨zero_le_one, le_rfl⟩).2]
    dsimp [waitDiff0, waitDiff1]
    rw [hroc1, hpall1, fdaLvoSens_def, brainReadTime_def]; norm_num
  let gapFun : ℝ → ℝ := fun u ↦ waitDiff0 u - waitDiff1 u
  have hcont_roc : Continuous sdhRocCurve := by
    rw [funext sdhRocCurve_def]; exact continuous_binormalRocCurve sdhBinormalSep
  have hcont_pall : Continuous pallFun := by dsimp only [pallFun]; fun_prop
  have hden_ne : ∀ u ∈ Set.Icc (0 : ℝ) u₀, (1 - pallFun u * (4 / 5)) * (1 - 4 / 5) ≠ 0 := by
    intro u hu
    have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hu₀_lt1.le⟩
    have := hpall_pos u hu1; have := hpall_lt1 u hu1; nlinarith
  have hcont_w0 : ContinuousOn waitDiff0 (Set.Icc 0 u₀) := by
    refine ContinuousOn.div ?_ ?_ hden_ne
    · exact (continuous_const.mul (continuous_const.sub hcont_pall)).neg.continuousOn
    · exact ((continuous_const.sub (hcont_pall.mul continuous_const)).mul
        continuous_const).continuousOn
  have hcont_w1 : ContinuousOn waitDiff1 (Set.Icc 0 u₀) := by
    refine ContinuousOn.div ?_ ?_ hden_ne
    · exact (continuous_const.mul (hcont_roc.sub hcont_pall)).neg.continuousOn
    · exact ((continuous_const.sub (hcont_pall.mul continuous_const)).mul
        continuous_const).continuousOn
  have hcont_gap : ContinuousOn gapFun (Set.Icc 0 u₀) := hcont_w0.sub hcont_w1
  have hgap0 : gapFun 0 < 0 := by
    dsimp [gapFun]
    rw [← (heq_on 0 ⟨le_rfl, zero_le_one⟩).1, ← (heq_on 0 ⟨le_rfl, zero_le_one⟩).2]
    linarith
  have hgap_u₀ : 0 < gapFun u₀ := by
    dsimp [gapFun]
    rw [← (heq_on u₀ hu₀_Icc).1, ← (heq_on u₀ hu₀_Icc).2]
    linarith
  obtain ⟨uStar, huStar, hzero⟩ :=
    intermediate_value_Ioo hu₀_pos.le hcont_gap ⟨hgap0, hgap_u₀⟩
  have huStar_Icc : uStar ∈ Set.Icc (0 : ℝ) 1 := ⟨huStar.1.le, huStar.2.le.trans hu₀_lt1.le⟩
  refine ⟨h0_neg, h0_pos, hu₀_flip, h1_flip, ⟨uStar, huStar, ?_⟩⟩
  rw [(heq_on uStar huStar_Icc).1, (heq_on uStar huStar_Icc).2]
  dsimp [gapFun] at hzero
  linarith

/-! ### 2. AI-LVO ROC SDH-savings erosion and zero-FPR delay (§5.2 line 360) -/

private lemma prio_const_pos_wait_strictMono {S ρ : ℝ} (hS : 0 < S) (hρ0 : 0 < ρ)
    {a b : ℝ} (hab : a < b) (hb1 : b < 1) (hρ1 : ρ < 1) :
    S * (a * ρ) / (1 - a * ρ) < S * (b * ρ) / (1 - b * ρ) := by
  have h1a : 0 < 1 - a * ρ := by nlinarith
  have h1b : 0 < 1 - b * ρ := by nlinarith
  rw [div_lt_div_iff₀ h1a h1b]
  have hid : S * (b * ρ) * (1 - a * ρ) - S * (a * ρ) * (1 - b * ρ) = S * ρ * (b - a) := by ring
  have hpos : 0 < S * ρ * (b - a) := mul_pos (mul_pos hS hρ0) (sub_pos.mpr hab)
  linarith

private lemma prio_const_neg_wait_strictMono {S ρ : ℝ} (hS : 0 < S) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {a b : ℝ} (hab : a < b) (hb1 : b < 1) :
    (S * (a * ρ) / (1 - a * ρ) + S * ρ) / (1 - ρ) <
      (S * (b * ρ) / (1 - b * ρ) + S * ρ) / (1 - ρ) := by
  refine div_lt_div_of_pos_right ?_ (sub_pos.mpr hρ1)
  linarith [prio_const_pos_wait_strictMono hS hρ0 hab hb1 hρ1]

private lemma hier_neg_wait_strictMono {S ρ : ℝ} (hS : 0 < S) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {a b : ℝ} (hab : a < b) (hb1 : b < 1) :
    (S * (a * ρ) / (1 - a * ρ) + S * ρ) / (1 - ρ) <
      (S * (b * ρ) / (1 - b * ρ) + S * ρ) / (1 - ρ) :=
  prio_const_neg_wait_strictMono hS hρ0 hρ1 hab hb1

private lemma exp2_lvoRoc_hw_info {lam : ℝ} (hlam : 0 < lam) (hρ : lam * brainReadTime < 1)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let W := exp2LvoRoc u
    W.triagePosProb 0 = (3 / 10) * ((1 / 8) * lvoRocCurve u + (7 / 8) * u) ∧
      W.triagePosProb 1 = 347907 / 2000000 ∧
      0 ≤ W.triagePosProb 0 ∧
      W.allPosProb = W.triagePosProb 0 + 347907 / 2000000 ∧
      0 < W.allPosProb ∧ W.allPosProb < 1 ∧
      (∀ j : Fin 2, 0 < W.groupProb (W.groupOf j) ∧ 0 < W.prevalence j) ∧
      W.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 1 =
        fdaSdhSens * (brainReadTime * (W.allPosProb * (lam * brainReadTime)) /
          (1 - W.allPosProb * (lam * brainReadTime))) +
          (1 - fdaSdhSens) * ((brainReadTime * (W.allPosProb * (lam * brainReadTime)) /
            (1 - W.allPosProb * (lam * brainReadTime)) +
            brainReadTime * (lam * brainReadTime)) / (1 - lam * brainReadTime)) -
          brainReadTime * (lam * brainReadTime) / (1 - lam * brainReadTime) ∧
      W.preempHierWaitDiff brainReadTime lam 1 =
        fdaSdhSens * (brainReadTime * (1 / ((1 - W.triagePosProb 0 * (lam * brainReadTime)) *
          (1 - W.allPosProb * (lam * brainReadTime))) - 1)) +
          (1 - fdaSdhSens) * ((brainReadTime * (W.allPosProb * (lam * brainReadTime)) /
            (1 - W.allPosProb * (lam * brainReadTime)) +
            brainReadTime * (lam * brainReadTime)) / (1 - lam * brainReadTime)) -
          brainReadTime * (lam * brainReadTime) / (1 - lam * brainReadTime) := by
  dsimp only
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hfifo : (exp2LvoRoc u).fifoMeanWait (fun _ ↦ brainReadTime)
      (fun _ ↦ brainReadTime) lam =
      brainReadTime * (lam * brainReadTime) / (1 - lam * brainReadTime) :=
    ((exp2LvoRoc u).fifoMeanWait_const hS lam).2
  have hseL : lvoRocCurve u ∈ Set.Icc 0 1 :=
    lvoRocCurve_def u ▸ binormalRocCurve_mem_Icc lvoBinormalSep u
  have hspL : 1 - u ∈ Set.Icc 0 1 := Set.mem_Icc.mpr ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
  set W := exp2LvoRoc u
  have hW : exp2Workflow (lvoRocCurve u) (1 - u) fdaSdhSens fdaSdhSpec
      hseL hspL fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc = W := by
    dsimp only [W]; rw [exp2LvoRoc_eq hu, exp2LvoRocWorkflow_eq]
  obtain ⟨hp0_eq, hp1_eq, hc00, hc01, hc0n, hc10, hc11, hc1n⟩ :=
    exp2_probs_and_routing (lvoRocCurve u) (1 - u) fdaSdhSens fdaSdhSpec
      hseL hspL fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc
  rw [hW] at hp0_eq hp1_eq hc00 hc01 hc0n hc10 hc11 hc1n
  have hp0_val : W.triagePosProb 0 = (3 / 10) * ((1 / 8) * lvoRocCurve u + (7 / 8) * u) := by
    rw [hp0_eq]; ring
  have hp1_val : W.triagePosProb 1 = 347907 / 2000000 := by
    rw [hp1_eq, fdaSdhSens_def, fdaSdhSpec_def]; norm_num
  have hp0_nn : 0 ≤ W.triagePosProb 0 := W.triagePosProb_nonneg 0
  have hall_eq : W.allPosProb = W.triagePosProb 0 + 347907 / 2000000 := by
    rw [TriageWorkflow.allPosProb_def, Fin.sum_univ_two, hp1_val]
  have hall_pos : 0 < W.allPosProb := by rw [hall_eq]; linarith
  have hp0_le310 : W.triagePosProb 0 ≤ 3 / 10 := by rw [hp0_val]; linarith [hseL.2, hu.2]
  have hall_lt1 : W.allPosProb < 1 := by rw [hall_eq]; linarith
  have hprio_pos := preempPrioPosWait_const W hS lam hall_pos
  have hprio_neg := preempPrioNegWait_const W hS lam hall_lt1
  have hH1 : W.triageSetPosProb (Finset.univ.filter (· < (1 : Fin 2))) = W.triagePosProb 0 := by
    have hf : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by ext k; fin_cases k <;> simp
    rw [W.triageSetPosProb_eq_sum, hf, Finset.sum_singleton]
  have hL1 : W.triageSetPosProb (Finset.univ.filter (· ≤ (1 : Fin 2))) = W.allPosProb := by
    have hf : Finset.univ.filter (· ≤ (1 : Fin 2)) = Finset.univ := by ext k; fin_cases k <;> simp
    rw [W.triageSetPosProb_eq_sum, hf, ← TriageWorkflow.allPosProb_def]
  have hw1 := W.preempHierPosWait_eq_closed hS hlam hρ (i := 1) (by rw [hp1_val]; norm_num)
  dsimp only at hw1
  rw [hH1, hL1] at hw1
  have hpos_j : ∀ j : Fin 2, 0 < W.groupProb (W.groupOf j) ∧ 0 < W.prevalence j := by
    intro j
    have h := exp2_pos_params (lvoRocCurve u) (1 - u) fdaSdhSens fdaSdhSpec
      hseL hspL fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc j
    rwa [hW] at h
  obtain ⟨hg1, hπ1⟩ := hpos_j 1
  refine ⟨hp0_val, hp1_val, hp0_nn, hall_eq, hall_pos, hall_lt1, hpos_j, ?_, ?_⟩
  · rw [TriageWorkflow.preempPrioWaitDiff_def, TriageWorkflow.preempPrioDiseasedWait_def,
      W.diseasedMeanWait_sub_const _ _ _ hg1 hπ1, Fin.sum_univ_two, hc10, hc11, hc1n, mul_zero,
      zero_add, hprio_pos, hprio_neg, TriageWorkflow.preempHierNegWait_def,
      preempModel1PosWait_def, hfifo]
    ring
  · rw [TriageWorkflow.preempHierWaitDiff_def, TriageWorkflow.preempHierDiseasedWait_def,
      W.diseasedMeanWait_sub_const _ _ _ hg1 hπ1, Fin.sum_univ_two, hc10, hc11, hc1n, mul_zero,
      zero_add, hw1, TriageWorkflow.preempHierNegWait_def, preempModel1PosWait_def, hfifo]
    ring

private lemma exp2_lvoRoc_sdh_mono {lam : ℝ} (hlam : 0 < lam) (hρ : lam * brainReadTime < 1) :
    StrictMonoOn (fun u ↦ (exp2LvoRoc u).preempPrioWaitDiff (fun _ ↦ brainReadTime)
        (fun _ ↦ brainReadTime) lam 1) (Set.Icc 0 1) ∧
      StrictMonoOn (fun u ↦ (exp2LvoRoc u).preempHierWaitDiff brainReadTime lam 1)
        (Set.Icc 0 1) ∧
      StrictMonoOn (fun u ↦ (exp2LvoRoc u).nonPreempPrioWaitDiff (fun _ ↦ brainReadTime)
        (fun _ ↦ brainReadTime) lam 1) (Set.Icc 0 1) ∧
      StrictMonoOn (fun u ↦ (exp2LvoRoc u).nonPreempHierWaitDiff (fun _ ↦ brainReadTime)
        (fun _ ↦ brainReadTime) lam 1) (Set.Icc 0 1) := by
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hρpos : 0 < lam * brainReadTime := mul_pos hlam hS
  have hp0_strictMono : StrictMonoOn (fun u : ℝ ↦
      (3 / 10 : ℝ) * ((1 / 8) * lvoRocCurve u + (7 / 8) * u)) (Set.Icc 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    have hroc_lt : lvoRocCurve u₁ < lvoRocCurve u₂ := by
      rw [lvoRocCurve_def, lvoRocCurve_def]
      exact strictMonoOn_binormalRocCurve lvoBinormalSep hu₁ hu₂ hlt
    linarith
  have hpp1_mono : StrictMonoOn (fun u ↦ (exp2LvoRoc u).preempPrioWaitDiff
      (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 1) (Set.Icc 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    obtain ⟨hp10, -, _, hall1, -, _, -, hform1, -⟩ := exp2_lvoRoc_hw_info hlam hρ hu₁
    obtain ⟨hp20, -, -, hall2, -, hall2_lt, -, hform2, -⟩ := exp2_lvoRoc_hw_info hlam hρ hu₂
    dsimp only
    rw [hform1, hform2]
    have hp0_lt : (exp2LvoRoc u₁).triagePosProb 0 < (exp2LvoRoc u₂).triagePosProb 0 := by
      rw [hp10, hp20]; exact hp0_strictMono hu₁ hu₂ hlt
    have hall_lt : (exp2LvoRoc u₁).allPosProb < (exp2LvoRoc u₂).allPosProb := by
      rw [hall1, hall2]; linarith
    have hpos_lt := prio_const_pos_wait_strictMono hS hρpos hall_lt hall2_lt hρ
    have hneg_lt := prio_const_neg_wait_strictMono hS hρpos hρ hall_lt hall2_lt
    have hse0 : (0 : ℝ) < fdaSdhSens := by rw [fdaSdhSens_def]; norm_num
    have h1se : (0 : ℝ) < 1 - fdaSdhSens := by rw [fdaSdhSens_def]; norm_num
    nlinarith
  have hph1_mono : StrictMonoOn (fun u ↦
      (exp2LvoRoc u).preempHierWaitDiff brainReadTime lam 1) (Set.Icc 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    obtain ⟨hp10, -, _, hall1, -, _, -, -, hform1⟩ := exp2_lvoRoc_hw_info hlam hρ hu₁
    obtain ⟨hp20, -, _, hall2, -, hall2_lt, -, -, hform2⟩ := exp2_lvoRoc_hw_info hlam hρ hu₂
    dsimp only
    rw [hform1, hform2]
    have hp0_lt : (exp2LvoRoc u₁).triagePosProb 0 < (exp2LvoRoc u₂).triagePosProb 0 := by
      rw [hp10, hp20]; exact hp0_strictMono hu₁ hu₂ hlt
    have hall_lt : (exp2LvoRoc u₁).allPosProb < (exp2LvoRoc u₂).allPosProb := by
      rw [hall1, hall2]; linarith
    have hp1_le_all1 : (exp2LvoRoc u₁).triagePosProb 0 ≤ (exp2LvoRoc u₁).allPosProb := by
      rw [hall1]; linarith
    have hp2_le_all2 : (exp2LvoRoc u₂).triagePosProb 0 ≤ (exp2LvoRoc u₂).allPosProb := by
      rw [hall2]; linarith
    have h_step1 :
        brainReadTime * (1 / ((1 - (exp2LvoRoc u₁).triagePosProb 0 * (lam * brainReadTime)) *
          (1 - (exp2LvoRoc u₁).allPosProb * (lam * brainReadTime))) - 1) <
        brainReadTime * (1 / ((1 - (exp2LvoRoc u₂).triagePosProb 0 * (lam * brainReadTime)) *
          (1 - (exp2LvoRoc u₁).allPosProb * (lam * brainReadTime))) - 1) := by
      have h1b : 0 < 1 - (exp2LvoRoc u₂).triagePosProb 0 * (lam * brainReadTime) := by
        nlinarith [hp2_le_all2]
      have h1c : 0 < 1 - (exp2LvoRoc u₁).allPosProb * (lam * brainReadTime) := by
        nlinarith [(exp2_lvoRoc_hw_info hlam hρ hu₁).2.2.2.2.1]
      refine mul_lt_mul_of_pos_left ?_ hS
      have hprod : (1 - (exp2LvoRoc u₂).triagePosProb 0 * (lam * brainReadTime)) *
          (1 - (exp2LvoRoc u₁).allPosProb * (lam * brainReadTime)) <
          (1 - (exp2LvoRoc u₁).triagePosProb 0 * (lam * brainReadTime)) *
          (1 - (exp2LvoRoc u₁).allPosProb * (lam * brainReadTime)) :=
        mul_lt_mul_of_pos_right (by nlinarith) h1c
      linarith [one_div_lt_one_div_of_lt (mul_pos h1b h1c) hprod]
    have h_step2 :
        brainReadTime * (1 / ((1 - (exp2LvoRoc u₂).triagePosProb 0 * (lam * brainReadTime)) *
          (1 - (exp2LvoRoc u₁).allPosProb * (lam * brainReadTime))) - 1) <
        brainReadTime * (1 / ((1 - (exp2LvoRoc u₂).triagePosProb 0 * (lam * brainReadTime)) *
          (1 - (exp2LvoRoc u₂).allPosProb * (lam * brainReadTime))) - 1) := by
      have h1b : 0 < 1 - (exp2LvoRoc u₂).triagePosProb 0 * (lam * brainReadTime) := by
        nlinarith [hp2_le_all2]
      have h1c2 : 0 < 1 - (exp2LvoRoc u₂).allPosProb * (lam * brainReadTime) := by
        nlinarith [(exp2_lvoRoc_hw_info hlam hρ hu₂).2.2.2.2.1]
      refine mul_lt_mul_of_pos_left ?_ hS
      have hprod : (1 - (exp2LvoRoc u₂).triagePosProb 0 * (lam * brainReadTime)) *
          (1 - (exp2LvoRoc u₂).allPosProb * (lam * brainReadTime)) <
          (1 - (exp2LvoRoc u₂).triagePosProb 0 * (lam * brainReadTime)) *
          (1 - (exp2LvoRoc u₁).allPosProb * (lam * brainReadTime)) :=
        mul_lt_mul_of_pos_left (by nlinarith) h1b
      linarith [one_div_lt_one_div_of_lt (mul_pos h1b h1c2) hprod]
    have hneg_lt := hier_neg_wait_strictMono hS hρpos hρ hall_lt hall2_lt
    have hse0 : (0 : ℝ) < fdaSdhSens := by rw [fdaSdhSens_def]; norm_num
    have h1se : (0 : ℝ) < 1 - fdaSdhSens := by rw [fdaSdhSens_def]; norm_num
    nlinarith [h_step1.trans h_step2]
  have hnp_p1_mono : StrictMonoOn (fun u ↦ (exp2LvoRoc u).nonPreempPrioWaitDiff
      (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 1) (Set.Icc 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    have hall1_lt : (exp2LvoRoc u₁).allPosProb < 1 :=
      (exp2_lvoRoc_hw_info hlam hρ hu₁).2.2.2.2.2.1
    have hall2_lt : (exp2LvoRoc u₂).allPosProb < 1 :=
      (exp2_lvoRoc_hw_info hlam hρ hu₂).2.2.2.2.2.1
    obtain ⟨hg1, hπ1⟩ := (exp2_lvoRoc_hw_info hlam hρ hu₁).2.2.2.2.2.2.1 1
    obtain ⟨hg2, hπ2⟩ := (exp2_lvoRoc_hw_info hlam hρ hu₂).2.2.2.2.2.2.1 1
    dsimp only
    rw [(exp2LvoRoc u₁).nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS hlam hρ hall1_lt
        hg1 hπ1,
      (exp2LvoRoc u₂).nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS hlam hρ hall2_lt
        hg2 hπ2]
    exact mul_lt_mul_of_pos_left (hpp1_mono hu₁ hu₂ hlt) hρpos
  have hnp_h1_mono : StrictMonoOn (fun u ↦ (exp2LvoRoc u).nonPreempHierWaitDiff
      (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 1) (Set.Icc 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    obtain ⟨hg1, hπ1⟩ := (exp2_lvoRoc_hw_info hlam hρ hu₁).2.2.2.2.2.2.1 1
    obtain ⟨hg2, hπ2⟩ := (exp2_lvoRoc_hw_info hlam hρ hu₂).2.2.2.2.2.2.1 1
    dsimp only
    rw [(exp2LvoRoc u₁).nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg1 hπ1,
      (exp2LvoRoc u₂).nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg2 hπ2]
    exact mul_lt_mul_of_pos_left (hph1_mono hu₁ hu₂ hlt) hρpos
  exact ⟨hpp1_mono, hph1_mono, hnp_p1_mono, hnp_h1_mono⟩

private lemma exp2_lvoRoc_zero_fpr {lam : ℝ} (hlam : 0 < lam) (hρ : lam * brainReadTime < 1) :
    0 < (exp2LvoRoc 0).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 0 ∧
      (exp2LvoRoc 0).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 1 < 0 ∧
      0 < (exp2LvoRoc 0).preempHierWaitDiff brainReadTime lam 0 ∧
      (exp2LvoRoc 0).preempHierWaitDiff brainReadTime lam 1 < 0 ∧
      0 < (exp2LvoRoc 0).nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 0 ∧
      (exp2LvoRoc 0).nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 1 < 0 ∧
      0 < (exp2LvoRoc 0).nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 0 ∧
      (exp2LvoRoc 0).nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 1 < 0 := by
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hρpos : 0 < lam * brainReadTime := mul_pos hlam hS
  have h1ρ : 0 < 1 - lam * brainReadTime := by linarith
  have hroc0 : lvoRocCurve 0 = 0 := (lvoRocCurve_def 0).trans (binormalRocCurve_zero lvoBinormalSep)
  have hse0_Icc : lvoRocCurve 0 ∈ Set.Icc 0 1 :=
    lvoRocCurve_def 0 ▸ binormalRocCurve_mem_Icc lvoBinormalSep 0
  have hsp0_Icc : 1 - (0 : ℝ) ∈ Set.Icc 0 1 := Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  have h0_Icc : (0 : ℝ) ∈ Set.Icc 0 1 := Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩
  set W0 := exp2LvoRoc 0
  have hW0 : exp2Workflow (lvoRocCurve 0) (1 - 0) fdaSdhSens fdaSdhSpec
      hse0_Icc hsp0_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc = W0 := by
    dsimp only [W0]; rw [exp2LvoRoc_eq h0_Icc, exp2LvoRocWorkflow_eq]
  have hfifo0 : W0.fifoMeanWait (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam =
      brainReadTime * (lam * brainReadTime) / (1 - lam * brainReadTime) :=
    (W0.fifoMeanWait_const hS lam).2
  obtain ⟨hp0_0, hp1_0, hc00, hc01, hc0n, hc10, hc11, hc1n⟩ :=
    exp2_probs_and_routing (lvoRocCurve 0) (1 - 0) fdaSdhSens fdaSdhSpec
      hse0_Icc hsp0_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc
  rw [hW0] at hp0_0 hp1_0 hc00 hc01 hc0n hc10 hc11 hc1n
  have hp0_zero : W0.triagePosProb 0 = 0 := by rw [hp0_0, hroc0]; ring
  have hp1_val : W0.triagePosProb 1 = 347907 / 2000000 := by
    rw [hp1_0, fdaSdhSens_def, fdaSdhSpec_def]; norm_num
  have hall_eq0 : W0.allPosProb = 347907 / 2000000 := by
    rw [TriageWorkflow.allPosProb_def, Fin.sum_univ_two, hp0_zero, zero_add, hp1_val]
  have hall_pos0 : 0 < W0.allPosProb := by rw [hall_eq0]; norm_num
  have hall_lt0 : W0.allPosProb < 1 := by rw [hall_eq0]; norm_num
  have hprio_pos0 := preempPrioPosWait_const W0 hS lam hall_pos0
  have hprio_neg0 := preempPrioNegWait_const W0 hS lam hall_lt0
  have h1p1 : 0 < 1 - W0.allPosProb * (lam * brainReadTime) := by rw [hall_eq0]; nlinarith
  have hH1_0 : W0.triageSetPosProb (Finset.univ.filter (· < (1 : Fin 2))) = 0 := by
    have hf : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by ext k; fin_cases k <;> simp
    rw [W0.triageSetPosProb_eq_sum, hf, Finset.sum_singleton, hp0_zero]
  have hL1_0 : W0.triageSetPosProb (Finset.univ.filter (· ≤ (1 : Fin 2))) = W0.allPosProb := by
    have hf : Finset.univ.filter (· ≤ (1 : Fin 2)) = Finset.univ := by ext k; fin_cases k <;> simp
    rw [W0.triageSetPosProb_eq_sum, hf, ← TriageWorkflow.allPosProb_def]
  have hw1_0 := W0.preempHierPosWait_eq_closed hS hlam hρ (i := 1) (by rw [hp1_val]; norm_num)
  dsimp only at hw1_0
  rw [hH1_0, hL1_0, zero_mul, sub_zero, one_mul] at hw1_0
  obtain ⟨hg0_0, hπ0_0⟩ := exp2_pos_params (lvoRocCurve 0) (1 - 0) fdaSdhSens fdaSdhSpec
    hse0_Icc hsp0_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc 0
  obtain ⟨hg1_0, hπ1_0⟩ := exp2_pos_params (lvoRocCurve 0) (1 - 0) fdaSdhSens fdaSdhSpec
    hse0_Icc hsp0_Icc fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc 1
  rw [hW0] at hg0_0 hπ0_0 hg1_0 hπ1_0
  have halg_neg : ∀ (S p ρ : ℝ), 1 - ρ ≠ 0 → 1 - p * ρ ≠ 0 →
      (S * (p * ρ) / (1 - p * ρ) + S * ρ) / (1 - ρ) - S * ρ / (1 - ρ) =
        S * ρ * p / ((1 - p * ρ) * (1 - ρ)) := by
    intro S p ρ ha hb; field_simp [ha, hb]; ring
  have halg_sdh : ∀ (S p se ρ : ℝ), 1 - ρ ≠ 0 → 1 - p * ρ ≠ 0 →
      (S * (p * ρ) / (1 - p * ρ) - S * ρ / (1 - ρ)) * se +
        ((S * (p * ρ) / (1 - p * ρ) + S * ρ) / (1 - ρ) - S * ρ / (1 - ρ)) * (1 - se) =
        -(S * ρ * (se - p)) / ((1 - p * ρ) * (1 - ρ)) := by
    intro S p se ρ ha hb; field_simp [ha, hb]; ring
  have hpp0_0 : 0 < W0.preempPrioWaitDiff (fun _ ↦ brainReadTime)
      (fun _ ↦ brainReadTime) lam 0 := by
    rw [TriageWorkflow.preempPrioWaitDiff_def, TriageWorkflow.preempPrioDiseasedWait_def,
      W0.diseasedMeanWait_sub_const _ _ _ hg0_0 hπ0_0, Fin.sum_univ_two, hc00, hc01, hc0n, hroc0]
    simp only [mul_zero, zero_add, sub_zero, mul_one]
    rw [hprio_neg0, TriageWorkflow.preempHierNegWait_def, preempModel1PosWait_def, hfifo0,
      halg_neg brainReadTime W0.allPosProb (lam * brainReadTime) h1ρ.ne' h1p1.ne']
    exact div_pos (mul_pos (mul_pos hS hρpos) hall_pos0) (mul_pos h1p1 h1ρ)
  have hph0_0 : 0 < W0.preempHierWaitDiff brainReadTime lam 0 := by
    rw [TriageWorkflow.preempHierWaitDiff_def, TriageWorkflow.preempHierDiseasedWait_def,
      W0.diseasedMeanWait_sub_const _ _ _ hg0_0 hπ0_0, Fin.sum_univ_two, hc00, hc01, hc0n, hroc0]
    simp only [mul_zero, zero_add, sub_zero, mul_one]
    rw [TriageWorkflow.preempHierNegWait_def, preempModel1PosWait_def, hfifo0,
      halg_neg brainReadTime W0.allPosProb (lam * brainReadTime) h1ρ.ne' h1p1.ne']
    exact div_pos (mul_pos (mul_pos hS hρpos) hall_pos0) (mul_pos h1p1 h1ρ)
  have hpp1_0 : W0.preempPrioWaitDiff (fun _ ↦ brainReadTime)
      (fun _ ↦ brainReadTime) lam 1 < 0 := by
    rw [TriageWorkflow.preempPrioWaitDiff_def, TriageWorkflow.preempPrioDiseasedWait_def,
      W0.diseasedMeanWait_sub_const _ _ _ hg1_0 hπ1_0, Fin.sum_univ_two, hc10, hc11, hc1n, mul_zero,
      zero_add, hprio_pos0, hprio_neg0, TriageWorkflow.preempHierNegWait_def,
      preempModel1PosWait_def, hfifo0,
      halg_sdh brainReadTime W0.allPosProb fdaSdhSens (lam * brainReadTime) h1ρ.ne' h1p1.ne']
    refine div_neg_of_neg_of_pos ?_ (mul_pos h1p1 h1ρ)
    have hd : 0 < fdaSdhSens - W0.allPosProb := by rw [hall_eq0, fdaSdhSens_def]; norm_num
    nlinarith [mul_pos hS hρpos]
  have hph1_0 : W0.preempHierWaitDiff brainReadTime lam 1 < 0 := by
    rw [TriageWorkflow.preempHierWaitDiff_def, TriageWorkflow.preempHierDiseasedWait_def,
      W0.diseasedMeanWait_sub_const _ _ _ hg1_0 hπ1_0, Fin.sum_univ_two, hc10, hc11, hc1n, mul_zero,
      zero_add, hw1_0, TriageWorkflow.preempHierNegWait_def, preempModel1PosWait_def, hfifo0]
    have h1_frac : 1 / (1 - W0.allPosProb * (lam * brainReadTime)) - 1 =
        W0.allPosProb * (lam * brainReadTime) / (1 - W0.allPosProb * (lam * brainReadTime)) := by
      have ha : 1 - W0.allPosProb * (lam * brainReadTime) ≠ 0 := h1p1.ne'
      rw [div_sub_one ha]; ring
    rw [h1_frac, mul_div_assoc',
      halg_sdh brainReadTime W0.allPosProb fdaSdhSens (lam * brainReadTime) h1ρ.ne' h1p1.ne']
    refine div_neg_of_neg_of_pos ?_ (mul_pos h1p1 h1ρ)
    have hd : 0 < fdaSdhSens - W0.allPosProb := by rw [hall_eq0, fdaSdhSens_def]; norm_num
    nlinarith [mul_pos hS hρpos]
  refine ⟨hpp0_0, hpp1_0, hph0_0, hph1_0, ?_, ?_, ?_, ?_⟩
  · rw [W0.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS hlam hρ hall_lt0 hg0_0 hπ0_0]
    exact mul_pos hρpos hpp0_0
  · rw [W0.nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS hlam hρ hall_lt0 hg1_0 hπ1_0]
    exact mul_neg_of_pos_of_neg hρpos hpp1_0
  · rw [W0.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg0_0 hπ0_0]
    exact mul_pos hρpos hph0_0
  · rw [W0.nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg1_0 hπ1_0]
    exact mul_neg_of_pos_of_neg hρpos hph1_0

/-- Experiment 2 AI-LVO ROC trade-off and zero-FPR delay (§5.2 line 360, Fig. 8 left): when AI-SDH
operates at its default OpenFDA operating point and AI-LVO varies along its calibrated OpenFDA
binormal ROC curve $u \in [0, 1]$, (1) SDH wait-time savings strictly diminish as AI-LVO FPR
increases ($\Delta W_{\mathrm{SDH}}$ is strictly increasing on `[0, 1]` under all four regimes
and every arrival rate $\lambda > 0$ with $30 \lambda < 1$); and (2) at $u = 0$ ($\mathrm{FPR} = 0$,
$\mathrm{Se}_{\mathrm{LVO}} = 0$), LVO suffers strict net wait-time delay
($\Delta W_{\mathrm{LVO}} > 0$) while SDH achieves strict wait-time savings
($\Delta W_{\mathrm{SDH}} < 0$) across all four regimes. -/
theorem exp2_lvo_roc_sdh_savings_diminish_and_zero_fpr_lvo_delayed
    {lam : ℝ} (hlam : 0 < lam) (hρ : lam * brainReadTime < 1) :
    StrictMonoOn (fun u ↦ (exp2LvoRoc u).preempPrioWaitDiff (fun _ ↦ brainReadTime)
        (fun _ ↦ brainReadTime) lam 1) (Set.Icc 0 1) ∧
      StrictMonoOn (fun u ↦ (exp2LvoRoc u).preempHierWaitDiff brainReadTime lam 1)
        (Set.Icc 0 1) ∧
      StrictMonoOn (fun u ↦ (exp2LvoRoc u).nonPreempPrioWaitDiff (fun _ ↦ brainReadTime)
        (fun _ ↦ brainReadTime) lam 1) (Set.Icc 0 1) ∧
      StrictMonoOn (fun u ↦ (exp2LvoRoc u).nonPreempHierWaitDiff (fun _ ↦ brainReadTime)
        (fun _ ↦ brainReadTime) lam 1) (Set.Icc 0 1) ∧
      0 < (exp2LvoRoc 0).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 0 ∧
      (exp2LvoRoc 0).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 1 < 0 ∧
      0 < (exp2LvoRoc 0).preempHierWaitDiff brainReadTime lam 0 ∧
      (exp2LvoRoc 0).preempHierWaitDiff brainReadTime lam 1 < 0 ∧
      0 < (exp2LvoRoc 0).nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 0 ∧
      (exp2LvoRoc 0).nonPreempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 1 < 0 ∧
      0 < (exp2LvoRoc 0).nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 0 ∧
      (exp2LvoRoc 0).nonPreempHierWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        lam 1 < 0 := by
  obtain ⟨hm1, hm2, hm3, hm4⟩ := exp2_lvoRoc_sdh_mono hlam hρ
  obtain ⟨hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8⟩ := exp2_lvoRoc_zero_fpr hlam hρ
  exact ⟨hm1, hm2, hm3, hm4, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8⟩

/-- Experiment 2 zero-FPR LVO delay corollary (§5.2 line 360) stated directly on `exp2Workflow`. -/
theorem exp2_zero_fpr_lvo_delayed {lam : ℝ} (hlam : 0 < lam) (hρ : lam * brainReadTime < 1) :
    let W := exp2Workflow (lvoRocCurve 0) 1 fdaSdhSens fdaSdhSpec
      (lvoRocCurve_def 0 ▸ binormalRocCurve_mem_Icc lvoBinormalSep 0) ⟨zero_le_one, le_rfl⟩
      fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc
    0 < W.preempHierWaitDiff brainReadTime lam 0 ∧
      W.preempHierWaitDiff brainReadTime lam 1 < 0 := by
  dsimp only
  have h0_Icc : (0 : ℝ) ∈ Set.Icc 0 1 := Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩
  have heq : exp2LvoRoc 0 = exp2Workflow (lvoRocCurve 0) 1 fdaSdhSens fdaSdhSpec
      (lvoRocCurve_def 0 ▸ binormalRocCurve_mem_Icc lvoBinormalSep 0) ⟨zero_le_one, le_rfl⟩
      fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc := by
    rw [exp2LvoRoc_eq h0_Icc, exp2LvoRocWorkflow_eq]
    simp only [sub_zero]
  rw [← heq]
  have h := exp2_lvo_roc_sdh_savings_diminish_and_zero_fpr_lvo_delayed hlam hρ
  exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

end Papers.arxiv_2510_27104
