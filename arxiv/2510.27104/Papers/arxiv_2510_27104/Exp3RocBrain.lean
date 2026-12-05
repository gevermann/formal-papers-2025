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
public import Papers.arxiv_2510_27104.Exp3Brain

/-!
# Experiment 3 ROC Curve Trade-Offs and Non-Monotonicity (§5.3)

Formalization under standard Lean axioms of the binormal ROC curve analysis in Experiment 3
(§5.3 lines 374–378, Fig. 9) of Michelle Mastrianni, Rucha Deshpande, Frank W. Samuelson, and Yee
Lam Elim Thompson, *A Quantitative Framework to Predict Wait-Time Impacts Due to AI-Triage Devices
in a Multi-AI, Multi-Disease Workflow* (`arXiv:2510.27104v1`).

## Main declarations

- `exp3_sah_sign_flip_and_zero_crossing`: sign reversal of $\Delta W_{\mathrm{SAH}}$ along the
  continuous OpenFDA AI-SDH binormal ROC curve at $\rho = 0.8$ and Intermediate Value Theorem
  existence of interior zero-crossing operating points $u^* \in (1 - \mathrm{fdaSdhSpec}, 1)$ for
  both priority and hierarchical protocols (§5.3 lines 374–378, Fig. 9 right).
- `exp3_lvo_roc_sdh_sah_mono`: along the AI-LVO binormal ROC curve at default AI-SDH, both
  $\Delta W_{\mathrm{SDH}}$ and $\Delta W_{\mathrm{SAH}}$ are strictly increasing in $u \in [0, 1]$
  across all four regimes (diminishing SDH savings and increasing SAH delay, §5.3 line 377,
  Fig. 9 left).
- `exp3_sdh_roc_nonmonotone_endpoints`: along the AI-SDH binormal ROC curve at default AI-LVO and
  $\rho = 0.8$, SDH switches from delay at $u = 0$ to non-monotone savings
  ($\Delta W_{\mathrm{SDH}}(u_0) < \Delta W_{\mathrm{SDH}}(1) < 0$) while untriaged SAH goes from
  delay at $u = 0$ to even greater delay at $u_0$ before reversing to savings at $u = 1$ (§5.3
  line 377, Fig. 9 right).

## Source correspondence

Anchored to `main.tex` (`arXiv:2510.27104v1`):
- §5.3 (`\label{fig:Exp3_AI}`, lines 368–378, Fig. 9): SAH delay-to-savings sign flip along
  AI-SDH ROC, monotonicity of SDH and SAH wait-time differences along AI-LVO ROC, and non-monotone
  SDH/SAH trade-off along AI-SDH ROC.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2510_27104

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

private lemma sah_prio_alg (S pall u ρ : ℝ) (h1ρ : 1 - ρ ≠ 0) (h1pall : 1 - pall * ρ ≠ 0) :
    (S * (pall * ρ) / (1 - pall * ρ) - S * ρ / (1 - ρ)) * u +
      ((S * (pall * ρ) / (1 - pall * ρ) + S * ρ) / (1 - ρ) - S * ρ / (1 - ρ)) * (1 - u) =
      -(S * ρ * (u - pall)) / ((1 - pall * ρ) * (1 - ρ)) := by
  field_simp [h1ρ, h1pall]; ring

private lemma sah_hier_alg (S p₀ pall u ρ : ℝ) (h1ρ : 1 - ρ ≠ 0)
    (h1p0 : 1 - p₀ * ρ ≠ 0) (h1pall' : 1 - ρ * pall ≠ 0) :
    (S * (1 / ((1 - p₀ * ρ) * (1 - pall * ρ)) - 1) - S * ρ / (1 - ρ)) * u +
      ((S * (pall * ρ) / (1 - pall * ρ) + S * ρ) / (1 - ρ) - S * ρ / (1 - ρ)) * (1 - u) =
      S * ρ * (pall + u * (p₀ - 1) - p₀ * pall * ρ) /
        ((1 - p₀ * ρ) * (1 - pall * ρ) * (1 - ρ)) := by
  field_simp [h1ρ, h1p0, h1pall']; ring

/-! ### 1. AI-SDH ROC sign reversal and IVT zero-crossing (§5.3 lines 374–378) -/

/-- Experiment 3 SAH delay-to-savings sign flip and interior zero-crossing theorem (§5.3 lines
374–378, Fig. 9 right): along the continuous OpenFDA AI-SDH binormal ROC curve at $\rho = 0.8$
(`defaultArrivalRate`), untriaged SAH (`1`) experiences strict wait-time delay at the default FDA
operating point $u_0 = 1 - \mathrm{fdaSdhSpec}$, flips to strict wait-time savings at high false
positive rate ($u = 1$), and admits interior operating points
$u_{\mathrm{Prio}}^*, u_{\mathrm{Hier}}^* \in (1 - \mathrm{fdaSdhSpec}, 1)$ where SAH wait-time
difference equals zero under priority and hierarchical protocols respectively. -/
theorem exp3_sah_sign_flip_and_zero_crossing :
    let u₀ := 1 - fdaSdhSpec
    have hu₀ : u₀ ∈ Set.Icc 0 1 :=
      ⟨sub_nonneg.mpr fdaSdhSpec_mem_Icc.2, sub_le_self 1 fdaSdhSpec_mem_Icc.1⟩
    0 < (exp3SdhRocWorkflow u₀ hu₀).preempPrioWaitDiff (fun _ ↦ brainReadTime)
        (fun _ ↦ brainReadTime) defaultArrivalRate 1 ∧
      0 < (exp3SdhRocWorkflow u₀ hu₀).preempHierWaitDiff brainReadTime defaultArrivalRate 1 ∧
      (exp3SdhRocWorkflow 1 ⟨zero_le_one, le_rfl⟩).preempPrioWaitDiff (fun _ ↦ brainReadTime)
        (fun _ ↦ brainReadTime) defaultArrivalRate 1 < 0 ∧
      (exp3SdhRocWorkflow 1 ⟨zero_le_one, le_rfl⟩).preempHierWaitDiff brainReadTime
        defaultArrivalRate 1 < 0 ∧
      (∃ uP : ℝ, ∃ huP : uP ∈ Set.Ioo u₀ 1,
        (exp3SdhRocWorkflow uP ⟨hu₀.1.trans huP.1.le, huP.2.le⟩).preempPrioWaitDiff
          (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) defaultArrivalRate 1 = 0) ∧
      (∃ uH : ℝ, ∃ huH : uH ∈ Set.Ioo u₀ 1,
        (exp3SdhRocWorkflow uH ⟨hu₀.1.trans huH.1.le, huH.2.le⟩).preempHierWaitDiff
          brainReadTime defaultArrivalRate 1 = 0) := by
  dsimp only
  set u₀ : ℝ := 1 - fdaSdhSpec
  have hu₀_Icc : u₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr fdaSdhSpec_mem_Icc.2, sub_le_self 1 fdaSdhSpec_mem_Icc.1⟩
  have hu₀_pos : 0 < u₀ := by dsimp [u₀]; rw [fdaSdhSpec_def]; norm_num
  have hu₀_lt1 : u₀ < 1 := by dsimp [u₀]; rw [fdaSdhSpec_def]; norm_num
  have hlam : (0 : ℝ) < defaultArrivalRate := by rw [defaultArrivalRate_def]; norm_num
  have hρ_eq : defaultArrivalRate * brainReadTime = 4 / 5 := by
    rw [defaultArrivalRate_def, brainReadTime_def]; norm_num
  have hρ : defaultArrivalRate * brainReadTime < 1 := by linarith
  have hcal : sdhRocCurve u₀ = fdaSdhSens := fda_binormal_calibration.2.2.2.1
  have hsub_u₀ : 1 - u₀ = fdaSdhSpec := by ring
  have hW_u₀ : exp3SdhRocWorkflow u₀ hu₀_Icc = exp3DefaultWorkflow := by
    rw [exp3SdhRocWorkflow_eq, exp3DefaultWorkflow_eq]
    simp only [hcal, hsub_u₀]
  obtain ⟨-, hp_def, -, -, hh_def, -⟩ := exp3_default_tradeoff hlam hρ
  have hp_u₀ : 0 < (exp3SdhRocWorkflow u₀ hu₀_Icc).preempPrioWaitDiff (fun _ ↦ brainReadTime)
      (fun _ ↦ brainReadTime) defaultArrivalRate 1 := by rwa [hW_u₀]
  have hh_u₀ : 0 < (exp3SdhRocWorkflow u₀ hu₀_Icc).preempHierWaitDiff brainReadTime
      defaultArrivalRate 1 := by rwa [hW_u₀]
  let pallFun : ℝ → ℝ := fun u ↦
    228525 / 4000000 + (7 / 10) * ((21 / 100) * sdhRocCurve u + (79 / 100) * u)
  let prioFun : ℝ → ℝ := fun u ↦
    -(brainReadTime * (4 / 5) * (u - pallFun u)) / ((1 - pallFun u * (4 / 5)) * (1 - 4 / 5))
  let hierFun : ℝ → ℝ := fun u ↦
    brainReadTime * (4 / 5) *
      (pallFun u + u * (228525 / 4000000 - 1) - (228525 / 4000000) * pallFun u * (4 / 5)) /
      ((1 - (228525 / 4000000) * (4 / 5)) * (1 - pallFun u * (4 / 5)) * (1 - 4 / 5))
  have hpall_lt1 : ∀ u ≤ (1 : ℝ), pallFun u < 1 := by
    intro u hu1
    have hroc_le : sdhRocCurve u ≤ 1 :=
      (sdhRocCurve_def u).trans_le (binormalRocCurve_mem_Icc sdhBinormalSep u).2
    dsimp only [pallFun]
    linarith
  have heq_on : ∀ u (hu_mem : u ∈ Set.Icc u₀ 1),
      let hu : u ∈ Set.Icc 0 1 := ⟨hu₀_Icc.1.trans hu_mem.1, hu_mem.2⟩
      (exp3SdhRocWorkflow u hu).preempPrioWaitDiff (fun _ ↦ brainReadTime)
          (fun _ ↦ brainReadTime) defaultArrivalRate 1 = prioFun u ∧
        (exp3SdhRocWorkflow u hu).preempHierWaitDiff brainReadTime defaultArrivalRate 1 =
          hierFun u := by
    intro u hu_mem
    dsimp only
    have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu₀_Icc.1.trans hu_mem.1, hu_mem.2⟩
    have hseS : sdhRocCurve u ∈ Set.Icc 0 1 :=
      sdhRocCurve_def u ▸ binormalRocCurve_mem_Icc sdhBinormalSep u
    have hspS : 1 - u ∈ Set.Icc 0 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    obtain ⟨hp0, hp1, hp2, -⟩ :=
      exp3_sah_cond_routing fdaLvoSens fdaLvoSpec (sdhRocCurve u) (1 - u)
        fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc hseS hspS
    set W := exp3SdhRocWorkflow u hu
    have hW : exp3Workflow fdaLvoSens fdaLvoSpec (sdhRocCurve u) (1 - u)
        fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc hseS hspS = W := (exp3SdhRocWorkflow_eq u hu).symm
    rw [hW] at hp0 hp1 hp2
    have hp0_val : W.triagePosProb 0 = 228525 / 4000000 := by
      rw [hp0, fdaLvoSens_def, fdaLvoSpec_def]; norm_num
    have hp2_eq : W.triagePosProb 2 = (7 / 10) * ((21 / 100) * sdhRocCurve u + (79 / 100) * u) := by
      rw [hp2]; ring
    have hp2_pos : 0 < W.triagePosProb 2 := by
      rw [hp2_eq]; linarith [hseS.1, hu_mem.1, hu₀_pos]
    have hall_eq : W.allPosProb = pallFun u := by
      rw [TriageWorkflow.allPosProb_def, Fin.sum_univ_three, hp0_val, hp1, hp2_eq, add_zero]
    have hall_lt1 : W.allPosProb < 1 := hall_eq ▸ hpall_lt1 u hu.2
    obtain ⟨hs_p, hs_h⟩ :=
      exp3_sah_waitDiff_formulas fdaLvoSens fdaLvoSpec (sdhRocCurve u) (1 - u)
        fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc hseS hspS
        (by rwa [hW]) (by rwa [hW]) hlam hρ
    rw [hW] at hs_p hs_h
    have h1u : 1 - (1 - u) = u := by ring
    rw [hs_p, hs_h, hp0_val, hall_eq, hρ_eq, h1u]
    exact ⟨rfl, rfl⟩
  have hroc1 : sdhRocCurve 1 = 1 :=
    (sdhRocCurve_def 1).trans (binormalRocCurve_one sdhBinormalSep)
  have hpall1 : pallFun 1 = 3028525 / 4000000 := by
    dsimp only [pallFun]; rw [hroc1]; norm_num
  have hp_1 : (exp3SdhRocWorkflow 1 ⟨zero_le_one, le_rfl⟩).preempPrioWaitDiff
      (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) defaultArrivalRate 1 < 0 := by
    rw [(heq_on 1 ⟨hu₀_lt1.le, le_rfl⟩).1]
    dsimp only [prioFun]
    rw [hpall1, brainReadTime_def]; norm_num
  have hh_1 : (exp3SdhRocWorkflow 1 ⟨zero_le_one, le_rfl⟩).preempHierWaitDiff
      brainReadTime defaultArrivalRate 1 < 0 := by
    rw [(heq_on 1 ⟨hu₀_lt1.le, le_rfl⟩).2]
    dsimp only [hierFun]
    rw [hpall1, brainReadTime_def]; norm_num
  have hcont_roc : Continuous sdhRocCurve := by
    rw [funext sdhRocCurve_def]
    exact continuous_binormalRocCurve sdhBinormalSep
  have hcont_pall : Continuous pallFun := by
    dsimp only [pallFun]; fun_prop
  have hden_p : ∀ u ∈ Set.Icc u₀ 1, (1 - pallFun u * (4 / 5)) * (1 - 4 / 5) ≠ 0 := by
    intro u hu; have := hpall_lt1 u hu.2; nlinarith
  have hden_h : ∀ u ∈ Set.Icc u₀ 1,
      (1 - (228525 / 4000000 : ℝ) * (4 / 5)) * (1 - pallFun u * (4 / 5)) * (1 - 4 / 5) ≠ 0 := by
    intro u hu; have := hpall_lt1 u hu.2; nlinarith
  have hcont_prio : ContinuousOn prioFun (Set.Icc u₀ 1) := by
    refine ContinuousOn.div ?_ ?_ hden_p
    · exact (continuous_const.mul (continuous_id.sub hcont_pall)).neg.continuousOn
    · exact ((continuous_const.sub (hcont_pall.mul continuous_const)).mul
        continuous_const).continuousOn
  have hcont_hier : ContinuousOn hierFun (Set.Icc u₀ 1) := by
    refine ContinuousOn.div ?_ ?_ hden_h
    · exact (continuous_const.mul ((hcont_pall.add (continuous_id.mul continuous_const)).sub
        ((continuous_const.mul hcont_pall).mul continuous_const))).continuousOn
    · exact ((continuous_const.mul (continuous_const.sub (hcont_pall.mul continuous_const))).mul
        continuous_const).continuousOn
  have hprio_u₀ : 0 < prioFun u₀ := by rwa [← (heq_on u₀ ⟨le_rfl, hu₀_lt1.le⟩).1]
  have hprio_1 : prioFun 1 < 0 := by rwa [← (heq_on 1 ⟨hu₀_lt1.le, le_rfl⟩).1]
  have hhier_u₀ : 0 < hierFun u₀ := by rwa [← (heq_on u₀ ⟨le_rfl, hu₀_lt1.le⟩).2]
  have hhier_1 : hierFun 1 < 0 := by rwa [← (heq_on 1 ⟨hu₀_lt1.le, le_rfl⟩).2]
  obtain ⟨uP, huP, hzeroP⟩ :=
    intermediate_value_Ioo' hu₀_lt1.le hcont_prio ⟨hprio_1, hprio_u₀⟩
  obtain ⟨uH, huH, hzeroH⟩ :=
    intermediate_value_Ioo' hu₀_lt1.le hcont_hier ⟨hhier_1, hhier_u₀⟩
  refine ⟨hp_u₀, hh_u₀, hp_1, hh_1, ⟨uP, huP, ?_⟩, ⟨uH, huH, ?_⟩⟩
  · rw [(heq_on uP ⟨huP.1.le, huP.2.le⟩).1, hzeroP]
  · rw [(heq_on uH ⟨huH.1.le, huH.2.le⟩).2, hzeroH]

/-! ### 2. AI-LVO ROC monotonicity & AI-SDH ROC non-monotonicity (§5.3 line 377, Fig. 9) -/

private lemma exp3_lvoRoc_hw_info {lam : ℝ} (hlam : 0 < lam) (hρ : lam * brainReadTime < 1)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let W := exp3LvoRoc u
    W.triagePosProb 0 = (3 / 10) * ((1 / 8) * lvoRocCurve u + (7 / 8) * u) ∧
      W.triagePosProb 1 = 0 ∧
      W.triagePosProb 2 = 347907 / 2000000 ∧
      W.allPosProb = W.triagePosProb 0 + 347907 / 2000000 ∧
      0 < W.allPosProb ∧ W.allPosProb < 1 ∧
      W.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 2 =
        fdaSdhSens * (brainReadTime * (W.allPosProb * (lam * brainReadTime)) /
          (1 - W.allPosProb * (lam * brainReadTime))) +
          (1 - fdaSdhSens) * ((brainReadTime * (W.allPosProb * (lam * brainReadTime)) /
            (1 - W.allPosProb * (lam * brainReadTime)) +
            brainReadTime * (lam * brainReadTime)) / (1 - lam * brainReadTime)) -
          brainReadTime * (lam * brainReadTime) / (1 - lam * brainReadTime) ∧
      W.preempHierWaitDiff brainReadTime lam 2 =
        fdaSdhSens * (brainReadTime * (1 / ((1 - W.triagePosProb 0 * (lam * brainReadTime)) *
          (1 - W.allPosProb * (lam * brainReadTime))) - 1)) +
          (1 - fdaSdhSens) * ((brainReadTime * (W.allPosProb * (lam * brainReadTime)) /
            (1 - W.allPosProb * (lam * brainReadTime)) +
            brainReadTime * (lam * brainReadTime)) / (1 - lam * brainReadTime)) -
          brainReadTime * (lam * brainReadTime) / (1 - lam * brainReadTime) ∧
      W.preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime) lam 1 =
        (1 - fdaSdhSpec) * (brainReadTime * (W.allPosProb * (lam * brainReadTime)) /
          (1 - W.allPosProb * (lam * brainReadTime))) +
          fdaSdhSpec * ((brainReadTime * (W.allPosProb * (lam * brainReadTime)) /
            (1 - W.allPosProb * (lam * brainReadTime)) +
            brainReadTime * (lam * brainReadTime)) / (1 - lam * brainReadTime)) -
          brainReadTime * (lam * brainReadTime) / (1 - lam * brainReadTime) ∧
      W.preempHierWaitDiff brainReadTime lam 1 =
        (1 - fdaSdhSpec) *
            (brainReadTime * (1 / ((1 - W.triagePosProb 0 * (lam * brainReadTime)) *
              (1 - W.allPosProb * (lam * brainReadTime))) - 1)) +
          fdaSdhSpec * ((brainReadTime * (W.allPosProb * (lam * brainReadTime)) /
            (1 - W.allPosProb * (lam * brainReadTime)) +
            brainReadTime * (lam * brainReadTime)) / (1 - lam * brainReadTime)) -
          brainReadTime * (lam * brainReadTime) / (1 - lam * brainReadTime) := by
  dsimp only
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hfifo : (exp3LvoRoc u).fifoMeanWait (fun _ ↦ brainReadTime)
      (fun _ ↦ brainReadTime) lam =
      brainReadTime * (lam * brainReadTime) / (1 - lam * brainReadTime) :=
    ((exp3LvoRoc u).fifoMeanWait_const hS lam).2
  have hseL : lvoRocCurve u ∈ Set.Icc 0 1 :=
    lvoRocCurve_def u ▸ binormalRocCurve_mem_Icc lvoBinormalSep u
  have hspL : 1 - u ∈ Set.Icc 0 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  set W := exp3LvoRoc u
  have hW : exp3Workflow (lvoRocCurve u) (1 - u) fdaSdhSens fdaSdhSpec
      hseL hspL fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc = W := by
    dsimp only [W]; rw [exp3LvoRoc_eq hu, exp3LvoRocWorkflow_eq]
  obtain ⟨hp0_eq, hp1_eq, hp2_eq, hc10, hc11, hc12, hc1n⟩ :=
    exp3_sah_cond_routing (lvoRocCurve u) (1 - u) fdaSdhSens fdaSdhSpec
      hseL hspL fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc
  obtain ⟨-, -, -, -, hc20, hc21, hc22, hc2n⟩ :=
    exp3_lvo_sdh_routing (lvoRocCurve u) (1 - u) fdaSdhSens fdaSdhSpec
      hseL hspL fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc
  rw [hW] at hp0_eq hp1_eq hp2_eq hc10 hc11 hc12 hc1n hc20 hc21 hc22 hc2n
  have hp0_val : W.triagePosProb 0 = (3 / 10) * ((1 / 8) * lvoRocCurve u + (7 / 8) * u) := by
    rw [hp0_eq]; ring
  have hp2_val : W.triagePosProb 2 = 347907 / 2000000 := by
    rw [hp2_eq, fdaSdhSens_def, fdaSdhSpec_def]; norm_num
  have hall_eq : W.allPosProb = W.triagePosProb 0 + 347907 / 2000000 := by
    rw [TriageWorkflow.allPosProb_def, Fin.sum_univ_three, hp1_eq, hp2_val, add_zero]
  have hall_pos : 0 < W.allPosProb := by
    rw [hall_eq]; linarith [W.triagePosProb_nonneg 0]
  have hp0_le310 : W.triagePosProb 0 ≤ 3 / 10 := by rw [hp0_val]; linarith [hseL.2, hu.2]
  have hall_lt1 : W.allPosProb < 1 := by rw [hall_eq]; linarith
  have hprio_pos := preempPrioPosWait_const W hS lam hall_pos
  have hprio_neg := preempPrioNegWait_const W hS lam hall_lt1
  have hH2 : W.triageSetPosProb (Finset.univ.filter (· < (2 : Fin 3))) = W.triagePosProb 0 := by
    have hf : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by ext k; fin_cases k <;> simp
    rw [W.triageSetPosProb_eq_sum, hf, Finset.sum_pair (by decide), hp1_eq, add_zero]
  have hL2 : W.triageSetPosProb (Finset.univ.filter (· ≤ (2 : Fin 3))) = W.allPosProb := by
    have hf : Finset.univ.filter (· ≤ (2 : Fin 3)) = Finset.univ := by ext k; fin_cases k <;> simp
    rw [W.triageSetPosProb_eq_sum, hf, ← TriageWorkflow.allPosProb_def]
  have hw2 := W.preempHierPosWait_eq_closed hS hlam hρ (i := 2) (by rw [hp2_val]; norm_num)
  dsimp only at hw2
  rw [hH2, hL2] at hw2
  obtain ⟨hg1, hπ1⟩ := exp3_pos_params (lvoRocCurve u) (1 - u) fdaSdhSens fdaSdhSpec
    hseL hspL fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc 1
  obtain ⟨hg2, hπ2⟩ := exp3_pos_params (lvoRocCurve u) (1 - u) fdaSdhSens fdaSdhSpec
    hseL hspL fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc 2
  rw [hW] at hg1 hπ1 hg2 hπ2
  refine ⟨hp0_val, hp1_eq, hp2_val, hall_eq, hall_pos, hall_lt1, ?_, ?_, ?_, ?_⟩
  · rw [TriageWorkflow.preempPrioWaitDiff_def, TriageWorkflow.preempPrioDiseasedWait_def,
      W.diseasedMeanWait_sub_const _ _ _ hg2 hπ2, Fin.sum_univ_three, hc20, hc21, hc22, hc2n]
    simp only [mul_zero, zero_add]
    rw [hprio_pos, hprio_neg, TriageWorkflow.preempHierNegWait_def, preempModel1PosWait_def, hfifo]
    ring
  · rw [TriageWorkflow.preempHierWaitDiff_def, TriageWorkflow.preempHierDiseasedWait_def,
      W.diseasedMeanWait_sub_const _ _ _ hg2 hπ2, Fin.sum_univ_three, hc20, hc21, hc22, hc2n]
    simp only [mul_zero, zero_add]
    rw [hw2, TriageWorkflow.preempHierNegWait_def, preempModel1PosWait_def, hfifo]
    ring
  · rw [TriageWorkflow.preempPrioWaitDiff_def, TriageWorkflow.preempPrioDiseasedWait_def,
      W.diseasedMeanWait_sub_const _ _ _ hg1 hπ1, Fin.sum_univ_three, hc10, hc11, hc12, hc1n]
    simp only [mul_zero, zero_add]
    rw [hprio_pos, hprio_neg, TriageWorkflow.preempHierNegWait_def, preempModel1PosWait_def, hfifo]
    ring
  · rw [TriageWorkflow.preempHierWaitDiff_def, TriageWorkflow.preempHierDiseasedWait_def,
      W.diseasedMeanWait_sub_const _ _ _ hg1 hπ1, Fin.sum_univ_three, hc10, hc11, hc12, hc1n]
    simp only [mul_zero, zero_add]
    rw [hw2, TriageWorkflow.preempHierNegWait_def, preempModel1PosWait_def, hfifo]
    ring

private lemma exp3_lvoRoc_hp_mono {lam : ℝ} (hlam : 0 < lam) (hρ : lam * brainReadTime < 1)
    {w1 w2 : ℝ} (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hsum : 0 < w1 + w2) :
    StrictMonoOn (fun u ↦
      w1 * (brainReadTime * ((exp3LvoRoc u).allPosProb * (lam * brainReadTime)) /
        (1 - (exp3LvoRoc u).allPosProb * (lam * brainReadTime))) +
      w2 * ((brainReadTime * ((exp3LvoRoc u).allPosProb * (lam * brainReadTime)) /
        (1 - (exp3LvoRoc u).allPosProb * (lam * brainReadTime)) +
        brainReadTime * (lam * brainReadTime)) / (1 - lam * brainReadTime)) -
      brainReadTime * (lam * brainReadTime) / (1 - lam * brainReadTime)) (Set.Icc 0 1) := by
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hρpos : 0 < lam * brainReadTime := mul_pos hlam hS
  have hp0_strictMono : StrictMonoOn (fun u : ℝ ↦
      (3 / 10 : ℝ) * ((1 / 8) * lvoRocCurve u + (7 / 8) * u)) (Set.Icc 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    have hroc_lt : lvoRocCurve u₁ < lvoRocCurve u₂ := by
      rw [lvoRocCurve_def, lvoRocCurve_def]
      exact strictMonoOn_binormalRocCurve lvoBinormalSep hu₁ hu₂ hlt
    linarith
  intro u₁ hu₁ u₂ hu₂ hlt
  obtain ⟨hp10, -, -, hall1, -, -, -⟩ := exp3_lvoRoc_hw_info hlam hρ hu₁
  obtain ⟨hp20, -, -, hall2, -, hall2_lt, -⟩ := exp3_lvoRoc_hw_info hlam hρ hu₂
  have hp0_lt : (exp3LvoRoc u₁).triagePosProb 0 < (exp3LvoRoc u₂).triagePosProb 0 := by
    rw [hp10, hp20]; exact hp0_strictMono hu₁ hu₂ hlt
  have hall_lt : (exp3LvoRoc u₁).allPosProb < (exp3LvoRoc u₂).allPosProb := by
    rw [hall1, hall2]; linarith
  have hpos_lt := prio_const_pos_wait_strictMono hS hρpos hall_lt hall2_lt hρ
  have hneg_lt := prio_const_neg_wait_strictMono hS hρpos hρ hall_lt hall2_lt
  dsimp only
  rcases eq_or_lt_of_le hw1 with h10 | h1p
  · subst h10; have h2p : 0 < w2 := by linarith
    nlinarith
  · have hc1 : w1 * (brainReadTime * ((exp3LvoRoc u₁).allPosProb * (lam * brainReadTime)) /
        (1 - (exp3LvoRoc u₁).allPosProb * (lam * brainReadTime))) <
        w1 * (brainReadTime * ((exp3LvoRoc u₂).allPosProb * (lam * brainReadTime)) /
          (1 - (exp3LvoRoc u₂).allPosProb * (lam * brainReadTime))) :=
      mul_lt_mul_of_pos_left hpos_lt h1p
    have hc2 : w2 * ((brainReadTime * ((exp3LvoRoc u₁).allPosProb * (lam * brainReadTime)) /
        (1 - (exp3LvoRoc u₁).allPosProb * (lam * brainReadTime)) +
        brainReadTime * (lam * brainReadTime)) / (1 - lam * brainReadTime)) ≤
        w2 * ((brainReadTime * ((exp3LvoRoc u₂).allPosProb * (lam * brainReadTime)) /
          (1 - (exp3LvoRoc u₂).allPosProb * (lam * brainReadTime)) +
          brainReadTime * (lam * brainReadTime)) / (1 - lam * brainReadTime)) :=
      mul_le_mul_of_nonneg_left hneg_lt.le hw2
    linarith

private lemma exp3_lvoRoc_hh_mono {lam : ℝ} (hlam : 0 < lam) (hρ : lam * brainReadTime < 1)
    {w1 w2 : ℝ} (hw1 : 0 < w1) (hw2 : 0 ≤ w2) :
    StrictMonoOn (fun u ↦
      w1 * (brainReadTime * (1 / ((1 - (exp3LvoRoc u).triagePosProb 0 * (lam * brainReadTime)) *
        (1 - (exp3LvoRoc u).allPosProb * (lam * brainReadTime))) - 1)) +
      w2 * ((brainReadTime * ((exp3LvoRoc u).allPosProb * (lam * brainReadTime)) /
        (1 - (exp3LvoRoc u).allPosProb * (lam * brainReadTime)) +
        brainReadTime * (lam * brainReadTime)) / (1 - lam * brainReadTime)) -
      brainReadTime * (lam * brainReadTime) / (1 - lam * brainReadTime)) (Set.Icc 0 1) := by
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hρpos : 0 < lam * brainReadTime := mul_pos hlam hS
  have hp0_strictMono : StrictMonoOn (fun u : ℝ ↦
      (3 / 10 : ℝ) * ((1 / 8) * lvoRocCurve u + (7 / 8) * u)) (Set.Icc 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    have hroc_lt : lvoRocCurve u₁ < lvoRocCurve u₂ := by
      rw [lvoRocCurve_def, lvoRocCurve_def]
      exact strictMonoOn_binormalRocCurve lvoBinormalSep hu₁ hu₂ hlt
    linarith
  intro u₁ hu₁ u₂ hu₂ hlt
  obtain ⟨hp10, -, -, hall1, -, -, -⟩ := exp3_lvoRoc_hw_info hlam hρ hu₁
  obtain ⟨hp20, -, -, hall2, -, hall2_lt, -⟩ := exp3_lvoRoc_hw_info hlam hρ hu₂
  have hp0_lt : (exp3LvoRoc u₁).triagePosProb 0 < (exp3LvoRoc u₂).triagePosProb 0 := by
    rw [hp10, hp20]; exact hp0_strictMono hu₁ hu₂ hlt
  have hall_lt : (exp3LvoRoc u₁).allPosProb < (exp3LvoRoc u₂).allPosProb := by
    rw [hall1, hall2]; linarith
  have hp1_le_all1 : (exp3LvoRoc u₁).triagePosProb 0 ≤ (exp3LvoRoc u₁).allPosProb := by
    rw [hall1]; linarith
  have hp2_le_all2 : (exp3LvoRoc u₂).triagePosProb 0 ≤ (exp3LvoRoc u₂).allPosProb := by
    rw [hall2]; linarith
  have h_step1 :
      brainReadTime * (1 / ((1 - (exp3LvoRoc u₁).triagePosProb 0 * (lam * brainReadTime)) *
        (1 - (exp3LvoRoc u₁).allPosProb * (lam * brainReadTime))) - 1) <
      brainReadTime * (1 / ((1 - (exp3LvoRoc u₂).triagePosProb 0 * (lam * brainReadTime)) *
        (1 - (exp3LvoRoc u₁).allPosProb * (lam * brainReadTime))) - 1) := by
    have h1b : 0 < 1 - (exp3LvoRoc u₂).triagePosProb 0 * (lam * brainReadTime) := by
      nlinarith [hp2_le_all2]
    have h1c : 0 < 1 - (exp3LvoRoc u₁).allPosProb * (lam * brainReadTime) := by
      nlinarith [(exp3_lvoRoc_hw_info hlam hρ hu₁).2.2.2.2.1]
    refine mul_lt_mul_of_pos_left ?_ hS
    have hprod : (1 - (exp3LvoRoc u₂).triagePosProb 0 * (lam * brainReadTime)) *
        (1 - (exp3LvoRoc u₁).allPosProb * (lam * brainReadTime)) <
        (1 - (exp3LvoRoc u₁).triagePosProb 0 * (lam * brainReadTime)) *
        (1 - (exp3LvoRoc u₁).allPosProb * (lam * brainReadTime)) :=
      mul_lt_mul_of_pos_right (by nlinarith) h1c
    linarith [one_div_lt_one_div_of_lt (mul_pos h1b h1c) hprod]
  have h_step2 :
      brainReadTime * (1 / ((1 - (exp3LvoRoc u₂).triagePosProb 0 * (lam * brainReadTime)) *
        (1 - (exp3LvoRoc u₁).allPosProb * (lam * brainReadTime))) - 1) <
      brainReadTime * (1 / ((1 - (exp3LvoRoc u₂).triagePosProb 0 * (lam * brainReadTime)) *
        (1 - (exp3LvoRoc u₂).allPosProb * (lam * brainReadTime))) - 1) := by
    have h1b : 0 < 1 - (exp3LvoRoc u₂).triagePosProb 0 * (lam * brainReadTime) := by
      nlinarith [hp2_le_all2]
    have h1c2 : 0 < 1 - (exp3LvoRoc u₂).allPosProb * (lam * brainReadTime) := by
      nlinarith [(exp3_lvoRoc_hw_info hlam hρ hu₂).2.2.2.2.1]
    refine mul_lt_mul_of_pos_left ?_ hS
    have hprod : (1 - (exp3LvoRoc u₂).triagePosProb 0 * (lam * brainReadTime)) *
        (1 - (exp3LvoRoc u₂).allPosProb * (lam * brainReadTime)) <
        (1 - (exp3LvoRoc u₂).triagePosProb 0 * (lam * brainReadTime)) *
        (1 - (exp3LvoRoc u₁).allPosProb * (lam * brainReadTime)) :=
      mul_lt_mul_of_pos_left (by nlinarith) h1b
    linarith [one_div_lt_one_div_of_lt (mul_pos h1b h1c2) hprod]
  have hneg_lt := hier_neg_wait_strictMono hS hρpos hρ hall_lt hall2_lt
  dsimp only
  have hc1 := mul_lt_mul_of_pos_left (h_step1.trans h_step2) hw1
  have hc2 := mul_le_mul_of_nonneg_left hneg_lt.le hw2
  linarith

/-- Experiment 3 AI-LVO ROC monotonicity (§5.3 line 377, Fig. 9 left): along the calibrated OpenFDA
AI-LVO binormal ROC curve at default AI-SDH operating point and every arrival rate $\lambda > 0$
with $30 \lambda < 1$, both SDH (`2`) and untriaged SAH (`1`) wait-time differences
($\Delta W_{\mathrm{SDH}}$, $\Delta W_{\mathrm{SAH}}$) strictly increase on `[0, 1]` across all
four workflow regimes (SDH savings diminish and SAH delay intensifies as AI-LVO FPR grows). -/
theorem exp3_lvo_roc_sdh_sah_mono {lam : ℝ} (hlam : 0 < lam) (hρ : lam * brainReadTime < 1) :
    StrictMonoOn (fun u ↦ (exp3LvoRoc u).preempPrioWaitDiff (fun _ ↦ brainReadTime)
        (fun _ ↦ brainReadTime) lam 2) (Set.Icc 0 1) ∧
      StrictMonoOn (fun u ↦ (exp3LvoRoc u).preempHierWaitDiff brainReadTime lam 2)
        (Set.Icc 0 1) ∧
      StrictMonoOn (fun u ↦ (exp3LvoRoc u).nonPreempPrioWaitDiff (fun _ ↦ brainReadTime)
        (fun _ ↦ brainReadTime) lam 2) (Set.Icc 0 1) ∧
      StrictMonoOn (fun u ↦ (exp3LvoRoc u).nonPreempHierWaitDiff (fun _ ↦ brainReadTime)
        (fun _ ↦ brainReadTime) lam 2) (Set.Icc 0 1) ∧
      StrictMonoOn (fun u ↦ (exp3LvoRoc u).preempPrioWaitDiff (fun _ ↦ brainReadTime)
        (fun _ ↦ brainReadTime) lam 1) (Set.Icc 0 1) ∧
      StrictMonoOn (fun u ↦ (exp3LvoRoc u).preempHierWaitDiff brainReadTime lam 1)
        (Set.Icc 0 1) ∧
      StrictMonoOn (fun u ↦ (exp3LvoRoc u).nonPreempPrioWaitDiff (fun _ ↦ brainReadTime)
        (fun _ ↦ brainReadTime) lam 1) (Set.Icc 0 1) ∧
      StrictMonoOn (fun u ↦ (exp3LvoRoc u).nonPreempHierWaitDiff (fun _ ↦ brainReadTime)
        (fun _ ↦ brainReadTime) lam 1) (Set.Icc 0 1) := by
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hρpos : 0 < lam * brainReadTime := mul_pos hlam hS
  have hpp2 : StrictMonoOn (fun u ↦ (exp3LvoRoc u).preempPrioWaitDiff (fun _ ↦ brainReadTime)
      (fun _ ↦ brainReadTime) lam 2) (Set.Icc 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    dsimp only
    rw [(exp3_lvoRoc_hw_info hlam hρ hu₁).2.2.2.2.2.2.1,
      (exp3_lvoRoc_hw_info hlam hρ hu₂).2.2.2.2.2.2.1]
    exact exp3_lvoRoc_hp_mono hlam hρ fdaSdhSens_mem_Icc.1
      (sub_nonneg.mpr fdaSdhSens_mem_Icc.2) (by norm_num) hu₁ hu₂ hlt
  have hph2 : StrictMonoOn (fun u ↦
      (exp3LvoRoc u).preempHierWaitDiff brainReadTime lam 2) (Set.Icc 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    dsimp only
    rw [(exp3_lvoRoc_hw_info hlam hρ hu₁).2.2.2.2.2.2.2.1,
      (exp3_lvoRoc_hw_info hlam hρ hu₂).2.2.2.2.2.2.2.1]
    exact exp3_lvoRoc_hh_mono hlam hρ (by rw [fdaSdhSens_def]; norm_num)
      (sub_nonneg.mpr fdaSdhSens_mem_Icc.2) hu₁ hu₂ hlt
  have hpp1 : StrictMonoOn (fun u ↦ (exp3LvoRoc u).preempPrioWaitDiff (fun _ ↦ brainReadTime)
      (fun _ ↦ brainReadTime) lam 1) (Set.Icc 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    dsimp only
    rw [(exp3_lvoRoc_hw_info hlam hρ hu₁).2.2.2.2.2.2.2.2.1,
      (exp3_lvoRoc_hw_info hlam hρ hu₂).2.2.2.2.2.2.2.2.1]
    exact exp3_lvoRoc_hp_mono hlam hρ (sub_nonneg.mpr fdaSdhSpec_mem_Icc.2)
      fdaSdhSpec_mem_Icc.1 (by norm_num) hu₁ hu₂ hlt
  have hph1 : StrictMonoOn (fun u ↦
      (exp3LvoRoc u).preempHierWaitDiff brainReadTime lam 1) (Set.Icc 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    dsimp only
    rw [(exp3_lvoRoc_hw_info hlam hρ hu₁).2.2.2.2.2.2.2.2.2,
      (exp3_lvoRoc_hw_info hlam hρ hu₂).2.2.2.2.2.2.2.2.2]
    exact exp3_lvoRoc_hh_mono hlam hρ (by rw [fdaSdhSpec_def]; norm_num)
      fdaSdhSpec_mem_Icc.1 hu₁ hu₂ hlt
  have hnp_wrap : ∀ (j : Fin 3),
      StrictMonoOn (fun u ↦ (exp3LvoRoc u).preempPrioWaitDiff (fun _ ↦ brainReadTime)
        (fun _ ↦ brainReadTime) lam j) (Set.Icc 0 1) →
      StrictMonoOn (fun u ↦ (exp3LvoRoc u).nonPreempPrioWaitDiff (fun _ ↦ brainReadTime)
        (fun _ ↦ brainReadTime) lam j) (Set.Icc 0 1) := by
    intro j hm u₁ hu₁ u₂ hu₂ hlt
    have hall1_lt : (exp3LvoRoc u₁).allPosProb < 1 :=
      (exp3_lvoRoc_hw_info hlam hρ hu₁).2.2.2.2.2.1
    have hall2_lt : (exp3LvoRoc u₂).allPosProb < 1 :=
      (exp3_lvoRoc_hw_info hlam hρ hu₂).2.2.2.2.2.1
    have hse1 : lvoRocCurve u₁ ∈ Set.Icc 0 1 :=
      lvoRocCurve_def u₁ ▸ binormalRocCurve_mem_Icc lvoBinormalSep u₁
    have hsp1 : 1 - u₁ ∈ Set.Icc 0 1 :=
      Set.mem_Icc.mpr ⟨sub_nonneg.mpr hu₁.2, sub_le_self 1 hu₁.1⟩
    have hse2 : lvoRocCurve u₂ ∈ Set.Icc 0 1 :=
      lvoRocCurve_def u₂ ▸ binormalRocCurve_mem_Icc lvoBinormalSep u₂
    have hsp2 : 1 - u₂ ∈ Set.Icc 0 1 :=
      Set.mem_Icc.mpr ⟨sub_nonneg.mpr hu₂.2, sub_le_self 1 hu₂.1⟩
    obtain ⟨hg1, hπ1⟩ := exp3_pos_params (lvoRocCurve u₁) (1 - u₁) fdaSdhSens fdaSdhSpec
      hse1 hsp1 fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc j
    obtain ⟨hg2, hπ2⟩ := exp3_pos_params (lvoRocCurve u₂) (1 - u₂) fdaSdhSens fdaSdhSpec
      hse2 hsp2 fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc j
    have hW1 : exp3Workflow (lvoRocCurve u₁) (1 - u₁) fdaSdhSens fdaSdhSpec
        hse1 hsp1 fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc = exp3LvoRoc u₁ := by
      rw [exp3LvoRoc_eq hu₁, exp3LvoRocWorkflow_eq]
    have hW2 : exp3Workflow (lvoRocCurve u₂) (1 - u₂) fdaSdhSens fdaSdhSpec
        hse2 hsp2 fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc = exp3LvoRoc u₂ := by
      rw [exp3LvoRoc_eq hu₂, exp3LvoRocWorkflow_eq]
    rw [hW1] at hg1 hπ1
    rw [hW2] at hg2 hπ2
    dsimp only
    rw [(exp3LvoRoc u₁).nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS hlam hρ hall1_lt
        hg1 hπ1,
      (exp3LvoRoc u₂).nonPreempPrioWaitDiff_eq_rho_mul_preempPrioWaitDiff hS hlam hρ hall2_lt
        hg2 hπ2]
    exact mul_lt_mul_of_pos_left (hm hu₁ hu₂ hlt) hρpos
  have hnh_wrap : ∀ (j : Fin 3),
      StrictMonoOn (fun u ↦ (exp3LvoRoc u).preempHierWaitDiff brainReadTime lam j)
        (Set.Icc 0 1) →
      StrictMonoOn (fun u ↦ (exp3LvoRoc u).nonPreempHierWaitDiff (fun _ ↦ brainReadTime)
        (fun _ ↦ brainReadTime) lam j) (Set.Icc 0 1) := by
    intro j hm u₁ hu₁ u₂ hu₂ hlt
    have hse1 : lvoRocCurve u₁ ∈ Set.Icc 0 1 :=
      lvoRocCurve_def u₁ ▸ binormalRocCurve_mem_Icc lvoBinormalSep u₁
    have hsp1 : 1 - u₁ ∈ Set.Icc 0 1 :=
      Set.mem_Icc.mpr ⟨sub_nonneg.mpr hu₁.2, sub_le_self 1 hu₁.1⟩
    have hse2 : lvoRocCurve u₂ ∈ Set.Icc 0 1 :=
      lvoRocCurve_def u₂ ▸ binormalRocCurve_mem_Icc lvoBinormalSep u₂
    have hsp2 : 1 - u₂ ∈ Set.Icc 0 1 :=
      Set.mem_Icc.mpr ⟨sub_nonneg.mpr hu₂.2, sub_le_self 1 hu₂.1⟩
    obtain ⟨hg1, hπ1⟩ := exp3_pos_params (lvoRocCurve u₁) (1 - u₁) fdaSdhSens fdaSdhSpec
      hse1 hsp1 fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc j
    obtain ⟨hg2, hπ2⟩ := exp3_pos_params (lvoRocCurve u₂) (1 - u₂) fdaSdhSens fdaSdhSpec
      hse2 hsp2 fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc j
    have hW1 : exp3Workflow (lvoRocCurve u₁) (1 - u₁) fdaSdhSens fdaSdhSpec
        hse1 hsp1 fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc = exp3LvoRoc u₁ := by
      rw [exp3LvoRoc_eq hu₁, exp3LvoRocWorkflow_eq]
    have hW2 : exp3Workflow (lvoRocCurve u₂) (1 - u₂) fdaSdhSens fdaSdhSpec
        hse2 hsp2 fdaSdhSens_mem_Icc fdaSdhSpec_mem_Icc = exp3LvoRoc u₂ := by
      rw [exp3LvoRoc_eq hu₂, exp3LvoRocWorkflow_eq]
    rw [hW1] at hg1 hπ1
    rw [hW2] at hg2 hπ2
    dsimp only
    rw [(exp3LvoRoc u₁).nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg1 hπ1,
      (exp3LvoRoc u₂).nonPreempHierWaitDiff_eq_rho_mul_preempHierWaitDiff hS hlam hρ hg2 hπ2]
    exact mul_lt_mul_of_pos_left (hm hu₁ hu₂ hlt) hρpos
  exact ⟨hpp2, hph2, hnp_wrap 2 hpp2, hnh_wrap 2 hph2, hpp1, hph1, hnp_wrap 1 hpp1, hnh_wrap 1 hph1⟩

private lemma exp3_sdhRoc_eval_sah {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let seS := sdhRocCurve u
    let p₀ := (228525 / 4000000 : ℝ)
    let pall := p₀ + (7 / 10) * ((21 / 100) * seS + (79 / 100) * u)
    (exp3SdhRoc u).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        defaultArrivalRate 1 =
      -(brainReadTime * (4 / 5) * (u - pall)) / ((1 - pall * (4 / 5)) * (1 - 4 / 5)) ∧
    (exp3SdhRoc u).preempHierWaitDiff brainReadTime defaultArrivalRate 1 =
      brainReadTime * (4 / 5) * (pall + u * (p₀ - 1) - p₀ * pall * (4 / 5)) /
        ((1 - p₀ * (4 / 5)) * (1 - pall * (4 / 5)) * (1 - 4 / 5)) := by
  dsimp only
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hlam : (0 : ℝ) < defaultArrivalRate := by rw [defaultArrivalRate_def]; norm_num
  have hρ : defaultArrivalRate * brainReadTime < 1 := by
    rw [defaultArrivalRate_def, brainReadTime_def]; norm_num
  have hρ_eq : defaultArrivalRate * brainReadTime = 4 / 5 := by
    rw [defaultArrivalRate_def, brainReadTime_def]; norm_num
  have hseS : sdhRocCurve u ∈ Set.Icc 0 1 :=
    sdhRocCurve_def u ▸ binormalRocCurve_mem_Icc sdhBinormalSep u
  have hspS : 1 - u ∈ Set.Icc 0 1 := Set.mem_Icc.mpr ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
  set W := exp3SdhRoc u
  have hW : exp3Workflow fdaLvoSens fdaLvoSpec (sdhRocCurve u) (1 - u)
      fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc hseS hspS = W := by
    dsimp only [W]; rw [exp3SdhRoc_eq hu, exp3SdhRocWorkflow_eq]
  obtain ⟨hp0, hp1, hp2, hc10, hc11, hc12, hc1n⟩ :=
    exp3_sah_cond_routing fdaLvoSens fdaLvoSpec (sdhRocCurve u) (1 - u)
      fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc hseS hspS
  rw [hW] at hp0 hp1 hp2 hc10 hc11 hc12 hc1n
  have hp0_val : W.triagePosProb 0 = 228525 / 4000000 := by
    rw [hp0, fdaLvoSens_def, fdaLvoSpec_def]; norm_num
  have hp2_val : W.triagePosProb 2 =
      (7 / 10) * ((21 / 100) * sdhRocCurve u + (79 / 100) * u) := by
    rw [hp2]; ring
  have hall_eq : W.allPosProb =
      228525 / 4000000 + (7 / 10) * ((21 / 100) * sdhRocCurve u + (79 / 100) * u) := by
    rw [TriageWorkflow.allPosProb_def, Fin.sum_univ_three, hp0_val, hp1, hp2_val, add_zero]
  have hall_pos : 0 < W.allPosProb := by rw [hall_eq]; linarith [hseS.1, hu.1]
  have hall_lt1 : W.allPosProb < 1 := by rw [hall_eq]; linarith [hseS.2, hu.2]
  have hprio_pos := preempPrioPosWait_const W hS defaultArrivalRate hall_pos
  have hprio_neg := preempPrioNegWait_const W hS defaultArrivalRate hall_lt1
  have hfifo := (W.fifoMeanWait_const hS defaultArrivalRate).2
  have h1ρ : 1 - (4 / 5 : ℝ) ≠ 0 := by norm_num
  have h1pall : 1 - W.allPosProb * (4 / 5) ≠ 0 := by
    have := hall_pos; have := hall_lt1; nlinarith
  have h1pall' : 1 - (4 / 5) * W.allPosProb ≠ 0 := by rw [mul_comm]; exact h1pall
  have h1p0 : 1 - W.triagePosProb 0 * (4 / 5) ≠ 0 := by rw [hp0_val]; norm_num
  obtain ⟨hg1, hπ1⟩ := exp3_pos_params fdaLvoSens fdaLvoSpec (sdhRocCurve u) (1 - u)
    fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc hseS hspS 1
  rw [hW] at hg1 hπ1
  constructor
  · rw [TriageWorkflow.preempPrioWaitDiff_def, TriageWorkflow.preempPrioDiseasedWait_def,
      W.diseasedMeanWait_sub_const _ _ _ hg1 hπ1, Fin.sum_univ_three, hc10, hc11, hc12, hc1n]
    simp only [mul_zero, zero_add]
    rw [hprio_pos, hprio_neg, TriageWorkflow.preempHierNegWait_def, preempModel1PosWait_def,
      hfifo, hρ_eq, show (1 - (1 - u) : ℝ) = u from by ring, ← hall_eq]
    exact sah_prio_alg brainReadTime W.allPosProb u (4 / 5) h1ρ h1pall
  · have hp2_nn : 0 ≤ W.triagePosProb 2 := by rw [hp2_val]; linarith [hseS.1, hu.1]
    rcases eq_or_lt_of_le hp2_nn with h20 | h2p
    · have hu_z : u = 0 := by linarith only [hp2_val, h20, hseS.1, hu.1]
      have hse_z : sdhRocCurve u = 0 := by linarith only [hp2_val, h20, hseS.1, hu.1]
      rw [TriageWorkflow.preempHierWaitDiff_def, TriageWorkflow.preempHierDiseasedWait_def,
        W.diseasedMeanWait_sub_const _ _ _ hg1 hπ1, Fin.sum_univ_three, hc10, hc11, hc12, hc1n,
        TriageWorkflow.preempHierNegWait_def, preempModel1PosWait_def, hfifo, hρ_eq]
      rw [show (1 - (1 - u) : ℝ) = 0 from by linarith,
        show (1 - u : ℝ) = 1 from by linarith]
      simp only [mul_zero, zero_add, mul_one]
      rw [hall_eq, hse_z, hu_z, brainReadTime_def]
      field_simp [h1ρ]
      norm_num
    · have hH2 : W.triageSetPosProb (Finset.univ.filter (· < (2 : Fin 3))) =
          W.triagePosProb 0 := by
        have hf : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by ext k; fin_cases k <;> simp
        rw [W.triageSetPosProb_eq_sum, hf, Finset.sum_pair (by decide), hp1, add_zero]
      have hL2 : W.triageSetPosProb (Finset.univ.filter (· ≤ (2 : Fin 3))) = W.allPosProb := by
        have hf : Finset.univ.filter (· ≤ (2 : Fin 3)) = Finset.univ := by
          ext k; fin_cases k <;> simp
        rw [W.triageSetPosProb_eq_sum, hf, ← TriageWorkflow.allPosProb_def]
      have hw2 := W.preempHierPosWait_eq_closed hS hlam hρ h2p
      dsimp only at hw2
      rw [hH2, hL2] at hw2
      rw [TriageWorkflow.preempHierWaitDiff_def, TriageWorkflow.preempHierDiseasedWait_def,
        W.diseasedMeanWait_sub_const _ _ _ hg1 hπ1, Fin.sum_univ_three, hc10, hc11, hc12, hc1n]
      simp only [mul_zero, zero_add]
      rw [hw2, TriageWorkflow.preempHierNegWait_def, preempModel1PosWait_def, hfifo, hρ_eq,
        show (1 - (1 - u) : ℝ) = u from by ring, ← hall_eq, ← hp0_val]
      exact sah_hier_alg brainReadTime (W.triagePosProb 0) W.allPosProb u (4 / 5) h1ρ h1p0 h1pall'

private lemma exp3_sdhRoc_eval_sdh {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let seS := sdhRocCurve u
    let p₀ := (228525 / 4000000 : ℝ)
    let pall := p₀ + (7 / 10) * ((21 / 100) * seS + (79 / 100) * u)
    (exp3SdhRoc u).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        defaultArrivalRate 2 =
      -(brainReadTime * (4 / 5) * (seS - pall)) / ((1 - pall * (4 / 5)) * (1 - 4 / 5)) ∧
    (exp3SdhRoc u).preempHierWaitDiff brainReadTime defaultArrivalRate 2 =
      brainReadTime * (4 / 5) * (pall + seS * (p₀ - 1) - p₀ * pall * (4 / 5)) /
        ((1 - p₀ * (4 / 5)) * (1 - pall * (4 / 5)) * (1 - 4 / 5)) := by
  dsimp only
  have hS : (0 : ℝ) < brainReadTime := by rw [brainReadTime_def]; norm_num
  have hlam : (0 : ℝ) < defaultArrivalRate := by rw [defaultArrivalRate_def]; norm_num
  have hρ : defaultArrivalRate * brainReadTime < 1 := by
    rw [defaultArrivalRate_def, brainReadTime_def]; norm_num
  have hρ_eq : defaultArrivalRate * brainReadTime = 4 / 5 := by
    rw [defaultArrivalRate_def, brainReadTime_def]; norm_num
  have hseS : sdhRocCurve u ∈ Set.Icc 0 1 :=
    sdhRocCurve_def u ▸ binormalRocCurve_mem_Icc sdhBinormalSep u
  have hspS : 1 - u ∈ Set.Icc 0 1 := Set.mem_Icc.mpr ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
  have h2_eq := exp3_lvo_sdh_eq_exp2 fdaLvoSens fdaLvoSpec (sdhRocCurve u) (1 - u)
    fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc hseS hspS
  have hall2 : (exp2Workflow fdaLvoSens fdaLvoSpec (sdhRocCurve u) (1 - u)
      fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc hseS hspS).allPosProb < 1 := by
    have := exp2_probs_and_routing fdaLvoSens fdaLvoSpec (sdhRocCurve u) (1 - u)
      fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc hseS hspS
    rw [TriageWorkflow.allPosProb_def, Fin.sum_univ_two, this.1, this.2.1, fdaLvoSens_def,
      fdaLvoSpec_def]
    linarith [hseS.2, hu.2]
  obtain ⟨_, hh2, _, hp2, -⟩ := h2_eq hall2 hlam hρ
  have hW3 : exp3Workflow fdaLvoSens fdaLvoSpec (sdhRocCurve u) (1 - u)
      fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc hseS hspS = exp3SdhRoc u := by
    rw [exp3SdhRoc_eq hu, exp3SdhRocWorkflow_eq]
  have hW2 : exp2Workflow fdaLvoSens fdaLvoSpec (sdhRocCurve u) (1 - u)
      fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc hseS hspS = exp2SdhRoc u := by
    rw [exp2SdhRoc_eq hu, exp2SdhRocWorkflow_eq]
  rw [hW3, hW2] at hh2 hp2
  rw [hh2, hp2]
  set W2 := exp2SdhRoc u
  obtain ⟨hp20, hp21, hc200, hc201, hc20n, hc210, hc211, hc21n⟩ :=
    exp2_probs_and_routing fdaLvoSens fdaLvoSpec (sdhRocCurve u) (1 - u)
      fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc hseS hspS
  rw [hW2] at hp20 hp21 hc200 hc201 hc20n hc210 hc211 hc21n
  have hp0_val : W2.triagePosProb 0 = 228525 / 4000000 := by
    rw [hp20, fdaLvoSens_def, fdaLvoSpec_def]; norm_num
  have hp1_val : W2.triagePosProb 1 =
      (7 / 10) * ((21 / 100) * sdhRocCurve u + (79 / 100) * u) := by
    rw [hp21]; ring
  have hall_eq : W2.allPosProb =
      228525 / 4000000 + (7 / 10) * ((21 / 100) * sdhRocCurve u + (79 / 100) * u) := by
    rw [TriageWorkflow.allPosProb_def, Fin.sum_univ_two, hp0_val, hp1_val]
  have hall_pos : 0 < W2.allPosProb := by rw [hall_eq]; linarith [hseS.1, hu.1]
  have hall_lt1 : W2.allPosProb < 1 := by rw [hall_eq]; linarith [hseS.2, hu.2]
  have hprio_pos := preempPrioPosWait_const W2 hS defaultArrivalRate hall_pos
  have hprio_neg := preempPrioNegWait_const W2 hS defaultArrivalRate hall_lt1
  have hfifo := (W2.fifoMeanWait_const hS defaultArrivalRate).2
  have h1ρ : 1 - (4 / 5 : ℝ) ≠ 0 := by norm_num
  have h1pall : 1 - W2.allPosProb * (4 / 5) ≠ 0 := by
    have := hall_pos; have := hall_lt1; nlinarith
  have h1pall' : 1 - (4 / 5) * W2.allPosProb ≠ 0 := by rw [mul_comm]; exact h1pall
  have h1p0 : 1 - W2.triagePosProb 0 * (4 / 5) ≠ 0 := by rw [hp0_val]; norm_num
  obtain ⟨hg1, hπ1⟩ := exp2_pos_params fdaLvoSens fdaLvoSpec (sdhRocCurve u) (1 - u)
    fdaLvoSens_mem_Icc fdaLvoSpec_mem_Icc hseS hspS 1
  rw [hW2] at hg1 hπ1
  constructor
  · rw [TriageWorkflow.preempPrioWaitDiff_def, TriageWorkflow.preempPrioDiseasedWait_def,
      W2.diseasedMeanWait_sub_const _ _ _ hg1 hπ1, Fin.sum_univ_two, hc210, hc211, hc21n,
      mul_zero, zero_add, hprio_pos, hprio_neg, TriageWorkflow.preempHierNegWait_def,
      preempModel1PosWait_def, hfifo, hρ_eq, ← hall_eq]
    exact sah_prio_alg brainReadTime W2.allPosProb (sdhRocCurve u) (4 / 5) h1ρ h1pall
  · have hp1_nn : 0 ≤ W2.triagePosProb 1 := by rw [hp1_val]; linarith [hseS.1, hu.1]
    rcases eq_or_lt_of_le hp1_nn with h10 | h1p
    · have hu_z : u = 0 := by linarith only [hp1_val, h10, hseS.1, hu.1]
      have hse_z : sdhRocCurve u = 0 := by linarith only [hp1_val, h10, hseS.1, hu.1]
      rw [TriageWorkflow.preempHierWaitDiff_def, TriageWorkflow.preempHierDiseasedWait_def,
        W2.diseasedMeanWait_sub_const _ _ _ hg1 hπ1, Fin.sum_univ_two, hc210, hc211, hc21n,
        hse_z, mul_zero, zero_mul, zero_add, sub_zero, mul_one,
        TriageWorkflow.preempHierNegWait_def, preempModel1PosWait_def, hfifo, hρ_eq]
      rw [hall_eq, hse_z, hu_z, brainReadTime_def]
      field_simp [h1ρ]
      norm_num
    · have hH1 : W2.triageSetPosProb (Finset.univ.filter (· < (1 : Fin 2))) =
          W2.triagePosProb 0 := by
        have hf : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by ext k; fin_cases k <;> simp
        rw [W2.triageSetPosProb_eq_sum, hf, Finset.sum_singleton]
      have hL1 : W2.triageSetPosProb (Finset.univ.filter (· ≤ (1 : Fin 2))) = W2.allPosProb := by
        have hf : Finset.univ.filter (· ≤ (1 : Fin 2)) = Finset.univ := by
          ext k; fin_cases k <;> simp
        rw [W2.triageSetPosProb_eq_sum, hf, ← TriageWorkflow.allPosProb_def]
      have hw1 := W2.preempHierPosWait_eq_closed hS hlam hρ h1p
      dsimp only at hw1
      rw [hH1, hL1] at hw1
      rw [TriageWorkflow.preempHierWaitDiff_def, TriageWorkflow.preempHierDiseasedWait_def,
        W2.diseasedMeanWait_sub_const _ _ _ hg1 hπ1, Fin.sum_univ_two, hc210, hc211, hc21n,
        mul_zero, zero_add, hw1, TriageWorkflow.preempHierNegWait_def, preempModel1PosWait_def,
        hfifo, hρ_eq, ← hall_eq, ← hp0_val]
      exact sah_hier_alg brainReadTime (W2.triagePosProb 0) W2.allPosProb (sdhRocCurve u)
        (4 / 5) h1ρ h1p0 h1pall'

/-- Experiment 3 non-monotone SDH/SAH trade-off along the calibrated OpenFDA AI-SDH binormal ROC
curve at default AI-LVO and $\rho = 0.8$ (§5.3 line 377, Fig. 9 right): SDH moves from strict net
delay at $u = 0$ to greater default savings at $u_0 = 1 - \mathrm{fdaSdhSpec}$ than at $u = 1$
($\Delta W_{\mathrm{SDH}}(u_0) < \Delta W_{\mathrm{SDH}}(1) < 0 < \Delta W_{\mathrm{SDH}}(0)$),
while untriaged SAH moves from moderate delay at $u = 0$ to strictly larger delay at $u_0$ before
flipping to savings at $u = 1$, in both priority and hierarchical protocols. -/
theorem exp3_sdh_roc_nonmonotone_endpoints :
    let u₀ := 1 - fdaSdhSpec
    0 < (exp3SdhRoc 0).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        defaultArrivalRate 2 ∧
      (exp3SdhRoc u₀).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          defaultArrivalRate 2 <
        (exp3SdhRoc 1).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          defaultArrivalRate 2 ∧
      (exp3SdhRoc 1).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        defaultArrivalRate 2 < 0 ∧
      0 < (exp3SdhRoc 0).preempHierWaitDiff brainReadTime defaultArrivalRate 2 ∧
      (exp3SdhRoc u₀).preempHierWaitDiff brainReadTime defaultArrivalRate 2 <
        (exp3SdhRoc 1).preempHierWaitDiff brainReadTime defaultArrivalRate 2 ∧
      (exp3SdhRoc 1).preempHierWaitDiff brainReadTime defaultArrivalRate 2 < 0 ∧
      0 < (exp3SdhRoc 0).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        defaultArrivalRate 1 ∧
      (exp3SdhRoc 0).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          defaultArrivalRate 1 <
        (exp3SdhRoc u₀).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
          defaultArrivalRate 1 ∧
      (exp3SdhRoc 1).preempPrioWaitDiff (fun _ ↦ brainReadTime) (fun _ ↦ brainReadTime)
        defaultArrivalRate 1 < 0 ∧
      0 < (exp3SdhRoc 0).preempHierWaitDiff brainReadTime defaultArrivalRate 1 ∧
      (exp3SdhRoc 0).preempHierWaitDiff brainReadTime defaultArrivalRate 1 <
        (exp3SdhRoc u₀).preempHierWaitDiff brainReadTime defaultArrivalRate 1 ∧
      (exp3SdhRoc 1).preempHierWaitDiff brainReadTime defaultArrivalRate 1 < 0 := by
  dsimp only
  set u₀ : ℝ := 1 - fdaSdhSpec
  have hu₀_Icc : u₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr fdaSdhSpec_mem_Icc.2, sub_le_self 1 fdaSdhSpec_mem_Icc.1⟩
  have hroc0 : sdhRocCurve 0 = 0 := (sdhRocCurve_def 0).trans (binormalRocCurve_zero sdhBinormalSep)
  have hroc1 : sdhRocCurve 1 = 1 := (sdhRocCurve_def 1).trans (binormalRocCurve_one sdhBinormalSep)
  have hroc_u₀ : sdhRocCurve u₀ = fdaSdhSens := fda_binormal_calibration.2.2.2.1
  have h0_Icc : (0 : ℝ) ∈ Set.Icc 0 1 := Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩
  have h1_Icc : (1 : ℝ) ∈ Set.Icc 0 1 := Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩
  obtain ⟨hp_sah0, hh_sah0⟩ := exp3_sdhRoc_eval_sah h0_Icc
  obtain ⟨hp_sah_u0, hh_sah_u0⟩ := exp3_sdhRoc_eval_sah hu₀_Icc
  obtain ⟨hp_sah1, hh_sah1⟩ := exp3_sdhRoc_eval_sah h1_Icc
  obtain ⟨hp_sdh0, hh_sdh0⟩ := exp3_sdhRoc_eval_sdh h0_Icc
  obtain ⟨hp_sdh_u0, hh_sdh_u0⟩ := exp3_sdhRoc_eval_sdh hu₀_Icc
  obtain ⟨hp_sdh1, hh_sdh1⟩ := exp3_sdhRoc_eval_sdh h1_Icc
  dsimp only [u₀] at *
  rw [hroc0] at hp_sah0 hh_sah0 hp_sdh0 hh_sdh0
  rw [hroc1] at hp_sah1 hh_sah1 hp_sdh1 hh_sdh1
  rw [show sdhRocCurve (1 - fdaSdhSpec) = fdaSdhSens from hroc_u₀]
    at hp_sah_u0 hh_sah_u0 hp_sdh_u0 hh_sdh_u0
  rw [hp_sdh0, hh_sdh0, hp_sdh_u0, hh_sdh_u0, hp_sdh1, hh_sdh1,
    hp_sah0, hh_sah0, hp_sah_u0, hh_sah_u0, hp_sah1, hh_sah1,
    fdaSdhSens_def, fdaSdhSpec_def, brainReadTime_def]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Papers.arxiv_2510_27104
