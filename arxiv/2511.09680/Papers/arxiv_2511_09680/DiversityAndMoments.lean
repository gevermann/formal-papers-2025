module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunyuan Shang, Ziyuan Shi, Mohamed-Slim
   Alouini, "SLIPT for Underwater IoT: System Modeling and Performance Analysis",
   arXiv:2511.09680, https://arxiv.org/abs/2511.09680. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2511_09680.CompositeChannel
public import Papers.arxiv_2511_09680.ReturnSNR
public import Papers.arxiv_2511_09680.SingleLinkChannel
public import Papers.arxiv_2511_09680.SystemModel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Return-Link Diversity Order and SNR Moments

Formalizes the asymptotic diversity order (Section III.C, Eq. (20), `\label{diversity}`) and the
repaired closed-form real-power moments of the instantaneous return-link SNR (Section III.E,
Corollary 3.1, Eqs. (21)--(22), `\label{DefMoments}`, `\label{Momentsgammau}`) of
*SLIPT for Underwater IoT: System Modeling and Performance Analysis* (`arXiv:2511.09680`).

## Main declarations

* `Papers.«arxiv-2511.09680».diversityOrder_eq`: high-SNR diversity order
  `-\log F_{\gamma_u}(\gamma_{\mathrm{th}}) / \log \overline{\gamma}_u \to \min(1, \mu_s^2, ac)`
  as `\overline{\gamma}_u \to \infty` for interior mixture weights `\alpha \in (0, 1)`.
* `Papers.«arxiv-2511.09680».diversityOrder_zero_eq` and
  `Papers.«arxiv-2511.09680».diversityOrder_one_eq`: exact boundary diversity orders at
  `\alpha = 0` (`\min(\mu_s^2, ac)`) and `\alpha = 1` (`\min(1, \mu_s^2)`), together with
  outage-probability specializations (`outageProbability_diversityOrder_eq`,
  `outageProbability_diversityOrder_zero_eq`, `outageProbability_diversityOrder_one_eq`).
* `Papers.«arxiv-2511.09680».returnSNRMoment`: repaired closed-form `s`-th moment
  `\mathbb{E}[\gamma_u^s]` correcting Eq. (22).
* `Papers.«arxiv-2511.09680».integrableOn_Ioi_rpow_mul_returnSNRPDFReal` and
  `Papers.«arxiv-2511.09680».integral_Ioi_rpow_mul_returnSNRPDFReal`: convergence and exact Mellin
  evaluation of `\int_0^\infty \gamma^s f_{\gamma_u}(\gamma)\,d\gamma` via
  `hasMellin_returnSNRPDFReal`.
* `Papers.«arxiv-2511.09680».integrable_rpow_forwardGainMeasure_of_bounds`,
  `Papers.«arxiv-2511.09680».integral_rpow_forwardGainMeasure_of_bounds`,
  `Papers.«arxiv-2511.09680».integrable_rpow_compositeGainMeasure_of_bounds`,
  `Papers.«arxiv-2511.09680».integral_rpow_compositeGainMeasure_of_bounds`,
  `Papers.«arxiv-2511.09680».integrable_rpow_returnSNRMeasure_of_bounds`,
  `Papers.«arxiv-2511.09680».integral_rpow_returnSNRMeasure_of_bounds`,
  `Papers.«arxiv-2511.09680».integrable_rpow_returnSNR_of_bounds`,
  `Papers.«arxiv-2511.09680».integral_rpow_returnSNR_of_bounds`,
  `Papers.«arxiv-2511.09680».integral_rpow_returnSNR`,
  `Papers.«arxiv-2511.09680».integral_rpow_instantaneousSNR_of_bounds`, and
  `Papers.«arxiv-2511.09680».integral_rpow_instantaneousSNR`: sharp-strip and strip-interior
  probabilistic `s`-th moments of `forwardGainMeasure`, `compositeGainMeasure`,
  `returnSNRMeasure`, `\overline{\gamma}_u (H_1 H_2)`, and `instantaneousSNR`.

## Source correspondence

* `FSO_HAP_IRS.tex`: Section III.C Eq. (20) (`\label{diversity}`) and Section III.E
  Corollary 3.1 Eqs. (21)--(22) (`\label{DefMoments}`, `\label{Momentsgammau}`).

## Formalization notes

* Literal Eq. (23) omits the `\alpha = 0` and `\alpha = 1` boundary
  restrictions under `\alpha \in [0, 1]` (Eq. (9)); `Errata.lean` disproves literal
  Eq. (23) at both endpoints, while `diversityOrder_eq`, `diversityOrder_zero_eq`, and
  `diversityOrder_one_eq` give the exact limit in each regime.
* Literal Eq. (26) inverts `\overline{\gamma}_u` and
  `(A_0 h_a \cdot)^2`, swaps arguments in `\Gamma(a + s)\Gamma(1 + c s) / (\mu_s^2 + c s)^2`,
  and introduces a spurious leading `c` and exponent `c s` in the third term (`Errata.lean`);
  `returnSNRMoment` gives the exact corrected moment.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_09680

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Product-Law Decomposition and Sharp Power-Moment Laws -/

section PowerMoments

private lemma map_compositeGainMeasure_eq_returnSNRMeasure
    {alpha beta a b c A0 h_a mu_s gammaBar : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar) :
    (compositeGainMeasure alpha beta a b c A0 h_a mu_s).map (fun x ↦ gammaBar * x) =
      returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar := by
  rw [compositeGainMeasure_def,
    show compositeGainPDF alpha beta a b c A0 h_a mu_s =
      fun x ↦ ENNReal.ofReal (compositeGainPDFReal alpha beta a b c A0 h_a mu_s x) from
      funext (compositeGainPDF_eq_ofReal alpha beta a b c A0 h_a mu_s),
    map_const_mul_withDensity_ofReal (measurable_compositeGainPDFReal alpha beta a b c A0 h_a mu_s)
      hγb,
    returnSNRMeasure_def]
  congr 1
  ext gamma
  rw [returnSNRPDF_eq_ofReal,
    returnSNRPDFReal_eq_inv_mul_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ hγb]

private lemma forwardGainMeasure_eq_map_egg_pointing
    {alpha beta a b c A0 h_a mu_s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) :
    ((eggMeasure alpha beta a b c).prod (pointingLossMeasure A0 (2 * mu_s) 1)).map
        (fun p : ℝ × ℝ ↦ forwardGain h_a p.1 p.2) =
      forwardGainMeasure alpha beta a b c A0 h_a mu_s := by
  let μt := eggMeasure alpha beta a b c
  let μp := pointingLossMeasure A0 (2 * mu_s) 1
  let _ := isProbabilityMeasure_eggMeasure h0 h1 hbeta ha hb hc
  let _ := isProbabilityMeasure_pointingLossMeasure (A0 := A0) (omega_e := 2 * mu_s)
    (sigma_s := 1) one_pos
  have h1' : HasLaw (Prod.fst : ℝ × ℝ → ℝ) μt (μt.prod μp) :=
    ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩
  have h2' : HasLaw (Prod.snd : ℝ × ℝ → ℝ) μp (μt.prod μp) :=
    ⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩
  have hIndep : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[μt.prod μp] Prod.snd :=
    (indepFun_iff_hasLaw_prodMk_prod h1' h2').mpr ⟨aemeasurable_id, Measure.map_id⟩
  have hlaw := forwardGain_hasLaw h0 h1 hbeta ha hb hc hA (mul_pos two_pos hμ) one_pos hha
    h1' h2' hIndep
  rw [show (2 * mu_s) / (2 * (1 : ℝ)) = mu_s by ring] at hlaw
  exact hlaw.map_eq

private lemma compositeGainMeasure_eq_map_forward
    {alpha beta a b c A0 h_a mu_s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) :
    ((forwardGainMeasure alpha beta a b c A0 h_a mu_s).prod
        (forwardGainMeasure alpha beta a b c A0 h_a mu_s)).map
        (fun p : ℝ × ℝ ↦ p.1 * p.2) =
      compositeGainMeasure alpha beta a b c A0 h_a mu_s := by
  let μ₁ := forwardGainMeasure alpha beta a b c A0 h_a mu_s
  let _ := isProbabilityMeasure_forwardGainMeasure h0 h1 hbeta ha hb hc hA hha hμ
  have h1' : HasLaw (Prod.fst : ℝ × ℝ → ℝ) μ₁ (μ₁.prod μ₁) :=
    ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩
  have h2' : HasLaw (Prod.snd : ℝ × ℝ → ℝ) μ₁ (μ₁.prod μ₁) :=
    ⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩
  have hIndep : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[μ₁.prod μ₁] Prod.snd :=
    (indepFun_iff_hasLaw_prodMk_prod h1' h2').mpr ⟨aemeasurable_id, Measure.map_id⟩
  simpa only [compositeGain_apply] using
    (compositeGain_hasLaw h0 h1 hbeta ha hb hc hA hha hμ h1' h2' hIndep).map_eq

private lemma forwardGainMeasure_Iic_zero (alpha beta a b c A0 h_a mu_s : ℝ) :
    forwardGainMeasure alpha beta a b c A0 h_a mu_s (Iic 0) = 0 := by
  rw [forwardGainMeasure_def, withDensity_apply _ measurableSet_Iic]
  refine setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ ?_
  rw [forwardGainPDF_eq_ofReal, forwardGainPDFReal_of_nonpos hx, ENNReal.ofReal_zero]
  rfl

private lemma compositeGainMeasure_Iic_zero (alpha beta a b c A0 h_a mu_s : ℝ) :
    compositeGainMeasure alpha beta a b c A0 h_a mu_s (Iic 0) = 0 := by
  rw [compositeGainMeasure_def, withDensity_apply _ measurableSet_Iic]
  refine setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ ?_
  rw [compositeGainPDF_eq_ofReal, compositeGainPDFReal_of_nonpos hx, ENNReal.ofReal_zero]
  rfl

private lemma ae_pos_forwardGainMeasure (alpha beta a b c A0 h_a mu_s : ℝ) :
    ∀ᵐ x ∂forwardGainMeasure alpha beta a b c A0 h_a mu_s, 0 < x := by
  rw [ae_iff, show {x : ℝ | ¬ 0 < x} = Iic 0 by ext x; simp]
  exact forwardGainMeasure_Iic_zero _ _ _ _ _ _ _ _

private lemma ae_pos_compositeGainMeasure (alpha beta a b c A0 h_a mu_s : ℝ) :
    ∀ᵐ x ∂compositeGainMeasure alpha beta a b c A0 h_a mu_s, 0 < x := by
  rw [ae_iff, show {x : ℝ | ¬ 0 < x} = Iic 0 by ext x; simp]
  exact compositeGainMeasure_Iic_zero _ _ _ _ _ _ _ _

private lemma ae_pos_returnSNRMeasure (alpha beta a b c A0 h_a mu_s gammaBar : ℝ) :
    ∀ᵐ γ ∂returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar, 0 < γ := by
  rw [ae_iff, show {x : ℝ | ¬ 0 < x} = Iic 0 by ext x; simp]
  exact returnSNRMeasure_Iic_zero _ _ _ _ _ _ _ _ _

/-- Closed-form `s`-th moment `\mathbb{E}[\gamma_u^s]` of the instantaneous return-link SNR
(repaired Corollary 3.1, Eq. (22)). -/
def returnSNRMoment (alpha beta a b c A0 h_a mu_s gammaBar s : ℝ) : ℝ :=
  (alpha * mu_s ^ 2 * Real.Gamma (1 + s) / (mu_s ^ 2 + s)) ^ 2 *
    (gammaBar * (A0 * h_a * beta) ^ 2) ^ s +
  2 * alpha * (1 - alpha) * mu_s ^ 4 * Real.Gamma (1 + s) * Real.Gamma (a + s / c) /
    ((mu_s ^ 2 + s) ^ 2 * Real.Gamma a) *
    (gammaBar * beta * b * (A0 * h_a) ^ 2) ^ s +
  ((1 - alpha) * mu_s ^ 2 * Real.Gamma (a + s / c) / (Real.Gamma a * (mu_s ^ 2 + s))) ^ 2 *
    (gammaBar * (A0 * h_a * b) ^ 2) ^ s

theorem returnSNRMoment_def (alpha beta a b c A0 h_a mu_s gammaBar s : ℝ) :
    returnSNRMoment alpha beta a b c A0 h_a mu_s gammaBar s =
      (alpha * mu_s ^ 2 * Real.Gamma (1 + s) / (mu_s ^ 2 + s)) ^ 2 *
        (gammaBar * (A0 * h_a * beta) ^ 2) ^ s +
      2 * alpha * (1 - alpha) * mu_s ^ 4 * Real.Gamma (1 + s) * Real.Gamma (a + s / c) /
        ((mu_s ^ 2 + s) ^ 2 * Real.Gamma a) *
        (gammaBar * beta * b * (A0 * h_a) ^ 2) ^ s +
      ((1 - alpha) * mu_s ^ 2 * Real.Gamma (a + s / c) / (Real.Gamma a * (mu_s ^ 2 + s))) ^ 2 *
        (gammaBar * (A0 * h_a * b) ^ 2) ^ s := by rfl

@[simp]
theorem returnSNRMoment_apply (alpha beta a b c A0 h_a mu_s gammaBar s : ℝ) :
    returnSNRMoment alpha beta a b c A0 h_a mu_s gammaBar s =
      (alpha * mu_s ^ 2 * Real.Gamma (1 + s) / (mu_s ^ 2 + s)) ^ 2 *
        (gammaBar * (A0 * h_a * beta) ^ 2) ^ s +
      2 * alpha * (1 - alpha) * mu_s ^ 4 * Real.Gamma (1 + s) * Real.Gamma (a + s / c) /
        ((mu_s ^ 2 + s) ^ 2 * Real.Gamma a) *
        (gammaBar * beta * b * (A0 * h_a) ^ 2) ^ s +
      ((1 - alpha) * mu_s ^ 2 * Real.Gamma (a + s / c) / (Real.Gamma a * (mu_s ^ 2 + s))) ^ 2 *
        (gammaBar * (A0 * h_a * b) ^ 2) ^ s := by rfl

/-- Integrability of `h₁ ↦ h₁ ^ q` under `forwardGainMeasure` on the sharp componentwise strip
`(0 < alpha → -1 < q) ∧ (alpha < 1 → -(a * c) < q) ∧ -(mu_s ^ 2) < q`. -/
theorem integrable_rpow_forwardGainMeasure_of_bounds
    {alpha beta a b c A0 h_a mu_s q : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hq0 : 0 < alpha → -1 < q) (hq1 : alpha < 1 → -(a * c) < q) (hqmu : -(mu_s ^ 2) < q) :
    Integrable (fun h₁ : ℝ ↦ h₁ ^ q) (forwardGainMeasure alpha beta a b c A0 h_a mu_s) := by
  let μt := eggMeasure alpha beta a b c
  let μp := pointingLossMeasure A0 (2 * mu_s) 1
  let μ₁ := forwardGainMeasure alpha beta a b c A0 h_a mu_s
  let _ := isProbabilityMeasure_eggMeasure h0 h1 hbeta ha hb hc
  let _ := isProbabilityMeasure_pointingLossMeasure (A0 := A0) (omega_e := 2 * mu_s)
    (sigma_s := 1) one_pos
  have ht_int : Integrable (fun x : ℝ ↦ x ^ q) μt :=
    (integrable_rpow_eggMeasure_iff h0 h1 hbeta ha hb hc q).2 ⟨hq0, hq1⟩
  have hp_int : Integrable (fun y : ℝ ↦ y ^ q) μp := by
    rw [integrable_rpow_pointingLossMeasure_iff hA (mul_pos two_pos hμ) one_pos q]
    simpa [show 2 * mu_s / (2 * (1 : ℝ)) = mu_s by ring] using hqmu
  have hprod : Integrable (fun p : ℝ × ℝ ↦ h_a ^ q * (p.1 ^ q * p.2 ^ q)) (μt.prod μp) :=
    (ht_int.mul_prod hp_int).const_mul (h_a ^ q)
  have hae_t : ∀ᵐ p : ℝ × ℝ ∂(μt.prod μp), 0 < p.1 := by
    have hmap : (μt.prod μp).map Prod.fst = μt := by simp [Measure.map_fst_prod]
    have hae : ∀ᵐ x ∂μt, 0 < x := ae_pos_eggMeasure _ _ _ _ _
    rw [← hmap] at hae
    exact ae_of_ae_map measurable_fst.aemeasurable hae
  have hae_p : ∀ᵐ p : ℝ × ℝ ∂(μt.prod μp), 0 < p.2 := by
    have hmap : (μt.prod μp).map Prod.snd = μp := by simp [Measure.map_snd_prod]
    have hae : ∀ᵐ y ∂μp, 0 < y := by
      filter_upwards [ae_Ioc_pointingLossMeasure (omega_e := 2 * mu_s) hA one_pos] with y hy
      exact hy.1
    rw [← hmap] at hae
    exact ae_of_ae_map measurable_snd.aemeasurable hae
  have hprod_fg : Integrable (fun p : ℝ × ℝ ↦ (forwardGain h_a p.1 p.2) ^ q) (μt.prod μp) := by
    refine hprod.congr ?_
    filter_upwards [hae_t, hae_p] with p hp1 hp2
    rw [forwardGain_apply, Real.mul_rpow (mul_pos hha hp1).le hp2.le,
      Real.mul_rpow hha.le hp1.le]
    ring
  have hmap := forwardGainMeasure_eq_map_egg_pointing h0 h1 hbeta ha hb hc hA hha hμ
  have hmeas : AEStronglyMeasurable (fun h₁ : ℝ ↦ h₁ ^ q) μ₁ :=
    (measurable_id.pow_const q).aemeasurable.aestronglyMeasurable
  have hmeas_fg : Measurable (fun p : ℝ × ℝ ↦ forwardGain h_a p.1 p.2) := by
    simp_rw [forwardGain_apply]
    exact (measurable_const.mul measurable_fst).mul measurable_snd
  dsimp only [μ₁] at hmeas ⊢
  rw [← hmap] at hmeas ⊢
  exact (integrable_map_measure hmeas hmeas_fg.aemeasurable).2 hprod_fg

/-- Exact `q`-th moment of `forwardGainMeasure` on the sharp componentwise strip. -/
theorem integral_rpow_forwardGainMeasure_of_bounds
    {alpha beta a b c A0 h_a mu_s q : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hq0 : 0 < alpha → -1 < q) (hq1 : alpha < 1 → -(a * c) < q) (hqmu : -(mu_s ^ 2) < q) :
    ∫ h₁ : ℝ, h₁ ^ q ∂forwardGainMeasure alpha beta a b c A0 h_a mu_s =
      (alpha * mu_s ^ 2 * Real.Gamma (1 + q) / (mu_s ^ 2 + q)) * (A0 * h_a * beta) ^ q +
        ((1 - alpha) * mu_s ^ 2 * Real.Gamma (a + q / c) /
          (Real.Gamma a * (mu_s ^ 2 + q))) * (A0 * h_a * b) ^ q := by
  let μt := eggMeasure alpha beta a b c
  let μp := pointingLossMeasure A0 (2 * mu_s) 1
  let μ₁ := forwardGainMeasure alpha beta a b c A0 h_a mu_s
  let _ := isProbabilityMeasure_eggMeasure h0 h1 hbeta ha hb hc
  let _ := isProbabilityMeasure_pointingLossMeasure (A0 := A0) (omega_e := 2 * mu_s)
    (sigma_s := 1) one_pos
  have hmap := forwardGainMeasure_eq_map_egg_pointing h0 h1 hbeta ha hb hc hA hha hμ
  have hmeas_fg : Measurable (fun p : ℝ × ℝ ↦ forwardGain h_a p.1 p.2) := by
    simp_rw [forwardGain_apply]
    exact (measurable_const.mul measurable_fst).mul measurable_snd
  have hmeas : AEStronglyMeasurable (fun h₁ : ℝ ↦ h₁ ^ q) μ₁ :=
    (measurable_id.pow_const q).aemeasurable.aestronglyMeasurable
  have hae_t : ∀ᵐ p : ℝ × ℝ ∂(μt.prod μp), 0 < p.1 := by
    have hm : (μt.prod μp).map Prod.fst = μt := by simp [Measure.map_fst_prod]
    have hae : ∀ᵐ x ∂μt, 0 < x := ae_pos_eggMeasure _ _ _ _ _
    rw [← hm] at hae
    exact ae_of_ae_map measurable_fst.aemeasurable hae
  have hae_p : ∀ᵐ p : ℝ × ℝ ∂(μt.prod μp), 0 < p.2 := by
    have hm : (μt.prod μp).map Prod.snd = μp := by simp [Measure.map_snd_prod]
    have hae : ∀ᵐ y ∂μp, 0 < y := by
      filter_upwards [ae_Ioc_pointingLossMeasure (omega_e := 2 * mu_s) hA one_pos] with y hy
      exact hy.1
    rw [← hm] at hae
    exact ae_of_ae_map measurable_snd.aemeasurable hae
  have hcongr : (fun p : ℝ × ℝ ↦ (forwardGain h_a p.1 p.2) ^ q) =ᵐ[μt.prod μp]
      fun p : ℝ × ℝ ↦ h_a ^ q * (p.1 ^ q * p.2 ^ q) := by
    filter_upwards [hae_t, hae_p] with p hp1 hp2
    rw [forwardGain_apply, Real.mul_rpow (mul_pos hha hp1).le hp2.le,
      Real.mul_rpow hha.le hp1.le]
    ring
  have hegg := integral_rpow_eggMeasure_of_bounds h0 h1 hbeta ha hb hc hq0 hq1
  have hpt : ∫ y : ℝ, y ^ q ∂μp = mu_s ^ 2 * A0 ^ q / (mu_s ^ 2 + q) := by
    have h := integral_rpow_pointingLossMeasure hA (mul_pos two_pos hμ) one_pos
      (by simpa [show 2 * mu_s / (2 * (1 : ℝ)) = mu_s by ring] using hqmu)
    simpa [show 2 * mu_s / (2 * (1 : ℝ)) = mu_s by ring] using h
  dsimp only [μ₁] at hmeas ⊢
  rw [← hmap] at hmeas ⊢
  rw [integral_map hmeas_fg.aemeasurable hmeas, integral_congr_ae hcongr, integral_const_mul,
    integral_prod_mul (fun x : ℝ ↦ x ^ q) (fun y : ℝ ↦ y ^ q), hegg, hpt,
    Real.mul_rpow (mul_pos hA hha).le hbeta.le, Real.mul_rpow hA.le hha.le,
    Real.mul_rpow (mul_pos hA hha).le hb.le, Real.mul_rpow hA.le hha.le]
  have hga : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hden : mu_s ^ 2 + q ≠ 0 := by linarith
  field_simp [hga, hden]

/-- Integrability of `h ↦ h ^ q` under `compositeGainMeasure` on the sharp componentwise strip
`(0 < alpha → -1 < q) ∧ (alpha < 1 → -(a * c) < q) ∧ -(mu_s ^ 2) < q`. -/
theorem integrable_rpow_compositeGainMeasure_of_bounds
    {alpha beta a b c A0 h_a mu_s q : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hq0 : 0 < alpha → -1 < q) (hq1 : alpha < 1 → -(a * c) < q) (hqmu : -(mu_s ^ 2) < q) :
    Integrable (fun h : ℝ ↦ h ^ q) (compositeGainMeasure alpha beta a b c A0 h_a mu_s) := by
  let μ₁ := forwardGainMeasure alpha beta a b c A0 h_a mu_s
  let μ := compositeGainMeasure alpha beta a b c A0 h_a mu_s
  let _ := isProbabilityMeasure_forwardGainMeasure h0 h1 hbeta ha hb hc hA hha hμ
  have hfg_int : Integrable (fun h₁ : ℝ ↦ h₁ ^ q) μ₁ :=
    integrable_rpow_forwardGainMeasure_of_bounds h0 h1 hbeta ha hb hc hA hha hμ hq0 hq1 hqmu
  have hprod : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ q * p.2 ^ q) (μ₁.prod μ₁) :=
    hfg_int.mul_prod hfg_int
  have hae_fg : ∀ᵐ h₁ ∂μ₁, 0 < h₁ := ae_pos_forwardGainMeasure _ _ _ _ _ _ _ _
  have hae1 : ∀ᵐ p : ℝ × ℝ ∂(μ₁.prod μ₁), 0 < p.1 := by
    have hm : (μ₁.prod μ₁).map Prod.fst = μ₁ := by simp [Measure.map_fst_prod]
    rw [← hm] at hae_fg
    exact ae_of_ae_map measurable_fst.aemeasurable hae_fg
  have hae2 : ∀ᵐ p : ℝ × ℝ ∂(μ₁.prod μ₁), 0 < p.2 := by
    have hm : (μ₁.prod μ₁).map Prod.snd = μ₁ := by simp [Measure.map_snd_prod]
    rw [← hm] at hae_fg
    exact ae_of_ae_map measurable_snd.aemeasurable hae_fg
  have hprod_mul : Integrable (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ q) (μ₁.prod μ₁) := by
    refine hprod.congr ?_
    filter_upwards [hae1, hae2] with p hp1 hp2
    exact (Real.mul_rpow hp1.le hp2.le).symm
  have hmap := compositeGainMeasure_eq_map_forward h0 h1 hbeta ha hb hc hA hha hμ
  have hmeas : AEStronglyMeasurable (fun h : ℝ ↦ h ^ q) μ :=
    (measurable_id.pow_const q).aemeasurable.aestronglyMeasurable
  dsimp only [μ] at hmeas ⊢
  rw [← hmap] at hmeas ⊢
  exact (integrable_map_measure hmeas measurable_mul.aemeasurable).2 hprod_mul

/-- Exact `q`-th moment of `compositeGainMeasure` on the sharp componentwise strip. -/
theorem integral_rpow_compositeGainMeasure_of_bounds
    {alpha beta a b c A0 h_a mu_s q : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hq0 : 0 < alpha → -1 < q) (hq1 : alpha < 1 → -(a * c) < q) (hqmu : -(mu_s ^ 2) < q) :
    ∫ h : ℝ, h ^ q ∂compositeGainMeasure alpha beta a b c A0 h_a mu_s =
      (alpha * mu_s ^ 2 * Real.Gamma (1 + q) / (mu_s ^ 2 + q)) ^ 2 *
        ((A0 * h_a * beta) ^ 2) ^ q +
      2 * alpha * (1 - alpha) * mu_s ^ 4 * Real.Gamma (1 + q) * Real.Gamma (a + q / c) /
        ((mu_s ^ 2 + q) ^ 2 * Real.Gamma a) *
        (beta * b * (A0 * h_a) ^ 2) ^ q +
      ((1 - alpha) * mu_s ^ 2 * Real.Gamma (a + q / c) / (Real.Gamma a * (mu_s ^ 2 + q))) ^ 2 *
        ((A0 * h_a * b) ^ 2) ^ q := by
  let μ₁ := forwardGainMeasure alpha beta a b c A0 h_a mu_s
  let μ := compositeGainMeasure alpha beta a b c A0 h_a mu_s
  let _ := isProbabilityMeasure_forwardGainMeasure h0 h1 hbeta ha hb hc hA hha hμ
  have hmap := compositeGainMeasure_eq_map_forward h0 h1 hbeta ha hb hc hA hha hμ
  have hmeas : AEStronglyMeasurable (fun h : ℝ ↦ h ^ q) μ :=
    (measurable_id.pow_const q).aemeasurable.aestronglyMeasurable
  have hae_fg : ∀ᵐ h₁ ∂μ₁, 0 < h₁ := ae_pos_forwardGainMeasure _ _ _ _ _ _ _ _
  have hae1 : ∀ᵐ p : ℝ × ℝ ∂(μ₁.prod μ₁), 0 < p.1 := by
    have hm : (μ₁.prod μ₁).map Prod.fst = μ₁ := by simp [Measure.map_fst_prod]
    rw [← hm] at hae_fg
    exact ae_of_ae_map measurable_fst.aemeasurable hae_fg
  have hae2 : ∀ᵐ p : ℝ × ℝ ∂(μ₁.prod μ₁), 0 < p.2 := by
    have hm : (μ₁.prod μ₁).map Prod.snd = μ₁ := by simp [Measure.map_snd_prod]
    rw [← hm] at hae_fg
    exact ae_of_ae_map measurable_snd.aemeasurable hae_fg
  have hcongr : (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ q) =ᵐ[μ₁.prod μ₁]
      fun p : ℝ × ℝ ↦ p.1 ^ q * p.2 ^ q := by
    filter_upwards [hae1, hae2] with p hp1 hp2
    exact Real.mul_rpow hp1.le hp2.le
  dsimp only [μ] at hmeas ⊢
  rw [← hmap] at hmeas ⊢
  rw [integral_map measurable_mul.aemeasurable hmeas, integral_congr_ae hcongr,
    integral_prod_mul (fun x : ℝ ↦ x ^ q) (fun y : ℝ ↦ y ^ q),
    integral_rpow_forwardGainMeasure_of_bounds h0 h1 hbeta ha hb hc hA hha hμ hq0 hq1 hqmu]
  have hX1 : 0 ≤ A0 * h_a * beta := (mul_pos (mul_pos hA hha) hbeta).le
  have hX2 : 0 ≤ A0 * h_a * b := (mul_pos (mul_pos hA hha) hb).le
  have hp1 : (A0 * h_a * beta) ^ q * (A0 * h_a * beta) ^ q = ((A0 * h_a * beta) ^ 2) ^ q := by
    rw [← Real.mul_rpow hX1 hX1, sq]
  have hp2 : (A0 * h_a * beta) ^ q * (A0 * h_a * b) ^ q = (beta * b * (A0 * h_a) ^ 2) ^ q := by
    rw [← Real.mul_rpow hX1 hX2]
    congr 1; ring
  have hp3 : (A0 * h_a * b) ^ q * (A0 * h_a * b) ^ q = ((A0 * h_a * b) ^ 2) ^ q := by
    rw [← Real.mul_rpow hX2 hX2, sq]
  have hga : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hden : mu_s ^ 2 + q ≠ 0 := by linarith
  calc
    ((alpha * mu_s ^ 2 * Real.Gamma (1 + q) / (mu_s ^ 2 + q)) * (A0 * h_a * beta) ^ q +
        ((1 - alpha) * mu_s ^ 2 * Real.Gamma (a + q / c) /
          (Real.Gamma a * (mu_s ^ 2 + q))) * (A0 * h_a * b) ^ q) *
      ((alpha * mu_s ^ 2 * Real.Gamma (1 + q) / (mu_s ^ 2 + q)) * (A0 * h_a * beta) ^ q +
        ((1 - alpha) * mu_s ^ 2 * Real.Gamma (a + q / c) /
          (Real.Gamma a * (mu_s ^ 2 + q))) * (A0 * h_a * b) ^ q)
      = (alpha * mu_s ^ 2 * Real.Gamma (1 + q) / (mu_s ^ 2 + q)) ^ 2 *
          ((A0 * h_a * beta) ^ q * (A0 * h_a * beta) ^ q) +
        2 * (alpha * mu_s ^ 2 * Real.Gamma (1 + q) / (mu_s ^ 2 + q)) *
          ((1 - alpha) * mu_s ^ 2 * Real.Gamma (a + q / c) / (Real.Gamma a * (mu_s ^ 2 + q))) *
          ((A0 * h_a * beta) ^ q * (A0 * h_a * b) ^ q) +
        ((1 - alpha) * mu_s ^ 2 * Real.Gamma (a + q / c) / (Real.Gamma a * (mu_s ^ 2 + q))) ^ 2 *
          ((A0 * h_a * b) ^ q * (A0 * h_a * b) ^ q) := by ring
    _ = _ := by
          rw [hp1, hp2, hp3]
          field_simp [hga, hden]

/-- Integrability of `γ ↦ γ ^ s` under `returnSNRMeasure` on the sharp componentwise strip
`(0 < alpha → -1 < s) ∧ (alpha < 1 → -(a * c) < s) ∧ -(mu_s ^ 2) < s`. -/
theorem integrable_rpow_returnSNRMeasure_of_bounds
    {alpha beta a b c A0 h_a mu_s gammaBar s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hs0 : 0 < alpha → -1 < s) (hs1 : alpha < 1 → -(a * c) < s) (hsmu : -(mu_s ^ 2) < s) :
    Integrable (fun γ : ℝ ↦ γ ^ s) (returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar) := by
  let μ := compositeGainMeasure alpha beta a b c A0 h_a mu_s
  let μsnr := returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar
  have hcomp_int : Integrable (fun h : ℝ ↦ h ^ s) μ :=
    integrable_rpow_compositeGainMeasure_of_bounds h0 h1 hbeta ha hb hc hA hha hμ hs0 hs1 hsmu
  have hscaled : Integrable (fun h : ℝ ↦ (gammaBar * h) ^ s) μ := by
    refine (hcomp_int.const_mul (gammaBar ^ s)).congr ?_
    filter_upwards [ae_pos_compositeGainMeasure alpha beta a b c A0 h_a mu_s] with h hh
    exact (Real.mul_rpow hγb.le hh.le).symm
  have hmap := map_compositeGainMeasure_eq_returnSNRMeasure
    h0 h1 hbeta ha hb hc hA hha hμ hγb
  have hmeas : AEStronglyMeasurable (fun γ : ℝ ↦ γ ^ s) μsnr :=
    (measurable_id.pow_const s).aemeasurable.aestronglyMeasurable
  dsimp only [μsnr] at hmeas ⊢
  rw [← hmap] at hmeas ⊢
  exact (integrable_map_measure hmeas (measurable_const_mul gammaBar).aemeasurable).2 hscaled

/-- Exact `s`-th moment of `returnSNRMeasure` on the sharp componentwise strip
`(0 < alpha → -1 < s) ∧ (alpha < 1 → -(a * c) < s) ∧ -(mu_s ^ 2) < s`. -/
theorem integral_rpow_returnSNRMeasure_of_bounds
    {alpha beta a b c A0 h_a mu_s gammaBar s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hs0 : 0 < alpha → -1 < s) (hs1 : alpha < 1 → -(a * c) < s) (hsmu : -(mu_s ^ 2) < s) :
    ∫ γ : ℝ, γ ^ s ∂returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar =
      returnSNRMoment alpha beta a b c A0 h_a mu_s gammaBar s := by
  let μ := compositeGainMeasure alpha beta a b c A0 h_a mu_s
  let μsnr := returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar
  have hmap := map_compositeGainMeasure_eq_returnSNRMeasure
    h0 h1 hbeta ha hb hc hA hha hμ hγb
  have hmeas : AEStronglyMeasurable (fun γ : ℝ ↦ γ ^ s) μsnr :=
    (measurable_id.pow_const s).aemeasurable.aestronglyMeasurable
  have hcongr : (fun h : ℝ ↦ (gammaBar * h) ^ s) =ᵐ[μ] fun h : ℝ ↦ gammaBar ^ s * h ^ s := by
    filter_upwards [ae_pos_compositeGainMeasure alpha beta a b c A0 h_a mu_s] with h hh
    exact Real.mul_rpow hγb.le hh.le
  dsimp only [μsnr] at hmeas ⊢
  rw [← hmap] at hmeas ⊢
  rw [integral_map (measurable_const_mul gammaBar).aemeasurable hmeas, integral_congr_ae hcongr,
    integral_const_mul,
    integral_rpow_compositeGainMeasure_of_bounds h0 h1 hbeta ha hb hc hA hha hμ hs0 hs1 hsmu,
    returnSNRMoment_apply]
  have h1s : gammaBar ^ s * ((A0 * h_a * beta) ^ 2) ^ s =
      (gammaBar * (A0 * h_a * beta) ^ 2) ^ s :=
    (Real.mul_rpow hγb.le (sq_nonneg _)).symm
  have h2s : gammaBar ^ s * (beta * b * (A0 * h_a) ^ 2) ^ s =
      (gammaBar * beta * b * (A0 * h_a) ^ 2) ^ s := by
    rw [← Real.mul_rpow hγb.le
      (mul_nonneg (mul_nonneg hbeta.le hb.le) (sq_nonneg _))]
    congr 1; ring
  have h3s : gammaBar ^ s * ((A0 * h_a * b) ^ 2) ^ s = (gammaBar * (A0 * h_a * b) ^ 2) ^ s :=
    (Real.mul_rpow hγb.le (sq_nonneg _)).symm
  rw [mul_add, mul_add]
  have hr1 : gammaBar ^ s * ((alpha * mu_s ^ 2 * Real.Gamma (1 + s) / (mu_s ^ 2 + s)) ^ 2 *
      ((A0 * h_a * beta) ^ 2) ^ s) =
      (alpha * mu_s ^ 2 * Real.Gamma (1 + s) / (mu_s ^ 2 + s)) ^ 2 *
        (gammaBar * (A0 * h_a * beta) ^ 2) ^ s := by
    rw [← h1s]; ring
  have hr2 : gammaBar ^ s * (2 * alpha * (1 - alpha) * mu_s ^ 4 * Real.Gamma (1 + s) *
      Real.Gamma (a + s / c) / ((mu_s ^ 2 + s) ^ 2 * Real.Gamma a) *
      (beta * b * (A0 * h_a) ^ 2) ^ s) =
      2 * alpha * (1 - alpha) * mu_s ^ 4 * Real.Gamma (1 + s) * Real.Gamma (a + s / c) /
        ((mu_s ^ 2 + s) ^ 2 * Real.Gamma a) * (gammaBar * beta * b * (A0 * h_a) ^ 2) ^ s := by
    rw [← h2s]; ring
  have hr3 : gammaBar ^ s * (((1 - alpha) * mu_s ^ 2 * Real.Gamma (a + s / c) /
      (Real.Gamma a * (mu_s ^ 2 + s))) ^ 2 * ((A0 * h_a * b) ^ 2) ^ s) =
      ((1 - alpha) * mu_s ^ 2 * Real.Gamma (a + s / c) / (Real.Gamma a * (mu_s ^ 2 + s))) ^ 2 *
        (gammaBar * (A0 * h_a * b) ^ 2) ^ s := by
    rw [← h3s]; ring
  rw [hr1, hr2, hr3]

/-- Nonnegativity of `returnSNRMoment` on the sharp componentwise integrability strip. -/
theorem returnSNRMoment_nonneg
    {alpha beta a b c A0 h_a mu_s gammaBar s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hs0 : 0 < alpha → -1 < s) (hs1 : alpha < 1 → -(a * c) < s) (hsmu : -(mu_s ^ 2) < s) :
    0 ≤ returnSNRMoment alpha beta a b c A0 h_a mu_s gammaBar s := by
  rw [← integral_rpow_returnSNRMeasure_of_bounds
    h0 h1 hbeta ha hb hc hA hha hμ hγb hs0 hs1 hsmu]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_pos_returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar] with γ hγ
  exact Real.rpow_nonneg hγ.le _

end PowerMoments

/-! ### 2. Diversity Order (Section III.C, Eq. (20) and Boundary Regimes) -/

section DiversityOrder

private lemma cdf_map_const_mul_eq_cdf_div {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {gammaBar gamma_th : ℝ} (hγ : 0 < gammaBar) :
    cdf (μ.map (fun h ↦ gammaBar * h)) gamma_th = cdf μ (gamma_th / gammaBar) := by
  have hpm : IsProbabilityMeasure (μ.map (fun h ↦ gammaBar * h)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_const_mul gammaBar).aemeasurable).mpr ‹_›
  rw [@cdf_eq_real _ hpm gamma_th, @cdf_eq_real _ ‹_› (gamma_th / gammaBar),
    Measure.real_def, Measure.real_def,
    Measure.map_apply (measurable_const_mul gammaBar) measurableSet_Iic]
  have hpre : (fun h : ℝ ↦ gammaBar * h) ⁻¹' Iic gamma_th = Iic (gamma_th / gammaBar) := by
    ext h
    simp only [mem_preimage, mem_Iic]
    exact ⟨fun hle ↦ (le_div_iff₀' hγ).2 hle, fun hle ↦ (le_div_iff₀' hγ).1 hle⟩
  rw [hpre]

private lemma cdf_compositeGainMeasure_le_mul_rpow
    {alpha beta a b c A0 h_a mu_s q t : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hq : 0 < q) (ht : 0 < t)
    (hq0 : 0 < alpha → q < 1) (hq1 : alpha < 1 → q < a * c) (hqmu : q < mu_s ^ 2) :
    cdf (compositeGainMeasure alpha beta a b c A0 h_a mu_s) t ≤
      (∫ h : ℝ, h ^ (-q) ∂compositeGainMeasure alpha beta a b c A0 h_a mu_s) * t ^ q := by
  let μ := compositeGainMeasure alpha beta a b c A0 h_a mu_s
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_compositeGainMeasure h0 h1 hbeta ha hb hc hA hha hμ
  have hint : Integrable (fun h : ℝ ↦ h ^ (-q)) μ :=
    integrable_rpow_compositeGainMeasure_of_bounds h0 h1 hbeta ha hb hc hA hha hμ
      (fun h ↦ by linarith [hq0 h]) (fun h ↦ by linarith [hq1 h]) (by linarith)
  have hIic : μ (Iic 0) = 0 := compositeGainMeasure_Iic_zero _ _ _ _ _ _ _ _
  have hcdf_eq : cdf μ t = ∫ _ in Ioc 0 t, (1 : ℝ) ∂μ := by
    rw [@cdf_eq_real _ ‹_› t, Measure.real_def]
    have hsplit : Iic t = Iic (0 : ℝ) ∪ Ioc 0 t := (Iic_union_Ioc_eq_Iic ht.le).symm
    rw [hsplit, measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, hIic, zero_add,
      ← Measure.real_def, setIntegral_const, smul_eq_mul, mul_one]
  have hmarkov : ∫ _ in Ioc 0 t, (1 : ℝ) ∂μ ≤ ∫ h in Ioc 0 t, t ^ q * h ^ (-q) ∂μ := by
    refine setIntegral_mono_on integrableOn_const (hint.const_mul (t ^ q)).integrableOn
      measurableSet_Ioc fun h hh ↦ ?_
    have hrpow_le : h ^ q ≤ t ^ q := Real.rpow_le_rpow hh.1.le hh.2 hq.le
    have hmul : h ^ q * h ^ (-q) = 1 := by
      rw [← Real.rpow_add hh.1, add_neg_cancel, Real.rpow_zero]
    calc (1 : ℝ) = h ^ q * h ^ (-q) := hmul.symm
      _ ≤ t ^ q * h ^ (-q) := mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hh.1.le _)
  have hset_le : ∫ h in Ioc 0 t, t ^ q * h ^ (-q) ∂μ ≤ (∫ h : ℝ, h ^ (-q) ∂μ) * t ^ q := by
    rw [integral_const_mul, mul_comm (t ^ q)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht.le _)
    refine setIntegral_le_integral hint ?_
    filter_upwards [ae_pos_compositeGainMeasure alpha beta a b c A0 h_a mu_s] with h hh
    exact Real.rpow_nonneg hh.le _
  exact hcdf_eq.trans_le (hmarkov.trans hset_le)

private lemma expMeasure_real_Ioc_eq {beta u : ℝ} (hbeta : 0 < beta) (hu : 0 ≤ u) :
    (expMeasure beta⁻¹).real (Ioc 0 u) = 1 - Real.exp (-u / beta) := by
  let _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hbeta)
  have h0 : cdf (expMeasure beta⁻¹) 0 = 0 := by
    have h := Measure.measureReal_Ioi_eq_one_sub_cdf (expMeasure beta⁻¹) 0
    rw [TauCeti.Probability.measureReal_Ioi_expMeasure (inv_pos.mpr hbeta) 0] at h
    simp only [le_refl, ↓reduceIte, mul_zero, neg_zero, Real.exp_zero] at h
    linarith
  have hu' : cdf (expMeasure beta⁻¹) u = 1 - Real.exp (-u / beta) := by
    have h := Measure.measureReal_Ioi_eq_one_sub_cdf (expMeasure beta⁻¹) u
    rw [TauCeti.Probability.measureReal_Ioi_expMeasure (inv_pos.mpr hbeta) u,
      ite_eq_left_iff.mpr fun hlt ↦ absurd hu hlt] at h
    have hexp : -(beta⁻¹ * u) = -u / beta := by ring
    rw [hexp] at h
    linarith
  rw [Measure.measureReal_Ioc_eq_cdf_sub (expMeasure beta⁻¹) hu, h0, hu', sub_zero]

private lemma expMeasure_real_Ioc_ge {beta u : ℝ} (hbeta : 0 < beta)
    (hu0 : 0 ≤ u) (hub : u ≤ beta) :
    u / (2 * beta) ≤ (expMeasure beta⁻¹).real (Ioc 0 u) := by
  rw [expMeasure_real_Ioc_eq hbeta hu0]
  set y : ℝ := u / beta
  have hy0 : 0 ≤ y := div_nonneg hu0 hbeta.le
  have hy1 : y ≤ 1 := (div_le_one hbeta).2 hub
  have hadd : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hexp_inv : Real.exp (-y) ≤ (1 + y)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) hadd
  have hinv_le : (1 + y)⁻¹ ≤ 1 - y / 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hy_eq : -u / beta = -y := by dsimp [y]; ring
  have hdiv_eq : u / (2 * beta) = y / 2 := by dsimp [y]; ring
  rw [hy_eq, hdiv_eq]
  linarith

private lemma generalizedGammaMeasure_real_Ioc_ge {a b c u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu0 : 0 < u) (hub : u ≤ b) :
    Real.exp (-1) / (a * b ^ (a * c) * Real.Gamma a) * u ^ (a * c) ≤
      (TauCeti.Probability.generalizedGammaMeasure a c b).real (Ioc 0 u) := by
  let μg := TauCeti.Probability.generalizedGammaMeasure a c b
  let _ := TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure ha hc.ne' hb
  have hg_int : Integrable (TauCeti.Probability.generalizedGammaPDFReal a c b) volume := by
    have : IsFiniteMeasure μg := inferInstance
    dsimp only [μg] at this
    rw [TauCeti.Probability.generalizedGammaMeasure_eq_withDensity,
      show TauCeti.Probability.generalizedGammaPDF a c b =
        fun x ↦ ENNReal.ofReal (TauCeti.Probability.generalizedGammaPDFReal a c b x) from
        funext (TauCeti.Probability.generalizedGammaPDF_eq_ofReal a c b)] at this
    exact TauCeti.Probability.integrable_of_eq_withDensity rfl
      (TauCeti.Probability.measurable_generalizedGammaPDFReal a c b).aemeasurable
      (ae_of_all _ (TauCeti.Probability.generalizedGammaPDFReal_nonneg a c b))
  have hg_real : μg.real (Ioc 0 u) =
      ∫ x in Ioc 0 u, TauCeti.Probability.generalizedGammaPDFReal a c b x := by
    dsimp only [μg]
    rw [TauCeti.Probability.generalizedGammaMeasure_eq_withDensity,
      show TauCeti.Probability.generalizedGammaPDF a c b =
        fun x ↦ ENNReal.ofReal (TauCeti.Probability.generalizedGammaPDFReal a c b x) from
        funext (TauCeti.Probability.generalizedGammaPDF_eq_ofReal a c b),
      TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_of_all _ (TauCeti.Probability.generalizedGammaPDFReal_nonneg a c b))
        measurableSet_Ioc hg_int.integrableOn.aemeasurable]
  let K : ℝ := c * Real.exp (-1) / (b ^ (a * c) * Real.Gamma a)
  have hK_nn : 0 ≤ K := by
    have := Real.Gamma_pos_of_pos ha
    positivity
  have hrpow_int : IntegrableOn (fun x : ℝ ↦ K * x ^ (a * c - 1)) (Ioc 0 u) := by
    have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff hu0).2
      (by linarith [mul_pos ha hc] : (-1 : ℝ) < a * c - 1)
    exact (hi.congr_set_ae Ioo_ae_eq_Ioc.symm).const_mul K
  have hmono : ∫ x in Ioc 0 u, K * x ^ (a * c - 1) ≤
      ∫ x in Ioc 0 u, TauCeti.Probability.generalizedGammaPDFReal a c b x := by
    refine setIntegral_mono_on hrpow_int hg_int.integrableOn measurableSet_Ioc fun x hx ↦ ?_
    rw [TauCeti.Probability.generalizedGammaPDFReal_of_pos ha hc.ne' hb hx.1, abs_of_pos hc]
    have hxb_le : (x / b) ^ c ≤ 1 :=
      Real.rpow_le_one (div_nonneg hx.1.le hb.le) ((div_le_one hb).2 (hx.2.trans hub)) hc.le
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-(x / b) ^ c) :=
      Real.exp_le_exp.2 (by linarith)
    have hdiv_rpow : (x / b) ^ (a * c - 1) = x ^ (a * c - 1) / b ^ (a * c - 1) :=
      Real.div_rpow hx.1.le hb.le _
    have hpow_b : b ^ (a * c) = b * b ^ (a * c - 1) := by
      conv_lhs => rw [show a * c = 1 + (a * c - 1) by ring]
      rw [Real.rpow_add hb, Real.rpow_one]
    have hcoeff : c / (b * Real.Gamma a) * (x / b) ^ (a * c - 1) =
        c / (b ^ (a * c) * Real.Gamma a) * x ^ (a * c - 1) := by
      rw [hdiv_rpow, hpow_b]
      have hbc1 : b ^ (a * c - 1) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
      have hga : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
      field_simp [hb.ne', hbc1, hga]
    have hxpow_nn : 0 ≤ x ^ (a * c - 1) := Real.rpow_nonneg hx.1.le _
    have hc_nn : 0 ≤ c / (b ^ (a * c) * Real.Gamma a) := by
      have := Real.Gamma_pos_of_pos ha
      positivity
    rw [hcoeff]
    calc K * x ^ (a * c - 1) =
          (c / (b ^ (a * c) * Real.Gamma a) * x ^ (a * c - 1)) * Real.exp (-1) := by
          dsimp [K]; ring
      _ ≤ (c / (b ^ (a * c) * Real.Gamma a) * x ^ (a * c - 1)) * Real.exp (-(x / b) ^ c) :=
          mul_le_mul_of_nonneg_left hexp_ge (mul_nonneg hc_nn hxpow_nn)
  have heval : ∫ x in Ioc 0 u, K * x ^ (a * c - 1) =
      Real.exp (-1) / (a * b ^ (a * c) * Real.Gamma a) * u ^ (a * c) := by
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hu0.le,
      integral_rpow (Or.inl (by linarith [mul_pos ha hc] : (-1 : ℝ) < a * c - 1))]
    have hexp : a * c - 1 + 1 = a * c := by ring
    rw [hexp, Real.zero_rpow (mul_pos ha hc).ne', sub_zero]
    have hga : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hba : b ^ (a * c) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
    dsimp [K]
    field_simp [hc.ne', ha.ne', hga, hba]
  rw [hg_real, ← heval]
  exact hmono

private lemma eggMeasure_real_Ioc_eq {alpha beta a b c u : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    (eggMeasure alpha beta a b c).real (Ioc 0 u) =
      alpha * (expMeasure beta⁻¹).real (Ioc 0 u) +
        (1 - alpha) * (TauCeti.Probability.generalizedGammaMeasure a c b).real (Ioc 0 u) := by
  let _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hbeta)
  let _ := TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure ha hc.ne' hb
  rw [eggMeasure_of_valid h0 h1 hbeta ha hb hc,
    TauCeti.Probability.finiteMixtureMeasure_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Measure.real_def, FunLike.coe_add,
    Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hfin0 : ((eggSimplex alpha h0 h1).weights 0 : ℝ≥0∞) * expMeasure beta⁻¹ (Ioc 0 u) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  have hfin1 : ((eggSimplex alpha h0 h1).weights 1 : ℝ≥0∞) *
      TauCeti.Probability.generalizedGammaMeasure a c b (Ioc 0 u) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  rw [ENNReal.toReal_add hfin0 hfin1, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.coe_toReal, eggSimplex_weights_zero, eggSimplex_weights_one]

private lemma eggMeasure_real_Ioc_one_pos {alpha beta a b c : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    0 < (eggMeasure alpha beta a b c).real (Ioc 0 1) := by
  rw [eggMeasure_real_Ioc_eq h0 h1 hbeta ha hb hc]
  have hexp_pos : 0 < (expMeasure beta⁻¹).real (Ioc 0 1) := by
    rw [expMeasure_real_Ioc_eq hbeta zero_le_one]
    have hlt : Real.exp (-1 / beta) < 1 :=
      Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by norm_num) hbeta)
    linarith
  have hgg_pos : 0 < (TauCeti.Probability.generalizedGammaMeasure a c b).real (Ioc 0 1) := by
    set u := min (1 : ℝ) b
    have hu_pos : 0 < u := lt_min one_pos hb
    have hle1 : u ≤ 1 := min_le_left _ _
    have hleb : u ≤ b := min_le_right _ _
    have hge := generalizedGammaMeasure_real_Ioc_ge ha hb hc hu_pos hleb
    have hmono : (TauCeti.Probability.generalizedGammaMeasure a c b).real (Ioc 0 u) ≤
        (TauCeti.Probability.generalizedGammaMeasure a c b).real (Ioc 0 1) :=
      measureReal_mono (Ioc_subset_Ioc_right hle1)
    have hpow_pos : 0 < Real.exp (-1) / (a * b ^ (a * c) * Real.Gamma a) * u ^ (a * c) := by
      have := Real.Gamma_pos_of_pos ha
      positivity
    exact hpow_pos.trans_le (hge.trans hmono)
  rcases h0.eq_or_lt with rfl | hpos
  · linarith
  · have hnn : 0 ≤ (1 - alpha) *
        (TauCeti.Probability.generalizedGammaMeasure a c b).real (Ioc 0 1) :=
      mul_nonneg (sub_nonneg.2 h1) measureReal_nonneg
    linarith [mul_pos hpos hexp_pos]

private lemma pointingLossMeasure_real_Ioc_eq {A0 mu_s u : ℝ}
    (hA : 0 < A0) (hμ : 0 < mu_s) (hu0 : 0 < u) (huA : u ≤ A0) :
    (pointingLossMeasure A0 (2 * mu_s) 1).real (Ioc 0 u) = (u / A0) ^ (mu_s ^ 2) := by
  let μp := pointingLossMeasure A0 (2 * mu_s) 1
  let _ := isProbabilityMeasure_pointingLossMeasure (A0 := A0) (omega_e := 2 * mu_s)
    (sigma_s := 1) one_pos
  have h0 : cdf μp 0 = 0 := by
    rw [cdf_pointingLossMeasure hA (mul_pos two_pos hμ) one_pos 0]
    simp
  have hu' : cdf μp u = (u / A0) ^ (mu_s ^ 2) := by
    rw [cdf_pointingLossMeasure hA (mul_pos two_pos hμ) one_pos u,
      ite_eq_right_iff.mpr fun hle ↦ absurd hu0 (not_lt.2 hle),
      ite_eq_left_iff.mpr fun hgt ↦ absurd huA hgt]
    congr 1; ring
  rw [Measure.measureReal_Ioc_eq_cdf_sub μp hu0.le, h0, hu', sub_zero]

private lemma cdf_compositeGainMeasure_ge_rectangle
    {alpha beta a b c A0 h_a mu_s u₁ v₁ u₂ v₂ t : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hu₁ : 0 < u₁) (hv₁ : 0 < v₁) (hu₂ : 0 < u₂) (hv₂ : 0 < v₂)
    (hle : (h_a * u₁ * v₁) * (h_a * u₂ * v₂) ≤ t) :
    (eggMeasure alpha beta a b c).real (Ioc 0 u₁) *
      (pointingLossMeasure A0 (2 * mu_s) 1).real (Ioc 0 v₁) *
      ((eggMeasure alpha beta a b c).real (Ioc 0 u₂) *
        (pointingLossMeasure A0 (2 * mu_s) 1).real (Ioc 0 v₂)) ≤
      cdf (compositeGainMeasure alpha beta a b c A0 h_a mu_s) t := by
  let μt := eggMeasure alpha beta a b c
  let μp := pointingLossMeasure A0 (2 * mu_s) 1
  let μ₁ := forwardGainMeasure alpha beta a b c A0 h_a mu_s
  let μ := compositeGainMeasure alpha beta a b c A0 h_a mu_s
  let _ : IsProbabilityMeasure μt := isProbabilityMeasure_eggMeasure h0 h1 hbeta ha hb hc
  let _ : IsProbabilityMeasure μp := isProbabilityMeasure_pointingLossMeasure (sigma_s := 1) one_pos
  let _ : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_forwardGainMeasure h0 h1 hbeta ha hb hc hA hha hμ
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_compositeGainMeasure h0 h1 hbeta ha hb hc hA hha hμ
  have hmeas_fg : Measurable (fun p : ℝ × ℝ ↦ forwardGain h_a p.1 p.2) := by
    simp_rw [forwardGain_apply]
    exact (measurable_const.mul measurable_fst).mul measurable_snd
  have hop (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      μt.real (Ioc 0 u) * μp.real (Ioc 0 v) ≤ μ₁.real (Ioc 0 (h_a * u * v)) := by
    have hsub : (Ioc 0 u) ×ˢ (Ioc 0 v) ⊆
        (fun p : ℝ × ℝ ↦ forwardGain h_a p.1 p.2) ⁻¹' Ioc 0 (h_a * u * v) := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      rw [mem_preimage, mem_Ioc, forwardGain_apply]
      refine ⟨mul_pos (mul_pos hha hx.1) hy.1, ?_⟩
      exact mul_le_mul (mul_le_mul_of_nonneg_left hx.2 hha.le) hy.2 hy.1.le
        (mul_nonneg hha.le hu.le)
    have hprod_le : (μt.prod μp).real ((Ioc 0 u) ×ˢ (Ioc 0 v)) ≤
        (μt.prod μp).real ((fun p : ℝ × ℝ ↦ forwardGain h_a p.1 p.2) ⁻¹' Ioc 0 (h_a * u * v)) :=
      measureReal_mono hsub
    have hprod_eq : (μt.prod μp).real ((Ioc 0 u) ×ˢ (Ioc 0 v)) =
        μt.real (Ioc 0 u) * μp.real (Ioc 0 v) := by
      simp only [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
    have hmap_eq : ((μt.prod μp).map (fun p : ℝ × ℝ ↦ forwardGain h_a p.1 p.2)).real
        (Ioc 0 (h_a * u * v)) = μ₁.real (Ioc 0 (h_a * u * v)) := by
      rw [forwardGainMeasure_eq_map_egg_pointing h0 h1 hbeta ha hb hc hA hha hμ]
    have hmap_pre : ((μt.prod μp).map (fun p : ℝ × ℝ ↦ forwardGain h_a p.1 p.2)).real
        (Ioc 0 (h_a * u * v)) =
        (μt.prod μp).real ((fun p : ℝ × ℝ ↦ forwardGain h_a p.1 p.2) ⁻¹' Ioc 0 (h_a * u * v)) := by
      simp only [Measure.real_def, Measure.map_apply hmeas_fg measurableSet_Ioc]
    rw [← hmap_eq, hmap_pre]
    rwa [hprod_eq] at hprod_le
  have hhop1 := hop u₁ v₁ hu₁ hv₁
  have hhop2 := hop u₂ v₂ hu₂ hv₂
  have hsub2 : (Ioc 0 (h_a * u₁ * v₁)) ×ˢ (Ioc 0 (h_a * u₂ * v₂)) ⊆
      (fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Ioc 0 t := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨mul_pos hx.1 hy.1, ?_⟩
    exact (mul_le_mul hx.2 hy.2 hy.1.le (mul_pos (mul_pos hha hu₁) hv₁).le).trans hle
  have hcomp_le : μ₁.real (Ioc 0 (h_a * u₁ * v₁)) * μ₁.real (Ioc 0 (h_a * u₂ * v₂)) ≤
      μ.real (Ioc 0 t) := by
    have hprod_le : (μ₁.prod μ₁).real ((Ioc 0 (h_a * u₁ * v₁)) ×ˢ (Ioc 0 (h_a * u₂ * v₂))) ≤
        (μ₁.prod μ₁).real ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Ioc 0 t) :=
      measureReal_mono hsub2
    have hprod_eq : (μ₁.prod μ₁).real ((Ioc 0 (h_a * u₁ * v₁)) ×ˢ (Ioc 0 (h_a * u₂ * v₂))) =
        μ₁.real (Ioc 0 (h_a * u₁ * v₁)) * μ₁.real (Ioc 0 (h_a * u₂ * v₂)) := by
      simp only [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
    have hmap_eq : ((μ₁.prod μ₁).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Ioc 0 t) =
        μ.real (Ioc 0 t) := by
      rw [compositeGainMeasure_eq_map_forward h0 h1 hbeta ha hb hc hA hha hμ]
    have hmap_pre : ((μ₁.prod μ₁).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Ioc 0 t) =
        (μ₁.prod μ₁).real ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Ioc 0 t) := by
      simp only [Measure.real_def, Measure.map_apply measurable_mul measurableSet_Ioc]
    rw [← hmap_eq, hmap_pre]
    rwa [hprod_eq] at hprod_le
  have hle_cdf : μ.real (Ioc 0 t) ≤ cdf μ t := by
    rw [@cdf_eq_real _ ‹_› t]
    exact measureReal_mono Ioc_subset_Iic_self
  have hmul_le : μt.real (Ioc 0 u₁) * μp.real (Ioc 0 v₁) *
      (μt.real (Ioc 0 u₂) * μp.real (Ioc 0 v₂)) ≤
      μ₁.real (Ioc 0 (h_a * u₁ * v₁)) * μ₁.real (Ioc 0 (h_a * u₂ * v₂)) :=
    mul_le_mul hhop1 hhop2 (mul_nonneg measureReal_nonneg measureReal_nonneg)
      measureReal_nonneg
  exact hmul_le.trans (hcomp_le.trans hle_cdf)

private lemma exists_cdf_compositeGainMeasure_ge_mul_rpow
    {alpha beta a b c A0 h_a mu_s d : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hd_lo : (d = 1 ∧ 0 < alpha) ∨ (d = a * c ∧ alpha < 1) ∨ d = mu_s ^ 2) :
    ∃ C_lo t₀ : ℝ, 0 < C_lo ∧ 0 < t₀ ∧
      ∀ t : ℝ, 0 < t → t ≤ t₀ →
        C_lo * t ^ d ≤ cdf (compositeGainMeasure alpha beta a b c A0 h_a mu_s) t := by
  let μt := eggMeasure alpha beta a b c
  let μp := pointingLossMeasure A0 (2 * mu_s) 1
  have hm_t1 : 0 < μt.real (Ioc 0 1) := eggMeasure_real_Ioc_one_pos h0 h1 hbeta ha hb hc
  have hm_pA : μp.real (Ioc 0 A0) = 1 := by
    rw [pointingLossMeasure_real_Ioc_eq hA hμ hA le_rfl, div_self hA.ne', Real.one_rpow]
  have hKpos : 0 < h_a ^ 2 * A0 ^ 2 := by positivity
  rcases hd_lo with ⟨rfl, hα_pos⟩ | ⟨rfl, hα_lt⟩ | rfl
  · refine ⟨alpha / (2 * beta * h_a ^ 2 * A0 ^ 2) * μt.real (Ioc 0 1),
        beta * (h_a ^ 2 * A0 ^ 2), by positivity, mul_pos hbeta hKpos, fun t ht_pos ht_le ↦ ?_⟩
    set u₁ := t / (h_a ^ 2 * A0 ^ 2)
    have hu₁_pos : 0 < u₁ := div_pos ht_pos hKpos
    have hu₁_le : u₁ ≤ beta := by rwa [div_le_iff₀ hKpos]
    have hrect := cdf_compositeGainMeasure_ge_rectangle h0 h1 hbeta ha hb hc hA hha hμ
      hu₁_pos hA one_pos hA (by dsimp [u₁]; rw [show (h_a * (t / (h_a ^ 2 * A0 ^ 2)) * A0) *
        (h_a * 1 * A0) = t by field_simp [hha.ne', hA.ne']])
    have hexp_ge := expMeasure_real_Ioc_ge hbeta hu₁_pos.le hu₁_le
    have hegg_ge : alpha * (u₁ / (2 * beta)) ≤ μt.real (Ioc 0 u₁) := by
      rw [eggMeasure_real_Ioc_eq h0 h1 hbeta ha hb hc]
      have hnn : 0 ≤ (1 - alpha) *
          (TauCeti.Probability.generalizedGammaMeasure a c b).real (Ioc 0 u₁) :=
        mul_nonneg (sub_nonneg.2 h1) measureReal_nonneg
      linarith [mul_le_mul_of_nonneg_left hexp_ge h0]
    rw [hm_pA, mul_one, mul_one] at hrect
    rw [Real.rpow_one]
    have hlhs : alpha / (2 * beta * h_a ^ 2 * A0 ^ 2) * μt.real (Ioc 0 1) * t =
        (alpha * (u₁ / (2 * beta))) * μt.real (Ioc 0 1) := by
      dsimp [u₁]; ring
    rw [hlhs]
    exact (mul_le_mul_of_nonneg_right hegg_ge hm_t1.le).trans hrect
  · let cgg := Real.exp (-1) / (a * b ^ (a * c) * Real.Gamma a)
    have hcgg_pos : 0 < cgg := by
      have := Real.Gamma_pos_of_pos ha
      dsimp [cgg]; positivity
    refine ⟨(1 - alpha) * cgg * (h_a ^ 2 * A0 ^ 2) ^ (-(a * c)) * μt.real (Ioc 0 1),
        b * (h_a ^ 2 * A0 ^ 2),
        mul_pos (mul_pos (mul_pos (sub_pos.2 hα_lt) hcgg_pos)
          (Real.rpow_pos_of_pos hKpos _)) hm_t1,
        mul_pos hb hKpos, fun t ht_pos ht_le ↦ ?_⟩
    set u₁ := t / (h_a ^ 2 * A0 ^ 2)
    have hu₁_pos : 0 < u₁ := div_pos ht_pos hKpos
    have hu₁_le : u₁ ≤ b := by rwa [div_le_iff₀ hKpos]
    have hrect := cdf_compositeGainMeasure_ge_rectangle h0 h1 hbeta ha hb hc hA hha hμ
      hu₁_pos hA one_pos hA (by dsimp [u₁]; rw [show (h_a * (t / (h_a ^ 2 * A0 ^ 2)) * A0) *
        (h_a * 1 * A0) = t by field_simp [hha.ne', hA.ne']])
    have hgg_ge := generalizedGammaMeasure_real_Ioc_ge ha hb hc hu₁_pos hu₁_le
    have hegg_ge : (1 - alpha) * (cgg * u₁ ^ (a * c)) ≤ μt.real (Ioc 0 u₁) := by
      rw [eggMeasure_real_Ioc_eq h0 h1 hbeta ha hb hc]
      have hnn : 0 ≤ alpha * (expMeasure beta⁻¹).real (Ioc 0 u₁) :=
        mul_nonneg h0 measureReal_nonneg
      linarith [mul_le_mul_of_nonneg_left hgg_ge (sub_nonneg.2 h1)]
    have hu_rpow : u₁ ^ (a * c) = (h_a ^ 2 * A0 ^ 2) ^ (-(a * c)) * t ^ (a * c) := by
      dsimp [u₁]
      rw [Real.div_rpow ht_pos.le hKpos.le, Real.rpow_neg hKpos.le]
      ring
    rw [hm_pA, mul_one, mul_one] at hrect
    have hlhs : (1 - alpha) * cgg * (h_a ^ 2 * A0 ^ 2) ^ (-(a * c)) * μt.real (Ioc 0 1) *
        t ^ (a * c) = ((1 - alpha) * (cgg * u₁ ^ (a * c))) * μt.real (Ioc 0 1) := by
      rw [hu_rpow]; ring
    rw [hlhs]
    exact (mul_le_mul_of_nonneg_right hegg_ge hm_t1.le).trans hrect
  · refine ⟨(h_a ^ 2 * A0 ^ 2) ^ (-(mu_s ^ 2)) * μt.real (Ioc 0 1) ^ 2,
        h_a ^ 2 * A0 ^ 2,
        mul_pos (Real.rpow_pos_of_pos hKpos _) (sq_pos_of_pos hm_t1),
        hKpos, fun t ht_pos ht_le ↦ ?_⟩
    set v₁ := t / (h_a ^ 2 * A0)
    have hv₁_pos : 0 < v₁ := div_pos ht_pos (mul_pos (sq_pos_of_pos hha) hA)
    have hv₁_le : v₁ ≤ A0 := by
      dsimp [v₁]
      rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hha) hA)]
      linarith
    have hrect := cdf_compositeGainMeasure_ge_rectangle h0 h1 hbeta ha hb hc hA hha hμ
      one_pos hv₁_pos one_pos hA (by dsimp [v₁]; rw [show (h_a * 1 * (t / (h_a ^ 2 * A0))) *
        (h_a * 1 * A0) = t by field_simp [hha.ne', hA.ne']])
    have hpv : μp.real (Ioc 0 v₁) = (h_a ^ 2 * A0 ^ 2) ^ (-(mu_s ^ 2)) * t ^ (mu_s ^ 2) := by
      rw [pointingLossMeasure_real_Ioc_eq hA hμ hv₁_pos hv₁_le,
        show v₁ / A0 = t / (h_a ^ 2 * A0 ^ 2) by dsimp [v₁]; field_simp [hha.ne', hA.ne'],
        Real.div_rpow ht_pos.le hKpos.le, Real.rpow_neg hKpos.le]
      ring
    rw [hm_pA, mul_one, hpv] at hrect
    have hlhs : (h_a ^ 2 * A0 ^ 2) ^ (-(mu_s ^ 2)) * μt.real (Ioc 0 1) ^ 2 * t ^ (mu_s ^ 2) =
        μt.real (Ioc 0 1) * ((h_a ^ 2 * A0 ^ 2) ^ (-(mu_s ^ 2)) * t ^ (mu_s ^ 2)) *
          μt.real (Ioc 0 1) := by ring
    rw [hlhs]
    exact hrect

private lemma tendsto_diversityOrder_of_bounds
    {alpha beta a b c A0 h_a mu_s gamma_th d : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγ : 0 < gamma_th)
    (hd_pos : 0 < d)
    (hd_hi : (0 < alpha → d ≤ 1) ∧ (alpha < 1 → d ≤ a * c) ∧ d ≤ mu_s ^ 2)
    (hd_lo : (d = 1 ∧ 0 < alpha) ∨ (d = a * c ∧ alpha < 1) ∨ d = mu_s ^ 2) :
    Tendsto
      (fun gammaBar : ℝ ↦
        -Real.log (returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar gamma_th) /
          Real.log gammaBar)
      atTop (nhds d) := by
  let μ := compositeGainMeasure alpha beta a b c A0 h_a mu_s
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_compositeGainMeasure h0 h1 hbeta ha hb hc hA hha hμ
  obtain ⟨C_lo, t₀, hC_lo, ht₀, hlo⟩ :=
    exists_cdf_compositeGainMeasure_ge_mul_rpow h0 h1 hbeta ha hb hc hA hha hμ hd_lo
  rw [Metric.tendsto_atTop]
  intro ε hε
  let q := d - min (ε / 2) (d / 2)
  have hq_pos : 0 < q := by dsimp [q]; linarith [min_le_right (ε / 2) (d / 2)]
  have hq_lt : q < d := by
    have hm : 0 < min (ε / 2) (d / 2) := lt_min (half_pos hε) (half_pos hd_pos)
    dsimp [q]; linarith
  have hq_eps : d - ε < q := by dsimp [q]; linarith [min_le_left (ε / 2) (d / 2)]
  let C_hi := ∫ h : ℝ, h ^ (-q) ∂μ
  have hhi : ∀ t : ℝ, 0 < t → cdf μ t ≤ C_hi * t ^ q := fun t ht ↦
    cdf_compositeGainMeasure_le_mul_rpow h0 h1 hbeta ha hb hc hA hha hμ hq_pos ht
      (fun h ↦ hq_lt.trans_le (hd_hi.1 h))
      (fun h ↦ hq_lt.trans_le (hd_hi.2.1 h))
      (hq_lt.trans_le hd_hi.2.2)
  have hC_hi_pos : 0 < C_hi := by
    have h1' := hlo t₀ ht₀ le_rfl
    have h2' := hhi t₀ ht₀
    have hpowq : 0 < t₀ ^ q := Real.rpow_pos_of_pos ht₀ q
    have hpowd : 0 < t₀ ^ d := Real.rpow_pos_of_pos ht₀ d
    have hpos_lo : 0 < C_lo * t₀ ^ d := mul_pos hC_lo hpowd
    nlinarith
  let C_lo' := C_lo * gamma_th ^ d
  let C_hi' := C_hi * gamma_th ^ q
  have hC_lo'_pos : 0 < C_lo' := mul_pos hC_lo (Real.rpow_pos_of_pos hγ d)
  have hC_hi'_pos : 0 < C_hi' := mul_pos hC_hi_pos (Real.rpow_pos_of_pos hγ q)
  have hlim_hi : Tendsto (fun gammaBar : ℝ ↦ Real.log C_hi' / Real.log gammaBar)
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlim_lo : Tendsto (fun gammaBar : ℝ ↦ Real.log C_lo' / Real.log gammaBar)
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  rw [Metric.tendsto_atTop] at hlim_hi hlim_lo
  obtain ⟨N1, hN1⟩ := hlim_hi (q - (d - ε)) (sub_pos.2 hq_eps)
  obtain ⟨N2, hN2⟩ := hlim_lo ε hε
  refine ⟨max (max 2 (gamma_th / t₀)) (max N1 N2), fun gammaBar hγb ↦ ?_⟩
  have hγ2 : 2 ≤ gammaBar := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hγb
  have hγ_t₀ : gamma_th / t₀ ≤ gammaBar :=
    (le_trans (le_max_right _ _) (le_max_left _ _)).trans hγb
  have hγ_N1 : N1 ≤ gammaBar := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hγb
  have hγ_N2 : N2 ≤ gammaBar := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hγb
  have hγb_pos : 0 < gammaBar := by linarith
  have hlog_pos : 0 < Real.log gammaBar := Real.log_pos (by linarith)
  have hcdf_eq : returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar gamma_th =
      cdf μ (gamma_th / gammaBar) := by
    rw [← cdf_returnSNRMeasure_eq h0 h1 hbeta ha hb hc hA hha hμ hγb_pos gamma_th,
      ← map_compositeGainMeasure_eq_returnSNRMeasure h0 h1 hbeta ha hb hc hA hha hμ hγb_pos,
      cdf_map_const_mul_eq_cdf_div hγb_pos]
  have ht_pos : 0 < gamma_th / gammaBar := div_pos hγ hγb_pos
  have ht_le : gamma_th / gammaBar ≤ t₀ := by
    rw [div_le_iff₀ hγb_pos]
    have hmul : gamma_th ≤ gammaBar * t₀ := (div_le_iff₀ ht₀).1 hγ_t₀
    linarith
  have hlo_t := hlo (gamma_th / gammaBar) ht_pos ht_le
  have hhi_t := hhi (gamma_th / gammaBar) ht_pos
  have hlo' : C_lo' * gammaBar ^ (-d) ≤ cdf μ (gamma_th / gammaBar) := by
    have hpow : C_lo' * gammaBar ^ (-d) = C_lo * (gamma_th / gammaBar) ^ d := by
      dsimp [C_lo']
      rw [Real.div_rpow hγ.le hγb_pos.le, Real.rpow_neg hγb_pos.le]
      ring
    rwa [hpow]
  have hhi' : cdf μ (gamma_th / gammaBar) ≤ C_hi' * gammaBar ^ (-q) := by
    have hpow : C_hi' * gammaBar ^ (-q) = C_hi * (gamma_th / gammaBar) ^ q := by
      dsimp [C_hi']
      rw [Real.div_rpow hγ.le hγb_pos.le, Real.rpow_neg hγb_pos.le]
      ring
    rwa [hpow]
  have hcdf_pos : 0 < cdf μ (gamma_th / gammaBar) :=
    lt_of_lt_of_le (mul_pos hC_lo'_pos (Real.rpow_pos_of_pos hγb_pos (-d))) hlo'
  have hlog_lo : Real.log C_lo' - d * Real.log gammaBar ≤
      Real.log (cdf μ (gamma_th / gammaBar)) := by
    have h := Real.log_le_log (mul_pos hC_lo'_pos (Real.rpow_pos_of_pos hγb_pos (-d))) hlo'
    rw [Real.log_mul hC_lo'_pos.ne' (Real.rpow_pos_of_pos hγb_pos (-d)).ne',
      Real.log_rpow hγb_pos] at h
    linarith
  have hlog_hi : Real.log (cdf μ (gamma_th / gammaBar)) ≤
      Real.log C_hi' - q * Real.log gammaBar := by
    have h := Real.log_le_log hcdf_pos hhi'
    rw [Real.log_mul hC_hi'_pos.ne' (Real.rpow_pos_of_pos hγb_pos (-q)).ne',
      Real.log_rpow hγb_pos] at h
    linarith
  have hdiv_lo : q - Real.log C_hi' / Real.log gammaBar ≤
      -Real.log (cdf μ (gamma_th / gammaBar)) / Real.log gammaBar := by
    rw [le_div_iff₀ hlog_pos, sub_mul, div_mul_cancel₀ _ hlog_pos.ne']
    linarith
  have hdiv_hi : -Real.log (cdf μ (gamma_th / gammaBar)) / Real.log gammaBar ≤
      d - Real.log C_lo' / Real.log gammaBar := by
    rw [div_le_iff₀ hlog_pos, sub_mul, div_mul_cancel₀ _ hlog_pos.ne']
    linarith
  have hN1' := hN1 gammaBar hγ_N1
  have hN2' := hN2 gammaBar hγ_N2
  rw [Real.dist_eq, sub_zero, abs_lt] at hN1' hN2'
  rw [Real.dist_eq, abs_lt, hcdf_eq]
  exact ⟨by linarith, by linarith⟩

/-- High-SNR diversity order of the return-link SNR outage probability (Eq. (20),
`\label{diversity}`) for interior mixture weights `0 < alpha < 1`:
`-\log F_{\gamma_u}(\gamma_{\mathrm{th}}) / \log \overline{\gamma}_u \to \min(1, \mu_s^2, a c)`. -/
theorem diversityOrder_eq
    {alpha beta a b c A0 h_a mu_s gamma_th : ℝ}
    (h0 : 0 < alpha) (h1 : alpha < 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγ : 0 < gamma_th) :
    Tendsto
      (fun gammaBar : ℝ ↦
        -Real.log (returnSNRCDF alpha beta a b c A0 h_a mu_s gammaBar gamma_th) /
          Real.log gammaBar)
      atTop (nhds (min 1 (min (mu_s ^ 2) (a * c)))) := by
  refine tendsto_diversityOrder_of_bounds h0.le h1.le hbeta ha hb hc hA hha hμ hγ
    (lt_min one_pos (lt_min (sq_pos_of_pos hμ) (mul_pos ha hc)))
    ⟨fun _ ↦ min_le_left _ _,
      fun _ ↦ (min_le_right _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _)⟩ ?_
  rcases min_choice 1 (min (mu_s ^ 2) (a * c)) with h | h
  · exact Or.inl ⟨h, h0⟩
  · rcases min_choice (mu_s ^ 2) (a * c) with h' | h'
    · exact Or.inr (Or.inr (h.trans h'))
    · exact Or.inr (Or.inl ⟨h.trans h', h1⟩)

/-- Exact high-SNR diversity order at the `alpha = 0` mixture boundary (generalized Gamma fading
only): equals `\min(\mu_s^2, a c)`. -/
theorem diversityOrder_zero_eq
    {beta a b c A0 h_a mu_s gamma_th : ℝ}
    (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγ : 0 < gamma_th) :
    Tendsto
      (fun gammaBar : ℝ ↦
        -Real.log (returnSNRCDF 0 beta a b c A0 h_a mu_s gammaBar gamma_th) /
          Real.log gammaBar)
      atTop (nhds (min (mu_s ^ 2) (a * c))) := by
  refine tendsto_diversityOrder_of_bounds le_rfl zero_le_one hbeta ha hb hc hA hha hμ hγ
    (lt_min (sq_pos_of_pos hμ) (mul_pos ha hc))
    ⟨fun h ↦ absurd h (lt_irrefl 0), fun _ ↦ min_le_right _ _, min_le_left _ _⟩ ?_
  rcases min_choice (mu_s ^ 2) (a * c) with h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl ⟨h, zero_lt_one⟩)

/-- Exact high-SNR diversity order at the `alpha = 1` mixture boundary (exponential fading only):
equals `\min(1, \mu_s^2)`. -/
theorem diversityOrder_one_eq
    {beta a b c A0 h_a mu_s gamma_th : ℝ}
    (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγ : 0 < gamma_th) :
    Tendsto
      (fun gammaBar : ℝ ↦
        -Real.log (returnSNRCDF 1 beta a b c A0 h_a mu_s gammaBar gamma_th) /
          Real.log gammaBar)
      atTop (nhds (min 1 (mu_s ^ 2))) := by
  refine tendsto_diversityOrder_of_bounds zero_le_one le_rfl hbeta ha hb hc hA hha hμ hγ
    (lt_min one_pos (sq_pos_of_pos hμ))
    ⟨fun _ ↦ min_le_left _ _, fun h ↦ absurd h (lt_irrefl 1), min_le_right _ _⟩ ?_
  rcases min_choice 1 (mu_s ^ 2) with h | h
  · exact Or.inl ⟨h, zero_lt_one⟩
  · exact Or.inr (Or.inr h)

/-- Outage-probability specialization of `diversityOrder_eq` for `0 < alpha < 1`. -/
theorem outageProbability_diversityOrder_eq
    {alpha beta a b c A0 h_a mu_s gamma_th : ℝ}
    (h0 : 0 < alpha) (h1 : alpha < 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγ : 0 < gamma_th) :
    Tendsto
      (fun gammaBar : ℝ ↦
        -Real.log (outageProbability alpha beta a b c A0 h_a mu_s gammaBar gamma_th) /
          Real.log gammaBar)
      atTop (nhds (min 1 (min (mu_s ^ 2) (a * c)))) := by
  simpa only [outageProbability_apply] using
    diversityOrder_eq h0 h1 hbeta ha hb hc hA hha hμ hγ

/-- Outage-probability specialization of `diversityOrder_zero_eq` at `alpha = 0`. -/
theorem outageProbability_diversityOrder_zero_eq
    {beta a b c A0 h_a mu_s gamma_th : ℝ}
    (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγ : 0 < gamma_th) :
    Tendsto
      (fun gammaBar : ℝ ↦
        -Real.log (outageProbability 0 beta a b c A0 h_a mu_s gammaBar gamma_th) /
          Real.log gammaBar)
      atTop (nhds (min (mu_s ^ 2) (a * c))) := by
  simpa only [outageProbability_apply] using
    diversityOrder_zero_eq hbeta ha hb hc hA hha hμ hγ

/-- Outage-probability specialization of `diversityOrder_one_eq` at `alpha = 1`. -/
theorem outageProbability_diversityOrder_one_eq
    {beta a b c A0 h_a mu_s gamma_th : ℝ}
    (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγ : 0 < gamma_th) :
    Tendsto
      (fun gammaBar : ℝ ↦
        -Real.log (outageProbability 1 beta a b c A0 h_a mu_s gammaBar gamma_th) /
          Real.log gammaBar)
      atTop (nhds (min 1 (mu_s ^ 2))) := by
  simpa only [outageProbability_apply] using
    diversityOrder_one_eq hbeta ha hb hc hA hha hμ hγ

end DiversityOrder

/-! ### 3. Return-Link SNR Moments (Corollary 3.1, Repaired Eq. (22)) -/

section SNRMoments

/-- Convergence of the `s`-th moment integral `\int_0^\infty \gamma^s f_{\gamma_u}(\gamma)\,d\gamma`
for `-min 1 (min (mu_s ^ 2) (a * c)) < s`. -/
theorem integrableOn_Ioi_rpow_mul_returnSNRPDFReal
    {alpha beta a b c A0 h_a mu_s gammaBar s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hs : -min 1 (min (mu_s ^ 2) (a * c)) < s) :
    IntegrableOn
      (fun gamma : ℝ ↦ gamma ^ s * returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma)
      (Ioi 0) := by
  let z : ℂ := ((s + 1 : ℝ) : ℂ)
  have hz : 1 - min 1 (min (mu_s ^ 2) (a * c)) < z.re := by
    simp only [z, Complex.ofReal_re]
    linarith
  have hm := hasMellin_returnSNRPDFReal h0 h1 hbeta ha hb hc hA hha hμ hγb hz
  have hre := Complex.reCLM.integrable_comp hm.1
  refine IntegrableOn.congr_fun hre (fun gamma (hγ : 0 < gamma) ↦ ?_) measurableSet_Ioi
  dsimp only [Complex.reCLM_apply]
  have hz1 : z - 1 = (s : ℂ) := by simp only [z, Complex.ofReal_add, Complex.ofReal_one]; ring
  rw [hz1, smul_eq_mul, ← Complex.ofReal_cpow hγ.le, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Closed-form `s`-th moment of `returnSNRPDFReal` (repaired Corollary 3.1, Eq. (22)) on
`-min 1 (min (mu_s ^ 2) (a * c)) < s`, proved directly via `hasMellin_returnSNRPDFReal` at
`((s + 1 : ℝ) : ℂ)`. -/
theorem integral_Ioi_rpow_mul_returnSNRPDFReal
    {alpha beta a b c A0 h_a mu_s gammaBar s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hs : -min 1 (min (mu_s ^ 2) (a * c)) < s) :
    ∫ gamma in Ioi (0 : ℝ),
        gamma ^ s * returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma =
      returnSNRMoment alpha beta a b c A0 h_a mu_s gammaBar s := by
  let z : ℂ := ((s + 1 : ℝ) : ℂ)
  have hz : 1 - min 1 (min (mu_s ^ 2) (a * c)) < z.re := by
    simp only [z, Complex.ofReal_re]
    linarith
  have hm := (hasMellin_returnSNRPDFReal h0 h1 hbeta ha hb hc hA hha hμ hγb hz).2
  have hm_comp := (hasMellin_compositeGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ hz).2
  rw [hm_comp, mellin] at hm
  have hcongr : EqOn
      (fun gamma : ℝ ↦ (gamma : ℂ) ^ (z - 1) •
        (returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma : ℂ))
      (fun gamma : ℝ ↦
        ((gamma ^ s * returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma : ℝ) : ℂ))
      (Ioi 0) := by
    intro gamma (hγ : 0 < gamma)
    dsimp only
    have hz1 : z - 1 = (s : ℂ) := by simp only [z, Complex.ofReal_add, Complex.ofReal_one]; ring
    rw [hz1, smul_eq_mul, ← Complex.ofReal_cpow hγ.le, ← Complex.ofReal_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, Complex.integral_ofReal_set] at hm
  have hm_re := congrArg Complex.re hm
  rw [Complex.ofReal_re] at hm_re
  have hz1 : z - 1 = (s : ℂ) := by simp only [z, Complex.ofReal_add, Complex.ofReal_one]; ring
  have hz_eq : z = ((1 + s : ℝ) : ℂ) := by dsimp [z]; push_cast; ring
  have hfac_eq : (a : ℂ) + (s : ℂ) / (c : ℂ) = ((a + s / c : ℝ) : ℂ) := by push_cast; rfl
  have hmu_eq : (mu_s ^ 2 : ℂ) + z - 1 = ((mu_s ^ 2 + s : ℝ) : ℂ) := by
    rw [show (mu_s ^ 2 : ℂ) + z - 1 = (mu_s ^ 2 : ℂ) + (z - 1) by ring, hz1]
    push_cast; rfl
  have hrhs_c :
      (gammaBar : ℂ) ^ (z - 1) *
        (((h_a : ℂ) ^ (z - 1) *
          ((alpha : ℂ) * (beta : ℂ) ^ (z - 1) * Complex.Gamma z +
            (1 - (alpha : ℂ)) * (b : ℂ) ^ (z - 1) *
              Complex.Gamma ((a : ℂ) + (z - 1) / (c : ℂ)) / (Real.Gamma a : ℂ)) *
          ((mu_s ^ 2 : ℂ) / ((mu_s ^ 2 : ℂ) + z - 1) * (A0 : ℂ) ^ (z - 1))) ^ 2) =
      ((gammaBar ^ s *
        (h_a ^ s *
          (alpha * beta ^ s * Real.Gamma (1 + s) +
            (1 - alpha) * b ^ s * Real.Gamma (a + s / c) / Real.Gamma a) *
          (mu_s ^ 2 / (mu_s ^ 2 + s) * A0 ^ s)) ^ 2 : ℝ) : ℂ) := by
    rw [hz1, hmu_eq, hz_eq, hfac_eq, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      ← Complex.ofReal_cpow hγb.le, ← Complex.ofReal_cpow hha.le, ← Complex.ofReal_cpow hbeta.le,
      ← Complex.ofReal_cpow hb.le, ← Complex.ofReal_cpow hA.le]
    push_cast; rfl
  rw [hrhs_c, Complex.ofReal_re] at hm_re
  rw [hm_re, returnSNRMoment_apply]
  have hs1 : -1 < s := by linarith [min_le_left (1 : ℝ) (min (mu_s ^ 2) (a * c))]
  have hsmu : -(mu_s ^ 2) < s := by
    linarith [min_le_right (1 : ℝ) (min (mu_s ^ 2) (a * c)), min_le_left (mu_s ^ 2) (a * c)]
  have hga : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hden : mu_s ^ 2 + s ≠ 0 := by linarith
  have hX1 : (A0 * h_a * beta) ^ s = A0 ^ s * h_a ^ s * beta ^ s := by
    rw [Real.mul_rpow (mul_pos hA hha).le hbeta.le, Real.mul_rpow hA.le hha.le]
  have hX2 : (A0 * h_a * b) ^ s = A0 ^ s * h_a ^ s * b ^ s := by
    rw [Real.mul_rpow (mul_pos hA hha).le hb.le, Real.mul_rpow hA.le hha.le]
  have hB1 : (gammaBar * (A0 * h_a * beta) ^ 2) ^ s =
      gammaBar ^ s * ((A0 * h_a * beta) ^ s * (A0 * h_a * beta) ^ s) := by
    rw [Real.mul_rpow hγb.le (sq_nonneg _), sq,
      Real.mul_rpow (mul_pos (mul_pos hA hha) hbeta).le
        (mul_pos (mul_pos hA hha) hbeta).le]
  have hB2 : (gammaBar * beta * b * (A0 * h_a) ^ 2) ^ s =
      gammaBar ^ s * ((A0 * h_a * beta) ^ s * (A0 * h_a * b) ^ s) := by
    rw [← Real.mul_rpow (mul_pos (mul_pos hA hha) hbeta).le
        (mul_pos (mul_pos hA hha) hb).le,
      ← Real.mul_rpow hγb.le (mul_nonneg (mul_pos (mul_pos hA hha) hbeta).le
        (mul_pos (mul_pos hA hha) hb).le)]
    congr 1; ring
  have hB3 : (gammaBar * (A0 * h_a * b) ^ 2) ^ s =
      gammaBar ^ s * ((A0 * h_a * b) ^ s * (A0 * h_a * b) ^ s) := by
    rw [Real.mul_rpow hγb.le (sq_nonneg _), sq,
      Real.mul_rpow (mul_pos (mul_pos hA hha) hb).le (mul_pos (mul_pos hA hha) hb).le]
  rw [hB1, hB2, hB3, hX1, hX2]
  field_simp [hga, hden]
  ring

/-- Sharp-strip version of `integral_Ioi_rpow_mul_returnSNRPDFReal` under the componentwise
bounds `(0 < alpha → -1 < s) ∧ (alpha < 1 → -(a * c) < s) ∧ -(mu_s ^ 2) < s`. -/
theorem integral_Ioi_rpow_mul_returnSNRPDFReal_of_bounds
    {alpha beta a b c A0 h_a mu_s gammaBar s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hs0 : 0 < alpha → -1 < s) (hs1 : alpha < 1 → -(a * c) < s) (hsmu : -(mu_s ^ 2) < s) :
    ∫ gamma in Ioi (0 : ℝ),
        gamma ^ s * returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar gamma =
      returnSNRMoment alpha beta a b c A0 h_a mu_s gammaBar s := by
  have hint := integral_rpow_returnSNRMeasure_of_bounds
    h0 h1 hbeta ha hb hc hA hha hμ hγb hs0 hs1 hsmu
  have hlaw : HasLaw (id : ℝ → ℝ)
      (volume.withDensity fun x ↦
        ENNReal.ofReal (returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar x))
      (returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar) := by
    rw [← show returnSNRPDF alpha beta a b c A0 h_a mu_s gammaBar = fun x ↦
        ENNReal.ofReal (returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar x) from
        funext (returnSNRPDF_eq_ofReal _ _ _ _ _ _ _ _ _),
      ← returnSNRMeasure_def]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hcomp := integral_comp_of_hasLaw_withDensity
    (measurable_returnSNRPDFReal alpha beta a b c A0 h_a mu_s gammaBar)
    (returnSNRPDFReal_nonneg alpha beta a b c A0 h_a mu_s gammaBar)
    (fun _ hγ ↦ returnSNRPDFReal_of_nonpos hγ)
    (measurable_id.pow_const s).aestronglyMeasurable hlaw
  simpa only [id_eq] using hcomp.symm.trans hint

/-- Sharp-strip integrability of `\gamma_u^s` for i.i.d. forward/return gains `H_1, H_2` with
law `forwardGainMeasure`. -/
theorem integrable_rpow_returnSNR_of_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ} {alpha beta a b c A0 h_a mu_s gammaBar s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hs0 : 0 < alpha → -1 < s) (hs1 : alpha < 1 → -(a * c) < s) (hsmu : -(mu_s ^ 2) < s)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    Integrable (fun ω ↦ (gammaBar * compositeGain (H_1 ω) (H_2 ω)) ^ s) P :=
  (returnSNR_hasLaw h0 h1 hbeta ha hb hc hA hha hμ hγb hH1 hH2 hIndep).integrable_comp
    (integrable_rpow_returnSNRMeasure_of_bounds h0 h1 hbeta ha hb hc hA hha hμ hγb hs0 hs1 hsmu)

/-- Sharp-strip closed-form `s`-th moment `\mathbb{E}[\gamma_u^s]` for i.i.d. forward/return
gains `H_1, H_2` with law `forwardGainMeasure` (repaired Corollary 3.1, Eq. (22)). -/
theorem integral_rpow_returnSNR_of_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ} {alpha beta a b c A0 h_a mu_s gammaBar s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hs0 : 0 < alpha → -1 < s) (hs1 : alpha < 1 → -(a * c) < s) (hsmu : -(mu_s ^ 2) < s)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    ∫ ω, (gammaBar * compositeGain (H_1 ω) (H_2 ω)) ^ s ∂P =
      returnSNRMoment alpha beta a b c A0 h_a mu_s gammaBar s := by
  have hlaw := returnSNR_hasLaw h0 h1 hbeta ha hb hc hA hha hμ hγb hH1 hH2 hIndep
  have hm : AEStronglyMeasurable (fun γ : ℝ ↦ γ ^ s)
      (returnSNRMeasure alpha beta a b c A0 h_a mu_s gammaBar) :=
    (measurable_id.pow_const s).aemeasurable.aestronglyMeasurable
  change ∫ ω, ((fun γ : ℝ ↦ γ ^ s) ∘ fun ω ↦ gammaBar * compositeGain (H_1 ω) (H_2 ω)) ω ∂P = _
  rw [hlaw.integral_comp hm]
  exact integral_rpow_returnSNRMeasure_of_bounds
    h0 h1 hbeta ha hb hc hA hha hμ hγb hs0 hs1 hsmu

/-- Closed-form `s`-th moment `\mathbb{E}[\gamma_u^s]` on `-min 1 (min (mu_s ^ 2) (a * c)) < s`
for i.i.d. forward/return gains `H_1, H_2` with law `forwardGainMeasure`. -/
theorem integral_rpow_returnSNR
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ} {alpha beta a b c A0 h_a mu_s gammaBar s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hγb : 0 < gammaBar)
    (hs : -min 1 (min (mu_s ^ 2) (a * c)) < s)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    ∫ ω, (gammaBar * compositeGain (H_1 ω) (H_2 ω)) ^ s ∂P =
      returnSNRMoment alpha beta a b c A0 h_a mu_s gammaBar s :=
  integral_rpow_returnSNR_of_bounds h0 h1 hbeta ha hb hc hA hha hμ hγb
    (fun _ ↦ by linarith [min_le_left (1 : ℝ) (min (mu_s ^ 2) (a * c))])
    (fun _ ↦ by
      linarith [min_le_right (1 : ℝ) (min (mu_s ^ 2) (a * c)), min_le_right (mu_s ^ 2) (a * c)])
    (by
      linarith [min_le_right (1 : ℝ) (min (mu_s ^ 2) (a * c)), min_le_left (mu_s ^ 2) (a * c)])
    hH1 hH2 hIndep

/-- Sharp-strip closed-form `s`-th moment specialization for `instantaneousSNR` when
`\overline{\gamma}_u = avgReturnSNR`. -/
theorem integral_rpow_instantaneousSNR_of_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ}
    {alpha beta a b c A0 h_a mu_s rho eta_t eta_r eta_s P_t sigma2_sq s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hρ : rho < 1) (ht : 0 < eta_t) (hr : 0 < eta_r) (hηs : 0 < eta_s)
    (hP : 0 < P_t) (hσ2 : 0 < sigma2_sq)
    (hs0 : 0 < alpha → -1 < s) (hs1 : alpha < 1 → -(a * c) < s) (hsmu : -(mu_s ^ 2) < s)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    ∫ ω, (instantaneousSNR rho eta_t eta_r eta_s P_t sigma2_sq
        (compositeGain (H_1 ω) (H_2 ω))) ^ s ∂P =
      returnSNRMoment alpha beta a b c A0 h_a mu_s
        (avgReturnSNR rho eta_t eta_r eta_s P_t sigma2_sq) s := by
  simpa only [instantaneousSNR_apply] using
    integral_rpow_returnSNR_of_bounds h0 h1 hbeta ha hb hc hA hha hμ
      (avgReturnSNR_pos hρ ht hr hηs hP hσ2) hs0 hs1 hsmu hH1 hH2 hIndep

/-- Closed-form `s`-th moment specialization for `instantaneousSNR` on
`-min 1 (min (mu_s ^ 2) (a * c)) < s`. -/
theorem integral_rpow_instantaneousSNR
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_1 H_2 : Ω → ℝ}
    {alpha beta a b c A0 h_a mu_s rho eta_t eta_r eta_s P_t sigma2_sq s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hρ : rho < 1) (ht : 0 < eta_t) (hr : 0 < eta_r) (hηs : 0 < eta_s)
    (hP : 0 < P_t) (hσ2 : 0 < sigma2_sq)
    (hs : -min 1 (min (mu_s ^ 2) (a * c)) < s)
    (hH1 : HasLaw H_1 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hH2 : HasLaw H_2 (forwardGainMeasure alpha beta a b c A0 h_a mu_s) P)
    (hIndep : H_1 ⟂ᵢ[P] H_2) :
    ∫ ω, (instantaneousSNR rho eta_t eta_r eta_s P_t sigma2_sq
        (compositeGain (H_1 ω) (H_2 ω))) ^ s ∂P =
      returnSNRMoment alpha beta a b c A0 h_a mu_s
        (avgReturnSNR rho eta_t eta_r eta_s P_t sigma2_sq) s := by
  simpa only [instantaneousSNR_apply] using
    integral_rpow_returnSNR h0 h1 hbeta ha hb hc hA hha hμ
      (avgReturnSNR_pos hρ ht hr hηs hP hσ2) hs hH1 hH2 hIndep

/-- Sharp-strip closed-form `s`-th moment `\mathbb{E}[\gamma_u^s]` expressed directly in
terms of the underlying turbulence and pointing-error random variables `H_t1, H_p1, H_t2, H_p2`
for forward and return hops. -/
theorem integral_rpow_returnSNR_of_components_of_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_t1 H_p1 H_t2 H_p2 : Ω → ℝ}
    {alpha beta a b c A0 omega_e sigma_s h_a gammaBar s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hω : 0 < omega_e) (hσ : 0 < sigma_s) (hha : 0 < h_a)
    (hγb : 0 < gammaBar)
    (hs0 : 0 < alpha → -1 < s) (hs1 : alpha < 1 → -(a * c) < s)
    (hsmu : -((omega_e / (2 * sigma_s)) ^ 2) < s)
    (hHt1 : HasLaw H_t1 (eggMeasure alpha beta a b c) P)
    (hHp1 : HasLaw H_p1 (pointingLossMeasure A0 omega_e sigma_s) P)
    (hIndep1 : H_t1 ⟂ᵢ[P] H_p1)
    (hHt2 : HasLaw H_t2 (eggMeasure alpha beta a b c) P)
    (hHp2 : HasLaw H_p2 (pointingLossMeasure A0 omega_e sigma_s) P)
    (hIndep2 : H_t2 ⟂ᵢ[P] H_p2)
    (hHops : (fun ω ↦ forwardGain h_a (H_t1 ω) (H_p1 ω)) ⟂ᵢ[P]
      (fun ω ↦ forwardGain h_a (H_t2 ω) (H_p2 ω))) :
    ∫ ω, (gammaBar * compositeGain (forwardGain h_a (H_t1 ω) (H_p1 ω))
        (forwardGain h_a (H_t2 ω) (H_p2 ω))) ^ s ∂P =
      returnSNRMoment alpha beta a b c A0 h_a (omega_e / (2 * sigma_s)) gammaBar s :=
  integral_rpow_returnSNR_of_bounds h0 h1 hbeta ha hb hc hA hha
    (div_pos hω (mul_pos two_pos hσ)) hγb hs0 hs1 hsmu
    (forwardGain_hasLaw h0 h1 hbeta ha hb hc hA hω hσ hha hHt1 hHp1 hIndep1)
    (forwardGain_hasLaw h0 h1 hbeta ha hb hc hA hω hσ hha hHt2 hHp2 hIndep2)
    hHops

end SNRMoments

end Papers.arxiv_2511_09680

end
