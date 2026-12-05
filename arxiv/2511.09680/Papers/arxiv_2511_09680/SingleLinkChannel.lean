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

public import PaperLib.Analysis.SpecialFunctions.FoxH.Basic
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2511_09680.FoxHBridge
public import Papers.arxiv_2511_09680.MellinDensityBridge
public import Papers.arxiv_2511_09680.SystemModel

import PaperLib.Analysis.MellinTransform.Strip
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FoxH
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.GeneralizedGamma.Moments

/-!
# Single-Link Forward Channel Gain Distribution

Formalizes the signal/power equations of Section II.B, the canonical open-strip contour
`channelContour`, Mellin transforms of the mixture EGG and pointing-loss components, and the
Meijer-$G$ forward-link channel gain PDF `f_{h_1}` of
*SLIPT for Underwater IoT: System Modeling and Performance Analysis* (`arXiv:2511.09680`).

## Main declarations

* `Papers.«arxiv-2511.09680».receivedSensorSignal`,
  `Papers.«arxiv-2511.09680».harvestedPower`,
  `Papers.«arxiv-2511.09680».receivedReturnSignal`,
  `Papers.«arxiv-2511.09680».receivedReturnSignal_eq`,
  `Papers.«arxiv-2511.09680».instantaneousSNR`, and
  `Papers.«arxiv-2511.09680».forwardGain`: Section II.B and II.C signal, power, and channel
  equations.
* `Papers.«arxiv-2511.09680».channelContour`: canonical open-strip contour abscissa shared across
  the channel Meijer-$G$ and Fox-$H$ representations.
* `Papers.«arxiv-2511.09680».hasMellin_eggPDFReal` and
  `Papers.«arxiv-2511.09680».hasMellin_pointingLossPDFReal`: exact Mellin transforms of the
  turbulence and pointing-loss densities.
* `Papers.«arxiv-2511.09680».forwardGainPDFReal`,
  `Papers.«arxiv-2511.09680».forwardGainPDF`, and
  `Papers.«arxiv-2511.09680».forwardGainMeasure`: Meijer-$G$ PDF and measure of `h_1 = h_a h_t h_p`,
  with contour invariance, Mellin transform (`hasMellin_forwardGainPDFReal`), nonnegativity,
  integrability, normalization, and probabilistic `HasLaw` / `HasPDF` identification
  (`forwardGain_hasLaw`, `forwardGain_hasPDF`, `forwardGain_pdf_ae_eq`).

## Source correspondence

* `FSO_HAP_IRS.tex`: Eqs. (1)–(6) (`sec:system_model`), Theorem 1 (`\label{thm:pdf_h1}`,
  `\label{PDFh1}`, Appendix `\label{proof_pdf_h1}`).

## Formalization notes

None for the single-link forward channel gain `h_1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_09680

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Signal, Power, and Link Gain Equations (Section II.B & II.C) -/

section SignalAndPower

/-- Forward-link electrical signal received at the IoT sensor,
`y_s(t) = rho * eta_r * P_t * h_1 * s_1(t) + n_1(t)`. -/
def receivedSensorSignal (rho eta_r P_t h1 s1 n1 : ℝ) : ℝ :=
  rho * eta_r * P_t * h1 * s1 + n1

theorem receivedSensorSignal_def (rho eta_r P_t h1 s1 n1 : ℝ) :
    receivedSensorSignal rho eta_r P_t h1 s1 n1 = rho * eta_r * P_t * h1 * s1 + n1 := by
  rfl

@[simp]
theorem receivedSensorSignal_apply (rho eta_r P_t h1 s1 n1 : ℝ) :
    receivedSensorSignal rho eta_r P_t h1 s1 n1 = rho * eta_r * P_t * h1 * s1 + n1 := by
  rfl

/-- Instantaneous harvested DC power at the PV front end,
`P_s = (1 - rho) * eta_r * P_t * h_1`. -/
def harvestedPower (rho eta_r P_t h1 : ℝ) : ℝ :=
  (1 - rho) * eta_r * P_t * h1

theorem harvestedPower_def (rho eta_r P_t h1 : ℝ) :
    harvestedPower rho eta_r P_t h1 = (1 - rho) * eta_r * P_t * h1 := by rfl

@[simp]
theorem harvestedPower_apply (rho eta_r P_t h1 : ℝ) :
    harvestedPower rho eta_r P_t h1 = (1 - rho) * eta_r * P_t * h1 := by rfl

theorem harvestedPower_eq_factor_mul (rho eta_r P_t h1 : ℝ) :
    harvestedPower rho eta_r P_t h1 = harvestedPowerFactor rho eta_r P_t * h1 := by
  rw [harvestedPower_apply, harvestedPowerFactor_apply]

/-- Return-link electrical signal received at the submarine,
`y_u(t) = eta_s * eta_t * P_s * h_2 * s_2(t) + n_2(t)`. -/
def receivedReturnSignal (eta_s eta_t P_s h2 s2 n2 : ℝ) : ℝ :=
  eta_s * eta_t * P_s * h2 * s2 + n2

theorem receivedReturnSignal_def (eta_s eta_t P_s h2 s2 n2 : ℝ) :
    receivedReturnSignal eta_s eta_t P_s h2 s2 n2 = eta_s * eta_t * P_s * h2 * s2 + n2 := by
  rfl

@[simp]
theorem receivedReturnSignal_apply (eta_s eta_t P_s h2 s2 n2 : ℝ) :
    receivedReturnSignal eta_s eta_t P_s h2 s2 n2 = eta_s * eta_t * P_s * h2 * s2 + n2 := by
  rfl

/-- Expanded return-link received signal substituting `P_s = (1 - rho) * eta_r * P_t * h_1`. -/
theorem receivedReturnSignal_eq (rho eta_t eta_r eta_s P_t h1 h2 s2 n2 : ℝ) :
    receivedReturnSignal eta_s eta_t (harvestedPower rho eta_r P_t h1) h2 s2 n2 =
      (1 - rho) * eta_t * eta_r * eta_s * P_t * (h1 * h2) * s2 + n2 := by
  rw [receivedReturnSignal_apply, harvestedPower_apply]
  ring

/-- Instantaneous return-link SNR `gamma_u = avgReturnSNR * h`. -/
def instantaneousSNR (rho eta_t eta_r eta_s P_t sigma2_sq h : ℝ) : ℝ :=
  avgReturnSNR rho eta_t eta_r eta_s P_t sigma2_sq * h

theorem instantaneousSNR_def (rho eta_t eta_r eta_s P_t sigma2_sq h : ℝ) :
    instantaneousSNR rho eta_t eta_r eta_s P_t sigma2_sq h =
      avgReturnSNR rho eta_t eta_r eta_s P_t sigma2_sq * h := by rfl

@[simp]
theorem instantaneousSNR_apply (rho eta_t eta_r eta_s P_t sigma2_sq h : ℝ) :
    instantaneousSNR rho eta_t eta_r eta_s P_t sigma2_sq h =
      avgReturnSNR rho eta_t eta_r eta_s P_t sigma2_sq * h := by rfl

/-- Forward-link underwater optical channel gain `h_1 = h_a * h_t * h_p`. -/
def forwardGain (h_a h_t h_p : ℝ) : ℝ := h_a * h_t * h_p

theorem forwardGain_def (h_a h_t h_p : ℝ) :
    forwardGain h_a h_t h_p = h_a * h_t * h_p := by rfl

@[simp]
theorem forwardGain_apply (h_a h_t h_p : ℝ) :
    forwardGain h_a h_t h_p = h_a * h_t * h_p := by rfl

end SignalAndPower

/-! ### 2. Canonical Contour and Open-Strip Lemmas for `(1, 2; 2, 0)` Meijer-$G$ Kernels -/

section ContourAndStrips

/-- Canonical strictly-positive vertical contour abscissa `(min 1 (min (mu_s ^ 2) (a * c))) / 2`,
lying inside the intersection of the valid open strips of all single-link and composite channel
PDF and CDF Meijer-$G$ and Fox-$H$ functions. -/
def channelContour (a c mu_s : ℝ) : ℝ :=
  min 1 (min (mu_s ^ 2) (a * c)) / 2

theorem channelContour_def (a c mu_s : ℝ) :
    channelContour a c mu_s = min 1 (min (mu_s ^ 2) (a * c)) / 2 := by rfl

theorem channelContour_apply (a c mu_s : ℝ) :
    channelContour a c mu_s = min 1 (min (mu_s ^ 2) (a * c)) / 2 := by rfl

theorem channelContour_pos {a c mu_s : ℝ} (ha : 0 < a) (hc : 0 < c) (hμ : 0 < mu_s) :
    0 < channelContour a c mu_s := by
  rw [channelContour_apply]
  exact div_pos (lt_min one_pos (lt_min (sq_pos_of_pos hμ) (mul_pos ha hc))) two_pos

theorem channelContour_lt_min_one_sq {a c mu_s : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hμ : 0 < mu_s) :
    channelContour a c mu_s < min 1 (mu_s ^ 2) := by
  have hpos : 0 < channelContour a c mu_s := channelContour_pos ha hc hμ
  rw [channelContour_apply] at hpos ⊢
  have hle : min 1 (min (mu_s ^ 2) (a * c)) ≤ min 1 (mu_s ^ 2) :=
    min_le_min le_rfl (min_le_left _ _)
  linarith

theorem channelContour_lt_min_all {a c mu_s : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hμ : 0 < mu_s) :
    channelContour a c mu_s < min 1 (min (mu_s ^ 2) (a * c)) := by
  have hpos : 0 < channelContour a c mu_s := channelContour_pos ha hc hμ
  rw [channelContour_apply] at hpos ⊢
  linarith

theorem channelContour_div_pos {a c mu_s : ℝ} (ha : 0 < a) (hc : 0 < c) (hμ : 0 < mu_s) :
    0 < channelContour a c mu_s / c :=
  div_pos (channelContour_pos ha hc hμ) hc

theorem channelContour_div_lt_min {a c mu_s : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hμ : 0 < mu_s) :
    channelContour a c mu_s / c < min a (mu_s ^ 2 / c) := by
  have hlt := channelContour_lt_min_all ha hc hμ
  have hlt' : channelContour a c mu_s < min (mu_s ^ 2) (a * c) :=
    lt_of_lt_of_le hlt (min_le_right _ _)
  rw [lt_min_iff]
  refine ⟨?_, ?_⟩
  · rw [div_lt_iff₀ hc]
    exact lt_of_lt_of_le hlt' (min_le_right _ _)
  · exact div_lt_div_of_pos_right (lt_of_lt_of_le hlt' (min_le_left _ _)) hc

/-- Open-strip validity for the single-link Meijer-$G$ kernel
`G_{1,2}^{2,0}[z | mu + 1 ; nu, mu]` on `Ioo c₁ (min nu mu)` for any `c₁ < min nu mu`. -/
theorem isComplexFoxHOpenStrip_one_two_two_zero
    {nu mu c₁ : ℝ} (hc₁ : c₁ < min nu mu) :
    IsComplexFoxHOpenStrip 1 2 2 0
      (fun i ↦ ((![(((mu + 1 : ℝ) : ℂ))] : Fin 1 → ℂ) i, (1 : ℝ)))
      (fun j ↦ ((![((nu : ℂ)), ((mu : ℂ))] : Fin 2 → ℂ) j, (1 : ℝ)))
      c₁ (min nu mu) := by
  rw [isComplexFoxHOpenStrip_iff]
  refine ⟨hc₁, by decide, by decide, fun i ↦ by fin_cases i; exact zero_lt_one,
    fun j ↦ by fin_cases j <;> exact zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Hypergeometric.foxHConvergenceCoeff_def, Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
  · intro j _
    fin_cases j <;> simp
  · intro i hi
    fin_cases i
    simp at hi
  · intro j hj
    fin_cases j <;> simp at hj
  · intro i _
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [Matrix.cons_val_zero, Complex.ofReal_re, one_mul]
    linarith [min_le_right nu mu]

private theorem integrableOn_inv_mul_complexMeijerG_re {p q m n : ℕ}
    {a : Fin p → ℂ} {b : Fin q → ℂ} {c₁ c₂ κ α σ : ℝ} {s : ℂ}
    (ha : ∀ i, (a i).im = 0) (hb : ∀ j, (b j).im = 0)
    (hstrip : IsComplexFoxHOpenStrip p q m n (fun i ↦ (a i, 1)) (fun j ↦ (b j, 1)) c₁ c₂)
    (hκ : κ ∈ Ioo c₁ c₂) (hα : 0 < α) (hσ : 0 < σ)
    (hs₀ : c₁ < -((s - 1) / (σ : ℂ)).re) (hs₁ : -((s - 1) / (σ : ℂ)).re < c₂) :
    IntegrableOn (fun x : ℝ ↦
      (x : ℂ) ^ (s - 1) • ((if 0 < x then
        x⁻¹ * (Complex.meijerG p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)).re else 0 : ℝ) : ℂ))
      (Ioi 0) :=
  (hasMellin_ofReal_inv_mul_complexFoxH_rpow_re (a := fun i ↦ (a i, 1))
    (b := fun j ↦ (b j, 1)) ha hb hstrip hκ hα hσ hs₀ hs₁).1

private theorem continuousOn_inv_mul_complexMeijerG_re {p q m n : ℕ}
    {a : Fin p → ℂ} {b : Fin q → ℂ} {c₁ c₂ κ α σ : ℝ}
    (hstrip : IsComplexFoxHOpenStrip p q m n (fun i ↦ (a i, 1)) (fun j ↦ (b j, 1)) c₁ c₂)
    (hκ : κ ∈ Ioo c₁ c₂) (hα : 0 < α) :
    ContinuousOn (fun x : ℝ ↦
      x⁻¹ * (Complex.meijerG p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)).re) (Ioi 0) := by
  have hcont_g : ContinuousOn (fun y : ℝ ↦
      Complex.meijerG p q m n a b κ (y : ℂ)) (Ioi 0) :=
    continuousOn_complexFoxH (hstrip.isComplexFoxHStrip hκ)
  have harg : ContinuousOn (fun x : ℝ ↦ α * x ^ σ) (Ioi 0) := by
    intro x (hx : 0 < x)
    exact (continuousAt_const.mul (ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl hx.ne'))).continuousWithinAt
  have hmaps : MapsTo (fun x : ℝ ↦ α * x ^ σ) (Ioi 0) (Ioi 0) :=
    fun _ hx ↦ mul_pos hα (Real.rpow_pos_of_pos hx σ)
  have hcomp : ContinuousOn
      (fun x : ℝ ↦ (Complex.meijerG p q m n a b κ ((α * x ^ σ : ℝ) : ℂ)).re) (Ioi 0) :=
    Complex.continuous_re.comp_continuousOn (hcont_g.comp harg hmaps)
  have hinv : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Ioi 0) :=
    continuousOn_inv₀.mono fun _ hx ↦ ne_of_gt hx
  exact hinv.mul hcomp

end ContourAndStrips

/-! ### 3. Mellin Transforms of EGG and Pointing-Loss Densities -/

section ComponentMellin

private theorem integral_Ioi_cpow_exp_neg_div {beta : ℝ} (hbeta : 0 < beta)
    {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) *
        (((beta⁻¹ * Real.exp (-x / beta) : ℝ)) : ℂ)) =
      (beta : ℂ) ^ (s - 1) * Complex.Gamma s := by
  have h0 := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := s) (r := beta⁻¹) hs
    (inv_pos.mpr hbeta)
  have hcongr : EqOn
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (((beta⁻¹ * Real.exp (-x / beta) : ℝ)) : ℂ))
      (fun x : ℝ ↦ ((beta⁻¹ : ℝ) : ℂ) *
        ((x : ℂ) ^ (s - 1) * Complex.exp (-(((beta⁻¹ : ℝ) : ℂ) * (x : ℂ)))))
      (Ioi 0) := by
    intro x _
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_div]
    have hexp : -(x : ℂ) / (beta : ℂ) = -(((beta : ℂ)⁻¹) * (x : ℂ)) := by
      rw [div_eq_inv_mul]; ring
    rw [hexp]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  rw [show (∫ a in Ioi (0 : ℝ), (a : ℂ) ^ (s - 1) *
      Complex.exp (-(((beta⁻¹ : ℝ) : ℂ) * (a : ℂ)))) =
      ((1 : ℂ) / ((beta⁻¹ : ℝ) : ℂ)) ^ s * Complex.Gamma s from h0]
  have h1 : ((1 : ℂ) / ((beta⁻¹ : ℝ) : ℂ)) ^ s = (beta : ℂ) ^ s := by
    rw [Complex.ofReal_inv, one_div, inv_inv]
  have hbc : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hbeta.ne'
  have hs' : (beta : ℂ) ^ s = (beta : ℂ) * (beta : ℂ) ^ (s - 1) := by
    conv_lhs => rw [show s = 1 + (s - 1) by ring]
    rw [Complex.cpow_add _ _ hbc, Complex.cpow_one]
  rw [h1, hs', Complex.ofReal_inv]
  field_simp [hbc]

private theorem integral_Ioi_cpow_generalizedGamma {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {s : ℂ} (hs : 0 < a + (s.re - 1) / c) :
    (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) *
        ((TauCeti.Probability.generalizedGammaPDFReal a c b x : ℝ) : ℂ)) =
      (b : ℂ) ^ (s - 1) * Complex.Gamma ((a : ℂ) + (s - 1) / (c : ℂ)) /
        (Real.Gamma a : ℂ) := by
  let w : ℂ := (a : ℂ) + (s - 1) / (c : ℂ)
  have hw_re : 0 < w.re := by
    simpa [w, Complex.div_ofReal_re] using hs
  have hbc_pos : 0 < b ^ c := Real.rpow_pos_of_pos hb c
  have h0 := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := w) (r := (b ^ c)⁻¹) hw_re
    (inv_pos.mpr hbc_pos)
  let f : ℝ → ℂ := fun u ↦ Complex.exp (-(((b ^ c)⁻¹ : ℝ) : ℂ) * (u : ℂ))
  have hm_rpow := mellin_comp_rpow f (s + ((a * c - 1 : ℝ) : ℂ)) c
  have hm_f : mellin f ((s + ((a * c - 1 : ℝ) : ℂ)) / (c : ℝ)) =
      ((b ^ c : ℝ) : ℂ) ^ w * Complex.Gamma w := by
    rw [mellin]
    have hw_eq : (s + ((a * c - 1 : ℝ) : ℂ)) / (c : ℝ) = w := by
      have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
      simp only [w, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one]
      field_simp [hcC]
      ring
    rw [hw_eq]
    have hcongr_u : EqOn
        (fun u : ℝ ↦ (u : ℂ) ^ (w - 1) • f u)
        (fun u : ℝ ↦ (u : ℂ) ^ (w - 1) * Complex.exp (-(((b ^ c)⁻¹ : ℝ) * (u : ℂ))))
        (Ioi 0) := by
      intro u _
      simp [f, smul_eq_mul, neg_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_u, h0, one_div,
      Complex.ofReal_inv, inv_inv]
  have hcongr_x : EqOn
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) *
        ((TauCeti.Probability.generalizedGammaPDFReal a c b x : ℝ) : ℂ))
      (fun x : ℝ ↦ ((c / (b ^ (a * c) * Real.Gamma a) : ℝ) : ℂ) *
        ((x : ℂ) ^ ((s + ((a * c - 1 : ℝ) : ℂ)) - 1) • f (x ^ c)))
      (Ioi 0) := by
    intro x (hx : 0 < x)
    dsimp only
    rw [TauCeti.Probability.generalizedGammaPDFReal_of_pos ha hc.ne' hb hx, abs_of_pos hc]
    have hdiv_rpow : (x / b) ^ (a * c - 1) = x ^ (a * c - 1) / b ^ (a * c - 1) :=
      Real.div_rpow hx.le hb.le _
    have hbc_pow : b ^ (a * c) = b * b ^ (a * c - 1) := by
      conv_lhs => rw [show a * c = 1 + (a * c - 1) by ring]
      rw [Real.rpow_add hb, Real.rpow_one]
    have hxb_c : -((x / b) ^ c) = -((b ^ c)⁻¹ * x ^ c) := by
      rw [Real.div_rpow hx.le hb.le]; ring
    have hcoeff : c / (b * Real.Gamma a) * ((x / b) ^ (a * c - 1)) =
        c / (b ^ (a * c) * Real.Gamma a) * x ^ (a * c - 1) := by
      rw [hdiv_rpow, hbc_pow]
      have hb0 : b ≠ 0 := hb.ne'
      have hbc1 : b ^ (a * c - 1) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
      have hga : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
      field_simp [hb0, hbc1, hga]
    have hexp_eq : ((Real.exp (-((x / b) ^ c)) : ℝ) : ℂ) = f (x ^ c) := by
      dsimp only [f]
      rw [hxb_c, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
      ring_nf
    rw [hcoeff]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_cpow hx.le, smul_eq_mul]
    rw [hexp_eq]
    have hx_cpow : (x : ℂ) ^ (s - 1) * (x : ℂ) ^ ((a * c - 1 : ℝ) : ℂ) =
        (x : ℂ) ^ ((s + ((a * c - 1 : ℝ) : ℂ)) - 1) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hx.ne')]; congr 1; ring
    calc (x : ℂ) ^ (s - 1) * (((c : ℂ) / (((b ^ (a * c) : ℝ) : ℂ) * (Real.Gamma a : ℂ))) *
          (x : ℂ) ^ ((a * c - 1 : ℝ) : ℂ) * f (x ^ c))
        = ((c : ℂ) / (((b ^ (a * c) : ℝ) : ℂ) * (Real.Gamma a : ℂ))) *
            (((x : ℂ) ^ (s - 1) * (x : ℂ) ^ ((a * c - 1 : ℝ) : ℂ)) * f (x ^ c)) := by ring
      _ = ((c : ℂ) / (((b ^ (a * c) : ℝ) : ℂ) * (Real.Gamma a : ℂ))) *
            ((x : ℂ) ^ (s + ((a * c - 1 : ℝ) : ℂ) - 1) * f (x ^ c)) := by
            rw [hx_cpow]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_x, integral_const_mul]
  change ((c / (b ^ (a * c) * Real.Gamma a) : ℝ) : ℂ) *
      mellin (fun x ↦ f (x ^ c)) (s + ((a * c - 1 : ℝ) : ℂ)) = _
  rw [hm_rpow, abs_of_pos hc, Complex.real_smul, Complex.ofReal_inv, hm_f]
  have hbc_cpow : ((b ^ c : ℝ) : ℂ) ^ w =
      ((b ^ (a * c) : ℝ) : ℂ) * (b : ℂ) ^ (s - 1) := by
    rw [Complex.ofReal_rpow_cpow hb c w, Complex.ofReal_cpow hb.le,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hb.ne')]
    congr 1
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    simp only [w, Complex.ofReal_mul]
    field_simp [hcC]
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  rw [hbc_cpow]
  dsimp only [w]
  push_cast
  have hbaC : ((b ^ (a * c) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hb _).ne'
  have hgaC : (Real.Gamma a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.Gamma_pos_of_pos ha).ne'
  field_simp [hcC, hbaC, hgaC]

/-- Exact complex Mellin transform of the mixture EGG density `eggPDFReal` on the vertical strip
`0 < s.re` and `0 < a + (s.re - 1) / c`. -/
theorem hasMellin_eggPDFReal {alpha beta a b c : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {s : ℂ} (hs1 : 0 < s.re) (hs2 : 0 < a + (s.re - 1) / c) :
    HasMellin (fun x : ℝ ↦ (eggPDFReal alpha beta a b c x : ℂ)) s
      ((alpha : ℂ) * (beta : ℂ) ^ (s - 1) * Complex.Gamma s +
        (1 - (alpha : ℂ)) * (b : ℂ) ^ (s - 1) *
          Complex.Gamma ((a : ℂ) + (s - 1) / (c : ℂ)) / (Real.Gamma a : ℂ)) := by
  have hint_exp : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (((beta⁻¹ * Real.exp (-x / beta) : ℝ)) : ℂ))
      (Ioi 0) := by
    have h0' := Complex.GammaIntegral_convergent hs1
    let g : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (s - 1) * Complex.exp (-(u : ℂ))
    have hg_Ioi : IntegrableOn g (Ioi 0) := by
      refine IntegrableOn.congr_fun h0' (fun x _ ↦ ?_) measurableSet_Ioi
      dsimp only [g]
      rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]
    have hcomp : IntegrableOn (fun x ↦ g (beta⁻¹ * x)) (Ioi 0) := by
      have h := (integrableOn_Ioi_comp_mul_left_iff g 0 (inv_pos.mpr hbeta)).mpr
        (by simpa [mul_zero] using hg_Ioi)
      simpa [mul_zero] using h
    have hmul : IntegrableOn (fun x ↦ ((beta⁻¹ : ℝ) : ℂ) * (beta : ℂ) ^ (s - 1) *
        g (beta⁻¹ * x)) (Ioi 0) :=
      hcomp.const_mul (((beta⁻¹ : ℝ) : ℂ) * ((beta : ℂ) ^ (s - 1)))
    refine IntegrableOn.congr_fun hmul (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    dsimp only [g]
    have hpow : (beta : ℂ) ^ (s - 1) * ((beta⁻¹ * x : ℝ) : ℂ) ^ (s - 1) =
        (x : ℂ) ^ (s - 1) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hbeta.le) hx.le,
        ← mul_assoc, ← Complex.mul_cpow_ofReal_nonneg hbeta.le (inv_nonneg.mpr hbeta.le),
        ← Complex.ofReal_mul, mul_inv_cancel₀ hbeta.ne', Complex.ofReal_one,
        Complex.one_cpow, one_mul]
    have hexp_eq : Complex.exp (-((beta⁻¹ * x : ℝ) : ℂ)) =
        Complex.exp (-((x : ℂ) / (beta : ℂ))) := by
      congr 1; push_cast; ring
    calc ((beta⁻¹ : ℝ) : ℂ) * (beta : ℂ) ^ (s - 1) *
          (((beta⁻¹ * x : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-((beta⁻¹ * x : ℝ) : ℂ)))
        = ((beta⁻¹ : ℝ) : ℂ) * ((beta : ℂ) ^ (s - 1) * ((beta⁻¹ * x : ℝ) : ℂ) ^ (s - 1)) *
            Complex.exp (-((beta⁻¹ * x : ℝ) : ℂ)) := by ring
      _ = (x : ℂ) ^ (s - 1) * (((beta⁻¹ * Real.exp (-x / beta) : ℝ)) : ℂ) := by
            rw [hpow, hexp_eq, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div,
              Complex.ofReal_neg, neg_div]
            ring
  have hint_gg : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) *
        ((TauCeti.Probability.generalizedGammaPDFReal a c b x : ℝ) : ℂ)) (Ioi 0) := by
    let q : ℝ := s.re - 1
    have hq_gg : Integrable (fun x : ℝ ↦ x ^ q)
        (TauCeti.Probability.generalizedGammaMeasure a c b) :=
      (TauCeti.Probability.integrable_rpow_generalizedGammaMeasure_iff ha hb q).mpr hs2
    have hgg_pdf : TauCeti.Probability.generalizedGammaPDF a c b =
        fun x ↦ ENNReal.ofReal (TauCeti.Probability.generalizedGammaPDFReal a c b x) :=
      funext (TauCeti.Probability.generalizedGammaPDF_eq_ofReal a c b)
    rw [TauCeti.Probability.generalizedGammaMeasure_eq_withDensity, hgg_pdf] at hq_gg
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff
      (TauCeti.Probability.measurable_generalizedGammaPDFReal a c b).aemeasurable
      (ae_of_all _ (TauCeti.Probability.generalizedGammaPDFReal_nonneg a c b))] at hq_gg
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) *
          ((TauCeti.Probability.generalizedGammaPDFReal a c b x : ℝ) : ℂ))
        (volume.restrict (Ioi 0)) := by
      have hm1 : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ (s - 1))
          (volume.restrict (Ioi 0)) :=
        ContinuousOn.aestronglyMeasurable
          (fun x (hx : 0 < x) ↦
            (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hx.ne')).continuousWithinAt)
          measurableSet_Ioi
      have hm2 : AEStronglyMeasurable
          (fun x : ℝ ↦ ((TauCeti.Probability.generalizedGammaPDFReal a c b x : ℝ) : ℂ))
          (volume.restrict (Ioi 0)) :=
        (Complex.continuous_ofReal.measurable.comp
          (TauCeti.Probability.measurable_generalizedGammaPDFReal a c b)).aestronglyMeasurable
          |>.restrict
      exact hm1.mul hm2
    refine (hq_gg.integrableOn (s := Ioi 0)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    simp only [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_real,
      Real.norm_of_nonneg (TauCeti.Probability.generalizedGammaPDFReal_nonneg a c b x),
      Complex.sub_re, Complex.one_re]
    exact le_of_eq (mul_comm _ _)
  have hcongr : EqOn
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • (eggPDFReal alpha beta a b c x : ℂ))
      (fun x : ℝ ↦ (alpha : ℂ) * ((x : ℂ) ^ (s - 1) *
        (((beta⁻¹ * Real.exp (-x / beta) : ℝ)) : ℂ)) +
        (1 - (alpha : ℂ)) * ((x : ℂ) ^ (s - 1) *
          ((TauCeti.Probability.generalizedGammaPDFReal a c b x : ℝ) : ℂ)))
      (Ioi 0) := by
    intro x (hx : 0 < x)
    dsimp only
    rw [smul_eq_mul, eggPDFReal_of_pos h0 h1 hbeta ha hb hc hx,
      TauCeti.Probability.generalizedGammaPDFReal_of_pos ha hc.ne' hb hx, abs_of_pos hc]
    have hpow : b ^ (a * c) = b * b ^ (a * c - 1) := by
      conv_lhs => rw [show a * c = 1 + (a * c - 1) by ring]
      rw [Real.rpow_add hb, Real.rpow_one]
    have hdiv : (x / b) ^ (a * c - 1) = x ^ (a * c - 1) / b ^ (a * c - 1) :=
      Real.div_rpow hx.le hb.le _
    have hreal : alpha / beta * Real.exp (-x / beta) +
        (1 - alpha) * c * x ^ (a * c - 1) / (b ^ (a * c) * Real.Gamma a) *
          Real.exp (-(x / b) ^ c) =
        alpha * (beta⁻¹ * Real.exp (-x / beta)) +
          (1 - alpha) * (c / (b * Real.Gamma a) * (x / b) ^ (a * c - 1) *
            Real.exp (-(x / b) ^ c)) := by
      rw [hpow, hdiv]
      have hb0 : b ≠ 0 := hb.ne'
      have hbc1 : b ^ (a * c - 1) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
      have hga : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
      field_simp [hbeta.ne', hb0, hbc1, hga]
    rw [hreal]
    push_cast; ring
  have hint_sum : IntegrableOn
      (fun x : ℝ ↦ (alpha : ℂ) * ((x : ℂ) ^ (s - 1) *
        (((beta⁻¹ * Real.exp (-x / beta) : ℝ)) : ℂ)) +
        (1 - (alpha : ℂ)) * ((x : ℂ) ^ (s - 1) *
          ((TauCeti.Probability.generalizedGammaPDFReal a c b x : ℝ) : ℂ)))
      (Ioi 0) :=
    (hint_exp.const_mul (alpha : ℂ)).add (hint_gg.const_mul (1 - (alpha : ℂ)))
  refine ⟨hint_sum.congr_fun (fun x hx ↦ (hcongr hx).symm) measurableSet_Ioi, ?_⟩
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_add (hint_exp.const_mul (alpha : ℂ)) (hint_gg.const_mul (1 - (alpha : ℂ))),
    integral_const_mul, integral_const_mul,
    integral_Ioi_cpow_exp_neg_div hbeta hs1,
    integral_Ioi_cpow_generalizedGamma ha hb hc hs2]
  ring

/-- Exact complex Mellin transform of the pointing-error loss density `pointingLossPDFReal` on the
half-plane `1 - mu_s ^ 2 < s.re`. -/
theorem hasMellin_pointingLossPDFReal {A0 mu_s : ℝ}
    (hA : 0 < A0) (hμ : 0 < mu_s) {s : ℂ} (hs : 1 - mu_s ^ 2 < s.re) :
    HasMellin (fun x : ℝ ↦ (pointingLossPDFReal A0 mu_s x : ℂ)) s
      ((mu_s ^ 2 : ℂ) / ((mu_s ^ 2 : ℂ) + s - 1) * (A0 : ℂ) ^ (s - 1)) := by
  let r : ℂ := ((mu_s ^ 2 : ℝ) : ℂ) + s - 2
  have hr_re : -1 < r.re := by
    simp only [r, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofNat]
    linarith
  have hcongr_Ioc : EqOn
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • (pointingLossPDFReal A0 mu_s x : ℂ))
      (fun x : ℝ ↦ ((mu_s ^ 2 / A0 ^ (mu_s ^ 2) : ℝ) : ℂ) * (x : ℂ) ^ r)
      (Ioc 0 A0) := by
    intro x hx
    dsimp only
    rw [smul_eq_mul, pointingLossPDFReal_of_mem hA hμ hx.1 hx.2]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_cpow hA.le, Complex.ofReal_cpow hx.1.le]
    have hpow : (x : ℂ) ^ (s - 1) * (x : ℂ) ^ ((mu_s ^ 2 - 1 : ℝ) : ℂ) = (x : ℂ) ^ r := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hx.1.ne')]
      congr 1; simp only [r, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]; ring
    rw [← mul_comm ((x : ℂ) ^ ((mu_s ^ 2 - 1 : ℝ) : ℂ)), ← mul_assoc, hpow, mul_comm ((x : ℂ) ^ r)]
  have hint_Ioo : IntegrableOn
      (fun x : ℝ ↦ ((mu_s ^ 2 / A0 ^ (mu_s ^ 2) : ℝ) : ℂ) * (x : ℂ) ^ r) (Ioo 0 A0) := by
    refine Integrable.const_mul ?_ _
    have hnorm : IntegrableOn (fun x : ℝ ↦ x ^ r.re) (Ioo 0 A0) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hA).2 hr_re
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ r) (volume.restrict (Ioo 0 A0)) :=
      ContinuousOn.aestronglyMeasurable
        (fun x hx ↦
          (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hx.1.ne')).continuousWithinAt)
        measurableSet_Ioo
    refine hnorm.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
  have hint_Ioc : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • (pointingLossPDFReal A0 mu_s x : ℂ)) (Ioc 0 A0) :=
    (hint_Ioo.congr_set_ae Ioo_ae_eq_Ioc.symm).congr_fun (fun x hx ↦ (hcongr_Ioc hx).symm)
      measurableSet_Ioc
  have hIoi_eq :
      (Ioi (0 : ℝ)).indicator
        (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • (pointingLossPDFReal A0 mu_s x : ℂ)) =
      (Ioc 0 A0).indicator
        (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • (pointingLossPDFReal A0 mu_s x : ℂ)) := by
    ext x
    by_cases hx0 : 0 < x
    · by_cases hxA : x ≤ A0
      · simp [mem_Ioi.2 hx0, mem_Ioc.2 ⟨hx0, hxA⟩]
      · simp [mem_Ioi.2 hx0, hxA, pointingLossPDFReal_of_gt (lt_of_not_ge hxA)]
    · simp [hx0]
  have hint_Ioi : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • (pointingLossPDFReal A0 mu_s x : ℂ)) (Ioi 0) := by
    rw [← integrable_indicator_iff measurableSet_Ioi, hIoi_eq,
      integrable_indicator_iff measurableSet_Ioc]
    exact hint_Ioc
  refine ⟨hint_Ioi, ?_⟩
  rw [mellin, ← integral_indicator measurableSet_Ioi, hIoi_eq, integral_indicator measurableSet_Ioc,
    setIntegral_congr_fun measurableSet_Ioc hcongr_Ioc, integral_const_mul,
    ← intervalIntegral.integral_of_le hA.le,
    integral_cpow (Or.inl hr_re)]
  have hr1_re : 0 < (r + 1).re := by
    rw [Complex.add_re, Complex.one_re]; linarith
  have hr1_eq : r + 1 = (mu_s ^ 2 : ℂ) + s - 1 := by
    simp only [r]; push_cast; ring
  rw [hr1_eq, Complex.ofReal_zero,
    Complex.zero_cpow (Complex.ne_zero_of_re_pos (by simpa [hr1_eq] using hr1_re)), sub_zero]
  have hA_cpow : (A0 : ℂ) ^ ((mu_s ^ 2 : ℂ) + s - 1) =
      (A0 : ℂ) ^ ((mu_s ^ 2 : ℝ) : ℂ) * (A0 : ℂ) ^ (s - 1) := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hA.ne')]
    congr 1; push_cast; ring
  rw [hA_cpow, Complex.ofReal_div, Complex.ofReal_cpow hA.le, Complex.ofReal_pow]
  have hApow_ne : (A0 : ℂ) ^ (mu_s ^ 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.2 hA.ne'))
  have hden_ne : (mu_s : ℂ) ^ 2 + s - 1 ≠ 0 :=
    Complex.ne_zero_of_re_pos (hr1_eq ▸ hr1_re)
  field_simp [hApow_ne, hden_ne]

end ComponentMellin

/-! ### 4. Forward-Link Channel Gain `h_1 = h_a h_t h_p` (Theorem 1 / `PDFh1`) -/

section ForwardLinkGain

/-- Real-valued PDF `f_{h_1}(h)` of the single-link channel gain `h_1 = h_a h_t h_p` expressed in
terms of `(1, 2; 2, 0)` Meijer-$G$ functions, evaluating to `0` on `h ≤ 0` or invalid parameters. -/
def forwardGainPDFReal (alpha beta a b c A0 h_a mu_s h : ℝ) : ℝ :=
  if 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < h then
    let κ₁ := channelContour a c mu_s
    let κ₂ := channelContour a c mu_s / c
    alpha * mu_s ^ 2 / h *
      (Complex.meijerG 1 2 2 0 ![((mu_s ^ 2 + 1 : ℝ) : ℂ)]
        ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ)] κ₁ ((h / (A0 * h_a * beta) : ℝ) : ℂ)).re +
    (1 - alpha) * mu_s ^ 2 / (Real.Gamma a * h) *
      (Complex.meijerG 1 2 2 0 ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
        ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)] κ₂
        (((h / (A0 * h_a * b)) ^ c : ℝ) : ℂ)).re
  else 0

/-- Extended nonnegative single-link forward channel gain density `f_{h_1}`. -/
def forwardGainPDF (alpha beta a b c A0 h_a mu_s h : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (forwardGainPDFReal alpha beta a b c A0 h_a mu_s h)

/-- Single-link forward channel gain measure `volume.withDensity (forwardGainPDF ...)`. -/
def forwardGainMeasure (alpha beta a b c A0 h_a mu_s : ℝ) : Measure ℝ :=
  volume.withDensity (forwardGainPDF alpha beta a b c A0 h_a mu_s)

theorem forwardGainPDFReal_def (alpha beta a b c A0 h_a mu_s h : ℝ) :
    forwardGainPDFReal alpha beta a b c A0 h_a mu_s h =
      if 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
          0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ 0 < h then
        let κ₁ := channelContour a c mu_s
        let κ₂ := channelContour a c mu_s / c
        alpha * mu_s ^ 2 / h *
          (Complex.meijerG 1 2 2 0 ![((mu_s ^ 2 + 1 : ℝ) : ℂ)]
            ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ)] κ₁ ((h / (A0 * h_a * beta) : ℝ) : ℂ)).re +
        (1 - alpha) * mu_s ^ 2 / (Real.Gamma a * h) *
          (Complex.meijerG 1 2 2 0 ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
            ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)] κ₂
            (((h / (A0 * h_a * b)) ^ c : ℝ) : ℂ)).re
      else 0 := by rfl

theorem forwardGainPDF_eq_ofReal (alpha beta a b c A0 h_a mu_s h : ℝ) :
    forwardGainPDF alpha beta a b c A0 h_a mu_s h =
      ENNReal.ofReal (forwardGainPDFReal alpha beta a b c A0 h_a mu_s h) := by rfl

theorem forwardGainMeasure_def (alpha beta a b c A0 h_a mu_s : ℝ) :
    forwardGainMeasure alpha beta a b c A0 h_a mu_s =
      volume.withDensity (forwardGainPDF alpha beta a b c A0 h_a mu_s) := by rfl

@[simp]
theorem forwardGainPDFReal_of_pos {alpha beta a b c A0 h_a mu_s h : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hh : 0 < h) :
    forwardGainPDFReal alpha beta a b c A0 h_a mu_s h =
      alpha * mu_s ^ 2 / h *
        (Complex.meijerG 1 2 2 0 ![((mu_s ^ 2 + 1 : ℝ) : ℂ)]
          ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ)] (channelContour a c mu_s)
          ((h / (A0 * h_a * beta) : ℝ) : ℂ)).re +
      (1 - alpha) * mu_s ^ 2 / (Real.Gamma a * h) *
        (Complex.meijerG 1 2 2 0 ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
          ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)] (channelContour a c mu_s / c)
          (((h / (A0 * h_a * b)) ^ c : ℝ) : ℂ)).re := by
  rw [forwardGainPDFReal_def]
  split_ifs with hp
  · rfl
  · exact (hp ⟨h0, h1, hbeta, ha, hb, hc, hA, hha, hμ, hh⟩).elim

@[simp]
theorem forwardGainPDFReal_of_nonpos {alpha beta a b c A0 h_a mu_s h : ℝ} (hh : h ≤ 0) :
    forwardGainPDFReal alpha beta a b c A0 h_a mu_s h = 0 := by
  rw [forwardGainPDFReal_def]
  split_ifs with hp
  · exact ((not_lt.mpr hh) hp.2.2.2.2.2.2.2.2.2).elim
  · rfl

@[simp]
theorem forwardGainPDFReal_of_not_valid {alpha beta a b c A0 h_a mu_s : ℝ}
    (hinv : ¬ (0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s)) (h : ℝ) :
    forwardGainPDFReal alpha beta a b c A0 h_a mu_s h = 0 := by
  rw [forwardGainPDFReal_def]
  split_ifs with hp
  · exact (hinv ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1⟩).elim
  · rfl

/-- Contour-independence of `forwardGainPDFReal`: for any `κ₁ < min 1 (mu_s ^ 2)` and
`κ₂ < min a (mu_s ^ 2 / c)`, `forwardGainPDFReal` equals the Meijer-$G$ combination evaluated
along `(κ₁, κ₂)`. -/
theorem forwardGainPDFReal_eq_at_contour {alpha beta a b c A0 h_a mu_s h κ₁ κ₂ : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hh : 0 < h)
    (hκ₁ : κ₁ < min 1 (mu_s ^ 2)) (hκ₂ : κ₂ < min a (mu_s ^ 2 / c)) :
    forwardGainPDFReal alpha beta a b c A0 h_a mu_s h =
      alpha * mu_s ^ 2 / h *
        (Complex.meijerG 1 2 2 0 ![((mu_s ^ 2 + 1 : ℝ) : ℂ)]
          ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ)] κ₁ ((h / (A0 * h_a * beta) : ℝ) : ℂ)).re +
      (1 - alpha) * mu_s ^ 2 / (Real.Gamma a * h) *
        (Complex.meijerG 1 2 2 0 ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
          ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)] κ₂
          (((h / (A0 * h_a * b)) ^ c : ℝ) : ℂ)).re := by
  let L₁ : ℝ := min κ₁ (channelContour a c mu_s) - 1
  let L₂ : ℝ := min κ₂ (channelContour a c mu_s / c) - 1
  have hL₁ : L₁ < min 1 (mu_s ^ 2) := by
    have := channelContour_lt_min_one_sq ha hc hμ
    linarith [min_le_right κ₁ (channelContour a c mu_s)]
  have hL₂ : L₂ < min a (mu_s ^ 2 / c) := by
    have := channelContour_div_lt_min ha hc hμ
    linarith [min_le_right κ₂ (channelContour a c mu_s / c)]
  have hs₁ := isComplexFoxHOpenStrip_one_two_two_zero (nu := 1) (mu := mu_s ^ 2) hL₁
  have hs₂ := isComplexFoxHOpenStrip_one_two_two_zero (nu := a) (mu := mu_s ^ 2 / c) hL₂
  have hκ₁_mem : κ₁ ∈ Ioo L₁ (min 1 (mu_s ^ 2)) :=
    ⟨by linarith [min_le_left κ₁ (channelContour a c mu_s)], hκ₁⟩
  have hκ₀_mem : channelContour a c mu_s ∈ Ioo L₁ (min 1 (mu_s ^ 2)) :=
    ⟨by linarith [min_le_right κ₁ (channelContour a c mu_s)],
      channelContour_lt_min_one_sq ha hc hμ⟩
  have hκ₂_mem : κ₂ ∈ Ioo L₂ (min a (mu_s ^ 2 / c)) :=
    ⟨by linarith [min_le_left κ₂ (channelContour a c mu_s / c)], hκ₂⟩
  have hκ₀₂_mem : channelContour a c mu_s / c ∈ Ioo L₂ (min a (mu_s ^ 2 / c)) :=
    ⟨by linarith [min_le_right κ₂ (channelContour a c mu_s / c)],
      channelContour_div_lt_min ha hc hμ⟩
  have hz₁ : 0 < h / (A0 * h_a * beta) :=
    div_pos hh (mul_pos (mul_pos hA hha) hbeta)
  have hz₂ : 0 < (h / (A0 * h_a * b)) ^ c :=
    Real.rpow_pos_of_pos (div_pos hh (mul_pos (mul_pos hA hha) hb)) c
  have heq₁ := complexMeijerG_contour_eq hs₁ hκ₀_mem hκ₁_mem hz₁
  have heq₂ := complexMeijerG_contour_eq hs₂ hκ₀₂_mem hκ₂_mem hz₂
  rw [forwardGainPDFReal_of_pos h0 h1 hbeta ha hb hc hA hha hμ hh]
  simp only [Complex.ofReal_one] at heq₁
  rw [heq₁, heq₂]

/-- Continuity of `forwardGainPDFReal` on `(0, ∞)`. -/
theorem continuousOn_forwardGainPDFReal {alpha beta a b c A0 h_a mu_s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) :
    ContinuousOn (forwardGainPDFReal alpha beta a b c A0 h_a mu_s) (Ioi 0) := by
  have hs₁ := isComplexFoxHOpenStrip_one_two_two_zero (nu := 1) (mu := mu_s ^ 2)
    (by linarith [channelContour_pos ha hc hμ, channelContour_lt_min_one_sq ha hc hμ] :
      (-1 : ℝ) < min 1 (mu_s ^ 2))
  have hs₂ := isComplexFoxHOpenStrip_one_two_two_zero (nu := a) (mu := mu_s ^ 2 / c)
    (by linarith [channelContour_div_pos ha hc hμ, channelContour_div_lt_min ha hc hμ] :
      (-1 : ℝ) < min a (mu_s ^ 2 / c))
  have hc₁ : ContinuousOn (fun h : ℝ ↦
      h⁻¹ * (Complex.meijerG 1 2 2 0 ![((mu_s ^ 2 + 1 : ℝ) : ℂ)]
        ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ)] (channelContour a c mu_s)
        ((((A0 * h_a * beta)⁻¹ * h ^ (1 : ℝ) : ℝ) : ℂ))).re) (Ioi 0) :=
    continuousOn_inv_mul_complexMeijerG_re hs₁
      ⟨by linarith [channelContour_pos ha hc hμ], channelContour_lt_min_one_sq ha hc hμ⟩
      (inv_pos.mpr (mul_pos (mul_pos hA hha) hbeta))
  have hc₂ : ContinuousOn (fun h : ℝ ↦
      h⁻¹ * (Complex.meijerG 1 2 2 0 ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
        ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)] (channelContour a c mu_s / c)
        ((((A0 * h_a * b) ^ (-c) * h ^ c : ℝ) : ℂ))).re) (Ioi 0) :=
    continuousOn_inv_mul_complexMeijerG_re hs₂
      ⟨by linarith [channelContour_div_pos ha hc hμ], channelContour_div_lt_min ha hc hμ⟩
      (Real.rpow_pos_of_pos (mul_pos (mul_pos hA hha) hb) (-c))
  have hsum : ContinuousOn (fun h : ℝ ↦
      (alpha * mu_s ^ 2) * (h⁻¹ * (Complex.meijerG 1 2 2 0 ![((mu_s ^ 2 + 1 : ℝ) : ℂ)]
        ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ)] (channelContour a c mu_s)
        ((((A0 * h_a * beta)⁻¹ * h ^ (1 : ℝ) : ℝ) : ℂ))).re) +
      ((1 - alpha) * mu_s ^ 2 / Real.Gamma a) *
        (h⁻¹ * (Complex.meijerG 1 2 2 0 ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
          ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)] (channelContour a c mu_s / c)
          ((((A0 * h_a * b) ^ (-c) * h ^ c : ℝ) : ℂ))).re)) (Ioi 0) :=
    (continuousOn_const.mul hc₁).add (continuousOn_const.mul hc₂)
  refine hsum.congr fun h (hh : 0 < h) ↦ ?_
  rw [forwardGainPDFReal_of_pos h0 h1 hbeta ha hb hc hA hha hμ hh]
  have ha1 : (A0 * h_a * beta)⁻¹ * h ^ (1 : ℝ) = h / (A0 * h_a * beta) := by
    rw [Real.rpow_one]; ring
  have ha2 : (A0 * h_a * b) ^ (-c) * h ^ c = (h / (A0 * h_a * b)) ^ c := by
    rw [Real.div_rpow hh.le (mul_pos (mul_pos hA hha) hb).le,
      Real.rpow_neg (mul_pos (mul_pos hA hha) hb).le]
    ring
  dsimp only
  rw [ha1, ha2]
  ring

/-- Measurability of `forwardGainPDFReal`. -/
@[fun_prop]
theorem measurable_forwardGainPDFReal (alpha beta a b c A0 h_a mu_s : ℝ) :
    Measurable (forwardGainPDFReal alpha beta a b c A0 h_a mu_s) := by
  by_cases hvalid : 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s
  · rcases hvalid with ⟨h0, h1, hbeta, ha, hb, hc, hA, hha, hμ⟩
    have hind : forwardGainPDFReal alpha beta a b c A0 h_a mu_s =
        (Ioi (0 : ℝ)).piecewise (forwardGainPDFReal alpha beta a b c A0 h_a mu_s) 0 := by
      ext h
      by_cases hh : 0 < h
      · simp [Set.piecewise_eq_of_mem, mem_Ioi.2 hh]
      · simp [Set.piecewise_eq_of_notMem, mem_Ioi, hh, forwardGainPDFReal_of_nonpos (not_lt.1 hh)]
    rw [hind]
    exact ContinuousOn.measurable_piecewise
      (continuousOn_forwardGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ)
      continuousOn_const measurableSet_Ioi
  · have hz : forwardGainPDFReal alpha beta a b c A0 h_a mu_s = 0 :=
      funext (forwardGainPDFReal_of_not_valid hvalid)
    rw [hz]
    exact measurable_const

/-- Measurability of `forwardGainPDF`. -/
@[fun_prop]
theorem measurable_forwardGainPDF (alpha beta a b c A0 h_a mu_s : ℝ) :
    Measurable (forwardGainPDF alpha beta a b c A0 h_a mu_s) :=
  (measurable_forwardGainPDFReal alpha beta a b c A0 h_a mu_s).ennreal_ofReal

private lemma kernel_one_two_two_zero_eval {nu mu : ℝ} {w : ℂ}
    (hμw : 0 < (mu + w.re)) :
    Complex.mellinBarnesKernel 1 2 2 0
        (fun i ↦ ((![(((mu + 1 : ℝ) : ℂ))] : Fin 1 → ℂ) i, 1))
        (fun j ↦ ((![(((nu : ℝ) : ℂ)), (((mu : ℝ) : ℂ))] : Fin 2 → ℂ) j, 1)) (-w) =
      Complex.Gamma ((nu : ℂ) + w) * (mu + w)⁻¹ := by
  rw [Complex.mellinBarnesKernel_def,
    show Finset.univ.filter (fun j : Fin 2 ↦ (j : ℕ) < 2) = Finset.univ by
      ext j; fin_cases j <;> simp,
    show Finset.univ.filter (fun i : Fin 1 ↦ (i : ℕ) < 0) = ∅ by ext i; fin_cases i; simp,
    show Finset.univ.filter (fun j : Fin 2 ↦ 2 ≤ (j : ℕ)) = ∅ by ext j; fin_cases j <;> simp,
    show Finset.univ.filter (fun i : Fin 1 ↦ 0 ≤ (i : ℕ)) = Finset.univ by ext i; fin_cases i; simp]
  simp only [Finset.prod_empty, Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.ofReal_one, one_mul, mul_one, mul_neg, sub_neg_eq_add,
    Complex.ofReal_add]
  have hre : 0 < ((mu : ℂ) + w).re := by simpa using hμw
  have hne : (mu : ℂ) + w ≠ 0 := Complex.ne_zero_of_re_pos hre
  have hG_ne : Complex.Gamma ((mu : ℂ) + w) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre
  have hrec : Complex.Gamma ((mu : ℂ) + 1 + w) = ((mu : ℂ) + w) * Complex.Gamma ((mu : ℂ) + w) := by
    rw [show (mu : ℂ) + 1 + w = ((mu : ℂ) + w) + 1 by ring]
    exact Complex.Gamma_add_one _ hne
  rw [hrec]
  field_simp [hne, hG_ne]

/-- Exact complex Mellin transform of `forwardGainPDFReal` on the strip
`1 - min 1 (min (mu_s ^ 2) (a * c)) < s.re`, proving exact agreement with
`(h_a : ℂ) ^ (s - 1) * mellin egg * mellin pointingLoss`. -/
theorem hasMellin_forwardGainPDFReal {alpha beta a b c A0 h_a mu_s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    {s : ℂ} (hs : 1 - min 1 (min (mu_s ^ 2) (a * c)) < s.re) :
    HasMellin (fun x : ℝ ↦ (forwardGainPDFReal alpha beta a b c A0 h_a mu_s x : ℂ)) s
      ((h_a : ℂ) ^ (s - 1) *
        ((alpha : ℂ) * (beta : ℂ) ^ (s - 1) * Complex.Gamma s +
          (1 - (alpha : ℂ)) * (b : ℂ) ^ (s - 1) *
            Complex.Gamma ((a : ℂ) + (s - 1) / (c : ℂ)) / (Real.Gamma a : ℂ)) *
        ((mu_s ^ 2 : ℂ) / ((mu_s ^ 2 : ℂ) + s - 1) * (A0 : ℂ) ^ (s - 1))) := by
  have hmin1 : 1 - s.re < 1 := by linarith [min_le_left (1 : ℝ) (min (mu_s ^ 2) (a * c))]
  have hmin_mu : 1 - s.re < mu_s ^ 2 := by
    linarith [min_le_right (1 : ℝ) (min (mu_s ^ 2) (a * c)), min_le_left (mu_s ^ 2) (a * c)]
  have hmin_ac : 1 - s.re < a * c := by
    linarith [min_le_right (1 : ℝ) (min (mu_s ^ 2) (a * c)), min_le_right (mu_s ^ 2) (a * c)]
  have hs_div_lt_a : (1 - s.re) / c < a := by rw [div_lt_iff₀ hc]; exact hmin_ac
  have hs_div_lt_mu : (1 - s.re) / c < mu_s ^ 2 / c := div_lt_div_of_pos_right hmin_mu hc
  let L₁ : ℝ := min 0 (-((s - 1) / (1 : ℂ)).re) - 1
  let L₂ : ℝ := min 0 (-((s - 1) / (c : ℂ)).re) - 1
  have hL₁_lt : L₁ < min 1 (mu_s ^ 2) := by
    have := channelContour_lt_min_one_sq ha hc hμ
    linarith [channelContour_pos ha hc hμ, min_le_left (0 : ℝ) (-((s - 1) / (1 : ℂ)).re)]
  have hL₂_lt : L₂ < min a (mu_s ^ 2 / c) := by
    have := channelContour_div_lt_min ha hc hμ
    linarith [channelContour_div_pos ha hc hμ, min_le_left (0 : ℝ) (-((s - 1) / (c : ℂ)).re)]
  have hs₁_strip := isComplexFoxHOpenStrip_one_two_two_zero (nu := 1) (mu := mu_s ^ 2) hL₁_lt
  have hs₂_strip := isComplexFoxHOpenStrip_one_two_two_zero (nu := a) (mu := mu_s ^ 2 / c) hL₂_lt
  have hκ₁_mem : channelContour a c mu_s ∈ Ioo L₁ (min 1 (mu_s ^ 2)) :=
    ⟨by linarith [channelContour_pos ha hc hμ, min_le_left (0 : ℝ) (-((s - 1) / (1 : ℂ)).re)],
      channelContour_lt_min_one_sq ha hc hμ⟩
  have hκ₂_mem : channelContour a c mu_s / c ∈ Ioo L₂ (min a (mu_s ^ 2 / c)) :=
    ⟨by linarith [channelContour_div_pos ha hc hμ, min_le_left (0 : ℝ) (-((s - 1) / (c : ℂ)).re)],
      channelContour_div_lt_min ha hc hμ⟩
  have hs₁_re₀ : L₁ < -((s - 1) / (1 : ℂ)).re := by
    linarith [min_le_right (0 : ℝ) (-((s - 1) / (1 : ℂ)).re)]
  have hs₁_re₁ : -((s - 1) / (1 : ℂ)).re < min 1 (mu_s ^ 2) := by
    have heq : -((s - 1) / (1 : ℂ)).re = 1 - s.re := by simp
    rw [heq, lt_min_iff]
    exact ⟨hmin1, hmin_mu⟩
  have hs₂_re₀ : L₂ < -((s - 1) / (c : ℂ)).re := by
    linarith [min_le_right (0 : ℝ) (-((s - 1) / (c : ℂ)).re)]
  have hs₂_re₁ : -((s - 1) / (c : ℂ)).re < min a (mu_s ^ 2 / c) := by
    have heq : -((s - 1) / (c : ℂ)).re = (1 - s.re) / c := by
      rw [Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]; ring
    rw [heq, lt_min_iff]
    exact ⟨hs_div_lt_a, hs_div_lt_mu⟩
  let a₁ : Fin 1 → ℂ × ℝ := fun i ↦ ((![(((mu_s ^ 2 + 1 : ℝ) : ℂ))] : Fin 1 → ℂ) i, 1)
  let b₁ : Fin 2 → ℂ × ℝ :=
    fun j ↦ ((![(((1 : ℝ) : ℂ)), (((mu_s ^ 2 : ℝ) : ℂ))] : Fin 2 → ℂ) j, 1)
  let a₂ : Fin 1 → ℂ × ℝ := fun i ↦ ((![(((mu_s ^ 2 / c + 1 : ℝ) : ℂ))] : Fin 1 → ℂ) i, 1)
  let b₂ : Fin 2 → ℂ × ℝ :=
    fun j ↦ ((![(((a : ℝ) : ℂ)), (((mu_s ^ 2 / c : ℝ) : ℂ))] : Fin 2 → ℂ) j, 1)
  have hm₁ := hasMellin_ofReal_inv_mul_complexFoxH_rpow_re (a := a₁) (b := b₁)
    (fun i ↦ by fin_cases i; exact Complex.ofReal_im _)
    (fun j ↦ by
      fin_cases j
      · exact Complex.ofReal_im _
      · exact Complex.ofReal_im _)
    hs₁_strip hκ₁_mem (inv_pos.mpr (mul_pos (mul_pos hA hha) hbeta)) one_pos hs₁_re₀ hs₁_re₁
  have hm₂ := hasMellin_ofReal_inv_mul_complexFoxH_rpow_re (a := a₂) (b := b₂)
    (fun i ↦ by fin_cases i; exact Complex.ofReal_im _)
    (fun j ↦ by fin_cases j <;> exact Complex.ofReal_im _)
    hs₂_strip hκ₂_mem (Real.rpow_pos_of_pos (mul_pos (mul_pos hA hha) hb) (-c)) hc
    hs₂_re₀ hs₂_re₁
  have hm_sum : HasMellin
      (fun x : ℝ ↦ (alpha * mu_s ^ 2 : ℂ) *
        ((if 0 < x then x⁻¹ * (Complex.foxH 1 2 2 0 a₁ b₁ (channelContour a c mu_s)
          ((((A0 * h_a * beta)⁻¹ * x ^ (1 : ℝ) : ℝ) : ℂ))).re else 0 : ℝ) : ℂ) +
        ((1 - alpha) * mu_s ^ 2 / Real.Gamma a : ℂ) *
        ((if 0 < x then x⁻¹ * (Complex.foxH 1 2 2 0 a₂ b₂ (channelContour a c mu_s / c)
          ((((A0 * h_a * b) ^ (-c) * x ^ c : ℝ) : ℂ))).re else 0 : ℝ) : ℂ)) s
      ((alpha * mu_s ^ 2 : ℂ) *
        ((1 : ℂ)⁻¹ * (((A0 * h_a * beta)⁻¹ : ℝ) : ℂ) ^ (-((s - 1) / (1 : ℂ))) *
          Complex.mellinBarnesKernel 1 2 2 0 a₁ b₁ (-((s - 1) / (1 : ℂ)))) +
       ((1 - alpha) * mu_s ^ 2 / Real.Gamma a : ℂ) *
        ((c : ℂ)⁻¹ * (((A0 * h_a * b) ^ (-c) : ℝ) : ℂ) ^ (-((s - 1) / (c : ℂ))) *
          Complex.mellinBarnesKernel 1 2 2 0 a₂ b₂ (-((s - 1) / (c : ℂ))))) := by
    have h1c_int : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • ((alpha * mu_s ^ 2 : ℂ) *
        ((if 0 < x then x⁻¹ * (Complex.foxH 1 2 2 0 a₁ b₁ (channelContour a c mu_s)
          ((((A0 * h_a * beta)⁻¹ * x ^ (1 : ℝ) : ℝ) : ℂ))).re else 0 : ℝ) : ℂ))) (Ioi 0) :=
      IntegrableOn.congr_fun (hm₁.1.const_mul (alpha * mu_s ^ 2 : ℂ))
        (fun x _ ↦ by dsimp only; rw [smul_eq_mul, smul_eq_mul]; ring) measurableSet_Ioi
    have h2c_int : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) •
        (((1 - alpha) * mu_s ^ 2 / Real.Gamma a : ℂ) *
          ((if 0 < x then x⁻¹ * (Complex.foxH 1 2 2 0 a₂ b₂ (channelContour a c mu_s / c)
            ((((A0 * h_a * b) ^ (-c) * x ^ c : ℝ) : ℂ))).re else 0 : ℝ) : ℂ))) (Ioi 0) :=
      IntegrableOn.congr_fun (hm₂.1.const_mul ((1 - alpha) * mu_s ^ 2 / Real.Gamma a : ℂ))
        (fun x _ ↦ by dsimp only; rw [smul_eq_mul, smul_eq_mul]; ring) measurableSet_Ioi
    refine ⟨IntegrableOn.congr_fun (h1c_int.add h2c_int)
      (fun x _ ↦ by simp only [Pi.add_apply, smul_eq_mul, mul_add])
      measurableSet_Ioi, ?_⟩
    have hm_split :
        (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) •
          ((alpha * mu_s ^ 2 : ℂ) *
            ((if 0 < x then x⁻¹ * (Complex.foxH 1 2 2 0 a₁ b₁ (channelContour a c mu_s)
              ((((A0 * h_a * beta)⁻¹ * x ^ (1 : ℝ) : ℝ) : ℂ))).re else 0 : ℝ) : ℂ) +
          ((1 - alpha) * mu_s ^ 2 / Real.Gamma a : ℂ) *
            ((if 0 < x then x⁻¹ * (Complex.foxH 1 2 2 0 a₂ b₂ (channelContour a c mu_s / c)
              ((((A0 * h_a * b) ^ (-c) * x ^ c : ℝ) : ℂ))).re else 0 : ℝ) : ℂ))) =
        (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) • ((alpha * mu_s ^ 2 : ℂ) *
          ((if 0 < x then x⁻¹ * (Complex.foxH 1 2 2 0 a₁ b₁ (channelContour a c mu_s)
            ((((A0 * h_a * beta)⁻¹ * x ^ (1 : ℝ) : ℝ) : ℂ))).re else 0 : ℝ) : ℂ))) +
        (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) •
          (((1 - alpha) * mu_s ^ 2 / Real.Gamma a : ℂ) *
            ((if 0 < x then x⁻¹ * (Complex.foxH 1 2 2 0 a₂ b₂ (channelContour a c mu_s / c)
              ((((A0 * h_a * b) ^ (-c) * x ^ c : ℝ) : ℂ))).re else 0 : ℝ) : ℂ))) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ ↦
          (x : ℂ) ^ (s - 1) • ((alpha * mu_s ^ 2 : ℂ) *
            ((if 0 < x then x⁻¹ * (Complex.foxH 1 2 2 0 a₁ b₁ (channelContour a c mu_s)
              ((((A0 * h_a * beta)⁻¹ * x ^ (1 : ℝ) : ℝ) : ℂ))).re else 0 : ℝ) : ℂ)) +
          (x : ℂ) ^ (s - 1) •
            (((1 - alpha) * mu_s ^ 2 / Real.Gamma a : ℂ) *
              ((if 0 < x then x⁻¹ * (Complex.foxH 1 2 2 0 a₂ b₂ (channelContour a c mu_s / c)
                ((((A0 * h_a * b) ^ (-c) * x ^ c : ℝ) : ℂ))).re else 0 : ℝ) : ℂ)))
        (fun x _ ↦ smul_add _ _ _)]
      exact integral_add h1c_int h2c_int
    have hi1 : (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) • ((alpha * mu_s ^ 2 : ℂ) *
        ((if 0 < x then x⁻¹ * (Complex.foxH 1 2 2 0 a₁ b₁ (channelContour a c mu_s)
          ((((A0 * h_a * beta)⁻¹ * x ^ (1 : ℝ) : ℝ) : ℂ))).re else 0 : ℝ) : ℂ))) =
        (alpha * mu_s ^ 2 : ℂ) *
          ((1 : ℂ)⁻¹ * (((A0 * h_a * beta)⁻¹ : ℝ) : ℂ) ^ (-((s - 1) / (1 : ℂ))) *
            Complex.mellinBarnesKernel 1 2 2 0 a₁ b₁ (-((s - 1) / (1 : ℂ)))) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ ↦
          (alpha * mu_s ^ 2 : ℂ) * ((x : ℂ) ^ (s - 1) •
            ((if 0 < x then x⁻¹ * (Complex.foxH 1 2 2 0 a₁ b₁ (channelContour a c mu_s)
              ((((A0 * h_a * beta)⁻¹ * x ^ (1 : ℝ) : ℝ) : ℂ))).re else 0 : ℝ) : ℂ)))
        (fun x _ ↦ by simp only [smul_eq_mul]; ring),
        integral_const_mul, ← mellin, hm₁.2]
      simp only [Complex.ofReal_one]
    have hi2 : (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) •
        (((1 - alpha) * mu_s ^ 2 / Real.Gamma a : ℂ) *
          ((if 0 < x then x⁻¹ * (Complex.foxH 1 2 2 0 a₂ b₂ (channelContour a c mu_s / c)
            ((((A0 * h_a * b) ^ (-c) * x ^ c : ℝ) : ℂ))).re else 0 : ℝ) : ℂ))) =
        ((1 - alpha) * mu_s ^ 2 / Real.Gamma a : ℂ) *
          ((c : ℂ)⁻¹ * (((A0 * h_a * b) ^ (-c) : ℝ) : ℂ) ^ (-((s - 1) / (c : ℂ))) *
            Complex.mellinBarnesKernel 1 2 2 0 a₂ b₂ (-((s - 1) / (c : ℂ)))) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ ↦
          ((1 - alpha) * mu_s ^ 2 / Real.Gamma a : ℂ) * ((x : ℂ) ^ (s - 1) •
            ((if 0 < x then x⁻¹ * (Complex.foxH 1 2 2 0 a₂ b₂ (channelContour a c mu_s / c)
              ((((A0 * h_a * b) ^ (-c) * x ^ c : ℝ) : ℂ))).re else 0 : ℝ) : ℂ)))
        (fun x _ ↦ by simp only [smul_eq_mul]; ring),
        integral_const_mul, ← mellin, hm₂.2]
    rw [mellin, hm_split, hi1, hi2]
  have hcongr : EqOn
      (fun x : ℝ ↦ (forwardGainPDFReal alpha beta a b c A0 h_a mu_s x : ℂ))
      (fun x : ℝ ↦ (alpha * mu_s ^ 2 : ℂ) *
        ((if 0 < x then x⁻¹ * (Complex.foxH 1 2 2 0 a₁ b₁ (channelContour a c mu_s)
          ((((A0 * h_a * beta)⁻¹ * x ^ (1 : ℝ) : ℝ) : ℂ))).re else 0 : ℝ) : ℂ) +
        ((1 - alpha) * mu_s ^ 2 / Real.Gamma a : ℂ) *
        ((if 0 < x then x⁻¹ * (Complex.foxH 1 2 2 0 a₂ b₂ (channelContour a c mu_s / c)
          ((((A0 * h_a * b) ^ (-c) * x ^ c : ℝ) : ℂ))).re else 0 : ℝ) : ℂ))
      (Ioi 0) := by
    intro x (hx : 0 < x)
    dsimp only
    rw [forwardGainPDFReal_of_pos h0 h1 hbeta ha hb hc hA hha hμ hx]
    simp only [ite_eq_left_iff.mpr fun h ↦ absurd hx h, Complex.meijerG_def]
    have ha1 : (A0 * h_a * beta)⁻¹ * x ^ (1 : ℝ) = x / (A0 * h_a * beta) := by
      rw [Real.rpow_one]; ring
    have ha2 : (A0 * h_a * b) ^ (-c) * x ^ c = (x / (A0 * h_a * b)) ^ c := by
      rw [Real.div_rpow hx.le (mul_pos (mul_pos hA hha) hb).le,
        Real.rpow_neg (mul_pos (mul_pos hA hha) hb).le]
      ring
    dsimp only [a₁, b₁, a₂, b₂]
    rw [ha1, ha2]
    push_cast; simp [div_eq_inv_mul]; ring
  have hval :
      (alpha * mu_s ^ 2 : ℂ) *
        ((1 : ℂ)⁻¹ * (((A0 * h_a * beta)⁻¹ : ℝ) : ℂ) ^ (-((s - 1) / (1 : ℂ))) *
          Complex.mellinBarnesKernel 1 2 2 0 a₁ b₁ (-((s - 1) / (1 : ℂ)))) +
      ((1 - alpha) * mu_s ^ 2 / Real.Gamma a : ℂ) *
        ((c : ℂ)⁻¹ * (((A0 * h_a * b) ^ (-c) : ℝ) : ℂ) ^ (-((s - 1) / (c : ℂ))) *
          Complex.mellinBarnesKernel 1 2 2 0 a₂ b₂ (-((s - 1) / (c : ℂ)))) =
      (h_a : ℂ) ^ (s - 1) *
        ((alpha : ℂ) * (beta : ℂ) ^ (s - 1) * Complex.Gamma s +
          (1 - (alpha : ℂ)) * (b : ℂ) ^ (s - 1) *
            Complex.Gamma ((a : ℂ) + (s - 1) / (c : ℂ)) / (Real.Gamma a : ℂ)) *
        ((mu_s ^ 2 : ℂ) / ((mu_s ^ 2 : ℂ) + s - 1) * (A0 : ℂ) ^ (s - 1)) := by
    have hk₁ : Complex.mellinBarnesKernel 1 2 2 0 a₁ b₁ (-((s - 1) / (1 : ℂ))) =
        Complex.Gamma s / ((mu_s ^ 2 : ℂ) + s - 1) := by
      have hker := kernel_one_two_two_zero_eval (nu := 1) (mu := mu_s ^ 2)
        (w := (s - 1) / (1 : ℂ)) (by rw [div_one, Complex.sub_re, Complex.one_re]; linarith)
      dsimp only [a₁, b₁]
      rw [hker, div_one, div_eq_inv_mul, mul_comm, Complex.ofReal_one]
      push_cast; ring_nf
    have hk₂ : Complex.mellinBarnesKernel 1 2 2 0 a₂ b₂ (-((s - 1) / (c : ℂ))) =
        Complex.Gamma ((a : ℂ) + (s - 1) / (c : ℂ)) *
          ((c : ℂ) / ((mu_s ^ 2 : ℂ) + s - 1)) := by
      have hker := kernel_one_two_two_zero_eval (nu := a) (mu := mu_s ^ 2 / c)
        (w := (s - 1) / (c : ℂ)) (by
          rw [Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]
          have : mu_s ^ 2 / c + (s.re - 1) / c = (mu_s ^ 2 + s.re - 1) / c := by
            field_simp [hc.ne']; ring
          rw [this]
          exact div_pos (by linarith) hc)
      have hdiv : ((mu_s ^ 2 / c : ℝ) : ℂ) + (s - 1) / (c : ℂ) =
          ((mu_s ^ 2 : ℂ) + s - 1) / (c : ℂ) := by
        have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
        push_cast; field_simp [hcC]; ring
      dsimp only [a₂, b₂] at hker ⊢
      rw [hker, hdiv, inv_div]
    have hbase₁ : (((A0 * h_a * beta)⁻¹ : ℝ) : ℂ) ^ (-((s - 1) / (1 : ℂ))) =
        (A0 : ℂ) ^ (s - 1) * (h_a : ℂ) ^ (s - 1) * (beta : ℂ) ^ (s - 1) := by
      have hpos_m : 0 < A0 * h_a * beta := mul_pos (mul_pos hA hha) hbeta
      have harg : ((A0 * h_a * beta : ℝ) : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hpos_m.le]; exact Real.pi_ne_zero.symm
      rw [div_one, Complex.ofReal_inv,
        Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h harg),
        ← Complex.cpow_neg, neg_neg, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (mul_pos hA hha).le hbeta.le,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hA.le hha.le]
    have hbase₂ : (((A0 * h_a * b) ^ (-c) : ℝ) : ℂ) ^ (-((s - 1) / (c : ℂ))) =
        (A0 : ℂ) ^ (s - 1) * (h_a : ℂ) ^ (s - 1) * (b : ℂ) ^ (s - 1) := by
      have hpos_m : 0 < A0 * h_a * b := mul_pos (mul_pos hA hha) hb
      have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
      rw [Complex.ofReal_rpow_cpow hpos_m (-c) (-((s - 1) / (c : ℂ)))]
      have hexp : ((-c : ℝ) : ℂ) * (-((s - 1) / (c : ℂ))) = s - 1 := by
        push_cast; field_simp [hcC]
      rw [hexp, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (mul_pos hA hha).le hb.le,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hA.le hha.le]
    rw [hk₁, hk₂, hbase₁, hbase₂]
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    have hgaC : (Real.Gamma a : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.Gamma_pos_of_pos ha).ne'
    have hden_ne : (mu_s : ℂ) ^ 2 + s - 1 ≠ 0 :=
      Complex.ne_zero_of_re_pos (by
        have heq : ((mu_s : ℂ) ^ 2 + s - 1).re = mu_s ^ 2 + s.re - 1 := by
          rw [← Complex.ofReal_pow, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
            Complex.one_re]
        linarith)
    field_simp [hcC, hgaC, hden_ne]
  refine ⟨hm_sum.1.congr_fun (fun x hx ↦ congrArg ((x : ℂ) ^ (s - 1) • ·) (hcongr hx).symm)
      measurableSet_Ioi, ?_⟩
  rw [← hval, ← hm_sum.2, mellin, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
    congrArg ((x : ℂ) ^ (s - 1) • ·) (hcongr hx)

private theorem forwardGainPDFReal_props_and_law
    {alpha beta a b c A0 h_a mu_s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) :
    (∀ x, 0 ≤ forwardGainPDFReal alpha beta a b c A0 h_a mu_s x) ∧
    Integrable (forwardGainPDFReal alpha beta a b c A0 h_a mu_s) volume ∧
    ((volume.withDensity
        (fun x ↦ ENNReal.ofReal (h_a⁻¹ * eggPDFReal alpha beta a b c (x / h_a)))).prod
      (volume.withDensity
        (fun y ↦ ENNReal.ofReal (pointingLossPDFReal A0 mu_s y)))).map
        (fun p : ℝ × ℝ ↦ p.1 * p.2) =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (forwardGainPDFReal alpha beta a b c A0 h_a mu_s x)) := by
  let f₁ : ℝ → ℝ := fun u ↦ h_a⁻¹ * eggPDFReal alpha beta a b c (u / h_a)
  have hf₁_meas : Measurable f₁ :=
    measurable_const.mul
      ((measurable_eggPDFReal alpha beta a b c).comp (measurable_id.div_const h_a))
  have hf₁_nn : ∀ x, 0 ≤ f₁ x :=
    fun x ↦ mul_nonneg (inv_nonneg.mpr hha.le) (eggPDFReal_nonneg alpha beta a b c _)
  have hf₁_supp : ∀ x ≤ 0, f₁ x = 0 := fun x hx ↦ by
    dsimp [f₁]; rw [eggPDFReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hha.le), mul_zero]
  have hf_int : Integrable (eggPDFReal alpha beta a b c) volume := by
    have : IsFiniteMeasure (eggMeasure alpha beta a b c) := inferInstance
    rw [eggMeasure_eq_withDensity,
      show eggPDF alpha beta a b c = fun x ↦ ENNReal.ofReal (eggPDFReal alpha beta a b c x) from
        funext (eggPDF_eq_ofReal alpha beta a b c)] at this
    exact TauCeti.Probability.integrable_of_eq_withDensity rfl
      (measurable_eggPDFReal alpha beta a b c).aemeasurable
      (ae_of_all _ (eggPDFReal_nonneg alpha beta a b c))
  have hf₁_int : Integrable f₁ volume := by
    have hmap := map_const_mul_withDensity_ofReal (measurable_eggPDFReal alpha beta a b c) hha
    have : IsFiniteMeasure (volume.withDensity
        (fun x ↦ ENNReal.ofReal (eggPDFReal alpha beta a b c x))) := by
      rw [← show eggPDF alpha beta a b c = fun x ↦ ENNReal.ofReal (eggPDFReal alpha beta a b c x)
        from funext (eggPDF_eq_ofReal alpha beta a b c), ← eggMeasure_eq_withDensity]
      infer_instance
    have : IsFiniteMeasure ((volume.withDensity
        (fun x ↦ ENNReal.ofReal (eggPDFReal alpha beta a b c x))).map (fun x ↦ h_a * x)) :=
      Measure.isFiniteMeasure_map _ _
    exact TauCeti.Probability.integrable_of_eq_withDensity hmap hf₁_meas.aemeasurable
      (ae_of_all _ hf₁_nn)
  have hh_m1 : HasMellin
      (fun x : ℝ ↦ (forwardGainPDFReal alpha beta a b c A0 h_a mu_s x : ℂ)) 1
      ((h_a : ℂ) ^ ((1 : ℂ) - 1) * _ * _) :=
    hasMellin_forwardGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ
      (by have : 0 < min 1 (min (mu_s ^ 2) (a * c)) :=
            lt_min one_pos (lt_min (sq_pos_of_pos hμ) (mul_pos ha hc))
          rw [Complex.one_re]; linarith)
  have heq : ∀ y : ℝ,
      mellin (fun x : ℝ ↦ (forwardGainPDFReal alpha beta a b c A0 h_a mu_s x : ℂ))
        (1 + (y : ℂ) * Complex.I) =
      mellin (fun x : ℝ ↦ (f₁ x : ℂ)) (1 + (y : ℂ) * Complex.I) *
        mellin (fun x : ℝ ↦ (pointingLossPDFReal A0 mu_s x : ℂ)) (1 + (y : ℂ) * Complex.I) := by
    intro y
    let s : ℂ := 1 + (y : ℂ) * Complex.I
    have hs_re : s.re = 1 := by simp [s]
    have hmin_pos : 0 < min 1 (min (mu_s ^ 2) (a * c)) :=
      lt_min one_pos (lt_min (sq_pos_of_pos hμ) (mul_pos ha hc))
    have hm_fg := (hasMellin_forwardGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ
      (by linarith)).2
    have hm_egg := (hasMellin_eggPDFReal h0 h1 hbeta ha hb hc
      (by linarith : (0 : ℝ) < s.re) (by rw [hs_re, sub_self, zero_div, add_zero]; exact ha)).2
    have hm_pt := (hasMellin_pointingLossPDFReal hA hμ
      (by linarith [sq_pos_of_pos hμ] : 1 - mu_s ^ 2 < s.re)).2
    have hm_f1 : mellin (fun x : ℝ ↦ (f₁ x : ℂ)) s =
        (h_a : ℂ) ^ (s - 1) * mellin (fun x : ℝ ↦ (eggPDFReal alpha beta a b c x : ℂ)) s := by
      have hm_div : mellin (fun u : ℝ ↦ (f₁ u : ℂ)) s =
          (h_a⁻¹ : ℂ) * mellin (fun u : ℝ ↦ (eggPDFReal alpha beta a b c (h_a⁻¹ * u) : ℂ)) s := by
        simp only [f₁, mellin, Complex.ofReal_mul, Complex.ofReal_inv, smul_eq_mul, div_eq_inv_mul]
        simp_rw [mul_left_comm _ (h_a⁻¹ : ℂ)]
        exact integral_const_mul _ _
      have hm_scale := mellin_comp_mul_left
        (fun x : ℝ ↦ (eggPDFReal alpha beta a b c x : ℂ)) s (inv_pos.mpr hha)
      simp only [smul_eq_mul, Complex.ofReal_inv] at hm_scale
      rw [hm_div, hm_scale]
      have hha0 : (h_a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hha.ne'
      have harg : (h_a : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hha.le]; exact Real.pi_ne_zero.symm
      have hcp : (h_a : ℂ)⁻¹ * (h_a : ℂ)⁻¹ ^ (-s) = (h_a : ℂ) ^ (s - 1) := by
        rw [Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h harg),
          ← Complex.cpow_neg, neg_neg, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hha0]
        congr 1; ring
      rw [← mul_assoc, hcp]
    rw [hm_fg, hm_f1, hm_egg, hm_pt]
  obtain ⟨hnn_Ioi, hint, hmap⟩ := map_mul_prod_withDensity_ofReal_eq_of_mellin_eq
    hf₁_meas (measurable_pointingLossPDFReal A0 mu_s)
    (measurable_forwardGainPDFReal alpha beta a b c A0 h_a mu_s)
    hf₁_nn (pointingLossPDFReal_nonneg A0 mu_s)
    hf₁_supp (fun _ hx ↦ pointingLossPDFReal_of_nonpos hx)
    (fun _ hx ↦ forwardGainPDFReal_of_nonpos hx)
    hf₁_int (integrable_pointingLossPDFReal hA hμ)
    (continuousOn_forwardGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ)
    hh_m1.1 heq
  refine ⟨fun x ↦ ?_, hint, hmap⟩
  by_cases hx : 0 < x
  · exact hnn_Ioi x hx
  · rw [forwardGainPDFReal_of_nonpos (not_lt.1 hx)]

/-- Everywhere nonnegativity of `forwardGainPDFReal`. -/
theorem forwardGainPDFReal_nonneg (alpha beta a b c A0 h_a mu_s x : ℝ) :
    0 ≤ forwardGainPDFReal alpha beta a b c A0 h_a mu_s x := by
  by_cases h : 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s
  · rcases h with ⟨h0, h1, hbeta, ha, hb, hc, hA, hha, hμ⟩
    exact (forwardGainPDFReal_props_and_law h0 h1 hbeta ha hb hc hA hha hμ).1 x
  · rw [forwardGainPDFReal_of_not_valid h]

@[simp]
theorem toReal_forwardGainPDF (alpha beta a b c A0 h_a mu_s x : ℝ) :
    (forwardGainPDF alpha beta a b c A0 h_a mu_s x).toReal =
      forwardGainPDFReal alpha beta a b c A0 h_a mu_s x :=
  ENNReal.toReal_ofReal (forwardGainPDFReal_nonneg alpha beta a b c A0 h_a mu_s x)

/-- Lebesgue integrability of `forwardGainPDFReal`. -/
theorem integrable_forwardGainPDFReal {alpha beta a b c A0 h_a mu_s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) :
    Integrable (forwardGainPDFReal alpha beta a b c A0 h_a mu_s) volume :=
  (forwardGainPDFReal_props_and_law h0 h1 hbeta ha hb hc hA hha hμ).2.1

/-- Total integral normalization `∫ x, forwardGainPDFReal ... x = 1`. -/
theorem integral_forwardGainPDFReal {alpha beta a b c A0 h_a mu_s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) :
    ∫ x, forwardGainPDFReal alpha beta a b c A0 h_a mu_s x = 1 := by
  have hmap := (forwardGainPDFReal_props_and_law h0 h1 hbeta ha hb hc hA hha hμ).2.2
  have hp_f1 : IsProbabilityMeasure
      (volume.withDensity
        (fun x ↦ ENNReal.ofReal (h_a⁻¹ * eggPDFReal alpha beta a b c (x / h_a)))) := by
    rw [← map_const_mul_withDensity_ofReal (measurable_eggPDFReal alpha beta a b c) hha]
    have : IsProbabilityMeasure
        (volume.withDensity (fun x ↦ ENNReal.ofReal (eggPDFReal alpha beta a b c x))) := by
      have hp_egg := isProbabilityMeasure_eggMeasure h0 h1 hbeta ha hb hc
      rw [eggMeasure_eq_withDensity,
        show eggPDF alpha beta a b c = fun x ↦ ENNReal.ofReal (eggPDFReal alpha beta a b c x) from
          funext (eggPDF_eq_ofReal alpha beta a b c)] at hp_egg
      exact hp_egg
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_const_mul h_a).aemeasurable).mpr this
  have hp_pt : IsProbabilityMeasure
      (volume.withDensity (fun y ↦ ENNReal.ofReal (pointingLossPDFReal A0 mu_s y))) := by
    refine ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← show pointingLossPDF A0 mu_s = fun y ↦ ENNReal.ofReal (pointingLossPDFReal A0 mu_s y)
          from funext (pointingLossPDF_eq_ofReal A0 mu_s)]
      exact lintegral_pointingLossPDF_eq_one hA hμ⟩
  have hp_prod : IsProbabilityMeasure
      (((volume.withDensity
          (fun x ↦ ENNReal.ofReal (h_a⁻¹ * eggPDFReal alpha beta a b c (x / h_a)))).prod
        (volume.withDensity (fun y ↦ ENNReal.ofReal (pointingLossPDFReal A0 mu_s y)))).map
          (fun p : ℝ × ℝ ↦ p.1 * p.2)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_mul.aemeasurable).mpr inferInstance
  rw [hmap] at hp_prod
  have huniv := hp_prod.measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_forwardGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ)
      (ae_of_all _ (forwardGainPDFReal_nonneg alpha beta a b c A0 h_a mu_s))] at huniv
  exact (ENNReal.ofReal_eq_one.1 huniv)

/-- For valid positive parameters, `forwardGainMeasure` is a probability measure. -/
theorem isProbabilityMeasure_forwardGainMeasure {alpha beta a b c A0 h_a mu_s : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) :
    IsProbabilityMeasure (forwardGainMeasure alpha beta a b c A0 h_a mu_s) := by
  refine ⟨?_⟩
  rw [forwardGainMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [forwardGainPDF_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_forwardGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ)
      (ae_of_all _ (forwardGainPDFReal_nonneg alpha beta a b c A0 h_a mu_s)),
    integral_forwardGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ, ENNReal.ofReal_one]

/-- Forward-link channel gain law: if `H_t` follows `eggMeasure` and `H_p` is independently
distributed according to `pointingLossMeasure` with `mu_s = omega_e / (2 * sigma_s)`, then
`h_1 = h_a * H_t * H_p` has law `forwardGainMeasure`. -/
theorem forwardGain_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_t H_p : Ω → ℝ} {alpha beta a b c A0 omega_e sigma_s h_a : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hω : 0 < omega_e) (hσ : 0 < sigma_s) (hha : 0 < h_a)
    (hHt : HasLaw H_t (eggMeasure alpha beta a b c) P)
    (hHp : HasLaw H_p (pointingLossMeasure A0 omega_e sigma_s) P)
    (hIndep : H_t ⟂ᵢ[P] H_p) :
    HasLaw (fun ω ↦ forwardGain h_a (H_t ω) (H_p ω))
      (forwardGainMeasure alpha beta a b c A0 h_a (omega_e / (2 * sigma_s))) P := by
  let mu_s : ℝ := omega_e / (2 * sigma_s)
  have hμ : 0 < mu_s := div_pos hω (mul_pos two_pos hσ)
  have hHt' : HasLaw H_t
      (volume.withDensity (fun x ↦ ENNReal.ofReal (eggPDFReal alpha beta a b c x))) P := by
    rw [eggMeasure_eq_withDensity,
      show eggPDF alpha beta a b c = fun x ↦ ENNReal.ofReal (eggPDFReal alpha beta a b c x) from
        funext (eggPDF_eq_ofReal alpha beta a b c)] at hHt
    exact hHt
  have hHp' : HasLaw H_p
      (volume.withDensity (fun y ↦ ENNReal.ofReal (pointingLossPDFReal A0 mu_s y))) P := by
    rw [pointingLossMeasure_eq_withDensity hA hω hσ,
      show pointingLossPDF A0 mu_s = fun y ↦ ENNReal.ofReal (pointingLossPDFReal A0 mu_s y) from
        funext (pointingLossPDF_eq_ofReal A0 mu_s)] at hHp
    exact hHp
  have h_egg_int : Integrable (eggPDFReal alpha beta a b c) volume := by
    have : IsFiniteMeasure (eggMeasure alpha beta a b c) := inferInstance
    rw [eggMeasure_eq_withDensity,
      show eggPDF alpha beta a b c = fun x ↦ ENNReal.ofReal (eggPDFReal alpha beta a b c x) from
        funext (eggPDF_eq_ofReal alpha beta a b c)] at this
    exact TauCeti.Probability.integrable_of_eq_withDensity rfl
      (measurable_eggPDFReal alpha beta a b c).aemeasurable
      (ae_of_all _ (eggPDFReal_nonneg alpha beta a b c))
  have hh_m1 : MellinConvergent
      (fun x : ℝ ↦ (forwardGainPDFReal alpha beta a b c A0 h_a mu_s x : ℂ)) 1 :=
    (hasMellin_forwardGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ
      (by have : 0 < min 1 (min (mu_s ^ 2) (a * c)) :=
            lt_min one_pos (lt_min (sq_pos_of_pos hμ) (mul_pos ha hc))
          rw [Complex.one_re]; linarith)).1
  have heq : ∀ y : ℝ,
      mellin (fun x : ℝ ↦ (forwardGainPDFReal alpha beta a b c A0 h_a mu_s x : ℂ))
        (1 + (y : ℂ) * Complex.I) =
      (h_a : ℂ) ^ ((y : ℂ) * Complex.I) *
        mellin (fun x : ℝ ↦ (eggPDFReal alpha beta a b c x : ℂ)) (1 + (y : ℂ) * Complex.I) *
        mellin (fun x : ℝ ↦ (pointingLossPDFReal A0 mu_s x : ℂ)) (1 + (y : ℂ) * Complex.I) := by
    intro y
    let s : ℂ := 1 + (y : ℂ) * Complex.I
    have hs_re : s.re = 1 := by simp [s]
    have hmin_pos : 0 < min 1 (min (mu_s ^ 2) (a * c)) :=
      lt_min one_pos (lt_min (sq_pos_of_pos hμ) (mul_pos ha hc))
    have hm_fg := (hasMellin_forwardGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ
      (by rw [hs_re]; linarith)).2
    have hm_egg := (hasMellin_eggPDFReal h0 h1 hbeta ha hb hc
      (by rw [hs_re]; exact zero_lt_one)
      (by rw [hs_re, sub_self, zero_div, add_zero]; exact ha)).2
    have hm_pt := (hasMellin_pointingLossPDFReal hA hμ
      (by rw [hs_re]; linarith [sq_pos_of_pos hμ])).2
    have hpow : s - 1 = (y : ℂ) * Complex.I := by simp [s]
    rw [hm_fg, hm_egg, hm_pt, hpow]
  have hlaw := hasLaw_const_mul_mul_withDensity_of_mellin_eq hha
    (measurable_eggPDFReal alpha beta a b c) (measurable_pointingLossPDFReal A0 mu_s)
    (measurable_forwardGainPDFReal alpha beta a b c A0 h_a mu_s)
    (eggPDFReal_nonneg alpha beta a b c) (pointingLossPDFReal_nonneg A0 mu_s)
    (fun _ hx ↦ eggPDFReal_of_nonpos hx) (fun _ hx ↦ pointingLossPDFReal_of_nonpos hx)
    (fun _ hx ↦ forwardGainPDFReal_of_nonpos hx)
    h_egg_int (integrable_pointingLossPDFReal hA hμ)
    (continuousOn_forwardGainPDFReal h0 h1 hbeta ha hb hc hA hha hμ)
    hh_m1 heq hHt' hHp' hIndep
  rw [forwardGainMeasure_def,
    show forwardGainPDF alpha beta a b c A0 h_a mu_s =
      fun x ↦ ENNReal.ofReal (forwardGainPDFReal alpha beta a b c A0 h_a mu_s x) from
      funext (forwardGainPDF_eq_ofReal alpha beta a b c A0 h_a mu_s)]
  simpa only [forwardGain_apply] using hlaw

/-- Forward-link channel gain `h_1 = h_a h_t h_p` admits a Lebesgue PDF under `P`. -/
theorem forwardGain_hasPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_t H_p : Ω → ℝ} {alpha beta a b c A0 omega_e sigma_s h_a : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hω : 0 < omega_e) (hσ : 0 < sigma_s) (hha : 0 < h_a)
    (hHt : HasLaw H_t (eggMeasure alpha beta a b c) P)
    (hHp : HasLaw H_p (pointingLossMeasure A0 omega_e sigma_s) P)
    (hIndep : H_t ⟂ᵢ[P] H_p) :
    HasPDF (fun ω ↦ forwardGain h_a (H_t ω) (H_p ω)) P volume :=
  hasPDF_of_hasLaw_withDensity_ofReal
    (measurable_forwardGainPDFReal alpha beta a b c A0 h_a (omega_e / (2 * sigma_s)))
    (forwardGain_hasLaw h0 h1 hbeta ha hb hc hA hω hσ hha hHt hHp hIndep)

/-- Lebesgue-a.e. PDF identification for `h_1 = h_a h_t h_p`. -/
theorem forwardGain_pdf_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_t H_p : Ω → ℝ} {alpha beta a b c A0 omega_e sigma_s h_a : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hω : 0 < omega_e) (hσ : 0 < sigma_s) (hha : 0 < h_a)
    (hHt : HasLaw H_t (eggMeasure alpha beta a b c) P)
    (hHp : HasLaw H_p (pointingLossMeasure A0 omega_e sigma_s) P)
    (hIndep : H_t ⟂ᵢ[P] H_p) :
    pdf (fun ω ↦ forwardGain h_a (H_t ω) (H_p ω)) P volume =ᵐ[volume]
      forwardGainPDF alpha beta a b c A0 h_a (omega_e / (2 * sigma_s)) :=
  pdf_eq_of_hasLaw_withDensity_ofReal
    (measurable_forwardGainPDFReal alpha beta a b c A0 h_a (omega_e / (2 * sigma_s)))
    (forwardGain_hasLaw h0 h1 hbeta ha hb hc hA hω hσ hha hHt hHp hIndep)

end ForwardLinkGain

end Papers.arxiv_2511_09680

end
