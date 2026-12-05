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
public import Papers.arxiv_2511_09680.SingleLinkChannel
public import Papers.arxiv_2511_09680.SystemModel

/-!
# Harvested Power Distribution and Average Harvested Power

Formalizes Corollary 1 (harvested DC power PDF `f_{P_s}`), the general Meijer-$G$ Mellin integral
identity (`eq:meijerG-mellin`), and Corollary 2 (closed-form average harvested power
`\mathbb{E}[P_s]`) of *SLIPT for Underwater IoT: System Modeling and Performance Analysis*
(`arXiv:2511.09680`).

## Main declarations

* `Papers.«arxiv-2511.09680».harvestedPowerPDFReal` and
  `Papers.«arxiv-2511.09680».harvestedPowerPDF`: Meijer-$G$ PDF of `P_s = (1 - \rho)\eta_r P_t h_1`
  with change-of-variables identification `harvestedPowerPDFReal_eq_inv_mul_forwardGainPDFReal` and
  probabilistic `HasLaw` / `HasPDF` results (`harvestedPower_hasLaw`, `harvestedPower_hasPDF`,
  `harvestedPower_pdf_ae_eq`).
* `Papers.«arxiv-2511.09680».meijerG_rpow_mellin_integral`: Mellin integral formula for scaled
  power-argument Meijer-$G$ functions.
* `Papers.«arxiv-2511.09680».integral_Ioi_mul_harvestedPowerPDFReal` and
  `Papers.«arxiv-2511.09680».integral_harvestedPower`: closed-form average harvested power
  `\mathbb{E}[P_s]`.

## Source correspondence

* `FSO_HAP_IRS.tex`: Corollary 1 (`\label{PDFPs}`), Corollary 2 (`\label{E_Ps}`,
  `\label{eq:meijerG-mellin}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_09680

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Harvested Power PDF (`PDFPs`) -/

section HarvestedPowerPDF

/-- Real-valued PDF `f_{P_s}(p)` of the instantaneous harvested DC power
`P_s = (1 - rho) * eta_r * P_t * h_1`. -/
def harvestedPowerPDFReal (alpha beta a b c A0 h_a mu_s rho eta_r P_t p : ℝ) : ℝ :=
  if 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ rho < 1 ∧ 0 < eta_r ∧ 0 < P_t ∧ 0 < p then
    let k := (1 - rho) * eta_r * P_t
    let κ₁ := channelContour a c mu_s
    let κ₂ := channelContour a c mu_s / c
    alpha * mu_s ^ 2 / p *
      (Complex.meijerG 1 2 2 0 ![((mu_s ^ 2 + 1 : ℝ) : ℂ)]
        ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ)] κ₁ ((p / (A0 * h_a * beta * k) : ℝ) : ℂ)).re +
    (1 - alpha) * mu_s ^ 2 / (Real.Gamma a * p) *
      (Complex.meijerG 1 2 2 0 ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
        ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)] κ₂
        (((p / (A0 * h_a * b * k)) ^ c : ℝ) : ℂ)).re
  else 0

/-- Extended nonnegative harvested-power density `f_{P_s}`. -/
def harvestedPowerPDF (alpha beta a b c A0 h_a mu_s rho eta_r P_t p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (harvestedPowerPDFReal alpha beta a b c A0 h_a mu_s rho eta_r P_t p)

theorem harvestedPowerPDFReal_def (alpha beta a b c A0 h_a mu_s rho eta_r P_t p : ℝ) :
    harvestedPowerPDFReal alpha beta a b c A0 h_a mu_s rho eta_r P_t p =
      if 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
          0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ rho < 1 ∧ 0 < eta_r ∧ 0 < P_t ∧ 0 < p then
        let k := (1 - rho) * eta_r * P_t
        let κ₁ := channelContour a c mu_s
        let κ₂ := channelContour a c mu_s / c
        alpha * mu_s ^ 2 / p *
          (Complex.meijerG 1 2 2 0 ![((mu_s ^ 2 + 1 : ℝ) : ℂ)]
            ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ)] κ₁ ((p / (A0 * h_a * beta * k) : ℝ) : ℂ)).re +
        (1 - alpha) * mu_s ^ 2 / (Real.Gamma a * p) *
          (Complex.meijerG 1 2 2 0 ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
            ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)] κ₂
            (((p / (A0 * h_a * b * k)) ^ c : ℝ) : ℂ)).re
      else 0 := by rfl

theorem harvestedPowerPDF_eq_ofReal (alpha beta a b c A0 h_a mu_s rho eta_r P_t p : ℝ) :
    harvestedPowerPDF alpha beta a b c A0 h_a mu_s rho eta_r P_t p =
      ENNReal.ofReal (harvestedPowerPDFReal alpha beta a b c A0 h_a mu_s rho eta_r P_t p) := by rfl

@[simp]
theorem harvestedPowerPDFReal_of_pos {alpha beta a b c A0 h_a mu_s rho eta_r P_t p : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s) (hρ : rho < 1)
    (hη : 0 < eta_r) (hP : 0 < P_t) (hp : 0 < p) :
    harvestedPowerPDFReal alpha beta a b c A0 h_a mu_s rho eta_r P_t p =
      alpha * mu_s ^ 2 / p *
        (Complex.meijerG 1 2 2 0 ![((mu_s ^ 2 + 1 : ℝ) : ℂ)]
          ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ)] (channelContour a c mu_s)
          ((p / (A0 * h_a * beta * ((1 - rho) * eta_r * P_t)) : ℝ) : ℂ)).re +
      (1 - alpha) * mu_s ^ 2 / (Real.Gamma a * p) *
        (Complex.meijerG 1 2 2 0 ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
          ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)] (channelContour a c mu_s / c)
          (((p / (A0 * h_a * b * ((1 - rho) * eta_r * P_t))) ^ c : ℝ) : ℂ)).re := by
  rw [harvestedPowerPDFReal_def]
  split_ifs with h
  · rfl
  · exact (h ⟨h0, h1, hbeta, ha, hb, hc, hA, hha, hμ, hρ, hη, hP, hp⟩).elim

@[simp]
theorem harvestedPowerPDFReal_of_nonpos {alpha beta a b c A0 h_a mu_s rho eta_r P_t p : ℝ}
    (hp : p ≤ 0) :
    harvestedPowerPDFReal alpha beta a b c A0 h_a mu_s rho eta_r P_t p = 0 := by
  rw [harvestedPowerPDFReal_def]
  split_ifs with h
  · exact ((not_lt.mpr hp) h.2.2.2.2.2.2.2.2.2.2.2.2).elim
  · rfl

@[simp]
theorem harvestedPowerPDFReal_of_not_valid {alpha beta a b c A0 h_a mu_s rho eta_r P_t : ℝ}
    (hinv : ¬ (0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ rho < 1 ∧ 0 < eta_r ∧ 0 < P_t)) (p : ℝ) :
    harvestedPowerPDFReal alpha beta a b c A0 h_a mu_s rho eta_r P_t p = 0 := by
  rw [harvestedPowerPDFReal_def]
  split_ifs with h
  · exact (hinv ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩).elim
  · rfl

/-- Change-of-variables identity `f_{P_s}(p) = k⁻¹ * f_{h_1}(p / k)` with
`k = (1 - rho) * eta_r * P_t`. -/
theorem harvestedPowerPDFReal_eq_inv_mul_forwardGainPDFReal
    {alpha beta a b c A0 h_a mu_s rho eta_r P_t : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hρ : rho < 1) (hη : 0 < eta_r) (hP : 0 < P_t) (p : ℝ) :
    harvestedPowerPDFReal alpha beta a b c A0 h_a mu_s rho eta_r P_t p =
      (harvestedPowerFactor rho eta_r P_t)⁻¹ *
        forwardGainPDFReal alpha beta a b c A0 h_a mu_s
          (p / harvestedPowerFactor rho eta_r P_t) := by
  rw [harvestedPowerFactor_apply]
  set k : ℝ := (1 - rho) * eta_r * P_t
  have hk : 0 < k := by
    dsimp only [k]; rw [← harvestedPowerFactor_apply]; exact harvestedPowerFactor_pos hρ hη hP
  by_cases hp : 0 < p
  · have hpk : 0 < p / k := div_pos hp hk
    rw [harvestedPowerPDFReal_of_pos h0 h1 hbeta ha hb hc hA hha hμ hρ hη hP hp,
      forwardGainPDFReal_of_pos h0 h1 hbeta ha hb hc hA hha hμ hpk]
    have h1_arg : p / k / (A0 * h_a * beta) = p / (A0 * h_a * beta * k) := by
      field_simp [hk.ne']
    have h2_arg : p / k / (A0 * h_a * b) = p / (A0 * h_a * b * k) := by
      field_simp [hk.ne']
    have h1_coeff : alpha * mu_s ^ 2 / p = k⁻¹ * (alpha * mu_s ^ 2 / (p / k)) := by
      field_simp [hk.ne', hp.ne']
    have h2_coeff : (1 - alpha) * mu_s ^ 2 / (Real.Gamma a * p) =
        k⁻¹ * ((1 - alpha) * mu_s ^ 2 / (Real.Gamma a * (p / k))) := by
      field_simp [hk.ne', hp.ne', (Real.Gamma_pos_of_pos ha).ne']
    rw [h1_arg, h2_arg, h1_coeff, h2_coeff]
    dsimp only [k]
    ring
  · have hpk : p / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 hp) hk.le
    rw [harvestedPowerPDFReal_of_nonpos (not_lt.1 hp),
      forwardGainPDFReal_of_nonpos hpk, mul_zero]

/-- Everywhere nonnegativity of `harvestedPowerPDFReal`. -/
theorem harvestedPowerPDFReal_nonneg (alpha beta a b c A0 h_a mu_s rho eta_r P_t p : ℝ) :
    0 ≤ harvestedPowerPDFReal alpha beta a b c A0 h_a mu_s rho eta_r P_t p := by
  by_cases h : 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ rho < 1 ∧ 0 < eta_r ∧ 0 < P_t
  · rcases h with ⟨h0, h1, hbeta, ha, hb, hc, hA, hha, hμ, hρ, hη, hP⟩
    rw [harvestedPowerPDFReal_eq_inv_mul_forwardGainPDFReal
      h0 h1 hbeta ha hb hc hA hha hμ hρ hη hP p]
    exact mul_nonneg (inv_nonneg.mpr (harvestedPowerFactor_pos hρ hη hP).le)
      (forwardGainPDFReal_nonneg _ _ _ _ _ _ _ _ _)
  · rw [harvestedPowerPDFReal_of_not_valid h]

@[fun_prop]
theorem measurable_harvestedPowerPDFReal (alpha beta a b c A0 h_a mu_s rho eta_r P_t : ℝ) :
    Measurable (harvestedPowerPDFReal alpha beta a b c A0 h_a mu_s rho eta_r P_t) := by
  by_cases h : 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      0 < A0 ∧ 0 < h_a ∧ 0 < mu_s ∧ rho < 1 ∧ 0 < eta_r ∧ 0 < P_t
  · rcases h with ⟨h0, h1, hbeta, ha, hb, hc, hA, hha, hμ, hρ, hη, hP⟩
    have heq : harvestedPowerPDFReal alpha beta a b c A0 h_a mu_s rho eta_r P_t =
        fun p : ℝ ↦ (harvestedPowerFactor rho eta_r P_t)⁻¹ *
          forwardGainPDFReal alpha beta a b c A0 h_a mu_s
            (p / harvestedPowerFactor rho eta_r P_t) :=
      funext (harvestedPowerPDFReal_eq_inv_mul_forwardGainPDFReal
        h0 h1 hbeta ha hb hc hA hha hμ hρ hη hP)
    rw [heq]
    exact measurable_const.mul ((measurable_forwardGainPDFReal _ _ _ _ _ _ _ _).comp
      (measurable_id.div_const _))
  · rw [show harvestedPowerPDFReal alpha beta a b c A0 h_a mu_s rho eta_r P_t = 0 from
      funext (harvestedPowerPDFReal_of_not_valid h)]
    exact measurable_const

@[fun_prop]
theorem measurable_harvestedPowerPDF (alpha beta a b c A0 h_a mu_s rho eta_r P_t : ℝ) :
    Measurable (harvestedPowerPDF alpha beta a b c A0 h_a mu_s rho eta_r P_t) :=
  (measurable_harvestedPowerPDFReal alpha beta a b c A0 h_a mu_s rho eta_r P_t).ennreal_ofReal

/-- Law of the instantaneous harvested DC power `P_s = (1 - rho) * eta_r * P_t * h_1`. -/
theorem harvestedPower_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_t H_p : Ω → ℝ} {alpha beta a b c A0 omega_e sigma_s h_a rho eta_r P_t : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hω : 0 < omega_e) (hσ : 0 < sigma_s) (hha : 0 < h_a)
    (hρ : rho < 1) (hη : 0 < eta_r) (hP : 0 < P_t)
    (hHt : HasLaw H_t (eggMeasure alpha beta a b c) P)
    (hHp : HasLaw H_p (pointingLossMeasure A0 omega_e sigma_s) P)
    (hIndep : H_t ⟂ᵢ[P] H_p) :
    HasLaw (fun ω ↦ harvestedPower rho eta_r P_t (forwardGain h_a (H_t ω) (H_p ω)))
      (volume.withDensity
        (harvestedPowerPDF alpha beta a b c A0 h_a (omega_e / (2 * sigma_s)) rho eta_r P_t)) P := by
  let mu_s : ℝ := omega_e / (2 * sigma_s)
  have hμ : 0 < mu_s := div_pos hω (mul_pos two_pos hσ)
  have hk : 0 < harvestedPowerFactor rho eta_r P_t := harvestedPowerFactor_pos hρ hη hP
  have hlaw_h1 := forwardGain_hasLaw h0 h1 hbeta ha hb hc hA hω hσ hha hHt hHp hIndep
  rw [forwardGainMeasure_def,
    show forwardGainPDF alpha beta a b c A0 h_a mu_s = fun x ↦
      ENNReal.ofReal (forwardGainPDFReal alpha beta a b c A0 h_a mu_s x) from
      funext (forwardGainPDF_eq_ofReal alpha beta a b c A0 h_a mu_s)] at hlaw_h1
  have hscaled := hasLaw_const_mul_withDensity
    (measurable_forwardGainPDFReal alpha beta a b c A0 h_a mu_s) hk hlaw_h1
  have heq : (fun u : ℝ ↦ ENNReal.ofReal ((harvestedPowerFactor rho eta_r P_t)⁻¹ *
      forwardGainPDFReal alpha beta a b c A0 h_a mu_s (u / harvestedPowerFactor rho eta_r P_t))) =
      harvestedPowerPDF alpha beta a b c A0 h_a mu_s rho eta_r P_t := by
    ext u
    rw [harvestedPowerPDF_eq_ofReal, harvestedPowerPDFReal_eq_inv_mul_forwardGainPDFReal
      h0 h1 hbeta ha hb hc hA hha hμ hρ hη hP u]
  rw [heq] at hscaled
  simpa only [harvestedPower_eq_factor_mul] using hscaled

/-- Harvested DC power `P_s` admits a Lebesgue PDF under `P`. -/
theorem harvestedPower_hasPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_t H_p : Ω → ℝ} {alpha beta a b c A0 omega_e sigma_s h_a rho eta_r P_t : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hω : 0 < omega_e) (hσ : 0 < sigma_s) (hha : 0 < h_a)
    (hρ : rho < 1) (hη : 0 < eta_r) (hP : 0 < P_t)
    (hHt : HasLaw H_t (eggMeasure alpha beta a b c) P)
    (hHp : HasLaw H_p (pointingLossMeasure A0 omega_e sigma_s) P)
    (hIndep : H_t ⟂ᵢ[P] H_p) :
    HasPDF (fun ω ↦ harvestedPower rho eta_r P_t (forwardGain h_a (H_t ω) (H_p ω))) P volume :=
  hasPDF_of_hasLaw_withDensity_ofReal
    (measurable_harvestedPowerPDFReal alpha beta a b c A0 h_a (omega_e / (2 * sigma_s))
      rho eta_r P_t)
    (harvestedPower_hasLaw h0 h1 hbeta ha hb hc hA hω hσ hha hρ hη hP hHt hHp hIndep)

/-- Lebesgue-a.e. PDF identification for `P_s`. -/
theorem harvestedPower_pdf_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_t H_p : Ω → ℝ} {alpha beta a b c A0 omega_e sigma_s h_a rho eta_r P_t : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hω : 0 < omega_e) (hσ : 0 < sigma_s) (hha : 0 < h_a)
    (hρ : rho < 1) (hη : 0 < eta_r) (hP : 0 < P_t)
    (hHt : HasLaw H_t (eggMeasure alpha beta a b c) P)
    (hHp : HasLaw H_p (pointingLossMeasure A0 omega_e sigma_s) P)
    (hIndep : H_t ⟂ᵢ[P] H_p) :
    pdf (fun ω ↦ harvestedPower rho eta_r P_t (forwardGain h_a (H_t ω) (H_p ω))) P volume =ᵐ[volume]
      harvestedPowerPDF alpha beta a b c A0 h_a (omega_e / (2 * sigma_s)) rho eta_r P_t :=
  pdf_eq_of_hasLaw_withDensity_ofReal
    (measurable_harvestedPowerPDFReal alpha beta a b c A0 h_a (omega_e / (2 * sigma_s))
      rho eta_r P_t)
    (harvestedPower_hasLaw h0 h1 hbeta ha hb hc hA hω hσ hha hρ hη hP hHt hHp hIndep)

end HarvestedPowerPDF

/-! ### 2. Meijer-$G$ Mellin Identity and Average Harvested Power (`E_Ps`) -/

section AverageHarvestedPower

/-- Mellin integral identity for a scaled power-argument Meijer-$G$ function: for `0 < beta`,
`0 < c`, and `(-s / c).re ∈ Ioo c₁ c₂` inside an open valid strip for `meijerG p q m n a b`,
$$\int_0^\infty x^{s-1} G_{p,q}^{m,n}\!\left(\beta x^c \,\middle|\, \substack{a_1,\dots,a_p \\
b_1,\dots,b_q}\right) dx = \frac{1}{c} \beta^{-s/c}
\frac{\prod_{j < m} \Gamma(b_j + s/c) \prod_{i < n} \Gamma(1 - a_i - s/c)}
{\prod_{j \ge m} \Gamma(1 - b_j - s/c) \prod_{i \ge n} \Gamma(a_i + s/c)}.$$ -/
theorem meijerG_rpow_mellin_integral {p q m n : ℕ}
    {a : Fin p → ℂ} {b : Fin q → ℂ} {c₁ c₂ κ beta c : ℝ} {s : ℂ}
    (hstrip : IsComplexFoxHOpenStrip p q m n (fun i ↦ (a i, 1)) (fun j ↦ (b j, 1)) c₁ c₂)
    (hκ : κ ∈ Ioo c₁ c₂) (hbeta : 0 < beta) (hc : 0 < c)
    (hs₀ : c₁ < (-s / (c : ℂ)).re) (hs₁ : (-s / (c : ℂ)).re < c₂) :
    (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) *
        Complex.meijerG p q m n a b κ ((beta * x ^ c : ℝ) : ℂ)) =
      (c : ℂ)⁻¹ * (beta : ℂ) ^ (-s / (c : ℂ)) *
        (((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ (j : ℕ) < m),
            Complex.Gamma (b j + s / (c : ℂ))) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ (i : ℕ) < n),
            Complex.Gamma (1 - a i - s / (c : ℂ)))) /
        ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ (j : ℕ)),
            Complex.Gamma (1 - b j - s / (c : ℂ))) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ n ≤ (i : ℕ)),
            Complex.Gamma (a i + s / (c : ℂ))))) := by
  simp_rw [Complex.meijerG_def]
  rw [integral_Ioi_rpow_mul_complexFoxH hstrip hκ hbeta hc hs₀ hs₁,
    Complex.mellinBarnesKernel_def]
  congr 3 <;>
    exact Finset.prod_congr rfl fun idx _ ↦ by
      simp only [Complex.ofReal_one, one_mul, mul_neg, neg_div, sub_eq_add_neg, neg_neg]

/-- Closed-form first moment `∫ p in Ioi 0, p * f_{P_s}(p) dp` computed directly from
`harvestedPowerPDFReal` via `meijerG_rpow_mellin_integral`. -/
theorem integral_Ioi_mul_harvestedPowerPDFReal
    {alpha beta a b c A0 h_a mu_s rho eta_r P_t : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hha : 0 < h_a) (hμ : 0 < mu_s)
    (hρ : rho < 1) (hη : 0 < eta_r) (hP : 0 < P_t) :
    (∫ p in Ioi (0 : ℝ), p * harvestedPowerPDFReal alpha beta a b c A0 h_a mu_s rho eta_r P_t p) =
      A0 * h_a * (1 - rho) * eta_r * P_t * mu_s ^ 2 / (1 + mu_s ^ 2) *
        (alpha * beta + (1 - alpha) * b * Real.Gamma (a + 1 / c) / Real.Gamma a) := by
  let k : ℝ := (1 - rho) * eta_r * P_t
  have hk : 0 < k := by
    dsimp [k]; rw [← harvestedPowerFactor_apply]; exact harvestedPowerFactor_pos hρ hη hP
  have hL₁ : (-2 : ℝ) < min 1 (mu_s ^ 2) := by
    linarith [lt_min one_pos (sq_pos_of_pos hμ)]
  have hL₂ : -(1 / c + 1) < min a (mu_s ^ 2 / c) := by
    have : 0 < min a (mu_s ^ 2 / c) := lt_min ha (div_pos (sq_pos_of_pos hμ) hc)
    have : 0 < 1 / c := one_div_pos.mpr hc
    linarith
  have hs₁_strip := isComplexFoxHOpenStrip_one_two_two_zero (nu := 1) (mu := mu_s ^ 2) hL₁
  have hs₂_strip := isComplexFoxHOpenStrip_one_two_two_zero (nu := a) (mu := mu_s ^ 2 / c) hL₂
  have hκ₁ : channelContour a c mu_s ∈ Ioo (-2 : ℝ) (min 1 (mu_s ^ 2)) :=
    ⟨by linarith [channelContour_pos ha hc hμ], channelContour_lt_min_one_sq ha hc hμ⟩
  have hκ₂ : channelContour a c mu_s / c ∈ Ioo (-(1 / c + 1)) (min a (mu_s ^ 2 / c)) :=
    ⟨by have := channelContour_div_pos ha hc hμ; have := one_div_pos.mpr hc; linarith,
      channelContour_div_lt_min ha hc hμ⟩
  let a₁ : Fin 1 → ℂ := ![((mu_s ^ 2 + 1 : ℝ) : ℂ)]
  let b₁ : Fin 2 → ℂ := ![(1 : ℂ), ((mu_s ^ 2 : ℝ) : ℂ)]
  let a₂ : Fin 1 → ℂ := ![((mu_s ^ 2 / c + 1 : ℝ) : ℂ)]
  let b₂ : Fin 2 → ℂ := ![((a : ℝ) : ℂ), ((mu_s ^ 2 / c : ℝ) : ℂ)]
  have hm₁ := hasMellin_ofReal_inv_mul_complexFoxH_rpow_re
    (a := fun i ↦ (a₁ i, 1)) (b := fun j ↦ (b₁ j, 1))
    (fun i ↦ by fin_cases i; exact Complex.ofReal_im _)
    (fun j ↦ by fin_cases j <;> exact Complex.ofReal_im _)
    hs₁_strip hκ₁ (inv_pos.mpr (mul_pos (mul_pos (mul_pos hA hha) hbeta) hk)) one_pos (s := 2)
    (by simp)
    (by
      simp only [Complex.ofReal_one, div_one, Complex.sub_re, Complex.re_ofNat, Complex.one_re]
      linarith [lt_min one_pos (sq_pos_of_pos hμ)])
  have hm₂ := hasMellin_ofReal_inv_mul_complexFoxH_rpow_re
    (a := fun i ↦ (a₂ i, 1)) (b := fun j ↦ (b₂ j, 1))
    (fun i ↦ by fin_cases i; exact Complex.ofReal_im _)
    (fun j ↦ by fin_cases j <;> exact Complex.ofReal_im _)
    hs₂_strip hκ₂ (Real.rpow_pos_of_pos (mul_pos (mul_pos (mul_pos hA hha) hb) hk) (-c)) hc
    (s := 2)
    (by
      rw [Complex.div_ofReal_re, Complex.sub_re, Complex.re_ofNat, Complex.one_re,
        show (2 : ℝ) - 1 = 1 by norm_num]
      linarith [one_div_pos.mpr hc])
    (by
      rw [Complex.div_ofReal_re, Complex.sub_re, Complex.re_ofNat, Complex.one_re,
        show (2 : ℝ) - 1 = 1 by norm_num]
      have h1 : 0 < 1 / c := one_div_pos.mpr hc
      have h2 : 0 < min a (mu_s ^ 2 / c) := lt_min ha (div_pos (sq_pos_of_pos hμ) hc)
      linarith)
  have hm1_int : IntegrableOn (fun p : ℝ ↦ (p : ℂ) ^ ((2 : ℂ) - 1) • ((if 0 < p then
      p⁻¹ * (Complex.foxH 1 2 2 0 (fun i ↦ (a₁ i, 1)) (fun j ↦ (b₁ j, 1)) (channelContour a c mu_s)
        ((((A0 * h_a * beta * k)⁻¹ * p ^ (1 : ℝ) : ℝ) : ℂ))).re else 0 : ℝ) : ℂ)) (Ioi 0) :=
    hm₁.1
  have hm2_int : IntegrableOn (fun p : ℝ ↦ (p : ℂ) ^ ((2 : ℂ) - 1) • ((if 0 < p then
      p⁻¹ * (Complex.foxH 1 2 2 0 (fun i ↦ (a₂ i, 1)) (fun j ↦ (b₂ j, 1))
        (channelContour a c mu_s / c)
        ((((A0 * h_a * b * k) ^ (-c) * p ^ c : ℝ) : ℂ))).re else 0 : ℝ) : ℂ)) (Ioi 0) :=
    hm₂.1
  have hint_c1 : IntegrableOn (fun p : ℝ ↦ (p : ℂ) ^ ((2 : ℂ) - 1) • ((if 0 < p then
      p⁻¹ * (Complex.meijerG 1 2 2 0 a₁ b₁ (channelContour a c mu_s)
        ((((A0 * h_a * beta * k)⁻¹ * p ^ (1 : ℝ) : ℝ) : ℂ))).re else 0 : ℝ) : ℂ)) (Ioi 0) := by
    simpa only [Complex.meijerG_def] using hm1_int
  have hint_c2 : IntegrableOn (fun p : ℝ ↦ (p : ℂ) ^ ((2 : ℂ) - 1) • ((if 0 < p then
      p⁻¹ * (Complex.meijerG 1 2 2 0 a₂ b₂ (channelContour a c mu_s / c)
        ((((A0 * h_a * b * k) ^ (-c) * p ^ c : ℝ) : ℂ))).re else 0 : ℝ) : ℂ)) (Ioi 0) := by
    simpa only [Complex.meijerG_def] using hm2_int
  have hint_r1 : IntegrableOn (fun p : ℝ ↦
      (Complex.meijerG 1 2 2 0 a₁ b₁ (channelContour a c mu_s)
        ((p / (A0 * h_a * beta * k) : ℝ) : ℂ)).re) (Ioi 0) := by
    have hre := Complex.reCLM.integrable_comp hint_c1
    refine IntegrableOn.congr_fun hre (fun p (hp : 0 < p) ↦ ?_) measurableSet_Ioi
    dsimp only [Complex.reCLM_apply]
    rw [show (2 : ℂ) - 1 = 1 by ring, Complex.cpow_one, smul_eq_mul,
      ite_eq_left_iff.mpr fun h ↦ absurd hp h, ← Complex.ofReal_mul, Complex.ofReal_re,
      mul_inv_cancel_left₀ hp.ne']
    have ha1 : (A0 * h_a * beta * k)⁻¹ * p ^ (1 : ℝ) = p / (A0 * h_a * beta * k) := by
      rw [Real.rpow_one]; ring
    rw [ha1]
  have hint_r2 : IntegrableOn (fun p : ℝ ↦
      (Complex.meijerG 1 2 2 0 a₂ b₂ (channelContour a c mu_s / c)
        (((p / (A0 * h_a * b * k)) ^ c : ℝ) : ℂ)).re) (Ioi 0) := by
    have hre := Complex.reCLM.integrable_comp hint_c2
    refine IntegrableOn.congr_fun hre (fun p (hp : 0 < p) ↦ ?_) measurableSet_Ioi
    dsimp only [Complex.reCLM_apply]
    rw [show (2 : ℂ) - 1 = 1 by ring, Complex.cpow_one, smul_eq_mul,
      ite_eq_left_iff.mpr fun h ↦ absurd hp h, ← Complex.ofReal_mul, Complex.ofReal_re,
      mul_inv_cancel_left₀ hp.ne']
    have ha2 : (A0 * h_a * b * k) ^ (-c) * p ^ c = (p / (A0 * h_a * b * k)) ^ c := by
      rw [Real.div_rpow hp.le (mul_pos (mul_pos (mul_pos hA hha) hb) hk).le,
        Real.rpow_neg (mul_pos (mul_pos (mul_pos hA hha) hb) hk).le]
      ring
    rw [ha2]
  have hmg1 : (∫ p in Ioi (0 : ℝ),
      (Complex.meijerG 1 2 2 0 a₁ b₁ (channelContour a c mu_s)
        ((p / (A0 * h_a * beta * k) : ℝ) : ℂ)).re) =
      A0 * h_a * beta * k / (1 + mu_s ^ 2) := by
    have hM := meijerG_rpow_mellin_integral (a := a₁) (b := b₁) hs₁_strip hκ₁
      (inv_pos.mpr (mul_pos (mul_pos (mul_pos hA hha) hbeta) hk)) one_pos (s := 1)
      (by simp)
      (by
        simp only [Complex.neg_re, Complex.ofReal_one, div_one, Complex.one_re]
        linarith [lt_min one_pos (sq_pos_of_pos hμ)])
    have hM_re := congrArg Complex.re hM
    have hcongr_lhs : EqOn
        (fun p : ℝ ↦ (p : ℂ) ^ ((1 : ℂ) - 1) * Complex.meijerG 1 2 2 0 a₁ b₁
          (channelContour a c mu_s) (((A0 * h_a * beta * k)⁻¹ * p ^ (1 : ℝ) : ℝ) : ℂ))
        (fun p : ℝ ↦ ((Complex.meijerG 1 2 2 0 a₁ b₁ (channelContour a c mu_s)
          ((p / (A0 * h_a * beta * k) : ℝ) : ℂ)).re : ℂ)) (Ioi 0) := by
      intro p (hp : 0 < p)
      dsimp only
      have ha1 : (A0 * h_a * beta * k)⁻¹ * p ^ (1 : ℝ) = p / (A0 * h_a * beta * k) := by
        rw [Real.rpow_one]; ring
      rw [sub_self, Complex.cpow_zero, one_mul, ha1,
        complexMeijerG_re_ofReal (fun i ↦ by fin_cases i; exact Complex.ofReal_im _)
          (fun j ↦ by fin_cases j <;> exact Complex.ofReal_im _) (channelContour a c mu_s)
          (div_pos hp (mul_pos (mul_pos (mul_pos hA hha) hbeta) hk))]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_lhs, Complex.integral_ofReal_set,
      Complex.ofReal_re] at hM_re
    simp only [Complex.ofReal_one] at hM_re
    rw [hM_re]
    have hker_simp :
        (1 : ℂ)⁻¹ * (((A0 * h_a * beta * k)⁻¹ : ℝ) : ℂ) ^ (-(1 : ℂ) / (1 : ℂ)) *
          (((∏ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ (j : ℕ) < 2),
              Complex.Gamma (b₁ j + 1 / (1 : ℂ))) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin 1 ↦ (i : ℕ) < 0),
              Complex.Gamma (1 - a₁ i - 1 / (1 : ℂ)))) /
          ((∏ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ 2 ≤ (j : ℕ)),
              Complex.Gamma (1 - b₁ j - 1 / (1 : ℂ))) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin 1 ↦ 0 ≤ (i : ℕ)),
              Complex.Gamma (a₁ i + 1 / (1 : ℂ))))) =
        ((A0 * h_a * beta * k / (1 + mu_s ^ 2) : ℝ) : ℂ) := by
      rw [show Finset.univ.filter (fun j : Fin 2 ↦ (j : ℕ) < 2) = Finset.univ by
          ext j; fin_cases j <;> simp,
        show Finset.univ.filter (fun i : Fin 1 ↦ (i : ℕ) < 0) = ∅ by ext i; fin_cases i; simp,
        show Finset.univ.filter (fun j : Fin 2 ↦ 2 ≤ (j : ℕ)) = ∅ by ext j; fin_cases j <;> simp,
        show Finset.univ.filter (fun i : Fin 1 ↦ 0 ≤ (i : ℕ)) = Finset.univ by
          ext i; fin_cases i; simp]
      simp only [Finset.prod_empty, Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, div_one, inv_one, one_mul, mul_one, a₁, b₁]
      have hden_pos : 0 < mu_s ^ 2 + 1 := by positivity
      have hG2 : Complex.Gamma (1 + (1 : ℂ)) = 1 := by
        rw [show (1 : ℂ) + 1 = 2 by norm_num, Complex.Gamma_ofNat_eq_factorial 1]
        simp
      have hG_rec : Complex.Gamma (((mu_s ^ 2 + 1 : ℝ) : ℂ) + 1) =
          (((mu_s ^ 2 + 1 : ℝ) : ℂ)) * Complex.Gamma ((mu_s ^ 2 + 1 : ℝ) : ℂ) :=
        Complex.Gamma_add_one _ (Complex.ofReal_ne_zero.2 hden_pos.ne')
      have hG_ne : Complex.Gamma ((mu_s ^ 2 + 1 : ℝ) : ℂ) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.ofReal_re]; exact hden_pos)
      have hbase : (((A0 * h_a * beta * k)⁻¹ : ℝ) : ℂ) ^ (-(1 : ℂ)) =
          ((A0 * h_a * beta * k : ℝ) : ℂ) := by
        rw [Complex.cpow_neg_one, Complex.ofReal_inv, inv_inv]
      rw [hbase, hG2, one_mul, show ((mu_s ^ 2 : ℝ) : ℂ) + 1 = ((mu_s ^ 2 + 1 : ℝ) : ℂ) by
          push_cast; rfl, hG_rec]
      rw [show ((mu_s ^ 2 + 1 : ℝ) : ℂ) = 1 + (mu_s : ℂ) ^ 2 by push_cast; ring] at hG_ne ⊢
      push_cast
      have hden_ne : (mu_s : ℂ) ^ 2 + 1 ≠ 0 := by
        rw [show (mu_s : ℂ) ^ 2 + 1 = ((mu_s ^ 2 + 1 : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_ne_zero.2 hden_pos.ne'
      field_simp [hG_ne, hden_ne]
    rw [hker_simp, Complex.ofReal_re]
  have hmg2 : (∫ p in Ioi (0 : ℝ),
      (Complex.meijerG 1 2 2 0 a₂ b₂ (channelContour a c mu_s / c)
        (((p / (A0 * h_a * b * k)) ^ c : ℝ) : ℂ)).re) =
      A0 * h_a * b * k * Real.Gamma (a + 1 / c) / (1 + mu_s ^ 2) := by
    have hM := meijerG_rpow_mellin_integral (a := a₂) (b := b₂) hs₂_strip hκ₂
      (Real.rpow_pos_of_pos (mul_pos (mul_pos (mul_pos hA hha) hb) hk) (-c)) hc (s := 1)
      (by rw [Complex.div_ofReal_re, Complex.neg_re, Complex.one_re, neg_div]; linarith)
      (by
        rw [Complex.div_ofReal_re, Complex.neg_re, Complex.one_re, neg_div]
        have h1 : 0 < 1 / c := one_div_pos.mpr hc
        have h2 : 0 < min a (mu_s ^ 2 / c) := lt_min ha (div_pos (sq_pos_of_pos hμ) hc)
        linarith)
    have hM_re := congrArg Complex.re hM
    have hcongr_lhs : EqOn
        (fun p : ℝ ↦ (p : ℂ) ^ ((1 : ℂ) - 1) * Complex.meijerG 1 2 2 0 a₂ b₂
          (channelContour a c mu_s / c)
          ((((A0 * h_a * b * k) ^ (-c) * p ^ c : ℝ) : ℂ)))
        (fun p : ℝ ↦ ((Complex.meijerG 1 2 2 0 a₂ b₂ (channelContour a c mu_s / c)
          (((p / (A0 * h_a * b * k)) ^ c : ℝ) : ℂ)).re : ℂ)) (Ioi 0) := by
      intro p (hp : 0 < p)
      dsimp only
      have ha2 : (A0 * h_a * b * k) ^ (-c) * p ^ c = (p / (A0 * h_a * b * k)) ^ c := by
        rw [Real.div_rpow hp.le (mul_pos (mul_pos (mul_pos hA hha) hb) hk).le,
          Real.rpow_neg (mul_pos (mul_pos (mul_pos hA hha) hb) hk).le]
        ring
      rw [sub_self, Complex.cpow_zero, one_mul, ha2,
        complexMeijerG_re_ofReal (fun i ↦ by fin_cases i; exact Complex.ofReal_im _)
          (fun j ↦ by fin_cases j <;> exact Complex.ofReal_im _) (channelContour a c mu_s / c)
          (Real.rpow_pos_of_pos (div_pos hp (mul_pos (mul_pos (mul_pos hA hha) hb) hk)) c)]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_lhs, Complex.integral_ofReal_set,
      Complex.ofReal_re] at hM_re
    rw [hM_re]
    have hker_simp :
        (c : ℂ)⁻¹ * (((A0 * h_a * b * k) ^ (-c) : ℝ) : ℂ) ^ (-(1 : ℂ) / (c : ℂ)) *
          (((∏ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ (j : ℕ) < 2),
              Complex.Gamma (b₂ j + 1 / (c : ℂ))) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin 1 ↦ (i : ℕ) < 0),
              Complex.Gamma (1 - a₂ i - 1 / (c : ℂ)))) /
          ((∏ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ 2 ≤ (j : ℕ)),
              Complex.Gamma (1 - b₂ j - 1 / (c : ℂ))) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin 1 ↦ 0 ≤ (i : ℕ)),
              Complex.Gamma (a₂ i + 1 / (c : ℂ))))) =
        ((A0 * h_a * b * k * Real.Gamma (a + 1 / c) / (1 + mu_s ^ 2) : ℝ) : ℂ) := by
      rw [show Finset.univ.filter (fun j : Fin 2 ↦ (j : ℕ) < 2) = Finset.univ by
          ext j; fin_cases j <;> simp,
        show Finset.univ.filter (fun i : Fin 1 ↦ (i : ℕ) < 0) = ∅ by ext i; fin_cases i; simp,
        show Finset.univ.filter (fun j : Fin 2 ↦ 2 ≤ (j : ℕ)) = ∅ by ext j; fin_cases j <;> simp,
        show Finset.univ.filter (fun i : Fin 1 ↦ 0 ≤ (i : ℕ)) = Finset.univ by
          ext i; fin_cases i; simp]
      simp only [Finset.prod_empty, Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, a₂, b₂]
      have hden_pos : 0 < mu_s ^ 2 / c + 1 / c := by positivity
      have hden_eq : mu_s ^ 2 / c + 1 / c = (1 + mu_s ^ 2) / c := by field_simp [hc.ne']; ring
      have harg_eq : ((mu_s ^ 2 / c + 1 : ℝ) : ℂ) + 1 / (c : ℂ) =
          (((mu_s ^ 2 / c + 1 / c : ℝ) : ℂ) + 1) := by push_cast; ring
      have hG_rec : Complex.Gamma (((mu_s ^ 2 / c + 1 : ℝ) : ℂ) + 1 / (c : ℂ)) =
          ((mu_s ^ 2 / c + 1 / c : ℝ) : ℂ) *
            Complex.Gamma ((mu_s ^ 2 / c + 1 / c : ℝ) : ℂ) := by
        rw [harg_eq]
        exact Complex.Gamma_add_one _ (Complex.ofReal_ne_zero.2 hden_pos.ne')
      have hG_ne : Complex.Gamma ((mu_s ^ 2 / c + 1 / c : ℝ) : ℂ) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.ofReal_re]; exact hden_pos)
      have hbase : (((A0 * h_a * b * k) ^ (-c) : ℝ) : ℂ) ^ (-(1 : ℂ) / (c : ℂ)) =
          ((A0 * h_a * b * k : ℝ) : ℂ) := by
        have hpos_m : 0 < A0 * h_a * b * k := mul_pos (mul_pos (mul_pos hA hha) hb) hk
        rw [Complex.ofReal_rpow_cpow hpos_m (-c) (-(1 : ℂ) / (c : ℂ))]
        have hexp : ((-c : ℝ) : ℂ) * (-(1 : ℂ) / (c : ℂ)) = 1 := by
          push_cast; field_simp [Complex.ofReal_ne_zero.2 hc.ne']
        rw [hexp, Complex.cpow_one]
      have hGa_eq : Complex.Gamma (((a : ℝ) : ℂ) + 1 / (c : ℂ)) = (Real.Gamma (a + 1 / c) : ℂ) := by
        rw [← Complex.Gamma_ofReal]; push_cast; rfl
      rw [hbase, hG_rec, hGa_eq, show ((mu_s ^ 2 / c : ℝ) : ℂ) + 1 / (c : ℂ) =
          ((mu_s ^ 2 / c + 1 / c : ℝ) : ℂ) by push_cast; rfl, hden_eq]
      rw [hden_eq] at hG_ne
      have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
      have hsum_ne : (1 + (mu_s : ℂ) ^ 2) ≠ 0 := by
        rw [show (1 + (mu_s : ℂ) ^ 2) = ((1 + mu_s ^ 2 : ℝ) : ℂ) by push_cast; ring]
        exact Complex.ofReal_ne_zero.2 (by positivity)
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_pow] at hG_ne ⊢
      field_simp [hcC, hG_ne, hsum_ne]
    rw [hker_simp, Complex.ofReal_re]
  have hcongr_real : EqOn
      (fun p : ℝ ↦ p * harvestedPowerPDFReal alpha beta a b c A0 h_a mu_s rho eta_r P_t p)
      (fun p : ℝ ↦ (alpha * mu_s ^ 2) *
          (Complex.meijerG 1 2 2 0 a₁ b₁ (channelContour a c mu_s)
            ((p / (A0 * h_a * beta * k) : ℝ) : ℂ)).re +
        ((1 - alpha) * mu_s ^ 2 / Real.Gamma a) *
          (Complex.meijerG 1 2 2 0 a₂ b₂ (channelContour a c mu_s / c)
            (((p / (A0 * h_a * b * k)) ^ c : ℝ) : ℂ)).re)
      (Ioi 0) := by
    intro p (hp : 0 < p)
    dsimp only
    rw [harvestedPowerPDFReal_of_pos h0 h1 hbeta ha hb hc hA hha hμ hρ hη hP hp]
    dsimp only [a₁, b₁, a₂, b₂]
    rw [show (1 - rho) * eta_r * P_t = k by rfl]
    field_simp [hp.ne', (Real.Gamma_pos_of_pos ha).ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_real,
    integral_add (hint_r1.const_mul _) (hint_r2.const_mul _),
    integral_const_mul, integral_const_mul, hmg1, hmg2]
  have h1m : 1 + mu_s ^ 2 ≠ 0 := by positivity
  have hga : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  dsimp only [k]
  field_simp [h1m, hga]

/-- Closed-form expectation `\mathbb{E}[P_s]` of the harvested DC power:
`A_0 h_a (1 - \rho) \eta_r P_t \frac{\mu_s^2}{1 + \mu_s^2}
[\alpha\beta + \frac{(1 - \alpha)b\,\Gamma(a + 1/c)}{\Gamma(a)}]`. -/
theorem integral_harvestedPower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {H_t H_p : Ω → ℝ} {alpha beta a b c A0 omega_e sigma_s h_a rho eta_r P_t : ℝ}
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hA : 0 < A0) (hω : 0 < omega_e) (hσ : 0 < sigma_s) (hha : 0 < h_a)
    (hρ : rho < 1) (hη : 0 < eta_r) (hP : 0 < P_t)
    (hHt : HasLaw H_t (eggMeasure alpha beta a b c) P)
    (hHp : HasLaw H_p (pointingLossMeasure A0 omega_e sigma_s) P)
    (hIndep : H_t ⟂ᵢ[P] H_p) :
    ∫ ω, harvestedPower rho eta_r P_t (forwardGain h_a (H_t ω) (H_p ω)) ∂P =
      A0 * h_a * (1 - rho) * eta_r * P_t * (omega_e / (2 * sigma_s)) ^ 2 /
        (1 + (omega_e / (2 * sigma_s)) ^ 2) *
        (alpha * beta + (1 - alpha) * b * Real.Gamma (a + 1 / c) / Real.Gamma a) := by
  let mu_s : ℝ := omega_e / (2 * sigma_s)
  have hμ : 0 < mu_s := div_pos hω (mul_pos two_pos hσ)
  have hlaw := harvestedPower_hasLaw h0 h1 hbeta ha hb hc hA hω hσ hha hρ hη hP hHt hHp hIndep
  rw [show volume.withDensity (harvestedPowerPDF alpha beta a b c A0 h_a mu_s rho eta_r P_t) =
      volume.withDensity (fun p ↦ ENNReal.ofReal
        (harvestedPowerPDFReal alpha beta a b c A0 h_a mu_s rho eta_r P_t p)) from rfl] at hlaw
  change ∫ ω, (id : ℝ → ℝ) (harvestedPower rho eta_r P_t (forwardGain h_a (H_t ω) (H_p ω))) ∂P = _
  rw [integral_comp_of_hasLaw_withDensity
      (measurable_harvestedPowerPDFReal alpha beta a b c A0 h_a mu_s rho eta_r P_t)
      (harvestedPowerPDFReal_nonneg alpha beta a b c A0 h_a mu_s rho eta_r P_t)
      (fun _ hx ↦ harvestedPowerPDFReal_of_nonpos hx)
      measurable_id.aestronglyMeasurable hlaw]
  simpa only [id_eq] using integral_Ioi_mul_harvestedPowerPDFReal
    h0 h1 hbeta ha hb hc hA hha hμ hρ hη hP

end AverageHarvestedPower

end Papers.arxiv_2511_09680

end
