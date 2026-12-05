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

public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.GeneralizedGamma.Basic
public import TauCeti.Probability.Distributions.GeneralizedGamma.PDF
public import TauCeti.Probability.Distributions.Mixture.Basic
public import PaperLib.Probability.Distributions.Rayleigh
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.GeneralizedGamma.Moments
import TauCeti.Probability.Density
import TauCeti.Probability.Cdf
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Underwater SLIPT System Model and Component Channel Distributions

Formalizes Section II (Signal, Power, and Channel Models) of
*SLIPT for Underwater IoT: System Modeling and Performance Analysis* (`arXiv:2511.09680`):

1. **Attenuation, pointing coupling, and SNR definitions**: `attenuationCoeff`,
   `attenuationLoss` (`h_a`), `apertureParam` (`v`), `maxCollectedPower` (`A_0`),
   `effectiveBeamRadius` (`omega_e`), `jitterSeverity` (`mu_s`), `harvestedPowerFactor`, and
   `avgReturnSNR` (`gamma_bar_u`), with positivity and bound lemmas.
2. **Mixture EGG turbulence/bubble fading distribution (`PDFht`, Eq. (8))**: `eggSimplex`,
   `eggMeasure`, `eggPDFReal`, and `eggPDF` built on `ProbabilityTheory.expMeasure` and
   `TauCeti.Probability.generalizedGammaMeasure` via `TauCeti.Probability.finiteMixtureMeasure`,
   with density identification, normalization, positivity, and exact real-power moments.
3. **Pointing error loss distribution (`PDFhp`, Eq. (11))**: `pointingLossMap`,
   `pointingLossMeasure` (pushforward of `ProbabilityTheory.rayleighMeasure`),
   `pointingLossPDFReal`, and `pointingLossPDF`, with closed-form CDF, Lebesgue density
   identification, support on `(0, A_0]`, and exact real-power moments.
4. **Non-vacuity witness**: joint satisfaction of all parameter, positivity, and probability-law
   hypotheses on the Table I / Table II / Table IV clear-ocean parameters.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_09680

open Convexity MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Attenuation, Pointing Coupling, and SNR Definitions (Section II.B & II.C) -/

section PhysicalParameters

variable {a_lam b_lam d_vs r_a omega_b sigma_s rho eta_t eta_r eta_s P_t sigma2_sq : ℝ}

/-- Total underwater optical attenuation coefficient `c(λ) = a(λ) + b(λ)`. -/
def attenuationCoeff (a_lam b_lam : ℝ) : ℝ := a_lam + b_lam

theorem attenuationCoeff_def :
    attenuationCoeff = fun a_lam b_lam : ℝ ↦ a_lam + b_lam := by rfl

@[simp]
theorem attenuationCoeff_apply (a_lam b_lam : ℝ) :
    attenuationCoeff a_lam b_lam = a_lam + b_lam := by rfl

theorem attenuationCoeff_nonneg (ha : 0 ≤ a_lam) (hb : 0 ≤ b_lam) :
    0 ≤ attenuationCoeff a_lam b_lam := by
  rw [attenuationCoeff_apply]; exact add_nonneg ha hb

/-- Beer–Lambert optical attenuation loss `h_a = exp(-c(λ) * d_vs)`. -/
def attenuationLoss (a_lam b_lam d_vs : ℝ) : ℝ :=
  Real.exp (-attenuationCoeff a_lam b_lam * d_vs)

theorem attenuationLoss_def :
    attenuationLoss =
      fun a_lam b_lam d_vs : ℝ ↦ Real.exp (-attenuationCoeff a_lam b_lam * d_vs) := by rfl

theorem attenuationLoss_apply (a_lam b_lam d_vs : ℝ) :
    attenuationLoss a_lam b_lam d_vs = Real.exp (-attenuationCoeff a_lam b_lam * d_vs) := by rfl

theorem attenuationLoss_pos (a_lam b_lam d_vs : ℝ) :
    0 < attenuationLoss a_lam b_lam d_vs := by
  rw [attenuationLoss_apply]; exact Real.exp_pos _

theorem attenuationLoss_le_one (ha : 0 ≤ a_lam) (hb : 0 ≤ b_lam) (hd : 0 ≤ d_vs) :
    attenuationLoss a_lam b_lam d_vs ≤ 1 := by
  rw [attenuationLoss_apply, Real.exp_le_one_iff, neg_mul, neg_nonpos]
  exact mul_nonneg (attenuationCoeff_nonneg ha hb) hd

/-- Circular-aperture ratio parameter `v = r_a * sqrt(π / 2) / omega_b`. -/
def apertureParam (r_a omega_b : ℝ) : ℝ := r_a * Real.sqrt (Real.pi / 2) / omega_b

theorem apertureParam_def :
    apertureParam = fun r_a omega_b : ℝ ↦ r_a * Real.sqrt (Real.pi / 2) / omega_b := by rfl

theorem apertureParam_apply (r_a omega_b : ℝ) :
    apertureParam r_a omega_b = r_a * Real.sqrt (Real.pi / 2) / omega_b := by rfl

theorem apertureParam_pos (hr : 0 < r_a) (hω : 0 < omega_b) :
    0 < apertureParam r_a omega_b := by
  rw [apertureParam_apply]
  exact div_pos (mul_pos hr (Real.sqrt_pos.mpr (half_pos Real.pi_pos))) hω

/-- Maximum collected power fraction `A_0 = erf(v)^2` under perfect alignment. -/
def maxCollectedPower (r_a omega_b : ℝ) : ℝ :=
  (TauCeti.Real.erf (apertureParam r_a omega_b)) ^ 2

theorem maxCollectedPower_def :
    maxCollectedPower =
      fun r_a omega_b : ℝ ↦ (TauCeti.Real.erf (apertureParam r_a omega_b)) ^ 2 := by rfl

theorem maxCollectedPower_apply (r_a omega_b : ℝ) :
    maxCollectedPower r_a omega_b = (TauCeti.Real.erf (apertureParam r_a omega_b)) ^ 2 := by rfl

theorem maxCollectedPower_pos (hr : 0 < r_a) (hω : 0 < omega_b) :
    0 < maxCollectedPower r_a omega_b := by
  rw [maxCollectedPower_apply]
  exact sq_pos_of_pos (TauCeti.Real.erf_pos (apertureParam_pos hr hω))

theorem maxCollectedPower_lt_one (r_a omega_b : ℝ) :
    maxCollectedPower r_a omega_b < 1 := by
  rw [maxCollectedPower_apply]
  have h := abs_lt.mp (TauCeti.Real.abs_erf_lt_one (apertureParam r_a omega_b))
  nlinarith

/-- Effective beam radius `omega_e` at the receiver plane. -/
def effectiveBeamRadius (r_a omega_b : ℝ) : ℝ :=
  omega_b * Real.sqrt (Real.sqrt Real.pi * TauCeti.Real.erf (apertureParam r_a omega_b) /
    (2 * apertureParam r_a omega_b * Real.exp (-(apertureParam r_a omega_b) ^ 2)))

theorem effectiveBeamRadius_def :
    effectiveBeamRadius = fun r_a omega_b : ℝ ↦
      omega_b * Real.sqrt (Real.sqrt Real.pi * TauCeti.Real.erf (apertureParam r_a omega_b) /
        (2 * apertureParam r_a omega_b * Real.exp (-(apertureParam r_a omega_b) ^ 2))) := by rfl

theorem effectiveBeamRadius_apply (r_a omega_b : ℝ) :
    effectiveBeamRadius r_a omega_b =
      omega_b * Real.sqrt (Real.sqrt Real.pi * TauCeti.Real.erf (apertureParam r_a omega_b) /
        (2 * apertureParam r_a omega_b * Real.exp (-(apertureParam r_a omega_b) ^ 2))) := by rfl

theorem effectiveBeamRadius_pos (hr : 0 < r_a) (hω : 0 < omega_b) :
    0 < effectiveBeamRadius r_a omega_b := by
  rw [effectiveBeamRadius_apply]
  have hv : 0 < apertureParam r_a omega_b := apertureParam_pos hr hω
  have hnum : 0 < Real.sqrt Real.pi * TauCeti.Real.erf (apertureParam r_a omega_b) :=
    mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (TauCeti.Real.erf_pos hv)
  have hden : 0 < 2 * apertureParam r_a omega_b * Real.exp (-(apertureParam r_a omega_b) ^ 2) :=
    mul_pos (mul_pos two_pos hv) (Real.exp_pos _)
  exact mul_pos hω (Real.sqrt_pos.mpr (div_pos hnum hden))

/-- Pointing error jitter severity ratio `mu_s = omega_e / (2 * sigma_s)`. -/
def jitterSeverity (r_a omega_b sigma_s : ℝ) : ℝ :=
  effectiveBeamRadius r_a omega_b / (2 * sigma_s)

theorem jitterSeverity_def :
    jitterSeverity =
      fun r_a omega_b sigma_s : ℝ ↦ effectiveBeamRadius r_a omega_b / (2 * sigma_s) := by rfl

theorem jitterSeverity_apply (r_a omega_b sigma_s : ℝ) :
    jitterSeverity r_a omega_b sigma_s = effectiveBeamRadius r_a omega_b / (2 * sigma_s) := by
  rfl

theorem jitterSeverity_pos (hr : 0 < r_a) (hω : 0 < omega_b) (hσ : 0 < sigma_s) :
    0 < jitterSeverity r_a omega_b sigma_s := by
  rw [jitterSeverity_apply]
  exact div_pos (effectiveBeamRadius_pos hr hω) (mul_pos two_pos hσ)

/-- Harvested power proportionality constant `(1 - rho) * eta_r * P_t`. -/
def harvestedPowerFactor (rho eta_r P_t : ℝ) : ℝ := (1 - rho) * eta_r * P_t

theorem harvestedPowerFactor_def :
    harvestedPowerFactor = fun rho eta_r P_t : ℝ ↦ (1 - rho) * eta_r * P_t := by rfl

@[simp]
theorem harvestedPowerFactor_apply (rho eta_r P_t : ℝ) :
    harvestedPowerFactor rho eta_r P_t = (1 - rho) * eta_r * P_t := by rfl

theorem harvestedPowerFactor_pos (hρ : rho < 1) (hη : 0 < eta_r) (hP : 0 < P_t) :
    0 < harvestedPowerFactor rho eta_r P_t := by
  rw [harvestedPowerFactor_apply]
  exact mul_pos (mul_pos (sub_pos.mpr hρ) hη) hP

/-- Average return-link SNR scale `(1 - rho) * eta_t * eta_r * eta_s * P_t / sigma2_sq`. -/
def avgReturnSNR (rho eta_t eta_r eta_s P_t sigma2_sq : ℝ) : ℝ :=
  (1 - rho) * eta_t * eta_r * eta_s * P_t / sigma2_sq

theorem avgReturnSNR_def :
    avgReturnSNR = fun rho eta_t eta_r eta_s P_t sigma2_sq : ℝ ↦
      (1 - rho) * eta_t * eta_r * eta_s * P_t / sigma2_sq := by rfl

@[simp]
theorem avgReturnSNR_apply (rho eta_t eta_r eta_s P_t sigma2_sq : ℝ) :
    avgReturnSNR rho eta_t eta_r eta_s P_t sigma2_sq =
      (1 - rho) * eta_t * eta_r * eta_s * P_t / sigma2_sq := by rfl

theorem avgReturnSNR_pos (hρ : rho < 1) (ht : 0 < eta_t) (hr : 0 < eta_r)
    (hs : 0 < eta_s) (hP : 0 < P_t) (hσ : 0 < sigma2_sq) :
    0 < avgReturnSNR rho eta_t eta_r eta_s P_t sigma2_sq := by
  rw [avgReturnSNR_apply]
  exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr hρ) ht) hr) hs) hP) hσ

end PhysicalParameters

/-! ### 2. Mixture EGG Distribution (`PDFht`, Eq. (8)) -/

section MixtureEGG

variable {alpha beta a b c x q : ℝ}

/-- Two-component mixture weights `(alpha, 1 - alpha)` on `Fin 2`. -/
def eggSimplex (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    StdSimplex NNReal (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm
    ![(⟨alpha, h0⟩ : ℝ≥0), (⟨1 - alpha, sub_nonneg.mpr h1⟩ : ℝ≥0)]
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two, ← NNReal.coe_inj,
      NNReal.coe_add, NNReal.coe_one]
    change ((Finsupp.equivFunOnFinite.symm
      ![(⟨alpha, h0⟩ : ℝ≥0), (⟨1 - alpha, sub_nonneg.mpr h1⟩ : ℝ≥0)] 0 : ℝ≥0) : ℝ) +
      ((Finsupp.equivFunOnFinite.symm
      ![(⟨alpha, h0⟩ : ℝ≥0), (⟨1 - alpha, sub_nonneg.mpr h1⟩ : ℝ≥0)] 1 : ℝ≥0) : ℝ) = 1
    simp

@[simp]
theorem eggSimplex_weights_zero (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    ((eggSimplex alpha h0 h1).weights 0 : ℝ) = alpha := by
  change ((Finsupp.equivFunOnFinite.symm
    ![(⟨alpha, h0⟩ : ℝ≥0), (⟨1 - alpha, sub_nonneg.mpr h1⟩ : ℝ≥0)] 0 : ℝ≥0) : ℝ) = alpha
  simp

@[simp]
theorem eggSimplex_weights_one (alpha : ℝ) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) :
    ((eggSimplex alpha h0 h1).weights 1 : ℝ) = 1 - alpha := by
  change ((Finsupp.equivFunOnFinite.symm
    ![(⟨alpha, h0⟩ : ℝ≥0), (⟨1 - alpha, sub_nonneg.mpr h1⟩ : ℝ≥0)] 1 : ℝ≥0) : ℝ) = 1 - alpha
  simp

/-- Mixture Exponential-Generalized Gamma (EGG) Borel law on `ℝ` (`0` outside valid domain). -/
def eggMeasure (alpha beta a b c : ℝ) : Measure ℝ :=
  if h : 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c then
    TauCeti.Probability.finiteMixtureMeasure (eggSimplex alpha h.1 h.2.1)
      ![expMeasure beta⁻¹, TauCeti.Probability.generalizedGammaMeasure a c b]
  else 0

theorem eggMeasure_def (alpha beta a b c : ℝ) :
    eggMeasure alpha beta a b c =
      if h : 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c then
        TauCeti.Probability.finiteMixtureMeasure (eggSimplex alpha h.1 h.2.1)
          ![expMeasure beta⁻¹, TauCeti.Probability.generalizedGammaMeasure a c b]
      else 0 := by rfl

theorem eggMeasure_of_valid (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    eggMeasure alpha beta a b c =
      TauCeti.Probability.finiteMixtureMeasure (eggSimplex alpha h0 h1)
        ![expMeasure beta⁻¹, TauCeti.Probability.generalizedGammaMeasure a c b] := by
  rw [eggMeasure_def]
  split_ifs with hp
  · rfl
  · exact (hp ⟨h0, h1, hbeta, ha, hb, hc⟩).elim

@[simp]
theorem eggMeasure_of_not_valid
    (h : ¬ (0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c)) :
    eggMeasure alpha beta a b c = 0 := by
  rw [eggMeasure_def, dite_eq_right_iff.mpr fun hp ↦ absurd hp h]

/-- Real-valued mixture EGG probability density function (Eq. (8)). -/
def eggPDFReal (alpha beta a b c x : ℝ) : ℝ :=
  if 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < x then
    alpha / beta * Real.exp (-x / beta) +
      (1 - alpha) * c * x ^ (a * c - 1) / (b ^ (a * c) * Real.Gamma a) *
        Real.exp (-(x / b) ^ c)
  else 0

/-- Extended nonnegative mixture EGG density. -/
def eggPDF (alpha beta a b c x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (eggPDFReal alpha beta a b c x)

theorem eggPDFReal_def (alpha beta a b c x : ℝ) :
    eggPDFReal alpha beta a b c x =
      if 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < x then
        alpha / beta * Real.exp (-x / beta) +
          (1 - alpha) * c * x ^ (a * c - 1) / (b ^ (a * c) * Real.Gamma a) *
            Real.exp (-(x / b) ^ c)
      else 0 := by rfl

theorem eggPDF_eq_ofReal (alpha beta a b c x : ℝ) :
    eggPDF alpha beta a b c x = ENNReal.ofReal (eggPDFReal alpha beta a b c x) := by rfl

@[simp]
theorem eggPDFReal_of_pos (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) :
    eggPDFReal alpha beta a b c x =
      alpha / beta * Real.exp (-x / beta) +
        (1 - alpha) * c * x ^ (a * c - 1) / (b ^ (a * c) * Real.Gamma a) *
          Real.exp (-(x / b) ^ c) := by
  rw [eggPDFReal_def]
  split_ifs with hp
  · rfl
  · exact (hp ⟨h0, h1, hbeta, ha, hb, hc, hx⟩).elim

@[simp]
theorem eggPDFReal_of_not_valid
    (h : ¬ (0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c)) (x : ℝ) :
    eggPDFReal alpha beta a b c x = 0 := by
  rw [eggPDFReal_def]
  split_ifs with hx
  · exact (h ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1⟩).elim
  · rfl

@[simp]
theorem eggPDFReal_of_nonpos (hx : x ≤ 0) : eggPDFReal alpha beta a b c x = 0 := by
  rw [eggPDFReal_def]
  split_ifs with h
  · exact ((not_lt.mpr hx) h.2.2.2.2.2.2).elim
  · rfl

@[simp]
theorem eggPDF_of_pos (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) :
    eggPDF alpha beta a b c x = ENNReal.ofReal
      (alpha / beta * Real.exp (-x / beta) +
        (1 - alpha) * c * x ^ (a * c - 1) / (b ^ (a * c) * Real.Gamma a) *
          Real.exp (-(x / b) ^ c)) := by
  rw [eggPDF_eq_ofReal, eggPDFReal_of_pos h0 h1 hbeta ha hb hc hx]

@[simp]
theorem eggPDF_of_not_valid
    (h : ¬ (0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c)) (x : ℝ) :
    eggPDF alpha beta a b c x = 0 := by
  simp [eggPDF_eq_ofReal, eggPDFReal_of_not_valid h]

@[simp]
theorem eggPDF_of_nonpos (hx : x ≤ 0) : eggPDF alpha beta a b c x = 0 := by
  simp [eggPDF_eq_ofReal, eggPDFReal_of_nonpos hx]

theorem eggPDFReal_nonneg (alpha beta a b c x : ℝ) :
    0 ≤ eggPDFReal alpha beta a b c x := by
  rw [eggPDFReal_def]
  split_ifs with h
  · rcases h with ⟨h0, h1, hbeta, ha, hb, hc, hx⟩
    have hgamma : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
    have h1a : 0 ≤ 1 - alpha := sub_nonneg.mpr h1
    positivity
  · exact le_rfl

@[simp]
theorem toReal_eggPDF (alpha beta a b c x : ℝ) :
    (eggPDF alpha beta a b c x).toReal = eggPDFReal alpha beta a b c x :=
  ENNReal.toReal_ofReal (eggPDFReal_nonneg alpha beta a b c x)

@[fun_prop]
theorem measurable_eggPDFReal (alpha beta a b c : ℝ) :
    Measurable (eggPDFReal alpha beta a b c) := by
  have hdef : eggPDFReal alpha beta a b c = fun x ↦
      if 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < x then
        alpha / beta * Real.exp (-x / beta) +
          (1 - alpha) * c * x ^ (a * c - 1) / (b ^ (a * c) * Real.Gamma a) *
            Real.exp (-(x / b) ^ c)
      else 0 := funext (eggPDFReal_def alpha beta a b c)
  rw [hdef]
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

@[fun_prop]
theorem measurable_eggPDF (alpha beta a b c : ℝ) : Measurable (eggPDF alpha beta a b c) :=
  (measurable_eggPDFReal alpha beta a b c).ennreal_ofReal

private theorem exponentialPDFReal_eq_ite (r x : ℝ) (hr : 0 < r) :
    exponentialPDFReal r x = if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
  have h1 : (exponentialPDF r x).toReal = exponentialPDFReal r x :=
    ENNReal.toReal_ofReal (exponentialPDFReal_nonneg hr x)
  rw [← h1, exponentialPDF_eq, ENNReal.toReal_ofReal]
  split_ifs <;> positivity

/-- Pointwise mixture identity for `eggPDFReal` on `0 < x`. -/
theorem eggPDFReal_eq_mixture (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) :
    eggPDFReal alpha beta a b c x =
      alpha * exponentialPDFReal beta⁻¹ x +
        (1 - alpha) * TauCeti.Probability.generalizedGammaPDFReal a c b x := by
  have hpow : b ^ (a * c) = b * b ^ (a * c - 1) := by
    calc
      b ^ (a * c) = b ^ (1 + (a * c - 1)) := by ring_nf
      _ = b ^ (1 : ℝ) * b ^ (a * c - 1) := Real.rpow_add hb 1 (a * c - 1)
      _ = b * b ^ (a * c - 1) := by rw [Real.rpow_one]
  have hdiv2 : (x / b) ^ (a * c - 1) = x ^ (a * c - 1) / b ^ (a * c - 1) :=
    Real.div_rpow hx.le hb.le (a * c - 1)
  rw [eggPDFReal_of_pos h0 h1 hbeta ha hb hc hx,
    TauCeti.Probability.generalizedGammaPDFReal_of_pos ha hc.ne' hb hx,
    exponentialPDFReal_eq_ite beta⁻¹ x (inv_pos.mpr hbeta),
    ite_eq_left_iff.mpr (fun h ↦ (h hx.le).elim), abs_of_pos hc, hpow, hdiv2]
  have hbpow : b ^ (a * c - 1) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hga : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hexp1 : -(beta⁻¹ * x) = -x / beta := by ring
  rw [hexp1]
  field_simp [hbeta.ne', hb.ne', hbpow, hga]

/-- Pointwise mixture identity for `eggPDFReal` away from `0`. -/
theorem eggPDFReal_eq_mixture_of_ne_zero (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : x ≠ 0) :
    eggPDFReal alpha beta a b c x =
      alpha * exponentialPDFReal beta⁻¹ x +
        (1 - alpha) * TauCeti.Probability.generalizedGammaPDFReal a c b x := by
  rcases hx.lt_or_gt with hxneg | hxpos
  · rw [eggPDFReal_of_nonpos hxneg.le,
      TauCeti.Probability.generalizedGammaPDFReal_of_nonpos hxneg.le,
      exponentialPDFReal_eq_ite beta⁻¹ x (inv_pos.mpr hbeta),
      ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hxneg h).elim)]
    ring
  · exact eggPDFReal_eq_mixture h0 h1 hbeta ha hb hc hxpos

/-- Lebesgue-a.e. mixture identity for `eggPDFReal`. -/
theorem eggPDFReal_eq_mixture_ae (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    eggPDFReal alpha beta a b c =ᵐ[volume] fun x ↦
      alpha * exponentialPDFReal beta⁻¹ x +
        (1 - alpha) * TauCeti.Probability.generalizedGammaPDFReal a c b x := by
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hae] with x hx
  exact eggPDFReal_eq_mixture_of_ne_zero h0 h1 hbeta ha hb hc hx

/-- On valid parameters, `eggMeasure` is a probability measure. -/
theorem isProbabilityMeasure_eggMeasure (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1) (hbeta : 0 < beta)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsProbabilityMeasure (eggMeasure alpha beta a b c) := by
  rw [eggMeasure_of_valid h0 h1 hbeta ha hb hc]
  let _ : ∀ i : Fin 2, IsProbabilityMeasure
      (![expMeasure beta⁻¹, TauCeti.Probability.generalizedGammaMeasure a c b] i) := by
    intro i
    fin_cases i
    · exact isProbabilityMeasure_expMeasure (inv_pos.mpr hbeta)
    · exact TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure ha hc.ne' hb
  infer_instance

@[simp]
theorem isProbabilityMeasure_eggMeasure_iff :
    IsProbabilityMeasure (eggMeasure alpha beta a b c) ↔
      0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c := by
  refine ⟨fun hp ↦ ?_, fun h ↦
    isProbabilityMeasure_eggMeasure h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2⟩
  by_contra hnv
  have hne := hp.ne_zero
  exact hne (eggMeasure_of_not_valid hnv)

instance instIsFiniteMeasureEggMeasure (alpha beta a b c : ℝ) :
    IsFiniteMeasure (eggMeasure alpha beta a b c) := by
  by_cases h : 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c
  · let _ := isProbabilityMeasure_eggMeasure h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
    infer_instance
  · rw [eggMeasure_of_not_valid h]
    infer_instance

/-- Unconditional density representation `eggMeasure = volume.withDensity (eggPDF ...)`. -/
theorem eggMeasure_eq_withDensity (alpha beta a b c : ℝ) :
    eggMeasure alpha beta a b c = volume.withDensity (eggPDF alpha beta a b c) := by
  by_cases h : 0 ≤ alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < a ∧ 0 < b ∧ 0 < c
  swap
  · have hz : eggPDF alpha beta a b c = 0 := funext fun y ↦ eggPDF_of_not_valid h y
    rw [eggMeasure_of_not_valid h, hz, withDensity_zero]
  rcases h with ⟨h0, h1, hbeta, ha, hb, hc⟩
  have h1a : 0 ≤ 1 - alpha := sub_nonneg.mpr h1
  rw [eggMeasure_of_valid h0 h1 hbeta ha hb hc,
    TauCeti.Probability.finiteMixtureMeasure_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hw0 : ((eggSimplex alpha h0 h1).weights 0 : ℝ≥0∞) = ENNReal.ofReal alpha := by
    rw [ENNReal.ofReal_eq_coe_nnreal h0, ENNReal.coe_inj, ← NNReal.coe_inj,
      eggSimplex_weights_zero]
    rfl
  have hw1 : ((eggSimplex alpha h0 h1).weights 1 : ℝ≥0∞) = ENNReal.ofReal (1 - alpha) := by
    rw [ENNReal.ofReal_eq_coe_nnreal h1a, ENNReal.coe_inj, ← NNReal.coe_inj,
      eggSimplex_weights_one]
    rfl
  rw [hw0, hw1, TauCeti.Probability.expMeasure_eq_withDensity,
    TauCeti.Probability.generalizedGammaMeasure_eq_withDensity]
  have hm1 : Measurable (exponentialPDF beta⁻¹) :=
    (measurable_exponentialPDFReal beta⁻¹).ennreal_ofReal
  have hm2 : Measurable (TauCeti.Probability.generalizedGammaPDF a c b) :=
    TauCeti.Probability.measurable_generalizedGammaPDF a c b
  rw [← withDensity_smul _ hm1, ← withDensity_smul _ hm2,
    ← withDensity_add_left (hm1.const_smul _)]
  refine withDensity_congr_ae ?_
  filter_upwards [eggPDFReal_eq_mixture_ae h0 h1 hbeta ha hb hc] with x hx
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eggPDF_eq_ofReal,
    TauCeti.Probability.generalizedGammaPDF_eq_ofReal, hx]
  have hexp_nn : 0 ≤ exponentialPDFReal beta⁻¹ x :=
    exponentialPDFReal_nonneg (inv_pos.mpr hbeta) x
  have hgg_nn : 0 ≤ TauCeti.Probability.generalizedGammaPDFReal a c b x :=
    TauCeti.Probability.generalizedGammaPDFReal_nonneg a c b x
  change ENNReal.ofReal alpha * ENNReal.ofReal (exponentialPDFReal beta⁻¹ x) +
      ENNReal.ofReal (1 - alpha) *
        ENNReal.ofReal (TauCeti.Probability.generalizedGammaPDFReal a c b x) =
    ENNReal.ofReal (alpha * exponentialPDFReal beta⁻¹ x +
      (1 - alpha) * TauCeti.Probability.generalizedGammaPDFReal a c b x)
  rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h1a,
    ← ENNReal.ofReal_add (mul_nonneg h0 hexp_nn) (mul_nonneg h1a hgg_nn)]

instance instNullSingletonClassEggMeasure (alpha beta a b c : ℝ) :
    NullSingletonClass (eggMeasure alpha beta a b c) := by
  rw [eggMeasure_eq_withDensity]
  infer_instance

/-- Every `eggMeasure` is almost surely positive. -/
theorem ae_pos_eggMeasure (alpha beta a b c : ℝ) :
    ∀ᵐ x ∂eggMeasure alpha beta a b c, 0 < x := by
  rw [ae_iff, eggMeasure_eq_withDensity]
  have hset : {x : ℝ | ¬ 0 < x} = Iic (0 : ℝ) := by ext x; simp
  rw [hset, withDensity_apply _ measurableSet_Iic]
  exact setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ eggPDF_of_nonpos hx

/-- Sharp integrability criterion for `x ↦ x ^ q` under `eggMeasure`. -/
@[simp]
theorem integrable_rpow_eggMeasure_iff (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1)
    (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (q : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ q) (eggMeasure alpha beta a b c) ↔
      (0 < alpha → -1 < q) ∧ (alpha < 1 → -(a * c) < q) := by
  rw [eggMeasure_of_valid h0 h1 hbeta ha hb hc,
    TauCeti.Probability.integrable_finiteMixtureMeasure_iff]
  have h0_iff :
      (0 < (eggSimplex alpha h0 h1).weights 0 →
        Integrable (fun x : ℝ ↦ x ^ q) (expMeasure beta⁻¹)) ↔
      (0 < alpha → -1 < q) := by
    rw [← NNReal.coe_pos, eggSimplex_weights_zero,
      TauCeti.Probability.integrable_rpow_expMeasure_iff (inv_pos.mpr hbeta) q]
  have h1_iff :
      (0 < (eggSimplex alpha h0 h1).weights 1 →
        Integrable (fun x : ℝ ↦ x ^ q)
          (TauCeti.Probability.generalizedGammaMeasure a c b)) ↔
      (alpha < 1 → -(a * c) < q) := by
    rw [← NNReal.coe_pos, eggSimplex_weights_one, sub_pos,
      TauCeti.Probability.integrable_rpow_generalizedGammaMeasure_iff ha hb q]
    have hq_iff : 0 < a + q / c ↔ -(a * c) < q := by
      have hdiv : a + q / c = (a * c + q) / c := by field_simp [hc.ne']
      rw [hdiv, div_pos_iff_of_pos_right hc]
      constructor <;> intro h <;> linarith
    rw [hq_iff]
  constructor
  · intro hall
    exact ⟨h0_iff.mp (hall 0), h1_iff.mp (hall 1)⟩
  · rintro ⟨h_left, h_right⟩ i
    fin_cases i
    · exact h0_iff.mpr h_left
    · exact h1_iff.mpr h_right

/-- Sufficient integrability condition `-min 1 (a * c) < q` for `x ↦ x ^ q` under `eggMeasure`.
-/
theorem integrable_rpow_eggMeasure (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1)
    (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {q : ℝ} (hq : -min 1 (a * c) < q) :
    Integrable (fun x : ℝ ↦ x ^ q) (eggMeasure alpha beta a b c) := by
  rw [integrable_rpow_eggMeasure_iff h0 h1 hbeta ha hb hc q]
  exact ⟨fun _ ↦ by linarith [min_le_left (1 : ℝ) (a * c)],
    fun _ ↦ by linarith [min_le_right (1 : ℝ) (a * c)]⟩

/-- Real-power moment of `eggMeasure` under sharp componentwise integrability bounds. -/
theorem integral_rpow_eggMeasure_of_bounds (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1)
    (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {q : ℝ}
    (hq0 : 0 < alpha → -1 < q) (hq1 : alpha < 1 → -(a * c) < q) :
    ∫ x, x ^ q ∂eggMeasure alpha beta a b c =
      alpha * beta ^ q * Real.Gamma (1 + q) +
        (1 - alpha) * b ^ q * Real.Gamma (a + q / c) / Real.Gamma a := by
  have hint : Integrable (fun x : ℝ ↦ x ^ q) (eggMeasure alpha beta a b c) :=
    (integrable_rpow_eggMeasure_iff h0 h1 hbeta ha hb hc q).mpr ⟨hq0, hq1⟩
  rw [eggMeasure_of_valid h0 h1 hbeta ha hb hc] at hint ⊢
  rw [TauCeti.Probability.integral_finiteMixtureMeasure hint, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eggSimplex_weights_zero,
    eggSimplex_weights_one, smul_eq_mul]
  have hterm0 : alpha * ∫ x : ℝ, x ^ q ∂expMeasure beta⁻¹ =
      alpha * beta ^ q * Real.Gamma (1 + q) := by
    rcases h0.eq_or_lt with rfl | hpos
    · simp
    · rw [TauCeti.Probability.integral_rpow_expMeasure (inv_pos.mpr hbeta) (hq0 hpos),
        Real.inv_rpow hbeta.le, div_inv_eq_mul]
      ring
  have hterm1 : (1 - alpha) * ∫ x : ℝ, x ^ q ∂TauCeti.Probability.generalizedGammaMeasure a c b =
      (1 - alpha) * b ^ q * Real.Gamma (a + q / c) / Real.Gamma a := by
    rcases h1.eq_or_lt with rfl | hlt
    · simp
    · have hqq : 0 < a + q / c := by
        have hdiv : a + q / c = (a * c + q) / c := by field_simp [hc.ne']
        rw [hdiv]
        exact div_pos (by linarith [hq1 hlt]) hc
      rw [TauCeti.Probability.integral_rpow_generalizedGammaMeasure ha hc.ne' hb hqq]
      ring
  rw [hterm0, hterm1]

/-- Real-power moment of `eggMeasure` for `-min 1 (a * c) < q`. -/
theorem integral_rpow_eggMeasure (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1)
    (hbeta : 0 < beta) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {q : ℝ} (hq : -min 1 (a * c) < q) :
    ∫ x, x ^ q ∂eggMeasure alpha beta a b c =
      alpha * beta ^ q * Real.Gamma (1 + q) +
        (1 - alpha) * b ^ q * Real.Gamma (a + q / c) / Real.Gamma a :=
  integral_rpow_eggMeasure_of_bounds h0 h1 hbeta ha hb hc
    (fun _ ↦ by linarith [min_le_left (1 : ℝ) (a * c)])
    (fun _ ↦ by linarith [min_le_right (1 : ℝ) (a * c)])

end MixtureEGG

/-! ### 3. Pointing Error Loss Distribution (`PDFhp`, Eq. (11)) -/

section PointingError

variable {A0 omega_e sigma_s mu_s x y q : ℝ}

/-- Gaussian-beam circular-aperture pointing loss map `r ↦ A0 * exp(-2 * r^2 / omega_e^2)`. -/
def pointingLossMap (A0 omega_e r : ℝ) : ℝ :=
  A0 * Real.exp (-2 * r ^ 2 / omega_e ^ 2)

theorem pointingLossMap_def (A0 omega_e : ℝ) :
    pointingLossMap A0 omega_e = fun r : ℝ ↦ A0 * Real.exp (-2 * r ^ 2 / omega_e ^ 2) := by rfl

theorem pointingLossMap_apply (A0 omega_e r : ℝ) :
    pointingLossMap A0 omega_e r = A0 * Real.exp (-2 * r ^ 2 / omega_e ^ 2) := by rfl

@[fun_prop]
theorem continuous_pointingLossMap (A0 omega_e : ℝ) :
    Continuous (pointingLossMap A0 omega_e) := by
  rw [pointingLossMap_def]; fun_prop

@[fun_prop]
theorem measurable_pointingLossMap (A0 omega_e : ℝ) :
    Measurable (pointingLossMap A0 omega_e) :=
  (continuous_pointingLossMap A0 omega_e).measurable

/-- Pushforward pointing-error loss law from radial Rayleigh jitter `rayleighMeasure sigma_s`. -/
def pointingLossMeasure (A0 omega_e sigma_s : ℝ) : Measure ℝ :=
  (rayleighMeasure sigma_s).map (pointingLossMap A0 omega_e)

theorem pointingLossMeasure_def (A0 omega_e sigma_s : ℝ) :
    pointingLossMeasure A0 omega_e sigma_s =
      (rayleighMeasure sigma_s).map (pointingLossMap A0 omega_e) := by rfl

/-- Real-valued pointing-error loss probability density function (Eq. (11)). -/
def pointingLossPDFReal (A0 mu_s x : ℝ) : ℝ :=
  if 0 < A0 ∧ 0 < mu_s ∧ 0 < x ∧ x ≤ A0 then
    mu_s ^ 2 / A0 ^ (mu_s ^ 2) * x ^ (mu_s ^ 2 - 1)
  else 0

/-- Extended nonnegative pointing-error loss density. -/
def pointingLossPDF (A0 mu_s x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (pointingLossPDFReal A0 mu_s x)

theorem pointingLossPDFReal_def (A0 mu_s x : ℝ) :
    pointingLossPDFReal A0 mu_s x =
      if 0 < A0 ∧ 0 < mu_s ∧ 0 < x ∧ x ≤ A0 then
        mu_s ^ 2 / A0 ^ (mu_s ^ 2) * x ^ (mu_s ^ 2 - 1)
      else 0 := by rfl

theorem pointingLossPDF_eq_ofReal (A0 mu_s x : ℝ) :
    pointingLossPDF A0 mu_s x = ENNReal.ofReal (pointingLossPDFReal A0 mu_s x) := by rfl

@[simp]
theorem pointingLossPDFReal_of_mem (hA : 0 < A0) (hμ : 0 < mu_s) (hx0 : 0 < x) (hxA : x ≤ A0) :
    pointingLossPDFReal A0 mu_s x = mu_s ^ 2 / A0 ^ (mu_s ^ 2) * x ^ (mu_s ^ 2 - 1) := by
  rw [pointingLossPDFReal_def]
  split_ifs with hp
  · rfl
  · exact (hp ⟨hA, hμ, hx0, hxA⟩).elim

@[simp]
theorem pointingLossPDFReal_of_not_valid (h : ¬ (0 < A0 ∧ 0 < mu_s)) (x : ℝ) :
    pointingLossPDFReal A0 mu_s x = 0 := by
  rw [pointingLossPDFReal_def]
  split_ifs with hx
  · exact (h ⟨hx.1, hx.2.1⟩).elim
  · rfl

@[simp]
theorem pointingLossPDFReal_of_nonpos (hx : x ≤ 0) :
    pointingLossPDFReal A0 mu_s x = 0 := by
  rw [pointingLossPDFReal_def]
  split_ifs with h
  · exact ((not_lt.mpr hx) h.2.2.1).elim
  · rfl

@[simp]
theorem pointingLossPDFReal_of_gt (hx : A0 < x) :
    pointingLossPDFReal A0 mu_s x = 0 := by
  rw [pointingLossPDFReal_def]
  split_ifs with h
  · exact ((not_le.mpr hx) h.2.2.2).elim
  · rfl

@[simp]
theorem pointingLossPDF_of_mem (hA : 0 < A0) (hμ : 0 < mu_s) (hx0 : 0 < x) (hxA : x ≤ A0) :
    pointingLossPDF A0 mu_s x =
      ENNReal.ofReal (mu_s ^ 2 / A0 ^ (mu_s ^ 2) * x ^ (mu_s ^ 2 - 1)) := by
  rw [pointingLossPDF_eq_ofReal, pointingLossPDFReal_of_mem hA hμ hx0 hxA]

@[simp]
theorem pointingLossPDF_of_not_valid (h : ¬ (0 < A0 ∧ 0 < mu_s)) (x : ℝ) :
    pointingLossPDF A0 mu_s x = 0 := by
  simp [pointingLossPDF_eq_ofReal, pointingLossPDFReal_of_not_valid h]

@[simp]
theorem pointingLossPDF_of_nonpos (hx : x ≤ 0) : pointingLossPDF A0 mu_s x = 0 := by
  simp [pointingLossPDF_eq_ofReal, pointingLossPDFReal_of_nonpos hx]

@[simp]
theorem pointingLossPDF_of_gt (hx : A0 < x) : pointingLossPDF A0 mu_s x = 0 := by
  simp [pointingLossPDF_eq_ofReal, pointingLossPDFReal_of_gt hx]

theorem pointingLossPDFReal_nonneg (A0 mu_s x : ℝ) :
    0 ≤ pointingLossPDFReal A0 mu_s x := by
  rw [pointingLossPDFReal_def]
  split_ifs with h
  · rcases h with ⟨hA, hμ, hx0, _⟩
    positivity
  · exact le_rfl

@[simp]
theorem toReal_pointingLossPDF (A0 mu_s x : ℝ) :
    (pointingLossPDF A0 mu_s x).toReal = pointingLossPDFReal A0 mu_s x :=
  ENNReal.toReal_ofReal (pointingLossPDFReal_nonneg A0 mu_s x)

@[fun_prop]
theorem measurable_pointingLossPDFReal (A0 mu_s : ℝ) :
    Measurable (pointingLossPDFReal A0 mu_s) := by
  have hdef : pointingLossPDFReal A0 mu_s = fun x ↦
      if 0 < A0 ∧ 0 < mu_s ∧ 0 < x ∧ x ≤ A0 then
        mu_s ^ 2 / A0 ^ (mu_s ^ 2) * x ^ (mu_s ^ 2 - 1)
      else 0 := funext (pointingLossPDFReal_def A0 mu_s)
  rw [hdef]
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

@[fun_prop]
theorem measurable_pointingLossPDF (A0 mu_s : ℝ) :
    Measurable (pointingLossPDF A0 mu_s) :=
  (measurable_pointingLossPDFReal A0 mu_s).ennreal_ofReal

/-- For `0 < sigma_s`, `pointingLossMeasure` is a probability measure. -/
theorem isProbabilityMeasure_pointingLossMeasure (hσ : 0 < sigma_s) :
    IsProbabilityMeasure (pointingLossMeasure A0 omega_e sigma_s) := by
  rw [pointingLossMeasure_def]
  let _ := isProbabilityMeasure_rayleighMeasure hσ
  have hmeas := (measurable_pointingLossMap A0 omega_e).aemeasurable
    (μ := rayleighMeasure sigma_s)
  infer_instance

@[simp]
theorem isProbabilityMeasure_pointingLossMeasure_iff :
    IsProbabilityMeasure (pointingLossMeasure A0 omega_e sigma_s) ↔ 0 < sigma_s := by
  refine ⟨fun hp ↦ ?_, isProbabilityMeasure_pointingLossMeasure⟩
  by_contra hσ
  rw [pointingLossMeasure_def, rayleighMeasure_of_scale_nonpos (not_lt.mp hσ),
    Measure.map_zero] at hp
  exact not_isProbabilityMeasure_zero hp

private theorem pointingLossMap_le (hA : 0 < A0) (omega_e r : ℝ) :
    pointingLossMap A0 omega_e r ≤ A0 := by
  rw [pointingLossMap_apply]
  have hexp : Real.exp (-2 * r ^ 2 / omega_e ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (sq_nonneg r)) (sq_nonneg omega_e)
  nlinarith

/-- Under positive `A0` and `sigma_s`, `pointingLossMeasure` is concentrated on `(0, A0]`. -/
theorem ae_Ioc_pointingLossMeasure (hA : 0 < A0) (hσ : 0 < sigma_s) :
    ∀ᵐ x ∂pointingLossMeasure A0 omega_e sigma_s, x ∈ Ioc 0 A0 := by
  rw [pointingLossMeasure_def]
  change ∀ᵐ x ∂(rayleighMeasure sigma_s).map (pointingLossMap A0 omega_e), 0 < x ∧ x ≤ A0
  rw [ae_map_iff (measurable_pointingLossMap A0 omega_e).aemeasurable measurableSet_Ioc]
  filter_upwards [ae_pos_rayleighMeasure hσ] with r _
  refine ⟨?_, pointingLossMap_le hA omega_e r⟩
  rw [pointingLossMap_apply]
  exact mul_pos hA (Real.exp_pos _)

/-- Closed-form CDF of `pointingLossMeasure` for positive `A0`, `omega_e`, `sigma_s`. -/
theorem cdf_pointingLossMeasure (hA : 0 < A0) (hω : 0 < omega_e) (hσ : 0 < sigma_s) (y : ℝ) :
    cdf (pointingLossMeasure A0 omega_e sigma_s) y =
      if y ≤ 0 then 0
      else if y ≤ A0 then (y / A0) ^ ((omega_e / (2 * sigma_s)) ^ 2)
      else 1 := by
  let _ := isProbabilityMeasure_rayleighMeasure hσ
  rw [pointingLossMeasure_def,
    Measure.cdf_map (rayleighMeasure sigma_s) (pointingLossMap A0 omega_e)
      (measurable_pointingLossMap A0 omega_e).aemeasurable y]
  split_ifs with hy0 hyA
  · have hempty : pointingLossMap A0 omega_e ⁻¹' Iic y = ∅ := by
      ext r
      simp only [mem_preimage, mem_Iic, pointingLossMap_apply, mem_empty_iff_false, iff_false,
        not_le]
      exact lt_of_le_of_lt hy0 (mul_pos hA (Real.exp_pos _))
    simp [hempty]
  · have hypos : 0 < y := lt_of_not_ge hy0
    rcases hyA.eq_or_lt with hy_eq | hylt
    · have huniv : pointingLossMap A0 omega_e ⁻¹' Iic y = univ := by
        ext r; simp [hy_eq, pointingLossMap_le hA omega_e r]
      rw [huniv, hy_eq, div_self hA.ne', Real.one_rpow]
      simp
    · set r0 : ℝ := Real.sqrt (Real.log (A0 / y) * omega_e ^ 2 / 2)
      have hlog : 0 < Real.log (A0 / y) := Real.log_pos ((one_lt_div hypos).mpr hylt)
      have hω2 : 0 < omega_e ^ 2 := sq_pos_of_pos hω
      have hr0_sq : r0 ^ 2 = Real.log (A0 / y) * omega_e ^ 2 / 2 :=
        Real.sq_sqrt (div_nonneg (mul_nonneg hlog.le hω2.le) two_pos.le)
      have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr (div_pos (mul_pos hlog hω2) two_pos)
      have hlog_neg : Real.log (y / A0) = -Real.log (A0 / y) := by
        rw [Real.log_div hypos.ne' hA.ne', Real.log_div hA.ne' hypos.ne']; ring
      have hpre_Ioi : (pointingLossMap A0 omega_e ⁻¹' Iic y) ∩ Ioi 0 = Ici r0 := by
        ext r
        simp only [mem_inter_iff, mem_preimage, mem_Iic, pointingLossMap_apply, mem_Ioi, mem_Ici]
        have hiff (hrpos : 0 < r) : A0 * Real.exp (-2 * r ^ 2 / omega_e ^ 2) ≤ y ↔ r0 ≤ r := by
          rw [← le_div_iff₀' hA]
          have hlog_iff : Real.exp (-2 * r ^ 2 / omega_e ^ 2) ≤ y / A0 ↔
              -2 * r ^ 2 / omega_e ^ 2 ≤ Real.log (y / A0) := by
            refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · have := Real.log_le_log (Real.exp_pos _) h
              rwa [Real.log_exp] at this
            · simpa [Real.exp_log (div_pos hypos hA)] using Real.exp_le_exp.mpr h
          rw [hlog_iff, hlog_neg, div_le_iff₀ hω2]
          have hr2_iff : -(2 * r ^ 2) ≤ -Real.log (A0 / y) * omega_e ^ 2 ↔ r0 ^ 2 ≤ r ^ 2 := by
            rw [hr0_sq]; constructor <;> intro h <;> linarith
          have hmul : -2 * r ^ 2 = -(2 * r ^ 2) := by ring
          rw [hmul, hr2_iff, sq_le_sq₀ hr0_pos.le hrpos.le]
        exact ⟨fun ⟨h1, h2⟩ ↦ (hiff h2).mp h1,
          fun h ↦ ⟨(hiff (hr0_pos.trans_le h)).mpr h, hr0_pos.trans_le h⟩⟩
      have hreal_eq : (rayleighMeasure sigma_s).real (pointingLossMap A0 omega_e ⁻¹' Iic y) =
          (rayleighMeasure sigma_s).real (Ioi r0) := by
        have hm1 : (rayleighMeasure sigma_s).real (pointingLossMap A0 omega_e ⁻¹' Iic y) =
            (rayleighMeasure sigma_s).real ((pointingLossMap A0 omega_e ⁻¹' Iic y) ∩ Ioi 0) := by
          refine measureReal_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
          · rw [sdiff_self_inter]
            exact measure_mono_null (fun _ hr ↦ not_lt.mp hr.2) (rayleighMeasure_Iic_zero sigma_s)
          · exact measure_mono_null (fun _ hr ↦ hr.2 (inter_subset_left hr.1)) measure_empty
        rw [hm1, hpre_Ioi]
        refine measureReal_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
        · have hdiff : Ici r0 \ Ioi r0 = {r0} := by ext r; simp [le_antisymm_iff]
          rw [hdiff]
          exact measure_singleton r0
        · exact measure_mono_null (fun _ hr ↦ hr.2 (Ioi_subset_Ici_self hr.1)) measure_empty
      rw [hreal_eq, measureReal_Ioi_rayleighMeasure hσ hr0_pos.le, hr0_sq,
        Real.rpow_def_of_pos (div_pos hypos hA)]
      congr 1
      have hlog_neg' : Real.log (A0 / y) = -Real.log (y / A0) := by linarith
      rw [hlog_neg']
      field_simp [hσ.ne']
  · have hyA' : A0 < y := lt_of_not_ge hyA
    have huniv : pointingLossMap A0 omega_e ⁻¹' Iic y = univ := by
      ext r; simp [(pointingLossMap_le hA omega_e r).trans hyA'.le]
    rw [huniv]
    simp

private theorem integrable_pointingLossPDFReal_mul_rpow_iff
    (hA : 0 < A0) (hμ : 0 < mu_s) (q : ℝ) :
    Integrable (fun x : ℝ ↦ pointingLossPDFReal A0 mu_s x * x ^ q) volume ↔ -(mu_s ^ 2) < q := by
  have hfun : (fun x : ℝ ↦ pointingLossPDFReal A0 mu_s x * x ^ q) =
      (Ioc 0 A0).indicator (fun x : ℝ ↦ mu_s ^ 2 / A0 ^ (mu_s ^ 2) * x ^ (mu_s ^ 2 + q - 1)) := by
    ext x
    by_cases hx : x ∈ Ioc 0 A0
    · rw [indicator_of_mem hx, pointingLossPDFReal_of_mem hA hμ hx.1 hx.2, mul_assoc,
        ← Real.rpow_add hx.1]
      congr 2; ring
    · rw [indicator_of_notMem hx]
      rcases le_or_gt x 0 with hx0 | hx0
      · simp [pointingLossPDFReal_of_nonpos hx0]
      · simp [pointingLossPDFReal_of_gt (lt_of_not_ge fun hle ↦ hx ⟨hx0, hle⟩)]
  rw [hfun, integrable_indicator_iff measurableSet_Ioc,
    IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  change Integrable (fun x : ℝ ↦ mu_s ^ 2 / A0 ^ (mu_s ^ 2) * x ^ (mu_s ^ 2 + q - 1))
    (volume.restrict (Ioo 0 A0)) ↔ _
  rw [integrable_const_mul_iff
    (isUnit_iff_ne_zero.mpr (div_pos (sq_pos_of_pos hμ) (Real.rpow_pos_of_pos hA _)).ne')]
  change IntegrableOn (fun x : ℝ ↦ x ^ (mu_s ^ 2 + q - 1)) (Ioo 0 A0) volume ↔ _
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hA]
  constructor <;> intro h <;> linarith

/-- Integrability of `pointingLossPDFReal A0 mu_s` on `ℝ` for positive `A0` and `mu_s`. -/
theorem integrable_pointingLossPDFReal (hA : 0 < A0) (hμ : 0 < mu_s) :
    Integrable (pointingLossPDFReal A0 mu_s) volume := by
  simpa using (integrable_pointingLossPDFReal_mul_rpow_iff hA hμ 0).mpr
    (neg_lt_zero.mpr (sq_pos_of_pos hμ))

private theorem setIntegral_Iic_pointingLossPDFReal
    (hA : 0 < A0) (hμ : 0 < mu_s) (hy0 : 0 < y) (hyA : y ≤ A0) :
    ∫ x in Iic y, pointingLossPDFReal A0 mu_s x = (y / A0) ^ (mu_s ^ 2) := by
  have hind : (Iic y).indicator (pointingLossPDFReal A0 mu_s) =
      (Ioc 0 y).indicator (fun x : ℝ ↦ mu_s ^ 2 / A0 ^ (mu_s ^ 2) * x ^ (mu_s ^ 2 - 1)) := by
    ext x
    by_cases hxy : x ≤ y
    · by_cases hx0 : 0 < x
      · simp [mem_Iic.mpr hxy, mem_Ioc.mpr ⟨hx0, hxy⟩,
          pointingLossPDFReal_of_mem hA hμ hx0 (hxy.trans hyA)]
      · simp [mem_Iic.mpr hxy, hx0, pointingLossPDFReal_of_nonpos (not_lt.mp hx0)]
    · simp [hxy]
  rw [← integral_indicator measurableSet_Iic, hind, integral_indicator measurableSet_Ioc,
    MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hy0.le,
    integral_rpow (Or.inl (by linarith [sq_pos_of_pos hμ] : (-1 : ℝ) < mu_s ^ 2 - 1))]
  have hexp : mu_s ^ 2 - 1 + 1 = mu_s ^ 2 := by ring
  rw [hexp, Real.zero_rpow (pow_ne_zero 2 hμ.ne'), sub_zero, Real.div_rpow hy0.le hA.le]
  field_simp [(pow_ne_zero 2 hμ.ne'), (Real.rpow_pos_of_pos hA (mu_s ^ 2)).ne']

/-- For positive `A0` and `mu_s`, `pointingLossPDFReal A0 mu_s` integrates to `1` over `ℝ`. -/
theorem integral_pointingLossPDFReal (hA : 0 < A0) (hμ : 0 < mu_s) :
    ∫ x, pointingLossPDFReal A0 mu_s x = 1 := by
  have hind : pointingLossPDFReal A0 mu_s =
      (Iic A0).indicator (pointingLossPDFReal A0 mu_s) := by
    ext x
    by_cases hx : x ≤ A0
    · simp [mem_Iic.mpr hx]
    · simp [hx, pointingLossPDFReal_of_gt (lt_of_not_ge hx)]
  rw [hind, integral_indicator measurableSet_Iic,
    setIntegral_Iic_pointingLossPDFReal hA hμ hA le_rfl, div_self hA.ne', Real.one_rpow]

/-- For positive `A0` and `mu_s`, `pointingLossPDF A0 mu_s` has total Lebesgue integral `1`. -/
theorem lintegral_pointingLossPDF_eq_one (hA : 0 < A0) (hμ : 0 < mu_s) :
    ∫⁻ x, pointingLossPDF A0 mu_s x = 1 := by
  simp_rw [pointingLossPDF_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_pointingLossPDFReal hA hμ)
      (ae_of_all _ (pointingLossPDFReal_nonneg A0 mu_s)),
    integral_pointingLossPDFReal hA hμ, ENNReal.ofReal_one]

/-- Identification of `pointingLossMeasure` with `volume.withDensity (pointingLossPDF ...)`. -/
theorem pointingLossMeasure_eq_withDensity
    (hA : 0 < A0) (hω : 0 < omega_e) (hσ : 0 < sigma_s) :
    pointingLossMeasure A0 omega_e sigma_s =
      volume.withDensity (pointingLossPDF A0 (omega_e / (2 * sigma_s))) := by
  set mu_s : ℝ := omega_e / (2 * sigma_s)
  have hμ : 0 < mu_s := div_pos hω (mul_pos two_pos hσ)
  have hp1 : IsProbabilityMeasure (pointingLossMeasure A0 omega_e sigma_s) :=
    isProbabilityMeasure_pointingLossMeasure hσ
  have hp2 : IsProbabilityMeasure (volume.withDensity (pointingLossPDF A0 mu_s)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_pointingLossPDF_eq_one hA hμ]⟩
  refine Measure.eq_of_cdf _ _ ?_
  ext y
  rw [cdf_pointingLossMeasure hA hω hσ y]
  have hcdf2 : cdf (volume.withDensity (pointingLossPDF A0 mu_s)) y =
      ∫ x in Iic y, pointingLossPDFReal A0 mu_s x := by
    rw [@cdf_eq_real _ hp2 y,
      show volume.withDensity (pointingLossPDF A0 mu_s) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (pointingLossPDFReal A0 mu_s x)) from rfl,
      TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_of_all _ (pointingLossPDFReal_nonneg A0 mu_s)) measurableSet_Iic
        (integrable_pointingLossPDFReal hA hμ).integrableOn.aemeasurable]
  rw [hcdf2]
  split_ifs with hy0 hyA
  · have hzero : ∀ x ∈ Iic y, pointingLossPDFReal A0 mu_s x = 0 :=
      fun x hx ↦ pointingLossPDFReal_of_nonpos (hx.trans hy0)
    rw [setIntegral_congr_fun measurableSet_Iic hzero]
    simp
  · exact (setIntegral_Iic_pointingLossPDFReal hA hμ (lt_of_not_ge hy0) hyA).symm
  · have hind : (Iic y).indicator (pointingLossPDFReal A0 mu_s) =
        pointingLossPDFReal A0 mu_s := by
      ext x
      by_cases hx : x ≤ y
      · simp [mem_Iic.mpr hx]
      · simp [hx, pointingLossPDFReal_of_gt ((lt_of_not_ge hyA).trans (lt_of_not_ge hx))]
    rw [← integral_indicator measurableSet_Iic, hind, integral_pointingLossPDFReal hA hμ]

/-- Exact integrability criterion for `y ↦ y ^ q` under `pointingLossMeasure`. -/
@[simp]
theorem integrable_rpow_pointingLossMeasure_iff
    (hA : 0 < A0) (hω : 0 < omega_e) (hσ : 0 < sigma_s) (q : ℝ) :
    Integrable (fun y : ℝ ↦ y ^ q) (pointingLossMeasure A0 omega_e sigma_s) ↔
      -((omega_e / (2 * sigma_s)) ^ 2) < q := by
  set mu_s : ℝ := omega_e / (2 * sigma_s)
  have hμ : 0 < mu_s := div_pos hω (mul_pos two_pos hσ)
  rw [pointingLossMeasure_eq_withDensity hA hω hσ]
  change Integrable (fun y : ℝ ↦ y ^ q)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (pointingLossPDFReal A0 mu_s x))) ↔ _
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_pointingLossPDFReal A0 mu_s).aemeasurable
    (ae_of_all _ (pointingLossPDFReal_nonneg A0 mu_s))]
  simpa only [smul_eq_mul] using integrable_pointingLossPDFReal_mul_rpow_iff hA hμ q

/-- Closed-form `q`-th moment of `pointingLossMeasure` on `-(mu_s ^ 2) < q`. -/
theorem integral_rpow_pointingLossMeasure
    (hA : 0 < A0) (hω : 0 < omega_e) (hσ : 0 < sigma_s)
    {q : ℝ} (hq : -((omega_e / (2 * sigma_s)) ^ 2) < q) :
    ∫ y, y ^ q ∂pointingLossMeasure A0 omega_e sigma_s =
      (omega_e / (2 * sigma_s)) ^ 2 * A0 ^ q /
        ((omega_e / (2 * sigma_s)) ^ 2 + q) := by
  set mu_s : ℝ := omega_e / (2 * sigma_s)
  have hμ : 0 < mu_s := div_pos hω (mul_pos two_pos hσ)
  rw [pointingLossMeasure_eq_withDensity hA hω hσ]
  change ∫ y : ℝ, y ^ q ∂volume.withDensity
      (fun x ↦ ENNReal.ofReal (pointingLossPDFReal A0 mu_s x)) = _
  rw [TauCeti.Probability.integral_withDensity_ofReal
    (measurable_pointingLossPDFReal A0 mu_s).aemeasurable
    (ae_of_all _ (pointingLossPDFReal_nonneg A0 mu_s))]
  have hind : (fun x : ℝ ↦ pointingLossPDFReal A0 mu_s x • x ^ q) =
      (Ioc 0 A0).indicator (fun x : ℝ ↦ mu_s ^ 2 / A0 ^ (mu_s ^ 2) * x ^ (mu_s ^ 2 + q - 1)) := by
    ext x
    simp only [smul_eq_mul]
    by_cases hx : x ∈ Ioc 0 A0
    · rw [indicator_of_mem hx, pointingLossPDFReal_of_mem hA hμ hx.1 hx.2, mul_assoc,
        ← Real.rpow_add hx.1]
      congr 2; ring
    · rw [indicator_of_notMem hx]
      rcases le_or_gt x 0 with hx0 | hx0
      · simp [pointingLossPDFReal_of_nonpos hx0]
      · simp [pointingLossPDFReal_of_gt (lt_of_not_ge fun hle ↦ hx ⟨hx0, hle⟩)]
  rw [hind, integral_indicator measurableSet_Ioc, MeasureTheory.integral_const_mul,
    ← intervalIntegral.integral_of_le hA.le,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < mu_s ^ 2 + q - 1))]
  have hpos_exp : 0 < mu_s ^ 2 + q := by linarith
  have hexp : mu_s ^ 2 + q - 1 + 1 = mu_s ^ 2 + q := by ring
  rw [hexp, Real.zero_rpow hpos_exp.ne', sub_zero, Real.rpow_add hA]
  field_simp [hpos_exp.ne', (Real.rpow_pos_of_pos hA (mu_s ^ 2)).ne']

end PointingError

/-! ### 4. Table I / Table II / Table IV Non-Vacuity Parameter Witness -/

section NonVacuity

/-- All system-model positivity, range, and probability-measure conditions hold jointly on the
explicit clear-ocean baseline parameters from Tables I, II, and IV. -/
theorem tableIV_clear_ocean_nonvacuity :
    0 < attenuationLoss 0.014 0.003 30 ∧
      attenuationLoss 0.014 0.003 30 ≤ 1 ∧
      0 < maxCollectedPower 0.05 0.1 ∧
      maxCollectedPower 0.05 0.1 < 1 ∧
      0 < effectiveBeamRadius 0.05 0.1 ∧
      0 < jitterSeverity 0.05 0.1 0.025 ∧
      0 < harvestedPowerFactor 0.8 0.2 1 ∧
      0 < avgReturnSNR 0.8 0.8 0.2 0.9 1 1 ∧
      0 < (0.213 : ℝ) ∧
      (0.213 : ℝ) < 1 ∧
      IsProbabilityMeasure (eggMeasure 0.213 0.3291 1.4299 1.1817 17.1984) ∧
      IsProbabilityMeasure
        (pointingLossMeasure (maxCollectedPower 0.05 0.1)
          (effectiveBeamRadius 0.05 0.1) 0.025) := by
  refine ⟨attenuationLoss_pos _ _ _,
    attenuationLoss_le_one (by norm_num) (by norm_num) (by norm_num),
    maxCollectedPower_pos (by norm_num) (by norm_num), maxCollectedPower_lt_one _ _,
    effectiveBeamRadius_pos (by norm_num) (by norm_num),
    jitterSeverity_pos (by norm_num) (by norm_num) (by norm_num),
    harvestedPowerFactor_pos (by norm_num) (by norm_num) (by norm_num),
    avgReturnSNR_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    by norm_num, by norm_num,
    isProbabilityMeasure_eggMeasure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    isProbabilityMeasure_pointingLossMeasure (by norm_num)⟩

end NonVacuity

end Papers.arxiv_2511_09680

end

end
