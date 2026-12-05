module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Vega-Sánchez, V. H. Garzón Pacheco,
   N. V. Orozco Garzón, D. A. Riofrío Almeida, D. P. Moya Osorio, "Exploring Spatial Flexibility
   and Phase Design in Fluid Reconfigurable Intelligent Surfaces: A Physical Layer Security
   Perspective", arXiv:2511.18675 (v1), https://arxiv.org/abs/2511.18675. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.18675/README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.BetaPrime.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.BetaPrime.Gamma
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Secrecy Outage Probability Analysis for FRIS-Assisted Wiretap Channels

This module formalizes Section IV.B of J. D. Vega-Sánchez et al., *Exploring Spatial Flexibility
and Phase Design in Fluid Reconfigurable Intelligent Surfaces: A Physical Layer Security
Perspective* (`arXiv:2511.18675v1`), proved under standard Lean axioms.

Under passive wiretapping with secrecy rate `R_S`, the instantaneous secrecy capacity is
`C_S = max {C_B - C_E, 0}` with `C_i = log₂(1 + γ_i)`, and the exact secrecy outage probability
is `SOP = ℙ(C_S < R_S)`. Replacing `1 + γ_B < 2^{R_S}(1 + γ_E)` by the tighter threshold
`γ_B ≤ 2^{R_S} γ_E` (valid for `R_S > 0` and `γ_E ≥ 0`) yields the classical lower bound `SOP_L`.
When `γ_B` and `γ_E` follow independent Gamma laws with shapes `k_B, k_E` and scales
`avgSnrB * θ_B, avgSnrE * θ_E`, Fubini's theorem expresses `SOP_L` as a one-dimensional
incomplete-Gamma integral, which equals the Beta-prime cumulative distribution function
`I_{c / (1 + c)}(k_B, k_E)` with `c = 2^{R_S} ρ` and `ρ = (avgSnrE * θ_E) / (avgSnrB * θ_B)`.
We derive both the globally valid Pfaff-transformed `₂F₁` representation on `(0, 1)`, the
convergent-disk `₂F₁` representation for `c < 1` (including the Rayleigh-eavesdropper `k_E = 1`
specialization and its exact rational-power closed form `(c / (1 + c))^{k_B}`), strict probability
bounds, monotonicity in `R_S`, `avgSnrE`, and `avgSnrB`, and diversity-order scaling laws.

## Main declarations

* `SecrecyLinkParams` — positive shape, scale, average-SNR, and target secrecy-rate parameters.
* `channelCapacity`, `secrecyCapacity`, `secrecyCapacity_lt_iff`, `secrecyOutage_lower_event` —
  capacity definitions and the outage event inclusion for `R_S > 0`.
* `sopLowerBound`, `sopLowerBound_eq_prod_measureReal`, `sopLowerBound_le_exactSOP` — Fubini
  integral representation and inequality `SOP_L ≤ SOP`.
* `sopLowerBound_eq_cdf_betaPrime`, `sopLowerBound_eq_regularizedIncompleteBeta` — exact
  Beta-prime and regularized incomplete Beta closed forms.
* `sopLowerBound_eq_hypergeometric_global`, `sopLowerBound_eq_hypergeometric_of_lt_one`,
  `sopLowerBound_eq_prop2_of_ke_eq_one`, `sopLowerBound_eq_rpow_of_ke_eq_one` — Gauss
  hypergeometric formulas and `k_E = 1` closed form.
* `sopLowerBound_pos`, `sopLowerBound_lt_one`, `sopLowerBound_strictMono_rs`,
  `sopLowerBound_lt_of_avgSnrE_lt`, `sopLowerBound_lt_of_avgSnrB_lt`,
  `sopLowerBound_le_of_ke_eq_one`, `sopLowerBound_isBigO_rpow_neg_kb`,
  `benchmarkSecrecyLinkParams` — qualitative properties, diversity scaling, and benchmark instance.

## Source correspondence

* `main.tex` (`arXiv:2511.18675v1`, Section IV.B, lines 412–436):
  - Secrecy capacity `C_S = max {C_B - C_E, 0}` and `SOP = Pr{C_S < R_S}`:
    `channelCapacity`, `secrecyCapacity`, `secrecyCapacity_lt_iff`, `secrecyOutage_lower_event`.
  - `\label{eq15}` (`SOP_L` integral with `\label{eqEveBob}` Gamma density):
    `sopLowerBound`, `sopLowerBound_integrand_eq`, `sopLowerBound_eq_prod_measureReal`,
    `sopLowerBound_le_exactSOP`, `sopLowerBound_eq_regularizedIncompleteBeta`.
  - `\label{Propo2}` and `\label{eq17}` (Proposition 2, `₂F₁` formula at `k_E = 1` and general
    analytic continuation): `sopLowerBound_eq_hypergeometric_global`,
    `sopLowerBound_eq_hypergeometric_of_lt_one`, `sopLowerBound_eq_prop2_of_ke_eq_one`,
    `sopLowerBound_eq_rpow_of_ke_eq_one`.

## Formalization notes

The Gamma density uses the standard scale power `(avgSnrE * θ_E) ^ k_E` in the denominator.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2511_18675

/-! ### Link Parameters and Secrecy Capacity -/

/-- Positive Gamma fading and average-SNR link parameters together with target secrecy rate. -/
structure SecrecyLinkParams where
  /-- Nakagami/Gamma shape parameter of the legitimate link. -/
  kb : ℝ
  /-- Gamma scale parameter of the legitimate link. -/
  θb : ℝ
  /-- Average transmit SNR of the legitimate link. -/
  avgSnrB : ℝ
  /-- Nakagami/Gamma shape parameter of the eavesdropper link. -/
  ke : ℝ
  /-- Gamma scale parameter of the eavesdropper link. -/
  θe : ℝ
  /-- Average transmit SNR of the eavesdropper link. -/
  avgSnrE : ℝ
  /-- Target secrecy rate in bits per channel use. -/
  rs : ℝ
  /-- Positivity of the legitimate shape parameter. -/
  kb_pos : 0 < kb
  /-- Positivity of the legitimate scale parameter. -/
  thetab_pos : 0 < θb
  /-- Positivity of the legitimate average SNR. -/
  avgSnrB_pos : 0 < avgSnrB
  /-- Positivity of the eavesdropper shape parameter. -/
  ke_pos : 0 < ke
  /-- Positivity of the eavesdropper scale parameter. -/
  thetae_pos : 0 < θe
  /-- Positivity of the eavesdropper average SNR. -/
  avgSnrE_pos : 0 < avgSnrE

namespace SecrecyLinkParams

/-- Gamma rate parameter `1 / (avgSnrB * θ_B)` of the legitimate received SNR. -/
def rateB (p : SecrecyLinkParams) : ℝ := 1 / (p.avgSnrB * p.θb)

/-- Unfolding lemma for `SecrecyLinkParams.rateB`. -/
theorem rateB_def (p : SecrecyLinkParams) : p.rateB = 1 / (p.avgSnrB * p.θb) := rfl

/-- Positivity of the legitimate Gamma rate parameter. -/
theorem rateB_pos (p : SecrecyLinkParams) : 0 < p.rateB :=
  one_div_pos.mpr (mul_pos p.avgSnrB_pos p.thetab_pos)

/-- Cancellation between `rateB` and `avgSnrB * θ_B`. -/
@[simp]
theorem rateB_mul_avgSnrB_mul_thetab (p : SecrecyLinkParams) :
    p.rateB * (p.avgSnrB * p.θb) = 1 :=
  one_div_mul_cancel (mul_pos p.avgSnrB_pos p.thetab_pos).ne'

/-- Gamma rate parameter `1 / (avgSnrE * θ_E)` of the eavesdropper received SNR. -/
def rateE (p : SecrecyLinkParams) : ℝ := 1 / (p.avgSnrE * p.θe)

/-- Unfolding lemma for `SecrecyLinkParams.rateE`. -/
theorem rateE_def (p : SecrecyLinkParams) : p.rateE = 1 / (p.avgSnrE * p.θe) := rfl

/-- Positivity of the eavesdropper Gamma rate parameter. -/
theorem rateE_pos (p : SecrecyLinkParams) : 0 < p.rateE :=
  one_div_pos.mpr (mul_pos p.avgSnrE_pos p.thetae_pos)

/-- Cancellation between `rateE` and `avgSnrE * θ_E`. -/
@[simp]
theorem rateE_mul_avgSnrE_mul_thetae (p : SecrecyLinkParams) :
    p.rateE * (p.avgSnrE * p.θe) = 1 :=
  one_div_mul_cancel (mul_pos p.avgSnrE_pos p.thetae_pos).ne'

/-- Eavesdropper-to-legitimate mean-SNR ratio `(avgSnrE * θ_E) / (avgSnrB * θ_B)`. -/
def rho (p : SecrecyLinkParams) : ℝ := (p.avgSnrE * p.θe) / (p.avgSnrB * p.θb)

/-- Unfolding lemma for `SecrecyLinkParams.rho`. -/
theorem rho_def (p : SecrecyLinkParams) : p.rho = (p.avgSnrE * p.θe) / (p.avgSnrB * p.θb) := rfl

/-- Positivity of `rho`. -/
theorem rho_pos (p : SecrecyLinkParams) : 0 < p.rho :=
  div_pos (mul_pos p.avgSnrE_pos p.thetae_pos) (mul_pos p.avgSnrB_pos p.thetab_pos)

/-- Ratio of Gamma rates equals `rho`. -/
@[simp]
theorem rateB_div_rateE (p : SecrecyLinkParams) : p.rateB / p.rateE = p.rho := by
  rw [rateB_def, rateE_def, rho_def]
  field_simp

/-- Effective outage threshold ratio `2 ^ rs * rho`. -/
def threshRatio (p : SecrecyLinkParams) : ℝ := (2 : ℝ) ^ p.rs * p.rho

/-- Unfolding lemma for `SecrecyLinkParams.threshRatio`. -/
theorem threshRatio_def (p : SecrecyLinkParams) : p.threshRatio = (2 : ℝ) ^ p.rs * p.rho := rfl

/-- Positivity of `threshRatio`. -/
theorem threshRatio_pos (p : SecrecyLinkParams) : 0 < p.threshRatio :=
  mul_pos (Real.rpow_pos_of_pos two_pos p.rs) p.rho_pos

/-- Replace the target secrecy rate `rs`. -/
def withRs (p : SecrecyLinkParams) (rs : ℝ) : SecrecyLinkParams := { p with rs := rs }

/-- Unfolding lemma for `SecrecyLinkParams.withRs`. -/
theorem withRs_def (p : SecrecyLinkParams) (rs : ℝ) : p.withRs rs = { p with rs := rs } := rfl

/-- Updating `rs` preserves `kb`. -/
@[simp] theorem withRs_kb (p : SecrecyLinkParams) (rs : ℝ) : (p.withRs rs).kb = p.kb := rfl

/-- Updating `rs` preserves `ke`. -/
@[simp] theorem withRs_ke (p : SecrecyLinkParams) (rs : ℝ) : (p.withRs rs).ke = p.ke := rfl

/-- Updating `rs` preserves `rateB`. -/
@[simp] theorem withRs_rateB (p : SecrecyLinkParams) (rs : ℝ) :
    (p.withRs rs).rateB = p.rateB := rfl

/-- Updating `rs` preserves `rateE`. -/
@[simp] theorem withRs_rateE (p : SecrecyLinkParams) (rs : ℝ) :
    (p.withRs rs).rateE = p.rateE := rfl

/-- Updating `rs` preserves `rho`. -/
@[simp] theorem withRs_rho (p : SecrecyLinkParams) (rs : ℝ) : (p.withRs rs).rho = p.rho := rfl

/-- Updating `rs` sets the target secrecy rate to `rs`. -/
@[simp] theorem withRs_rs (p : SecrecyLinkParams) (rs : ℝ) : (p.withRs rs).rs = rs := rfl

/-- At zero secrecy rate `rs = 0`, the threshold ratio reduces to `rho`. -/
@[simp]
theorem threshRatio_withRs_zero (p : SecrecyLinkParams) :
    (p.withRs 0).threshRatio = p.rho := by
  simp [threshRatio_def]

/-- Replace the eavesdropper average SNR `avgSnrE`. -/
def withAvgSnrE (p : SecrecyLinkParams) {snrE : ℝ} (h : 0 < snrE) : SecrecyLinkParams :=
  { p with avgSnrE := snrE, avgSnrE_pos := h }

/-- Unfolding lemma for `SecrecyLinkParams.withAvgSnrE`. -/
theorem withAvgSnrE_def (p : SecrecyLinkParams) {snrE : ℝ} (h : 0 < snrE) :
    p.withAvgSnrE h = { p with avgSnrE := snrE, avgSnrE_pos := h } := rfl

/-- Updating `avgSnrE` preserves `kb`. -/
@[simp]
theorem withAvgSnrE_kb (p : SecrecyLinkParams) {snrE : ℝ} (h : 0 < snrE) :
    (p.withAvgSnrE h).kb = p.kb := rfl

/-- Updating `avgSnrE` preserves `ke`. -/
@[simp]
theorem withAvgSnrE_ke (p : SecrecyLinkParams) {snrE : ℝ} (h : 0 < snrE) :
    (p.withAvgSnrE h).ke = p.ke := rfl

/-- Updating `avgSnrE` sets the eavesdropper average SNR to `snrE`. -/
@[simp]
theorem withAvgSnrE_avgSnrE (p : SecrecyLinkParams) {snrE : ℝ} (h : 0 < snrE) :
    (p.withAvgSnrE h).avgSnrE = snrE := rfl

/-- Replace the legitimate average SNR `avgSnrB`. -/
def withAvgSnrB (p : SecrecyLinkParams) {snrB : ℝ} (h : 0 < snrB) : SecrecyLinkParams :=
  { p with avgSnrB := snrB, avgSnrB_pos := h }

/-- Unfolding lemma for `SecrecyLinkParams.withAvgSnrB`. -/
theorem withAvgSnrB_def (p : SecrecyLinkParams) {snrB : ℝ} (h : 0 < snrB) :
    p.withAvgSnrB h = { p with avgSnrB := snrB, avgSnrB_pos := h } := rfl

/-- Updating `avgSnrB` preserves `kb`. -/
@[simp]
theorem withAvgSnrB_kb (p : SecrecyLinkParams) {snrB : ℝ} (h : 0 < snrB) :
    (p.withAvgSnrB h).kb = p.kb := rfl

/-- Updating `avgSnrB` preserves `ke`. -/
@[simp]
theorem withAvgSnrB_ke (p : SecrecyLinkParams) {snrB : ℝ} (h : 0 < snrB) :
    (p.withAvgSnrB h).ke = p.ke := rfl

/-- Updating `avgSnrB` sets the legitimate average SNR to `snrB`. -/
@[simp]
theorem withAvgSnrB_avgSnrB (p : SecrecyLinkParams) {snrB : ℝ} (h : 0 < snrB) :
    (p.withAvgSnrB h).avgSnrB = snrB := rfl

/-- Replace the legitimate shape parameter `kb`. -/
def withKb (p : SecrecyLinkParams) {kb : ℝ} (h : 0 < kb) : SecrecyLinkParams :=
  { p with kb := kb, kb_pos := h }

/-- Unfolding lemma for `SecrecyLinkParams.withKb`. -/
theorem withKb_def (p : SecrecyLinkParams) {kb : ℝ} (h : 0 < kb) :
    p.withKb h = { p with kb := kb, kb_pos := h } := rfl

/-- Updating `kb` sets the legitimate shape parameter to `kb`. -/
@[simp]
theorem withKb_kb (p : SecrecyLinkParams) {kb : ℝ} (h : 0 < kb) :
    (p.withKb h).kb = kb := rfl

/-- Updating `kb` preserves `ke`. -/
@[simp]
theorem withKb_ke (p : SecrecyLinkParams) {kb : ℝ} (h : 0 < kb) :
    (p.withKb h).ke = p.ke := rfl

/-- Updating `kb` preserves `threshRatio`. -/
@[simp]
theorem withKb_threshRatio (p : SecrecyLinkParams) {kb : ℝ} (h : 0 < kb) :
    (p.withKb h).threshRatio = p.threshRatio := rfl

end SecrecyLinkParams

/-- Shannon channel capacity `log₂(1 + γ)` in bits per channel use. -/
def channelCapacity (γ : ℝ) : ℝ := Real.logb 2 (1 + γ)

/-- Unfolding lemma for `channelCapacity`. -/
theorem channelCapacity_def (γ : ℝ) : channelCapacity γ = Real.logb 2 (1 + γ) := rfl

/-- Channel capacity vanishes at zero SNR. -/
@[simp]
theorem channelCapacity_zero : channelCapacity 0 = 0 := by
  simp [channelCapacity]

/-- Channel capacity is nonnegative for nonnegative SNR. -/
theorem channelCapacity_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ channelCapacity γ :=
  Real.logb_nonneg one_lt_two (by linarith)

/-- Instantaneous wiretap secrecy capacity `max {C_B - C_E, 0}`. -/
def secrecyCapacity (γB γE : ℝ) : ℝ := max (channelCapacity γB - channelCapacity γE) 0

/-- Unfolding lemma for `secrecyCapacity`. -/
theorem secrecyCapacity_def (γB γE : ℝ) :
    secrecyCapacity γB γE = max (channelCapacity γB - channelCapacity γE) 0 := rfl

/-- Secrecy capacity is always nonnegative. -/
theorem secrecyCapacity_nonneg (γB γE : ℝ) : 0 ≤ secrecyCapacity γB γE :=
  le_max_right _ _

/-- Secrecy capacity vanishes when the legitimate and eavesdropper SNRs coincide. -/
@[simp]
theorem secrecyCapacity_self (γ : ℝ) : secrecyCapacity γ γ = 0 := by
  simp [secrecyCapacity]

/-- Secrecy capacity vanishes whenever `γ_B ≤ γ_E` (for `γ_B > -1`). -/
theorem secrecyCapacity_eq_zero_of_le {γB γE : ℝ} (hγB : -1 < γB) (h : γB ≤ γE) :
    secrecyCapacity γB γE = 0 := by
  rw [secrecyCapacity, channelCapacity, channelCapacity, max_eq_right_iff, sub_nonpos]
  exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)

/-- Characterization of the secrecy outage event `C_S < R_S` for positive `R_S` and nonnegative
SNRs: `C_S < R_S ↔ 1 + γ_B < 2 ^ R_S * (1 + γ_E)`. -/
theorem secrecyCapacity_lt_iff {γB γE rs : ℝ} (hγB : 0 ≤ γB) (hγE : 0 ≤ γE) (hrs : 0 < rs) :
    secrecyCapacity γB γE < rs ↔ 1 + γB < (2 : ℝ) ^ rs * (1 + γE) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1B : 0 < 1 + γB := by linarith
  have h1E : 0 < 1 + γE := by linarith
  have h2rs : 0 < (2 : ℝ) ^ rs := Real.rpow_pos_of_pos two_pos rs
  rw [secrecyCapacity, max_lt_iff, and_iff_left hrs, channelCapacity, channelCapacity,
    Real.logb, Real.logb, ← sub_div, div_lt_iff₀ hlog2, sub_lt_iff_lt_add,
    ← Real.log_rpow two_pos, ← Real.log_mul h2rs.ne' h1E.ne',
    Real.log_lt_log_iff h1B (mul_pos h2rs h1E)]

/-- Event inclusion for the secrecy outage lower bound: for `R_S > 0` and nonnegative SNRs,
`γ_B ≤ 2 ^ R_S * γ_E` implies `C_S < R_S`. -/
theorem secrecyOutage_lower_event {γB γE rs : ℝ} (hγB : 0 ≤ γB) (hγE : 0 ≤ γE) (hrs : 0 < rs)
    (hle : γB ≤ (2 : ℝ) ^ rs * γE) : secrecyCapacity γB γE < rs := by
  rw [secrecyCapacity_lt_iff hγB hγE hrs]
  have h2gt : (1 : ℝ) < (2 : ℝ) ^ rs := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hrs
  nlinarith

/-- For any finite measure on `ℝ × ℝ` supported on `[0, ∞) × [0, ∞)` and any `R_S > 0`, the
probability of `γ_B ≤ 2 ^ R_S * γ_E` is at most the exact secrecy outage probability. -/
theorem measureReal_thresh_le_secrecyOutage {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ q ∂μ, 0 ≤ q.1 ∧ 0 ≤ q.2) {rs : ℝ} (hrs : 0 < rs) :
    μ.real {q | q.1 ≤ (2 : ℝ) ^ rs * q.2} ≤ μ.real {q | secrecyCapacity q.1 q.2 < rs} := by
  refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
  filter_upwards [hsupp] with q ⟨hq1, hq2⟩ hle
  exact secrecyOutage_lower_event hq1 hq2 hrs hle

/-! ### Fubini Integral Representation and Beta-Prime Closed Form -/

/-- Secrecy outage probability lower bound `SOP_L` defined by integrating the legitimate Gamma
CDF `P(k_B, 2^{R_S} γ_E / (avgSnrB * θ_B))` against the eavesdropper Gamma density. -/
def sopLowerBound (p : SecrecyLinkParams) : ℝ :=
  ∫ γE in Set.Ioi (0 : ℝ),
    TauCeti.regularizedGamma p.kb ((2 : ℝ) ^ p.rs * γE / (p.avgSnrB * p.θb)) *
      ProbabilityTheory.gammaPDFReal p.ke p.rateE γE

/-- Unfolding lemma for `sopLowerBound`. -/
theorem sopLowerBound_def (p : SecrecyLinkParams) :
    sopLowerBound p =
      ∫ γE in Set.Ioi (0 : ℝ),
        TauCeti.regularizedGamma p.kb ((2 : ℝ) ^ p.rs * γE / (p.avgSnrB * p.θb)) *
          ProbabilityTheory.gammaPDFReal p.ke p.rateE γE := rfl

/-- On `(0, ∞)`, the `sopLowerBound` integrand agrees with the explicit Gamma density formula. -/
theorem sopLowerBound_integrand_eq (p : SecrecyLinkParams) {γE : ℝ} (hγE : 0 < γE) :
    TauCeti.regularizedGamma p.kb ((2 : ℝ) ^ p.rs * γE / (p.avgSnrB * p.θb)) *
        ProbabilityTheory.gammaPDFReal p.ke p.rateE γE =
      TauCeti.regularizedGamma p.kb ((2 : ℝ) ^ p.rs * γE / (p.avgSnrB * p.θb)) *
        (γE ^ (p.ke - 1) / (Real.Gamma p.ke * (p.avgSnrE * p.θe) ^ p.ke) *
          Real.exp (-γE / (p.avgSnrE * p.θe))) := by
  congr 1
  have hE : 0 < p.avgSnrE * p.θe := mul_pos p.avgSnrE_pos p.thetae_pos
  have hGamma : Real.Gamma p.ke ≠ 0 := (Real.Gamma_pos_of_pos p.ke_pos).ne'
  have hpow : (p.avgSnrE * p.θe) ^ p.ke ≠ 0 := (Real.rpow_pos_of_pos hE p.ke).ne'
  have hexp : -(1 / (p.avgSnrE * p.θe) * γE) = -γE / (p.avgSnrE * p.θe) := by ring
  rw [ProbabilityTheory.gammaPDFReal, ite_eq_left hγE.le, p.rateE_def,
    Real.div_rpow zero_le_one hE.le, Real.one_rpow, hexp]
  field_simp [hGamma, hpow]

/-- Explicit integral representation of `sopLowerBound` using the closed-form Gamma density. -/
theorem sopLowerBound_eq_integral_explicit (p : SecrecyLinkParams) :
    sopLowerBound p =
      ∫ γE in Set.Ioi (0 : ℝ),
        TauCeti.regularizedGamma p.kb ((2 : ℝ) ^ p.rs * γE / (p.avgSnrB * p.θb)) *
          (γE ^ (p.ke - 1) / (Real.Gamma p.ke * (p.avgSnrE * p.θe) ^ p.ke) *
            Real.exp (-γE / (p.avgSnrE * p.θe))) := by
  rw [sopLowerBound_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun γE hγE =>
    sopLowerBound_integrand_eq p hγE

/-- Fubini representation: `sopLowerBound p` equals the probability of `γ_B ≤ 2 ^ R_S * γ_E`
under the independent product of the legitimate and eavesdropper Gamma laws. -/
theorem sopLowerBound_eq_prod_measureReal (p : SecrecyLinkParams) :
    sopLowerBound p =
      ((ProbabilityTheory.gammaMeasure p.kb p.rateB).prod
        (ProbabilityTheory.gammaMeasure p.ke p.rateE)).real
        {q | q.1 ≤ (2 : ℝ) ^ p.rs * q.2} := by
  let μB := ProbabilityTheory.gammaMeasure p.kb p.rateB
  let μE := ProbabilityTheory.gammaMeasure p.ke p.rateE
  have hprobB : IsProbabilityMeasure μB :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure p.kb_pos p.rateB_pos
  have hprobE : IsProbabilityMeasure μE :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure p.ke_pos p.rateE_pos
  let S : Set (ℝ × ℝ) := {q | q.1 ≤ (2 : ℝ) ^ p.rs * q.2}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_fst (measurable_snd.const_mul _)
  have hint : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) (μB.prod μE) :=
    (integrable_const (1 : ℝ)).indicator hS
  have hinner : ∀ γE : ℝ,
      (∫ γB : ℝ, S.indicator (1 : ℝ × ℝ → ℝ) (γB, γE) ∂μB) =
        TauCeti.regularizedGamma p.kb ((2 : ℝ) ^ p.rs * γE / (p.avgSnrB * p.θb)) := by
    intro γE
    have hind : (fun γB : ℝ => S.indicator (1 : ℝ × ℝ → ℝ) (γB, γE)) =
        (Set.Iic ((2 : ℝ) ^ p.rs * γE)).indicator (1 : ℝ → ℝ) := by
      ext γB
      by_cases h : γB ≤ (2 : ℝ) ^ p.rs * γE
      · have h1 : (γB, γE) ∈ S := h
        have h2 : γB ∈ Set.Iic ((2 : ℝ) ^ p.rs * γE) := h
        simp [h1, h2]
      · have h1 : (γB, γE) ∉ S := h
        have h2 : γB ∉ Set.Iic ((2 : ℝ) ^ p.rs * γE) := h
        simp [h1, h2]
    have harg : p.rateB * ((2 : ℝ) ^ p.rs * γE) =
        (2 : ℝ) ^ p.rs * γE / (p.avgSnrB * p.θb) := by
      rw [p.rateB_def]
      ring
    rw [hind, integral_indicator_one measurableSet_Iic,
      TauCeti.Probability.measureReal_Iic_gammaMeasure p.kb_pos p.rateB_pos, harg]
  have hcompl : ∀ γE ∉ Set.Ici (0 : ℝ),
      TauCeti.regularizedGamma p.kb ((2 : ℝ) ^ p.rs * γE / (p.avgSnrB * p.θb)) *
        ProbabilityTheory.gammaPDFReal p.ke p.rateE γE = 0 := by
    intro γE hγE
    have hlt : γE < 0 := not_le.mp (by simpa using hγE)
    rw [ProbabilityTheory.gammaPDFReal, ite_eq_right (not_le.mpr hlt), mul_zero]
  symm
  calc
    (μB.prod μE).real S
        = ∫ q, S.indicator (1 : ℝ × ℝ → ℝ) q ∂(μB.prod μE) :=
          (integral_indicator_one hS).symm
    _ = ∫ γE, ∫ γB, S.indicator (1 : ℝ × ℝ → ℝ) (γB, γE) ∂μB ∂μE :=
          integral_prod_symm _ hint
    _ = ∫ γE, TauCeti.regularizedGamma p.kb ((2 : ℝ) ^ p.rs * γE / (p.avgSnrB * p.θb)) ∂μE :=
          integral_congr_ae (ae_of_all _ hinner)
    _ = ∫ γE,
          TauCeti.regularizedGamma p.kb ((2 : ℝ) ^ p.rs * γE / (p.avgSnrB * p.θb)) *
            ProbabilityTheory.gammaPDFReal p.ke p.rateE γE := by
          rw [TauCeti.Probability.integral_gammaMeasure_eq p.ke_pos p.rateE_pos]
          refine integral_congr_ae (ae_of_all _ fun γE => ?_)
          dsimp only
          rw [smul_eq_mul, mul_comm]
    _ = ∫ γE in Set.Ici (0 : ℝ),
          TauCeti.regularizedGamma p.kb ((2 : ℝ) ^ p.rs * γE / (p.avgSnrB * p.θb)) *
            ProbabilityTheory.gammaPDFReal p.ke p.rateE γE :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).symm
    _ = sopLowerBound p := by
          rw [integral_Ici_eq_integral_Ioi, sopLowerBound_def]

/-- Lower-bound inequality `SOP_L ≤ SOP`: for any joint probability measure `μ` on `ℝ × ℝ`
with independent Gamma marginals `gammaMeasure p.kb p.rateB` and `gammaMeasure p.ke p.rateE`
and `0 < p.rs`, `sopLowerBound p ≤ μ.real {q | secrecyCapacity q.1 q.2 < p.rs}`. -/
theorem sopLowerBound_le_exactSOP (p : SecrecyLinkParams) (hrs : 0 < p.rs)
    {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hindep : ProbabilityTheory.IndepFun Prod.fst Prod.snd μ)
    (hB : μ.map Prod.fst = ProbabilityTheory.gammaMeasure p.kb p.rateB)
    (hE : μ.map Prod.snd = ProbabilityTheory.gammaMeasure p.ke p.rateE) :
    sopLowerBound p ≤ μ.real {q | secrecyCapacity q.1 q.2 < p.rs} := by
  have hprod : μ = (ProbabilityTheory.gammaMeasure p.kb p.rateB).prod
      (ProbabilityTheory.gammaMeasure p.ke p.rateE) := by
    have hlaw := hindep.hasLaw_prod
      ⟨measurable_fst.aemeasurable, hB⟩ ⟨measurable_snd.aemeasurable, hE⟩
    simpa [Measure.map_id] using hlaw.map_eq
  have hsupp : ∀ᵐ q ∂μ, 0 ≤ q.1 ∧ 0 ≤ q.2 := by
    rw [hprod]
    filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure] with q hq
    exact ⟨hq.1.le, hq.2.le⟩
  rw [sopLowerBound_eq_prod_measureReal p, ← hprod]
  exact measureReal_thresh_le_secrecyOutage hsupp hrs

/-- Random-variable form of `SOP_L ≤ SOP` on an arbitrary probability space `(Ω, P)` for
independent Gamma-distributed SNRs `γ_B` and `γ_E` and `0 < p.rs`. -/
theorem sopLowerBound_le_exactSOP_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γB γE : Ω → ℝ} (p : SecrecyLinkParams) (hrs : 0 < p.rs)
    (hindep : ProbabilityTheory.IndepFun γB γE P)
    (hB : ProbabilityTheory.HasLaw γB (ProbabilityTheory.gammaMeasure p.kb p.rateB) P)
    (hE : ProbabilityTheory.HasLaw γE (ProbabilityTheory.gammaMeasure p.ke p.rateE) P) :
    sopLowerBound p ≤ P.real {ω | secrecyCapacity (γB ω) (γE ω) < p.rs} := by
  have hjoint := hindep.hasLaw_prod hB hE
  let μ := P.map (fun ω => (γB ω, γE ω))
  have hμ : μ = (ProbabilityTheory.gammaMeasure p.kb p.rateB).prod
      (ProbabilityTheory.gammaMeasure p.ke p.rateE) := hjoint.map_eq
  have hsupp : ∀ᵐ q ∂μ, 0 ≤ q.1 ∧ 0 ≤ q.2 := by
    rw [hμ]
    filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure] with q hq
    exact ⟨hq.1.le, hq.2.le⟩
  have hset : MeasurableSet {q : ℝ × ℝ | secrecyCapacity q.1 q.2 < p.rs} := by
    have hcap : Measurable (fun q : ℝ × ℝ => secrecyCapacity q.1 q.2) := by
      unfold secrecyCapacity channelCapacity
      simp only [Real.logb]
      fun_prop
    exact measurableSet_lt hcap measurable_const
  calc
    sopLowerBound p
        = μ.real {q | q.1 ≤ (2 : ℝ) ^ p.rs * q.2} := by
          rw [sopLowerBound_eq_prod_measureReal p, hμ]
    _ ≤ μ.real {q | secrecyCapacity q.1 q.2 < p.rs} :=
          measureReal_thresh_le_secrecyOutage hsupp hrs
    _ = P.real {ω | secrecyCapacity (γB ω) (γE ω) < p.rs} := by
          rw [map_measureReal_apply_of_aemeasurable
            (hB.aemeasurable.prodMk hE.aemeasurable) hset]
          rfl

/-- Beta-prime cumulative distribution function representation of `sopLowerBound`:
`sopLowerBound p = cdf (betaPrimeMeasure p.kb p.ke) p.threshRatio`. -/
theorem sopLowerBound_eq_cdf_betaPrime (p : SecrecyLinkParams) :
    sopLowerBound p =
      ProbabilityTheory.cdf (TauCeti.Probability.betaPrimeMeasure p.kb p.ke) p.threshRatio := by
  let μB := ProbabilityTheory.gammaMeasure p.kb p.rateB
  let μE := ProbabilityTheory.gammaMeasure p.ke p.rateE
  let μ1B := ProbabilityTheory.gammaMeasure p.kb 1
  let μ1E := ProbabilityTheory.gammaMeasure p.ke 1
  have hprobB : IsProbabilityMeasure μB :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure p.kb_pos p.rateB_pos
  have hprobE : IsProbabilityMeasure μE :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure p.ke_pos p.rateE_pos
  have hprob1B : IsProbabilityMeasure μ1B :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure p.kb_pos one_pos
  have hprob1E : IsProbabilityMeasure μ1E :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure p.ke_pos one_pos
  have hprobBP : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure p.kb p.ke) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure p.kb_pos p.ke_pos
  let f : ℝ × ℝ → ℝ × ℝ := Prod.map (p.rateB * ·) (p.rateE * ·)
  have hf : Measurable f := (measurable_const_mul p.rateB).prodMap (measurable_const_mul p.rateE)
  have hmap_prod : (μB.prod μE).map f = μ1B.prod μ1E := by
    dsimp only [f]
    rw [← Measure.map_prod_map μB μE (measurable_const_mul p.rateB) (measurable_const_mul p.rateE),
      TauCeti.Probability.gammaMeasure_map_const_mul p.rateB_pos,
      TauCeti.Probability.gammaMeasure_map_const_mul p.rateE_pos,
      div_self p.rateB_pos.ne', div_self p.rateE_pos.ne']
  let T : Set (ℝ × ℝ) := {z | z.1 ≤ p.threshRatio * z.2}
  have hT : MeasurableSet T := measurableSet_le measurable_fst (measurable_snd.const_mul _)
  have hpre : f ⁻¹' T = {q : ℝ × ℝ | q.1 ≤ (2 : ℝ) ^ p.rs * q.2} := by
    ext q
    simp only [mem_preimage, T, mem_ofPred_eq, f]
    have hcoeff : p.threshRatio * (p.rateE * q.2) = p.rateB * ((2 : ℝ) ^ p.rs * q.2) := by
      rw [p.threshRatio_def, p.rho_def, p.rateB_def, p.rateE_def]
      field_simp [p.avgSnrB_pos.ne', p.thetab_pos.ne', p.avgSnrE_pos.ne', p.thetae_pos.ne']
    dsimp only [Prod.map]
    rw [hcoeff, mul_le_mul_iff_right₀ p.rateB_pos]
  have hae : {z : ℝ × ℝ | z.1 / z.2 ≤ p.threshRatio} =ᵐ[μ1B.prod μ1E] T := by
    filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure] with z hz
    exact div_le_iff₀ hz.2
  have hdiv : Measurable (fun z : ℝ × ℝ => z.1 / z.2) := measurable_fst.div measurable_snd
  have hpre_div : {z : ℝ × ℝ | z.1 / z.2 ≤ p.threshRatio} =
      (fun z : ℝ × ℝ => z.1 / z.2) ⁻¹' Set.Iic p.threshRatio := rfl
  rw [sopLowerBound_eq_prod_measureReal p, ← hpre, ← map_measureReal_apply hf hT,
    hmap_prod, ← measureReal_congr hae, hpre_div, ← map_measureReal_apply hdiv measurableSet_Iic,
    TauCeti.Probability.map_div_gammaMeasure p.kb_pos p.ke_pos one_pos,
    ← ProbabilityTheory.cdf_eq_real]

/-- Regularized incomplete Beta closed form for `sopLowerBound`:
`sopLowerBound p = I_{c / (1 + c)}(k_B, k_E)` with `c = p.threshRatio`. -/
theorem sopLowerBound_eq_regularizedIncompleteBeta (p : SecrecyLinkParams) :
    sopLowerBound p =
      TauCeti.regularizedIncompleteBeta p.kb p.ke (p.threshRatio / (1 + p.threshRatio)) := by
  rw [sopLowerBound_eq_cdf_betaPrime p,
    TauCeti.Probability.cdf_betaPrimeMeasure_eq p.kb_pos p.ke_pos p.threshRatio,
    ite_eq_right (not_le.mpr p.threshRatio_pos)]

/-! ### Gauss Hypergeometric Evaluations and Global Analytic Continuation -/

private lemma integral_beta_prefix_eq_mul_euler {a b x : ℝ} (ha : 0 < a)
    (hx0 : 0 < x) (hx1 : x < 1) :
    ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1) =
      x ^ a / a * ordinaryHypergeometric a (1 - b) (1 + a) x := by
  have hac : a < 1 + a := by linarith
  have hx_abs : |x| < 1 := by rwa [abs_of_pos hx0]
  have hhg := Real.ordinaryHypergeometric_eq_euler_integral (1 - b) ha hac hx_abs
  have hgamma : Real.Gamma (1 + a) / (Real.Gamma a * Real.Gamma ((1 + a) - a)) = a := by
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    rw [add_sub_cancel_right, Real.Gamma_one, mul_one, add_comm 1 a,
      Real.Gamma_add_one ha.ne', mul_div_cancel_right₀ a hGa]
  have hint_eq :
      (∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - u) ^ ((1 + a) - a - 1) * (1 - x * u) ^ (-(1 - b))) =
        ∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - x * u) ^ (b - 1) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hexp1 : (1 + a) - a - 1 = 0 := by ring
    have hexp2 : -(1 - b) = b - 1 := by ring
    rw [hexp1, Real.rpow_zero, mul_one, hexp2]
  rw [hgamma, hint_eq] at hhg
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) hx0.ne' (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  have hfactor :
      (∫ u in (0 : ℝ)..1, (x * u) ^ (a - 1) * (1 - x * u) ^ (b - 1)) =
        x ^ (a - 1) * ∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - x * u) ^ (b - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    rw [Real.mul_rpow hx0.le hu.1]
    ring
  have hxpow : x * x ^ (a - 1) = x ^ a := by
    calc
      x * x ^ (a - 1) = x ^ (1 : ℝ) * x ^ (a - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (a - 1)) := (Real.rpow_add hx0 1 (a - 1)).symm
      _ = x ^ a := by ring_nf
  have hsub : ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1) =
      x ^ a * ∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - x * u) ^ (b - 1) := by
    have hmul := congrArg (x * ·) hcomp
    rw [← mul_assoc, mul_inv_cancel₀ hx0.ne', one_mul, hfactor, ← mul_assoc, hxpow] at hmul
    exact hmul.symm
  rw [hsub, hhg]
  field_simp [ha.ne']

private lemma integral_beta_prefix_eq_rpow_mul_mobius {a b c : ℝ} (hc : 0 < c) :
    ∫ t in (0 : ℝ)..(c / (1 + c)), t ^ (a - 1) * (1 - t) ^ (b - 1) =
      c ^ a * ∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 + c * u) ^ (-(a + b)) := by
  let x := c / (1 + c)
  have hx0 : 0 < x := div_pos hc (by linarith)
  have hx1 : x < 1 := (div_lt_one (by linarith)).mpr (lt_one_add c)
  let φ : ℝ → ℝ := fun u => (c * u) / (1 + c * u)
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt φ (c / (1 + c * u) ^ 2) (Set.Ioo (0 : ℝ) 1) u := by
    intro u hu
    have hden : 1 + c * u ≠ 0 := by nlinarith [hu.1]
    have h1 : HasDerivAt (fun v : ℝ => c * v) c u := by
      simpa using (hasDerivAt_id u).const_mul c
    have h2 : HasDerivAt (fun v : ℝ => 1 + c * v) c u := by
      simpa using h1.const_add (1 : ℝ)
    have hdiv := h1.div h2 hden
    have hval : (c * (1 + c * u) - (c * u) * c) / (1 + c * u) ^ 2 = c / (1 + c * u) ^ 2 := by
      ring
    rw [hval] at hdiv
    exact hdiv.hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioo (0 : ℝ) 1) := by
    intro u hu v hv huv
    have hu_den : 1 + c * u ≠ 0 := by nlinarith [hu.1]
    have hv_den : 1 + c * v ≠ 0 := by nlinarith [hv.1]
    dsimp only [φ] at huv
    rw [div_eq_div_iff hu_den hv_den] at huv
    have hcv : c * u = c * v := by linear_combination huv
    exact mul_left_cancel₀ hc.ne' hcv
  have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) x := by
    ext t
    simp only [mem_image, mem_Ioo, φ, x]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      have hden : 0 < 1 + c * u := by nlinarith
      refine ⟨div_pos (mul_pos hc hu0) hden, ?_⟩
      rw [div_lt_div_iff₀ hden (by linarith)]
      nlinarith
    · rintro ⟨ht0, ht1⟩
      have ht_lt1 : t < 1 := ht1.trans hx1
      have h1t : 0 < 1 - t := sub_pos.mpr ht_lt1
      have hnum : t < c * (1 - t) := by
        rw [lt_div_iff₀ (by linarith)] at ht1
        linarith
      refine ⟨t / (c * (1 - t)),
        ⟨div_pos ht0 (mul_pos hc h1t), (div_lt_one (mul_pos hc h1t)).mpr hnum⟩, ?_⟩
      have hcu : c * (t / (c * (1 - t))) = t / (1 - t) := by
        field_simp [hc.ne', h1t.ne']
      rw [hcu]
      have h1t_ne : 1 - t ≠ 0 := h1t.ne'
      field_simp [h1t_ne]
      ring
  have hcov : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      |c / (1 + c * u) ^ 2| • (φ u ^ (a - 1) * (1 - φ u) ^ (b - 1)) =
        c ^ a * (u ^ (a - 1) * (1 + c * u) ^ (-(a + b))) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hcu : 0 < c * u := mul_pos hc hu0
    have hden : 0 < 1 + c * u := by linarith
    have habs : |c / (1 + c * u) ^ 2| = c / (1 + c * u) ^ 2 :=
      abs_of_pos (div_pos hc (sq_pos_of_pos hden))
    have h1m : 1 - φ u = (1 + c * u)⁻¹ := by
      dsimp only [φ]
      field_simp [hden.ne']
      ring
    have hφ_pow : φ u ^ (a - 1) = c ^ (a - 1) * u ^ (a - 1) * (1 + c * u) ^ (-(a - 1)) := by
      dsimp only [φ]
      rw [Real.div_rpow hcu.le hden.le, Real.mul_rpow hc.le hu0.le,
        div_eq_mul_inv, Real.rpow_neg hden.le]
    have h1m_pow : (1 - φ u) ^ (b - 1) = (1 + c * u) ^ (-(b - 1)) := by
      rw [h1m, Real.inv_rpow hden.le, Real.rpow_neg hden.le]
    have hjac : c / (1 + c * u) ^ 2 = c * (1 + c * u) ^ (-(2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_two, Real.rpow_neg hden.le]
    have hc_pow : c * c ^ (a - 1) = c ^ a := by
      calc
        c * c ^ (a - 1) = c ^ (1 : ℝ) * c ^ (a - 1) := by rw [Real.rpow_one]
        _ = c ^ (1 + (a - 1)) := (Real.rpow_add hc 1 (a - 1)).symm
        _ = c ^ a := by ring_nf
    have hden_pow : (1 + c * u) ^ (-(2 : ℝ)) * (1 + c * u) ^ (-(a - 1)) *
        (1 + c * u) ^ (-(b - 1)) = (1 + c * u) ^ (-(a + b)) := by
      rw [← Real.rpow_add hden, ← Real.rpow_add hden]
      congr 1
      ring
    rw [smul_eq_mul, habs, hjac, hφ_pow, h1m_pow]
    calc
      c * (1 + c * u) ^ (-(2 : ℝ)) *
          (c ^ (a - 1) * u ^ (a - 1) * (1 + c * u) ^ (-(a - 1)) * (1 + c * u) ^ (-(b - 1)))
          = (c * c ^ (a - 1)) * (u ^ (a - 1) *
              ((1 + c * u) ^ (-(2 : ℝ)) * (1 + c * u) ^ (-(a - 1)) *
                (1 + c * u) ^ (-(b - 1)))) := by
            ring
      _ = c ^ a * (u ^ (a - 1) * (1 + c * u) ^ (-(a + b))) := by
            rw [hc_pow, hden_pow]
  rw [intervalIntegral.integral_of_le hx0.le, integral_Ioc_eq_integral_Ioo,
    ← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    setIntegral_congr_fun measurableSet_Ioo hcov,
    integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]

/-- **Global Gauss hypergeometric representation** of `sopLowerBound`, valid for all link
parameters without upper restriction on `2 ^ R_S * ρ` because `0 < c / (1 + c) < 1`. -/
theorem sopLowerBound_eq_hypergeometric_global (p : SecrecyLinkParams) :
    sopLowerBound p =
      (p.threshRatio / (1 + p.threshRatio)) ^ p.kb /
          (p.kb * ProbabilityTheory.beta p.kb p.ke) *
        ordinaryHypergeometric p.kb (1 - p.ke) (1 + p.kb)
          (p.threshRatio / (1 + p.threshRatio)) := by
  let x := p.threshRatio / (1 + p.threshRatio)
  have hx0 : 0 < x := div_pos p.threshRatio_pos (by linarith [p.threshRatio_pos])
  have hx1 : x < 1 := (div_lt_one (by linarith [p.threshRatio_pos])).mpr (lt_one_add p.threshRatio)
  have hbeta_ne : ProbabilityTheory.beta p.kb p.ke ≠ 0 :=
    (ProbabilityTheory.beta_pos p.kb_pos p.ke_pos).ne'
  rw [sopLowerBound_eq_regularizedIncompleteBeta p,
    TauCeti.regularizedIncompleteBeta_def_of_mem_Icc p.kb_pos p.ke_pos ⟨hx0.le, hx1.le⟩,
    integral_beta_prefix_eq_mul_euler p.kb_pos hx0 hx1]
  dsimp only [x]
  field_simp [p.kb_pos.ne', hbeta_ne]

/-- **Convergent-disk Gauss hypergeometric representation** of `sopLowerBound` for general
shape parameters `(k_B, k_E)` when `2 ^ R_S * ρ < 1`. -/
theorem sopLowerBound_eq_hypergeometric_of_lt_one (p : SecrecyLinkParams)
    (hc : p.threshRatio < 1) :
    sopLowerBound p =
      p.rho ^ p.kb * ((2 : ℝ) ^ (p.kb * p.rs) / (p.kb * ProbabilityTheory.beta p.kb p.ke)) *
        ordinaryHypergeometric (p.kb + p.ke) p.kb (1 + p.kb)
          (-((2 : ℝ) ^ p.rs * p.rho)) := by
  let c := p.threshRatio
  let x := c / (1 + c)
  have hc0 : 0 < c := p.threshRatio_pos
  have hx0 : 0 < x := div_pos hc0 (by linarith)
  have hx1 : x < 1 := (div_lt_one (by linarith)).mpr (lt_one_add c)
  have habs : |-c| < 1 := by
    rw [abs_neg, abs_of_pos hc0]
    exact hc
  have hhg := Real.ordinaryHypergeometric_eq_euler_integral (p.kb + p.ke) p.kb_pos
    (by linarith : p.kb < 1 + p.kb) habs
  have hgamma : Real.Gamma (1 + p.kb) / (Real.Gamma p.kb * Real.Gamma ((1 + p.kb) - p.kb)) =
      p.kb := by
    have hGa : Real.Gamma p.kb ≠ 0 := (Real.Gamma_pos_of_pos p.kb_pos).ne'
    rw [add_sub_cancel_right, Real.Gamma_one, mul_one, add_comm 1 p.kb,
      Real.Gamma_add_one p.kb_pos.ne', mul_div_cancel_right₀ p.kb hGa]
  have hint_eq :
      (∫ u in (0 : ℝ)..1,
          u ^ (p.kb - 1) * (1 - u) ^ ((1 + p.kb) - p.kb - 1) *
            (1 - (-c) * u) ^ (-(p.kb + p.ke))) =
        ∫ u in (0 : ℝ)..1, u ^ (p.kb - 1) * (1 + c * u) ^ (-(p.kb + p.ke)) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hexp : (1 + p.kb) - p.kb - 1 = 0 := by ring
    have harg : 1 - (-c) * u = 1 + c * u := by ring
    rw [hexp, Real.rpow_zero, mul_one, harg]
  rw [hgamma, hint_eq] at hhg
  have hcpow : c ^ p.kb = p.rho ^ p.kb * (2 : ℝ) ^ (p.kb * p.rs) := by
    dsimp only [c]
    rw [p.threshRatio_def, Real.mul_rpow (Real.rpow_pos_of_pos two_pos p.rs).le p.rho_pos.le,
      ← Real.rpow_mul two_pos.le p.rs p.kb, mul_comm p.rs p.kb, mul_comm]
  have hbeta_ne : ProbabilityTheory.beta p.kb p.ke ≠ 0 :=
    (ProbabilityTheory.beta_pos p.kb_pos p.ke_pos).ne'
  rw [sopLowerBound_eq_regularizedIncompleteBeta p,
    TauCeti.regularizedIncompleteBeta_def_of_mem_Icc p.kb_pos p.ke_pos ⟨hx0.le, hx1.le⟩]
  change (∫ t in (0 : ℝ)..x, t ^ (p.kb - 1) * (1 - t) ^ (p.ke - 1)) /
      ProbabilityTheory.beta p.kb p.ke = _
  rw [integral_beta_prefix_eq_rpow_mul_mobius hc0, hcpow,
    ordinaryHypergeometric_symm (p.kb + p.ke) p.kb (1 + p.kb) (-((2 : ℝ) ^ p.rs * p.rho))]
  have hhg' :
      (∫ u in (0 : ℝ)..1, u ^ (p.kb - 1) * (1 + c * u) ^ (-(p.kb + p.ke))) =
        ordinaryHypergeometric p.kb (p.kb + p.ke) (1 + p.kb) (-c) / p.kb := by
    rw [hhg]
    field_simp [p.kb_pos.ne']
  rw [hhg']
  dsimp only [c]
  rw [p.threshRatio_def]
  field_simp [p.kb_pos.ne', hbeta_ne]

/-- **Rayleigh-eavesdropper Gauss hypergeometric specialization** (`k_E = 1`, `2 ^ R_S * ρ < 1`):
`SOP_L = ρ^{k_B} * (2^{k_B R_S} / (k_B * Β(k_B, 1))) * ₂F₁(k_B + 1, k_B; 1 + k_B; -2^{R_S} ρ)`. -/
theorem sopLowerBound_eq_prop2_of_ke_eq_one (p : SecrecyLinkParams) (hke : p.ke = 1)
    (hc : p.threshRatio < 1) :
    sopLowerBound p =
      p.rho ^ p.kb * ((2 : ℝ) ^ (p.kb * p.rs) / (p.kb * ProbabilityTheory.beta p.kb 1)) *
        ordinaryHypergeometric (p.kb + 1) p.kb (1 + p.kb) (-((2 : ℝ) ^ p.rs * p.rho)) := by
  have h := sopLowerBound_eq_hypergeometric_of_lt_one p hc
  rw [hke] at h
  exact h

/-- Simplified hypergeometric specialization at `k_E = 1` using `k_B * Β(k_B, 1) = 1`. -/
theorem sopLowerBound_eq_prop2_simplified_of_ke_eq_one (p : SecrecyLinkParams) (hke : p.ke = 1)
    (hc : p.threshRatio < 1) :
    sopLowerBound p =
      p.rho ^ p.kb * (2 : ℝ) ^ (p.kb * p.rs) *
        ordinaryHypergeometric (p.kb + 1) p.kb (1 + p.kb) (-((2 : ℝ) ^ p.rs * p.rho)) := by
  rw [sopLowerBound_eq_prop2_of_ke_eq_one p hke hc,
    ProbabilityTheory.beta_one_right p.kb_pos, mul_one_div_cancel p.kb_pos.ne', div_one]

/-- **Exact closed-form rational power formula at `k_E = 1`**: for all link parameters (without
any upper bound on `2 ^ R_S * ρ`), `sopLowerBound p = (c / (1 + c)) ^ k_B`. -/
theorem sopLowerBound_eq_rpow_of_ke_eq_one (p : SecrecyLinkParams) (hke : p.ke = 1) :
    sopLowerBound p = (p.threshRatio / (1 + p.threshRatio)) ^ p.kb := by
  have hx0 : 0 ≤ p.threshRatio / (1 + p.threshRatio) :=
    div_nonneg p.threshRatio_pos.le (by linarith [p.threshRatio_pos])
  have hx1 : p.threshRatio / (1 + p.threshRatio) ≤ 1 :=
    (div_le_one (by linarith [p.threshRatio_pos])).mpr (le_add_of_nonneg_left zero_le_one)
  rw [sopLowerBound_eq_regularizedIncompleteBeta p, hke,
    ← TauCeti.Probability.cdf_betaMeasure_eq p.kb_pos one_pos,
    TauCeti.Probability.cdf_betaMeasure_one_right p.kb_pos ⟨hx0, hx1⟩]

/-! ### Qualitative Secrecy Properties, Diversity Scaling, and Benchmark Instantiation -/

/-- Strict positivity of the secrecy outage probability lower bound for all link parameters. -/
theorem sopLowerBound_pos (p : SecrecyLinkParams) : 0 < sopLowerBound p := by
  rw [sopLowerBound_eq_regularizedIncompleteBeta p,
    TauCeti.regularizedIncompleteBeta_pos_iff p.kb_pos p.ke_pos]
  exact div_pos p.threshRatio_pos (by linarith [p.threshRatio_pos])

/-- Strict upper bound `sopLowerBound p < 1` for all link parameters. -/
theorem sopLowerBound_lt_one (p : SecrecyLinkParams) : sopLowerBound p < 1 := by
  rw [sopLowerBound_eq_regularizedIncompleteBeta p,
    TauCeti.regularizedIncompleteBeta_lt_one_iff p.kb_pos p.ke_pos]
  exact (div_lt_one (by linarith [p.threshRatio_pos])).mpr (lt_one_add p.threshRatio)

/-- Strict monotonicity of `sopLowerBound` in the threshold ratio `c = 2 ^ R_S * ρ` when the
shape parameters `(k_B, k_E)` are held fixed. -/
theorem sopLowerBound_strictMono_threshRatio {p₁ p₂ : SecrecyLinkParams}
    (hkb : p₁.kb = p₂.kb) (hke : p₁.ke = p₂.ke) (hc : p₁.threshRatio < p₂.threshRatio) :
    sopLowerBound p₁ < sopLowerBound p₂ := by
  let x₁ := p₁.threshRatio / (1 + p₁.threshRatio)
  let x₂ := p₂.threshRatio / (1 + p₂.threshRatio)
  have hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg p₁.threshRatio_pos.le (by linarith [p₁.threshRatio_pos]),
      (div_le_one (by linarith [p₁.threshRatio_pos])).mpr (le_add_of_nonneg_left zero_le_one)⟩
  have hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg p₂.threshRatio_pos.le (by linarith [p₂.threshRatio_pos]),
      (div_le_one (by linarith [p₂.threshRatio_pos])).mpr (le_add_of_nonneg_left zero_le_one)⟩
  have hxlt : x₁ < x₂ := by
    dsimp only [x₁, x₂]
    rw [div_lt_div_iff₀ (by linarith [p₁.threshRatio_pos]) (by linarith [p₂.threshRatio_pos])]
    linarith
  rw [sopLowerBound_eq_regularizedIncompleteBeta p₁,
    sopLowerBound_eq_regularizedIncompleteBeta p₂, hkb, hke]
  exact TauCeti.strictMonoOn_regularizedIncompleteBeta p₂.kb_pos p₂.ke_pos hx₁ hx₂ hxlt

/-- `sopLowerBound` is strictly increasing in the target secrecy rate `R_S`. -/
theorem sopLowerBound_strictMono_rs (p : SecrecyLinkParams) :
    StrictMono fun rs : ℝ => sopLowerBound (p.withRs rs) := by
  intro rs₁ rs₂ hrs
  refine sopLowerBound_strictMono_threshRatio rfl rfl ?_
  simp only [SecrecyLinkParams.threshRatio_def, SecrecyLinkParams.withRs_rs,
    SecrecyLinkParams.withRs_rho]
  exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hrs) p.rho_pos

/-- `sopLowerBound` strictly increases when `rs` increases and all other parameters match. -/
theorem sopLowerBound_lt_of_rs_lt {p₁ p₂ : SecrecyLinkParams}
    (hkb : p₁.kb = p₂.kb) (hθb : p₁.θb = p₂.θb) (hB : p₁.avgSnrB = p₂.avgSnrB)
    (hke : p₁.ke = p₂.ke) (hθe : p₁.θe = p₂.θe) (hE : p₁.avgSnrE = p₂.avgSnrE)
    (hrs : p₁.rs < p₂.rs) : sopLowerBound p₁ < sopLowerBound p₂ := by
  refine sopLowerBound_strictMono_threshRatio hkb hke ?_
  have hrho : p₁.rho = p₂.rho := by simp only [SecrecyLinkParams.rho_def, hθb, hB, hθe, hE]
  rw [p₁.threshRatio_def, p₂.threshRatio_def, hrho]
  exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hrs) p₂.rho_pos

/-- `sopLowerBound` strictly increases when the eavesdropper average SNR `avgSnrE` increases and
all other parameters match. -/
theorem sopLowerBound_lt_of_avgSnrE_lt {p₁ p₂ : SecrecyLinkParams}
    (hkb : p₁.kb = p₂.kb) (hθb : p₁.θb = p₂.θb) (hB : p₁.avgSnrB = p₂.avgSnrB)
    (hke : p₁.ke = p₂.ke) (hθe : p₁.θe = p₂.θe) (hrs : p₁.rs = p₂.rs)
    (hE : p₁.avgSnrE < p₂.avgSnrE) : sopLowerBound p₁ < sopLowerBound p₂ := by
  refine sopLowerBound_strictMono_threshRatio hkb hke ?_
  rw [p₁.threshRatio_def, p₂.threshRatio_def, hrs, p₁.rho_def, p₂.rho_def, hθb, hB, hθe]
  refine mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos two_pos p₂.rs)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hE p₂.thetae_pos)
    (mul_pos p₂.avgSnrB_pos p₂.thetab_pos)

/-- `sopLowerBound` strictly decreases when the legitimate average SNR `avgSnrB` increases and
all other parameters match. -/
theorem sopLowerBound_lt_of_avgSnrB_lt {p₁ p₂ : SecrecyLinkParams}
    (hkb : p₁.kb = p₂.kb) (hθb : p₁.θb = p₂.θb) (hke : p₁.ke = p₂.ke)
    (hθe : p₁.θe = p₂.θe) (hE : p₁.avgSnrE = p₂.avgSnrE) (hrs : p₁.rs = p₂.rs)
    (hB : p₁.avgSnrB < p₂.avgSnrB) : sopLowerBound p₂ < sopLowerBound p₁ := by
  refine sopLowerBound_strictMono_threshRatio hkb.symm hke.symm ?_
  rw [p₁.threshRatio_def, p₂.threshRatio_def, hrs, p₁.rho_def, p₂.rho_def, hθb, hθe, hE]
  refine mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos two_pos p₂.rs)
  exact div_lt_div_of_pos_left (mul_pos p₂.avgSnrE_pos p₂.thetae_pos)
    (mul_pos p₁.avgSnrB_pos p₂.thetab_pos) (mul_lt_mul_of_pos_right hB p₂.thetab_pos)

/-- At `k_E = 1`, `sopLowerBound` strictly decreases as the legitimate diversity shape `k_B`
increases. -/
theorem sopLowerBound_strictAnti_kb_of_ke_eq_one (p : SecrecyLinkParams) (hke : p.ke = 1)
    {kb₁ kb₂ : ℝ} (h₁ : 0 < kb₁) (h₂ : 0 < kb₂) (hk : kb₁ < kb₂) :
    sopLowerBound (p.withKb h₂) < sopLowerBound (p.withKb h₁) := by
  have hx0 : 0 < p.threshRatio / (1 + p.threshRatio) :=
    div_pos p.threshRatio_pos (by linarith [p.threshRatio_pos])
  have hx1 : p.threshRatio / (1 + p.threshRatio) < 1 :=
    (div_lt_one (by linarith [p.threshRatio_pos])).mpr (lt_one_add p.threshRatio)
  rw [sopLowerBound_eq_rpow_of_ke_eq_one (p.withKb h₂) hke,
    sopLowerBound_eq_rpow_of_ke_eq_one (p.withKb h₁) hke]
  simp only [SecrecyLinkParams.withKb_kb, SecrecyLinkParams.withKb_threshRatio]
  exact Real.rpow_lt_rpow_of_exponent_gt hx0 hx1 hk

/-- Exponential decay of `sopLowerBound` in `k_B → ∞` when `k_E = 1`. -/
theorem tendsto_sopLowerBound_kb_atTop_of_ke_eq_one (p : SecrecyLinkParams) (hke : p.ke = 1) :
    Tendsto (fun kb : ℝ => if h : 0 < kb then sopLowerBound (p.withKb h) else 0)
      atTop (𝓝 0) := by
  let x := p.threshRatio / (1 + p.threshRatio)
  have hx0 : 0 < x := div_pos p.threshRatio_pos (by linarith [p.threshRatio_pos])
  have hx1 : x < 1 := (div_lt_one (by linarith [p.threshRatio_pos])).mpr (lt_one_add p.threshRatio)
  have hlim : Tendsto (fun kb : ℝ => x ^ kb) atTop (𝓝 0) := by
    have hlog : Real.log x < 0 := Real.log_neg hx0 hx1
    have hfun : (fun kb : ℝ => x ^ kb) = fun kb : ℝ => Real.exp (Real.log x * kb) := by
      ext kb
      exact Real.rpow_def_of_pos hx0 kb
    rw [hfun]
    exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hlog tendsto_id)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with kb hkb
  rw [dite_eq_left hkb, sopLowerBound_eq_rpow_of_ke_eq_one (p.withKb hkb) hke]
  simp [x]

/-- High-SNR diversity-order upper bound at `k_E = 1`:
`sopLowerBound p ≤ ((2 ^ R_S * avgSnrE * θ_E) / θ_B) ^ k_B * avgSnrB ^ (-k_B)`. -/
theorem sopLowerBound_le_of_ke_eq_one (p : SecrecyLinkParams) (hke : p.ke = 1) :
    sopLowerBound p ≤
      ((2 : ℝ) ^ p.rs * (p.avgSnrE * p.θe) / p.θb) ^ p.kb * p.avgSnrB ^ (-p.kb) := by
  have hx_nonneg : 0 ≤ p.threshRatio / (1 + p.threshRatio) :=
    div_nonneg p.threshRatio_pos.le (by linarith [p.threshRatio_pos])
  have hx_le : p.threshRatio / (1 + p.threshRatio) ≤ p.threshRatio :=
    div_le_self p.threshRatio_pos.le (by linarith [p.threshRatio_pos])
  have hfactor : p.threshRatio =
      ((2 : ℝ) ^ p.rs * (p.avgSnrE * p.θe) / p.θb) * p.avgSnrB⁻¹ := by
    rw [p.threshRatio_def, p.rho_def]
    field_simp [p.thetab_pos.ne', p.avgSnrB_pos.ne']
  have hbase_nonneg : 0 ≤ (2 : ℝ) ^ p.rs * (p.avgSnrE * p.θe) / p.θb := by
    positivity [Real.rpow_pos_of_pos two_pos p.rs, p.avgSnrE_pos, p.thetae_pos, p.thetab_pos]
  rw [sopLowerBound_eq_rpow_of_ke_eq_one p hke]
  calc
    (p.threshRatio / (1 + p.threshRatio)) ^ p.kb
        ≤ p.threshRatio ^ p.kb := Real.rpow_le_rpow hx_nonneg hx_le p.kb_pos.le
    _ = (((2 : ℝ) ^ p.rs * (p.avgSnrE * p.θe) / p.θb) * p.avgSnrB⁻¹) ^ p.kb := by
          rw [hfactor]
    _ = ((2 : ℝ) ^ p.rs * (p.avgSnrE * p.θe) / p.θb) ^ p.kb * (p.avgSnrB⁻¹) ^ p.kb :=
          Real.mul_rpow hbase_nonneg (inv_nonneg.mpr p.avgSnrB_pos.le)
    _ = ((2 : ℝ) ^ p.rs * (p.avgSnrE * p.θe) / p.θb) ^ p.kb * p.avgSnrB ^ (-p.kb) := by
          rw [Real.inv_rpow p.avgSnrB_pos.le, Real.rpow_neg p.avgSnrB_pos.le]

/-- Elementary power-law upper bound on the regularized incomplete Beta function on `[0, 1 / 2]`
for arbitrary positive shapes `(a, b)`. -/
theorem regularizedIncompleteBeta_le_of_le_half {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    TauCeti.regularizedIncompleteBeta a b x ≤
      max 1 ((2 : ℝ) ^ (1 - b)) / (a * ProbabilityTheory.beta a b) * x ^ a := by
  let M := max 1 ((2 : ℝ) ^ (1 - b))
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_left 1 _)
  have hint_lhs : IntervalIntegrable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 x :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb ⟨le_rfl, zero_le_one⟩
      ⟨hx0, hx1.trans (by norm_num)⟩
  have hint_rhs : IntervalIntegrable (fun t : ℝ => M * t ^ (a - 1)) volume 0 x :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < a - 1)).const_mul M
  have hmono :
      (∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) ≤
        ∫ t in (0 : ℝ)..x, M * t ^ (a - 1) := by
    refine intervalIntegral.integral_mono_on hx0 hint_lhs hint_rhs fun t ht => ?_
    have ht0 : 0 ≤ t := ht.1
    have ht_half : t ≤ 1 / 2 := ht.2.trans hx1
    have h1t_ge : (1 : ℝ) / 2 ≤ 1 - t := by linarith
    have h1t_le : 1 - t ≤ 1 := by linarith
    have hpow_le : (1 - t) ^ (b - 1) ≤ M := by
      rcases le_or_gt 1 b with hb1 | hb1
      · exact (Real.rpow_le_one (by linarith) h1t_le (by linarith)).trans (le_max_left 1 _)
      · have h2 : ((1 : ℝ) / 2) ^ (b - 1) = (2 : ℝ) ^ (1 - b) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
          congr 1
          ring
        exact (Real.rpow_le_rpow_of_nonpos (by norm_num) h1t_ge (by linarith)).trans
          (h2 ▸ le_max_right 1 _)
    calc
      t ^ (a - 1) * (1 - t) ^ (b - 1)
          ≤ t ^ (a - 1) * M := mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg ht0 _)
      _ = M * t ^ (a - 1) := mul_comm _ _
  have hrhs_eval : ∫ t in (0 : ℝ)..x, M * t ^ (a - 1) = M * (x ^ a / a) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < a - 1)),
      sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]
  have hbeta_pos : 0 < ProbabilityTheory.beta a b := ProbabilityTheory.beta_pos ha hb
  rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha hb ⟨hx0, hx1.trans (by norm_num)⟩]
  calc
    (∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) / ProbabilityTheory.beta a b
        ≤ (M * (x ^ a / a)) / ProbabilityTheory.beta a b :=
          div_le_div_of_nonneg_right (hmono.trans_eq hrhs_eval) hbeta_pos.le
    _ = M / (a * ProbabilityTheory.beta a b) * x ^ a := by
          field_simp [ha.ne', hbeta_pos.ne']

/-- General-`(k_B, k_E)` high-SNR diversity-order upper bound whenever `p.threshRatio ≤ 1`. -/
theorem sopLowerBound_le_of_threshRatio_le_one (p : SecrecyLinkParams)
    (hc : p.threshRatio ≤ 1) :
    sopLowerBound p ≤
      max 1 ((2 : ℝ) ^ (1 - p.ke)) / (p.kb * ProbabilityTheory.beta p.kb p.ke) *
        ((2 : ℝ) ^ p.rs * (p.avgSnrE * p.θe) / p.θb) ^ p.kb * p.avgSnrB ^ (-p.kb) := by
  let x := p.threshRatio / (1 + p.threshRatio)
  have hx0 : 0 ≤ x := div_nonneg p.threshRatio_pos.le (by linarith [p.threshRatio_pos])
  have hx_half : x ≤ 1 / 2 := by
    dsimp only [x]
    rw [div_le_div_iff₀ (by linarith [p.threshRatio_pos]) (by norm_num)]
    linarith
  have hx_le_c : x ≤ p.threshRatio :=
    div_le_self p.threshRatio_pos.le (by linarith [p.threshRatio_pos])
  have hfactor : p.threshRatio =
      ((2 : ℝ) ^ p.rs * (p.avgSnrE * p.θe) / p.θb) * p.avgSnrB⁻¹ := by
    rw [p.threshRatio_def, p.rho_def]
    field_simp [p.thetab_pos.ne', p.avgSnrB_pos.ne']
  have hbase_nonneg : 0 ≤ (2 : ℝ) ^ p.rs * (p.avgSnrE * p.θe) / p.θb := by
    positivity [Real.rpow_pos_of_pos two_pos p.rs, p.avgSnrE_pos, p.thetae_pos, p.thetab_pos]
  have hconst_nonneg :
      0 ≤ max 1 ((2 : ℝ) ^ (1 - p.ke)) / (p.kb * ProbabilityTheory.beta p.kb p.ke) :=
    div_nonneg (le_trans zero_le_one (le_max_left 1 _))
      (mul_pos p.kb_pos (ProbabilityTheory.beta_pos p.kb_pos p.ke_pos)).le
  have hcpow : p.threshRatio ^ p.kb =
      ((2 : ℝ) ^ p.rs * (p.avgSnrE * p.θe) / p.θb) ^ p.kb * p.avgSnrB ^ (-p.kb) := by
    rw [hfactor, Real.mul_rpow hbase_nonneg (inv_nonneg.mpr p.avgSnrB_pos.le),
      Real.inv_rpow p.avgSnrB_pos.le, Real.rpow_neg p.avgSnrB_pos.le]
  rw [sopLowerBound_eq_regularizedIncompleteBeta p]
  calc
    TauCeti.regularizedIncompleteBeta p.kb p.ke x
        ≤ max 1 ((2 : ℝ) ^ (1 - p.ke)) / (p.kb * ProbabilityTheory.beta p.kb p.ke) * x ^ p.kb :=
          regularizedIncompleteBeta_le_of_le_half p.kb_pos p.ke_pos hx0 hx_half
    _ ≤ max 1 ((2 : ℝ) ^ (1 - p.ke)) / (p.kb * ProbabilityTheory.beta p.kb p.ke) *
          p.threshRatio ^ p.kb :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0 hx_le_c p.kb_pos.le) hconst_nonneg
    _ = max 1 ((2 : ℝ) ^ (1 - p.ke)) / (p.kb * ProbabilityTheory.beta p.kb p.ke) *
          ((2 : ℝ) ^ p.rs * (p.avgSnrE * p.θe) / p.θb) ^ p.kb * p.avgSnrB ^ (-p.kb) := by
          rw [hcpow]
          ring

/-- Asymptotic diversity-order scaling `SOP_L = O(avgSnrB ^ (-k_B))` as `avgSnrB → ∞` for
arbitrary positive link shapes `(k_B, k_E)`. -/
theorem sopLowerBound_isBigO_rpow_neg_kb (p : SecrecyLinkParams) :
    (fun snrB : ℝ => if h : 0 < snrB then sopLowerBound (p.withAvgSnrB h) else 0) =O[atTop]
      fun snrB : ℝ => snrB ^ (-p.kb) := by
  let A := (2 : ℝ) ^ p.rs * (p.avgSnrE * p.θe) / p.θb
  let C := max 1 ((2 : ℝ) ^ (1 - p.ke)) / (p.kb * ProbabilityTheory.beta p.kb p.ke) * A ^ p.kb
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 A)] with snrB hsnrB
  have h1 : 1 ≤ snrB := (le_max_left 1 A).trans hsnrB
  have hA : A ≤ snrB := (le_max_right 1 A).trans hsnrB
  have hpos : 0 < snrB := lt_of_lt_of_le zero_lt_one h1
  let p' := p.withAvgSnrB hpos
  have hc : p'.threshRatio ≤ 1 := by
    have hcoeff : p'.threshRatio = A / snrB := by
      dsimp only [p', A]
      rw [SecrecyLinkParams.threshRatio_def, SecrecyLinkParams.rho_def]
      simp only [SecrecyLinkParams.withAvgSnrB]
      field_simp [p.thetab_pos.ne', hpos.ne']
    rw [hcoeff]
    exact (div_le_one hpos).mpr hA
  have hbound := sopLowerBound_le_of_threshRatio_le_one p' hc
  have hnonneg : 0 ≤ sopLowerBound p' := (sopLowerBound_pos p').le
  have hrpow_nonneg : 0 ≤ snrB ^ (-p.kb) := Real.rpow_nonneg hpos.le (-p.kb)
  rw [dite_eq_left hpos, Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hrpow_nonneg]
  simpa only [p', SecrecyLinkParams.withAvgSnrB, C, A] using hbound

/-- High-SNR vanishing limit: `sopLowerBound` converges to `0` as `avgSnrB → ∞`. -/
theorem tendsto_sopLowerBound_avgSnrB_atTop (p : SecrecyLinkParams) :
    Tendsto (fun snrB : ℝ => if h : 0 < snrB then sopLowerBound (p.withAvgSnrB h) else 0)
      atTop (𝓝 0) := by
  have hzero : Tendsto (fun snrB : ℝ => snrB ^ (-p.kb)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop p.kb_pos
  exact (sopLowerBound_isBigO_rpow_neg_kb p).trans_tendsto hzero

/-! ### Benchmark Instantiation -/

/-- Benchmark link parameters with `R_S = 1`, `avgSnrE = 10 ^ 1.2` (`12` dB),
`avgSnrB = 10 ^ 2` (`20` dB), `k_B = 4`, `k_E = 1`, and unit scales `θ_B = θ_E = 1`. -/
def benchmarkSecrecyLinkParams : SecrecyLinkParams where
  kb := 4
  θb := 1
  avgSnrB := (10 : ℝ) ^ (2 : ℝ)
  ke := 1
  θe := 1
  avgSnrE := (10 : ℝ) ^ (1.2 : ℝ)
  rs := 1
  kb_pos := by norm_num
  thetab_pos := by norm_num
  avgSnrB_pos := by positivity
  ke_pos := by norm_num
  thetae_pos := by norm_num
  avgSnrE_pos := by positivity

/-- Unfolding lemma for `benchmarkSecrecyLinkParams`. -/
theorem benchmarkSecrecyLinkParams_def :
    benchmarkSecrecyLinkParams =
      { kb := 4, θb := 1, avgSnrB := (10 : ℝ) ^ (2 : ℝ), ke := 1, θe := 1,
        avgSnrE := (10 : ℝ) ^ (1.2 : ℝ), rs := 1,
        kb_pos := by norm_num, thetab_pos := by norm_num, avgSnrB_pos := by positivity,
        ke_pos := by norm_num, thetae_pos := by norm_num, avgSnrE_pos := by positivity } := rfl

/-- Legitimate shape parameter of the benchmark link. -/
@[simp] theorem benchmarkSecrecyLinkParams_kb : benchmarkSecrecyLinkParams.kb = 4 := rfl

/-- Legitimate scale parameter of the benchmark link. -/
@[simp] theorem benchmarkSecrecyLinkParams_thetab : benchmarkSecrecyLinkParams.θb = 1 := rfl

/-- Legitimate average SNR of the benchmark link. -/
@[simp] theorem benchmarkSecrecyLinkParams_avgSnrB :
    benchmarkSecrecyLinkParams.avgSnrB = (10 : ℝ) ^ (2 : ℝ) := rfl

/-- Eavesdropper shape parameter of the benchmark link. -/
@[simp] theorem benchmarkSecrecyLinkParams_ke : benchmarkSecrecyLinkParams.ke = 1 := rfl

/-- Eavesdropper scale parameter of the benchmark link. -/
@[simp] theorem benchmarkSecrecyLinkParams_thetae : benchmarkSecrecyLinkParams.θe = 1 := rfl

/-- Eavesdropper average SNR of the benchmark link. -/
@[simp] theorem benchmarkSecrecyLinkParams_avgSnrE :
    benchmarkSecrecyLinkParams.avgSnrE = (10 : ℝ) ^ (1.2 : ℝ) := rfl

/-- Target secrecy rate of the benchmark link. -/
@[simp] theorem benchmarkSecrecyLinkParams_rs : benchmarkSecrecyLinkParams.rs = 1 := rfl

/-- The benchmark secrecy outage lower bound is strictly positive. -/
theorem benchmarkSecrecyLinkParams_pos : 0 < sopLowerBound benchmarkSecrecyLinkParams :=
  sopLowerBound_pos benchmarkSecrecyLinkParams

/-- The benchmark secrecy outage lower bound is strictly less than `1`. -/
theorem benchmarkSecrecyLinkParams_lt_one : sopLowerBound benchmarkSecrecyLinkParams < 1 :=
  sopLowerBound_lt_one benchmarkSecrecyLinkParams

/-- The benchmark parameters satisfy `2 ^ R_S * ρ < 1`, placing the hypergeometric series
strictly inside its open unit disk of convergence. -/
theorem benchmarkSecrecyLinkParams_threshRatio_lt_one :
    benchmarkSecrecyLinkParams.threshRatio < 1 := by
  have h10 : (0 : ℝ) < 10 := by norm_num
  have hpow5 : (2 : ℝ) ^ 5 < ((10 : ℝ) ^ (0.8 : ℝ)) ^ 5 := by
    rw [← Real.rpow_natCast ((10 : ℝ) ^ (0.8 : ℝ)) 5, ← Real.rpow_mul h10.le]
    norm_num
  have h2_lt : (2 : ℝ) < (10 : ℝ) ^ (0.8 : ℝ) :=
    (pow_lt_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg h10.le _) (by norm_num)).mp hpow5
  have hrho : benchmarkSecrecyLinkParams.rho = ((10 : ℝ) ^ (0.8 : ℝ))⁻¹ := by
    rw [SecrecyLinkParams.rho_def]
    simp only [benchmarkSecrecyLinkParams]
    rw [mul_one, mul_one, ← Real.rpow_sub h10, ← Real.rpow_neg h10.le]
    norm_num
  rw [SecrecyLinkParams.threshRatio_def, benchmarkSecrecyLinkParams_rs, Real.rpow_one, hrho,
    ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos h10 0.8)]
  exact h2_lt

/-- Exact closed-form evaluation of `sopLowerBound` on the benchmark link parameters. -/
theorem benchmarkSecrecyLinkParams_sopLowerBound_eq :
    sopLowerBound benchmarkSecrecyLinkParams =
      (benchmarkSecrecyLinkParams.threshRatio / (1 + benchmarkSecrecyLinkParams.threshRatio)) ^
        (4 : ℝ) :=
  sopLowerBound_eq_rpow_of_ke_eq_one benchmarkSecrecyLinkParams rfl

/-- Gauss hypergeometric evaluation of `sopLowerBound` on the benchmark link parameters. -/
theorem benchmarkSecrecyLinkParams_sopLowerBound_eq_hypergeometric :
    sopLowerBound benchmarkSecrecyLinkParams =
      benchmarkSecrecyLinkParams.rho ^ (4 : ℝ) *
        ((2 : ℝ) ^ ((4 : ℝ) * (1 : ℝ)) / ((4 : ℝ) * ProbabilityTheory.beta (4 : ℝ) (1 : ℝ))) *
        ordinaryHypergeometric ((4 : ℝ) + 1) (4 : ℝ) (1 + (4 : ℝ))
          (-((2 : ℝ) ^ (1 : ℝ) * benchmarkSecrecyLinkParams.rho)) := by
  simpa only [benchmarkSecrecyLinkParams_kb, benchmarkSecrecyLinkParams_rs] using
    sopLowerBound_eq_prop2_of_ke_eq_one benchmarkSecrecyLinkParams rfl
      benchmarkSecrecyLinkParams_threshRatio_lt_one

/-- Verification of `SOP_L ≤ SOP` on the canonical independent Gamma product law for the
benchmark link parameters. -/
theorem benchmarkSecrecyLinkParams_le_exactSOP :
    sopLowerBound benchmarkSecrecyLinkParams ≤
      ((ProbabilityTheory.gammaMeasure benchmarkSecrecyLinkParams.kb
          benchmarkSecrecyLinkParams.rateB).prod
        (ProbabilityTheory.gammaMeasure benchmarkSecrecyLinkParams.ke
          benchmarkSecrecyLinkParams.rateE)).real
        {q | secrecyCapacity q.1 q.2 < benchmarkSecrecyLinkParams.rs} := by
  let μB := ProbabilityTheory.gammaMeasure benchmarkSecrecyLinkParams.kb
    benchmarkSecrecyLinkParams.rateB
  let μE := ProbabilityTheory.gammaMeasure benchmarkSecrecyLinkParams.ke
    benchmarkSecrecyLinkParams.rateE
  have hprobB : IsProbabilityMeasure μB :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure benchmarkSecrecyLinkParams.kb_pos
      benchmarkSecrecyLinkParams.rateB_pos
  have hprobE : IsProbabilityMeasure μE :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure benchmarkSecrecyLinkParams.ke_pos
      benchmarkSecrecyLinkParams.rateE_pos
  have hsupp : ∀ᵐ q ∂(μB.prod μE), 0 ≤ q.1 ∧ 0 ≤ q.2 := by
    filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure] with q hq
    exact ⟨hq.1.le, hq.2.le⟩
  rw [sopLowerBound_eq_prod_measureReal benchmarkSecrecyLinkParams]
  exact measureReal_thresh_le_secrecyOutage hsupp (by norm_num : (0 : ℝ) < 1)

end Papers.arxiv_2511_18675
