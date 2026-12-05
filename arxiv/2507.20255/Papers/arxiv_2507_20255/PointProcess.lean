module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brendon McBain, Yi Hong, Emanuele Viterbo,
   "Stochastic Channel Models for Satellite Mega-Constellations", arXiv:2507.20255 (v1),
   https://arxiv.org/abs/2507.20255, DOI: https://doi.org/10.1109/TCOMM.2025.3591171. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Rayleigh
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2507_20255.Defs

/-!
# Marked Non-Homogeneous Binomial Point Process and Stochastic Channel Quantities

This module defines the probability measures of the marked mega-constellation
non-homogeneous binomial point process (NBPP), visible-cap probabilities, conditional
visible-satellite signal laws and densities, and global channel spread quantities from
Sections IV–V of `arXiv:2507.20255v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2507.20255».polarAnglePDF`, `polarAngleMeasure`, `polarAngleCDF`,
  `azimuthMeasure`, `directionMarkMeasure`, `satellitePosMeasure`,
  `markedSatelliteMeasure`, `nbppMeasure`: marked NBPP probability measures.
* `Papers.«arxiv-2507.20255».capProb`, `capProbCosDeriv`, `satSuccessProb`,
  `visibleCount`, `availabilityProb`: visible-cap probability and binomial counts.
* `Papers.«arxiv-2507.20255».visibleSatMeasure`, `visibleGainRV`, `visibleDelayRV`,
  `visibleDopplerRV`, `visibleMarkRV`, `visibleGainLaw`, `visibleDelayLaw`,
  `visibleDopplerLaw`, `visibleDopplerCondMeasure`, `visibleDopplerCondLaw`,
  `visibleDelayDopplerCondLaw`, `visibleGainPDF`, `visibleDelayPDF`: conditional laws
  and densities of visible-satellite signal parameters.
* `Papers.«arxiv-2507.20255».avgChannelGainSq`, `pathLossDB`, `meanDelay`,
  `rmsDelaySpread`, `meanDoppler`, `rmsDopplerSpread`, `channelSpreadFactor`:
  global channel spread parameters.

## Source correspondence

* `main.tex` (`arXiv:2507.20255v1`):
  - Mega-constellation NBPP (Definition 1) and cap probability (`\label{thm:p_cap}`):
    lines 313–448, 697–725.
  - Global channel parameters (Definition 3) and Rayleigh fading
    (`\label{appendix:Rayleigh_fading}`): lines 584–602, 647, 784–812.

## Formalization notes

* In `capProbCosDeriv`, the polar-angle integration interval is `[|ϕu - σ|, ϕu + σ]`
  rather than `[max 0 (σ₁ - ϕu), σ₁ + ϕu]`; see `CapProbability.lean` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2507_20255

open MeasureTheory ProbabilityTheory Real
open scoped Interval

/-! ### Marked non-homogeneous binomial point process (NBPP) and cap probability -/

/-- Probability density function `f_Φ(ϕ) = \sin ϕ / (π \sqrt{\sin^2 ϕ - \cos^2 b})` of a
satellite's polar angle on `(\overline{b}, π - \overline{b})` and `0` elsewhere. -/
noncomputable def polarAnglePDF (b ϕ : ℝ) : ℝ :=
  if ϕ ∈ Set.Ioo (polarInclination b) (Real.pi - polarInclination b) then
    Real.sin ϕ / (Real.pi * √(Real.sin ϕ ^ 2 - Real.cos b ^ 2))
  else 0

theorem polarAnglePDF_def :
    polarAnglePDF = fun b ϕ ↦
      if ϕ ∈ Set.Ioo (polarInclination b) (Real.pi - polarInclination b) then
        Real.sin ϕ / (Real.pi * √(Real.sin ϕ ^ 2 - Real.cos b ^ 2))
      else 0 := by rfl

@[simp]
theorem polarAnglePDF_apply (b ϕ : ℝ) :
    polarAnglePDF b ϕ =
      if ϕ ∈ Set.Ioo (polarInclination b) (Real.pi - polarInclination b) then
        Real.sin ϕ / (Real.pi * √(Real.sin ϕ ^ 2 - Real.cos b ^ 2))
      else 0 := by rfl

/-- Distribution of the polar angle `Φ` on `ℝ` with Lebesgue density `polarAnglePDF b`. -/
noncomputable def polarAngleMeasure (b : ℝ) : Measure ℝ :=
  volume.withDensity (fun ϕ ↦ ENNReal.ofReal (polarAnglePDF b ϕ))

theorem polarAngleMeasure_def (b : ℝ) :
    polarAngleMeasure b =
      volume.withDensity (fun ϕ ↦ ENNReal.ofReal (polarAnglePDF b ϕ)) := by rfl

/-- Cumulative distribution function `F_Φ` of `polarAngleMeasure b`. -/
noncomputable def polarAngleCDF (b ϕ : ℝ) : ℝ :=
  ProbabilityTheory.cdf (polarAngleMeasure b) ϕ

theorem polarAngleCDF_def :
    polarAngleCDF = fun b ϕ ↦ ProbabilityTheory.cdf (polarAngleMeasure b) ϕ := by rfl

@[simp]
theorem polarAngleCDF_apply (b ϕ : ℝ) :
    polarAngleCDF b ϕ = ProbabilityTheory.cdf (polarAngleMeasure b) ϕ := by rfl

/-- Continuous uniform distribution of the rotational (azimuthal) angle `Θ` on `[0, 2π]`. -/
noncomputable def azimuthMeasure : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Icc 0 (2 * Real.pi))

theorem azimuthMeasure_def :
    azimuthMeasure = ProbabilityTheory.cond volume (Set.Icc 0 (2 * Real.pi)) := by rfl

/-- Uniform distribution of the binary orbital direction mark `A` on `{1, -1}`. -/
noncomputable def directionMarkMeasure : Measure ℝ :=
  ProbabilityTheory.uniformOn ({1, -1} : Set ℝ)

theorem directionMarkMeasure_def :
    directionMarkMeasure = ProbabilityTheory.uniformOn ({1, -1} : Set ℝ) := by rfl

/-- Joint position distribution of `(Θ, Φ)` for a single NBPP satellite. -/
noncomputable def satellitePosMeasure (b : ℝ) : Measure (ℝ × ℝ) :=
  azimuthMeasure.prod (polarAngleMeasure b)

theorem satellitePosMeasure_def (b : ℝ) :
    satellitePosMeasure b = azimuthMeasure.prod (polarAngleMeasure b) := by rfl

/-- Joint marked distribution of `((Θ, Φ), A)` for a single NBPP satellite. -/
noncomputable def markedSatelliteMeasure (b : ℝ) : Measure ((ℝ × ℝ) × ℝ) :=
  (satellitePosMeasure b).prod directionMarkMeasure

theorem markedSatelliteMeasure_def (b : ℝ) :
    markedSatelliteMeasure b = (satellitePosMeasure b).prod directionMarkMeasure := by rfl

/-- Product probability measure of the `N`-satellite marked mega-constellation NBPP. -/
noncomputable def nbppMeasure (N : ℕ) (b : ℝ) : Measure (Fin N → (ℝ × ℝ) × ℝ) :=
  Measure.pi (fun _ : Fin N ↦ markedSatelliteMeasure b)

theorem nbppMeasure_def (N : ℕ) (b : ℝ) :
    nbppMeasure N b = Measure.pi (fun _ : Fin N ↦ markedSatelliteMeasure b) := by rfl

/-- Average fraction (probability) `p_cap(σ)` of satellites lying in the visible cap of
central angle `σ` around user polar angle `ϕu`. -/
noncomputable def capProb (b ϕu σ : ℝ) : ℝ :=
  (satellitePosMeasure b).real (visibleCap b ϕu σ)

theorem capProb_def :
    capProb = fun b ϕu σ ↦ (satellitePosMeasure b).real (visibleCap b ϕu σ) := by rfl

@[simp]
theorem capProb_apply (b ϕu σ : ℝ) :
    capProb b ϕu σ = (satellitePosMeasure b).real (visibleCap b ϕu σ) := by rfl

/-- Single-satellite visibility probability `p_sat = p_cap(σ₁)`. -/
noncomputable def satSuccessProb (b ϕu σ₁ : ℝ) : ℝ :=
  capProb b ϕu σ₁

theorem satSuccessProb_def :
    satSuccessProb = fun b ϕu σ₁ ↦ capProb b ϕu σ₁ := by rfl

@[simp]
theorem satSuccessProb_apply (b ϕu σ₁ : ℝ) :
    satSuccessProb b ϕu σ₁ = capProb b ϕu σ₁ := by rfl

/-- Number of visible satellites among `N` marked satellites in configuration `ω`. -/
noncomputable def visibleCount (b ϕu σ₁ : ℝ) {N : ℕ} (ω : Fin N → (ℝ × ℝ) × ℝ) : ℕ :=
  ∑ i : Fin N, (visibleCap b ϕu σ₁).indicator 1 (ω i).1

theorem visibleCount_def (b ϕu σ₁ : ℝ) {N : ℕ} (ω : Fin N → (ℝ × ℝ) × ℝ) :
    visibleCount b ϕu σ₁ ω =
      ∑ i : Fin N, (visibleCap b ϕu σ₁).indicator 1 (ω i).1 := by rfl

@[simp]
theorem visibleCount_apply (b ϕu σ₁ : ℝ) {N : ℕ} (ω : Fin N → (ℝ × ℝ) × ℝ) :
    visibleCount b ϕu σ₁ ω =
      ∑ i : Fin N, (visibleCap b ϕu σ₁).indicator 1 (ω i).1 := by rfl

/-- Constellation availability probability `p_a = 1 - (1 - p_sat)^N` that at least one of
the `N` satellites lies in the user's visible cap. -/
noncomputable def availabilityProb (N : ℕ) (b ϕu σ₁ : ℝ) : ℝ :=
  1 - (1 - satSuccessProb b ϕu σ₁) ^ N

theorem availabilityProb_def :
    availabilityProb = fun N b ϕu σ₁ ↦ 1 - (1 - satSuccessProb b ϕu σ₁) ^ N := by rfl

@[simp]
theorem availabilityProb_apply (N : ℕ) (b ϕu σ₁ : ℝ) :
    availabilityProb N b ϕu σ₁ = 1 - (1 - satSuccessProb b ϕu σ₁) ^ N := by rfl

/-- Derivative `p'_cap(σ)` of `p_cap(σ)` with respect to `\cos σ`. -/
noncomputable def capProbCosDeriv (b ϕu σ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ ϕ in |ϕu - σ|..(ϕu + σ),
      polarAnglePDF b ϕ * capArcLengthCosDeriv ϕu (Real.cos σ) ϕ

theorem capProbCosDeriv_def :
    capProbCosDeriv = fun b ϕu σ ↦
      (1 / (2 * Real.pi)) *
        ∫ ϕ in |ϕu - σ|..(ϕu + σ),
          polarAnglePDF b ϕ * capArcLengthCosDeriv ϕu (Real.cos σ) ϕ := by rfl

@[simp]
theorem capProbCosDeriv_apply (b ϕu σ : ℝ) :
    capProbCosDeriv b ϕu σ =
      (1 / (2 * Real.pi)) *
        ∫ ϕ in |ϕu - σ|..(ϕu + σ),
          polarAnglePDF b ϕ * capArcLengthCosDeriv ϕu (Real.cos σ) ϕ := by rfl

/-! ### Conditional visible-satellite random variables, laws, and densities -/

/-- Conditional distribution of a single marked NBPP satellite `((Θ, Φ), A)` given that
`(Θ, Φ)` lies in `visibleCap b ϕu σ₁`. -/
noncomputable def visibleSatMeasure (b ϕu σ₁ : ℝ) : Measure ((ℝ × ℝ) × ℝ) :=
  ProbabilityTheory.cond (markedSatelliteMeasure b) (Prod.fst ⁻¹' visibleCap b ϕu σ₁)

theorem visibleSatMeasure_def (b ϕu σ₁ : ℝ) :
    visibleSatMeasure b ϕu σ₁ =
      ProbabilityTheory.cond (markedSatelliteMeasure b) (Prod.fst ⁻¹' visibleCap b ϕu σ₁) := by rfl

/-- Channel gain random variable `\overline{G}` on the marked satellite space. -/
noncomputable def visibleGainRV (r R ϕu : ℝ) (ω : (ℝ × ℝ) × ℝ) : ℝ :=
  channelGain r R (centralAngle ϕu ω.1.1 ω.1.2)

theorem visibleGainRV_def (r R ϕu : ℝ) :
    visibleGainRV r R ϕu = fun ω ↦ channelGain r R (centralAngle ϕu ω.1.1 ω.1.2) := by rfl

@[simp]
theorem visibleGainRV_apply (r R ϕu : ℝ) (ω : (ℝ × ℝ) × ℝ) :
    visibleGainRV r R ϕu ω = channelGain r R (centralAngle ϕu ω.1.1 ω.1.2) := by rfl

/-- Propagation delay random variable `\overline{T}` on the marked satellite space. -/
noncomputable def visibleDelayRV (r R c ϕu : ℝ) (ω : (ℝ × ℝ) × ℝ) : ℝ :=
  propDelay r R c (centralAngle ϕu ω.1.1 ω.1.2)

theorem visibleDelayRV_def (r R c ϕu : ℝ) :
    visibleDelayRV r R c ϕu = fun ω ↦ propDelay r R c (centralAngle ϕu ω.1.1 ω.1.2) := by rfl

@[simp]
theorem visibleDelayRV_apply (r R c ϕu : ℝ) (ω : (ℝ × ℝ) × ℝ) :
    visibleDelayRV r R c ϕu ω = propDelay r R c (centralAngle ϕu ω.1.1 ω.1.2) := by rfl

/-- Normalised Doppler shift random variable `\overline{V}` on the marked satellite
space. -/
noncomputable def visibleDopplerRV (r R v b ϕu : ℝ) (ω : (ℝ × ℝ) × ℝ) : ℝ :=
  dopplerShift r R v b ϕu ω.2 ω.1.1 ω.1.2

theorem visibleDopplerRV_def (r R v b ϕu : ℝ) :
    visibleDopplerRV r R v b ϕu = fun ω ↦ dopplerShift r R v b ϕu ω.2 ω.1.1 ω.1.2 := by rfl

@[simp]
theorem visibleDopplerRV_apply (r R v b ϕu : ℝ) (ω : (ℝ × ℝ) × ℝ) :
    visibleDopplerRV r R v b ϕu ω = dopplerShift r R v b ϕu ω.2 ω.1.1 ω.1.2 := by rfl

/-- Ascending/descending mark projection `A` on the marked satellite space. -/
def visibleMarkRV (ω : (ℝ × ℝ) × ℝ) : ℝ :=
  ω.2

theorem visibleMarkRV_def : visibleMarkRV = fun ω ↦ ω.2 := by rfl

@[simp]
theorem visibleMarkRV_apply (ω : (ℝ × ℝ) × ℝ) : visibleMarkRV ω = ω.2 := by rfl

/-- Pushforward law of visible satellite gain `\overline{G}`. -/
noncomputable def visibleGainLaw (r R b ϕu σ₁ : ℝ) : Measure ℝ :=
  (visibleSatMeasure b ϕu σ₁).map (visibleGainRV r R ϕu)

theorem visibleGainLaw_def (r R b ϕu σ₁ : ℝ) :
    visibleGainLaw r R b ϕu σ₁ =
      (visibleSatMeasure b ϕu σ₁).map (visibleGainRV r R ϕu) := by rfl

/-- Pushforward law of visible satellite propagation delay `\overline{T}`. -/
noncomputable def visibleDelayLaw (r R c b ϕu σ₁ : ℝ) : Measure ℝ :=
  (visibleSatMeasure b ϕu σ₁).map (visibleDelayRV r R c ϕu)

theorem visibleDelayLaw_def (r R c b ϕu σ₁ : ℝ) :
    visibleDelayLaw r R c b ϕu σ₁ =
      (visibleSatMeasure b ϕu σ₁).map (visibleDelayRV r R c ϕu) := by rfl

/-- Pushforward law of visible satellite Doppler shift `\overline{V}`. -/
noncomputable def visibleDopplerLaw (r R v b ϕu σ₁ : ℝ) : Measure ℝ :=
  (visibleSatMeasure b ϕu σ₁).map (visibleDopplerRV r R v b ϕu)

theorem visibleDopplerLaw_def (r R v b ϕu σ₁ : ℝ) :
    visibleDopplerLaw r R v b ϕu σ₁ =
      (visibleSatMeasure b ϕu σ₁).map (visibleDopplerRV r R v b ϕu) := by rfl

/-- Visible satellite measure further conditioned on orbital direction mark `A = a`. -/
noncomputable def visibleDopplerCondMeasure (b ϕu σ₁ a : ℝ) : Measure ((ℝ × ℝ) × ℝ) :=
  ProbabilityTheory.cond (visibleSatMeasure b ϕu σ₁) {ω | visibleMarkRV ω = a}

theorem visibleDopplerCondMeasure_def (b ϕu σ₁ a : ℝ) :
    visibleDopplerCondMeasure b ϕu σ₁ a =
      ProbabilityTheory.cond (visibleSatMeasure b ϕu σ₁) {ω | visibleMarkRV ω = a} := by rfl

/-- Conditional distribution of `\overline{V}` given a visible satellite with mark
`A = a`. -/
noncomputable def visibleDopplerCondLaw (r R v b ϕu σ₁ a : ℝ) : Measure ℝ :=
  (visibleDopplerCondMeasure b ϕu σ₁ a).map (visibleDopplerRV r R v b ϕu)

theorem visibleDopplerCondLaw_def (r R v b ϕu σ₁ a : ℝ) :
    visibleDopplerCondLaw r R v b ϕu σ₁ a =
      (visibleDopplerCondMeasure b ϕu σ₁ a).map (visibleDopplerRV r R v b ϕu) := by rfl

/-- Joint conditional distribution of `(\overline{V}, \overline{T})` given a visible
satellite with mark `A = a`. -/
noncomputable def visibleDelayDopplerCondLaw (r R c v b ϕu σ₁ a : ℝ) :
    Measure (ℝ × ℝ) :=
  (visibleDopplerCondMeasure b ϕu σ₁ a).map
    (fun ω ↦ (visibleDopplerRV r R v b ϕu ω, visibleDelayRV r R c ϕu ω))

theorem visibleDelayDopplerCondLaw_def (r R c v b ϕu σ₁ a : ℝ) :
    visibleDelayDopplerCondLaw r R c v b ϕu σ₁ a =
      (visibleDopplerCondMeasure b ϕu σ₁ a).map
        (fun ω ↦ (visibleDopplerRV r R v b ϕu ω, visibleDelayRV r R c ϕu ω)) := by rfl

/-- Probability density function `f_{\overline{G}}(g)` of visible satellite gain on
`(G(σ₁), G(σmin))` and `0` elsewhere. -/
noncomputable def visibleGainPDF (r R b ϕu σ₁ g : ℝ) : ℝ :=
  if g ∈ Set.Ioo (channelGain r R σ₁) (channelGain r R (minCentralAngle b ϕu)) then
    -(1 / (2 * g ^ 2 * r * R)) *
      (capProbCosDeriv b ϕu (channelGainInv r R g) / satSuccessProb b ϕu σ₁)
  else 0

theorem visibleGainPDF_def :
    visibleGainPDF = fun r R b ϕu σ₁ g ↦
      if g ∈ Set.Ioo (channelGain r R σ₁) (channelGain r R (minCentralAngle b ϕu)) then
        -(1 / (2 * g ^ 2 * r * R)) *
          (capProbCosDeriv b ϕu (channelGainInv r R g) / satSuccessProb b ϕu σ₁)
      else 0 := by rfl

@[simp]
theorem visibleGainPDF_apply (r R b ϕu σ₁ g : ℝ) :
    visibleGainPDF r R b ϕu σ₁ g =
      if g ∈ Set.Ioo (channelGain r R σ₁) (channelGain r R (minCentralAngle b ϕu)) then
        -(1 / (2 * g ^ 2 * r * R)) *
          (capProbCosDeriv b ϕu (channelGainInv r R g) / satSuccessProb b ϕu σ₁)
      else 0 := by rfl

/-- Probability density function `f_{\overline{T}}(τ)` of visible satellite propagation
delay on `(T(σmin), T(σ₁))` and `0` elsewhere. -/
noncomputable def visibleDelayPDF (r R c b ϕu σ₁ τ : ℝ) : ℝ :=
  if τ ∈ Set.Ioo (propDelay r R c (minCentralAngle b ϕu)) (propDelay r R c σ₁) then
    -(c ^ 2 * τ / (r * R)) *
      (capProbCosDeriv b ϕu (propDelayInv r R c τ) / satSuccessProb b ϕu σ₁)
  else 0

theorem visibleDelayPDF_def :
    visibleDelayPDF = fun r R c b ϕu σ₁ τ ↦
      if τ ∈ Set.Ioo (propDelay r R c (minCentralAngle b ϕu)) (propDelay r R c σ₁) then
        -(c ^ 2 * τ / (r * R)) *
          (capProbCosDeriv b ϕu (propDelayInv r R c τ) / satSuccessProb b ϕu σ₁)
      else 0 := by rfl

@[simp]
theorem visibleDelayPDF_apply (r R c b ϕu σ₁ τ : ℝ) :
    visibleDelayPDF r R c b ϕu σ₁ τ =
      if τ ∈ Set.Ioo (propDelay r R c (minCentralAngle b ϕu)) (propDelay r R c σ₁) then
        -(c ^ 2 * τ / (r * R)) *
          (capProbCosDeriv b ϕu (propDelayInv r R c τ) / satSuccessProb b ϕu σ₁)
      else 0 := by rfl

/-! ### Global channel parameters and Rayleigh fading -/

/-- Average channel power gain `ρ² = p_a E[\overline{G}]` of the satellite channel. -/
noncomputable def avgChannelGainSq (N : ℕ) (r R b ϕu σ₁ : ℝ) : ℝ :=
  availabilityProb N b ϕu σ₁ * ∫ ω, visibleGainRV r R ϕu ω ∂(visibleSatMeasure b ϕu σ₁)

theorem avgChannelGainSq_def :
    avgChannelGainSq = fun N r R b ϕu σ₁ ↦
      availabilityProb N b ϕu σ₁ *
        ∫ ω, visibleGainRV r R ϕu ω ∂(visibleSatMeasure b ϕu σ₁) := by rfl

@[simp]
theorem avgChannelGainSq_apply (N : ℕ) (r R b ϕu σ₁ : ℝ) :
    avgChannelGainSq N r R b ϕu σ₁ =
      availabilityProb N b ϕu σ₁ *
        ∫ ω, visibleGainRV r R ϕu ω ∂(visibleSatMeasure b ϕu σ₁) := by rfl

/-- Channel path loss in decibels `P_L = -10 \log_{10}(ρ²)`. -/
noncomputable def pathLossDB (N : ℕ) (r R b ϕu σ₁ : ℝ) : ℝ :=
  -10 * Real.logb 10 (avgChannelGainSq N r R b ϕu σ₁)

theorem pathLossDB_def :
    pathLossDB = fun N r R b ϕu σ₁ ↦
      -10 * Real.logb 10 (avgChannelGainSq N r R b ϕu σ₁) := by rfl

@[simp]
theorem pathLossDB_apply (N : ℕ) (r R b ϕu σ₁ : ℝ) :
    pathLossDB N r R b ϕu σ₁ =
      -10 * Real.logb 10 (avgChannelGainSq N r R b ϕu σ₁) := by rfl

/-- Power-weighted mean propagation delay
`\overline{τ} = (p_a / ρ²) E[\overline{T} · \overline{G}]`. -/
noncomputable def meanDelay (N : ℕ) (r R c b ϕu σ₁ : ℝ) : ℝ :=
  (availabilityProb N b ϕu σ₁ / avgChannelGainSq N r R b ϕu σ₁) *
    ∫ ω, visibleDelayRV r R c ϕu ω * visibleGainRV r R ϕu ω ∂(visibleSatMeasure b ϕu σ₁)

theorem meanDelay_def :
    meanDelay = fun N r R c b ϕu σ₁ ↦
      (availabilityProb N b ϕu σ₁ / avgChannelGainSq N r R b ϕu σ₁) *
        ∫ ω, visibleDelayRV r R c ϕu ω * visibleGainRV r R ϕu ω
          ∂(visibleSatMeasure b ϕu σ₁) := by rfl

@[simp]
theorem meanDelay_apply (N : ℕ) (r R c b ϕu σ₁ : ℝ) :
    meanDelay N r R c b ϕu σ₁ =
      (availabilityProb N b ϕu σ₁ / avgChannelGainSq N r R b ϕu σ₁) *
        ∫ ω, visibleDelayRV r R c ϕu ω * visibleGainRV r R ϕu ω
          ∂(visibleSatMeasure b ϕu σ₁) := by rfl

/-- Root-mean-square delay spread
`σ_τ = ρ⁻¹ \sqrt{p_a E[(\overline{T} - \overline{τ})² \overline{G}]}`. -/
noncomputable def rmsDelaySpread (N : ℕ) (r R c b ϕu σ₁ : ℝ) : ℝ :=
  (√(avgChannelGainSq N r R b ϕu σ₁))⁻¹ *
    √(availabilityProb N b ϕu σ₁ *
      ∫ ω, (visibleDelayRV r R c ϕu ω - meanDelay N r R c b ϕu σ₁) ^ 2 *
        visibleGainRV r R ϕu ω ∂(visibleSatMeasure b ϕu σ₁))

theorem rmsDelaySpread_def :
    rmsDelaySpread = fun N r R c b ϕu σ₁ ↦
      (√(avgChannelGainSq N r R b ϕu σ₁))⁻¹ *
        √(availabilityProb N b ϕu σ₁ *
          ∫ ω, (visibleDelayRV r R c ϕu ω - meanDelay N r R c b ϕu σ₁) ^ 2 *
            visibleGainRV r R ϕu ω ∂(visibleSatMeasure b ϕu σ₁)) := by rfl

@[simp]
theorem rmsDelaySpread_apply (N : ℕ) (r R c b ϕu σ₁ : ℝ) :
    rmsDelaySpread N r R c b ϕu σ₁ =
      (√(avgChannelGainSq N r R b ϕu σ₁))⁻¹ *
        √(availabilityProb N b ϕu σ₁ *
          ∫ ω, (visibleDelayRV r R c ϕu ω - meanDelay N r R c b ϕu σ₁) ^ 2 *
            visibleGainRV r R ϕu ω ∂(visibleSatMeasure b ϕu σ₁)) := by rfl

/-- Power-weighted mean normalised Doppler shift
`\overline{ν} = (p_a / ρ²) E[\overline{V} · \overline{G}]`. -/
noncomputable def meanDoppler (N : ℕ) (r R v b ϕu σ₁ : ℝ) : ℝ :=
  (availabilityProb N b ϕu σ₁ / avgChannelGainSq N r R b ϕu σ₁) *
    ∫ ω, visibleDopplerRV r R v b ϕu ω * visibleGainRV r R ϕu ω
      ∂(visibleSatMeasure b ϕu σ₁)

theorem meanDoppler_def :
    meanDoppler = fun N r R v b ϕu σ₁ ↦
      (availabilityProb N b ϕu σ₁ / avgChannelGainSq N r R b ϕu σ₁) *
        ∫ ω, visibleDopplerRV r R v b ϕu ω * visibleGainRV r R ϕu ω
          ∂(visibleSatMeasure b ϕu σ₁) := by rfl

@[simp]
theorem meanDoppler_apply (N : ℕ) (r R v b ϕu σ₁ : ℝ) :
    meanDoppler N r R v b ϕu σ₁ =
      (availabilityProb N b ϕu σ₁ / avgChannelGainSq N r R b ϕu σ₁) *
        ∫ ω, visibleDopplerRV r R v b ϕu ω * visibleGainRV r R ϕu ω
          ∂(visibleSatMeasure b ϕu σ₁) := by rfl

/-- Root-mean-square normalised Doppler spread
`σ_ν = ρ⁻¹ \sqrt{p_a E[\overline{V}² \overline{G}]}`. -/
noncomputable def rmsDopplerSpread (N : ℕ) (r R v b ϕu σ₁ : ℝ) : ℝ :=
  (√(avgChannelGainSq N r R b ϕu σ₁))⁻¹ *
    √(availabilityProb N b ϕu σ₁ *
      ∫ ω, visibleDopplerRV r R v b ϕu ω ^ 2 * visibleGainRV r R ϕu ω
        ∂(visibleSatMeasure b ϕu σ₁))

theorem rmsDopplerSpread_def :
    rmsDopplerSpread = fun N r R v b ϕu σ₁ ↦
      (√(avgChannelGainSq N r R b ϕu σ₁))⁻¹ *
        √(availabilityProb N b ϕu σ₁ *
          ∫ ω, visibleDopplerRV r R v b ϕu ω ^ 2 * visibleGainRV r R ϕu ω
            ∂(visibleSatMeasure b ϕu σ₁)) := by rfl

@[simp]
theorem rmsDopplerSpread_apply (N : ℕ) (r R v b ϕu σ₁ : ℝ) :
    rmsDopplerSpread N r R v b ϕu σ₁ =
      (√(avgChannelGainSq N r R b ϕu σ₁))⁻¹ *
        √(availabilityProb N b ϕu σ₁ *
          ∫ ω, visibleDopplerRV r R v b ϕu ω ^ 2 * visibleGainRV r R ϕu ω
            ∂(visibleSatMeasure b ϕu σ₁)) := by rfl

/-- Delay-Doppler channel spread factor `2 σ_τ σ_ν`. -/
noncomputable def channelSpreadFactor (N : ℕ) (r R c v b ϕu σ₁ : ℝ) : ℝ :=
  2 * rmsDelaySpread N r R c b ϕu σ₁ * rmsDopplerSpread N r R v b ϕu σ₁

theorem channelSpreadFactor_def :
    channelSpreadFactor = fun N r R c v b ϕu σ₁ ↦
      2 * rmsDelaySpread N r R c b ϕu σ₁ * rmsDopplerSpread N r R v b ϕu σ₁ := by rfl

@[simp]
theorem channelSpreadFactor_apply (N : ℕ) (r R c v b ϕu σ₁ : ℝ) :
    channelSpreadFactor N r R c v b ϕu σ₁ =
      2 * rmsDelaySpread N r R c b ϕu σ₁ * rmsDopplerSpread N r R v b ϕu σ₁ := by rfl

end Papers.arxiv_2507_20255
