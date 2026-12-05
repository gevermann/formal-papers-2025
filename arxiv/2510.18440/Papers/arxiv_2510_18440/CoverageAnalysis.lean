module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bach Hung Luu, Samuel Harry Gardner, Sinh
   Cong Lam, Trong Minh Hoang, "Performance of Modified Fractional Frequency Reuse Algorithm in
   Random Ultra Dense Networks", arXiv:2510.18440 (v1), https://arxiv.org/abs/2510.18440.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.MarkedThinning
public import PaperLib.Probability.StochasticGeometry.PlanarShotNoise
public import Papers.arxiv_2510_18440.SystemModel

/-!
# Downlink SIR and Coverage Probability Analysis

This module formalizes Section 2.2 and Section 3 (Equations 12–19) of `arXiv:2510.18440v1`
(*Performance of Modified Fractional Frequency Reuse Algorithm in Random Ultra Dense Networks* by
Bach Hung Luu, Samuel Harry Gardner, Sinh Cong Lam, and Trong Minh Hoang):

1. **Downlink Desired Signal, Intercell Interference, and Conditional SIR (Section 2.2,
   `\label{ici}`, `\label{SIRc}`, `\label{SIRe}`, Equations 12–16)**:
   - Downlink desired signal powers for a cell-center user (`ccuDesiredSignal`, Equation 12) and a
     cell-edge user (`ceuDesiredSignal`, Equation 13), unified into `downlinkDesiredSignal`.
   - Total intercell interference both as a finite-window sum over CCU- and CEU-power interfering
     base-station sets `\theta_c, \theta_e` (`intercellInterference`,
     `intercellInterference_same_power_disjoint`, Equation 14) and as a planar marked Poisson
     Point Process shot-noise functional (`pppIntercellInterference`) with exact Laplace transform
     (`lintegral_expNeg_pppIntercellInterference`).
   - Downlink signal-to-interference ratios `ccuRawSIR`, `ceuRawSIR`, and `downlinkSIR`
     (`\label{SIRc}`, `\label{SIRe}`, Equations 15 and 16).
2. **Coverage Probability and Bayes' Rule Decomposition (Section 3, Equations 17–19)**:
   - Fixed-scenario unconditional coverage probability `coverageProb`
     (`\mathcal{P}(\hat{T}) = \mathbf{P}(SIR > \hat{T})`, Equation 17) and conditional CCU/CEU
     coverage probabilities `ccuCondCoverageProb` (`\mathbf{P}(SIR_c > \hat{T})`) and
     `ceuCondCoverageProb` (`\mathbf{P}(SIR_e > \hat{T})`) defined via `ProbabilityTheory.cond`.
   - Full proofs of the joint-event decomposition (`coverageProb_eq_add_joint`, Equation 19) and
     the Bayes-rule decomposition (`coverageProb_eq_cond_mul_add`,
     `coverageProb_eq_cond_mul_classProb`, Equation 18).
   - Closed-form Rayleigh-fading coverage probability identity for arbitrary random positive
     interference `I` (`coverageProb_eq_integral_exp_randomInterference`) and its deterministic
     specialization (`rayleighCoverageFormula`, `coverageProb_eq_rayleighCoverageFormula`).
   - Unconditional planar-PPP coverage probability (`overallCoverageProb`,
     `overallCCUCondCoverageProb`, `overallCEUCondCoverageProb`) with full random-distance
     joint-event and Bayes' rule decompositions (`overallCoverageProb_eq_add_joint`,
     `overallCoverageProb_eq_cond_mul_add`, `overallCoverageProb_eq_cond_mul_classProb`).

## Main declarations

- `Papers.«arxiv-2510.18440».ccuDesiredSignal`,
  `Papers.«arxiv-2510.18440».ceuDesiredSignal`,
  `Papers.«arxiv-2510.18440».downlinkDesiredSignal`,
  `Papers.«arxiv-2510.18440».intercellInterference`,
  `Papers.«arxiv-2510.18440».pppIntercellInterference`,
  `Papers.«arxiv-2510.18440».lintegral_expNeg_pppIntercellInterference`,
  `Papers.«arxiv-2510.18440».ccuRawSIR`,
  `Papers.«arxiv-2510.18440».ceuRawSIR`,
  `Papers.«arxiv-2510.18440».downlinkSIR`
- `Papers.«arxiv-2510.18440».coverageProb`,
  `Papers.«arxiv-2510.18440».ccuCondCoverageProb`,
  `Papers.«arxiv-2510.18440».ceuCondCoverageProb`,
  `Papers.«arxiv-2510.18440».coverageProb_eq_add_joint`,
  `Papers.«arxiv-2510.18440».coverageProb_eq_cond_mul_add`,
  `Papers.«arxiv-2510.18440».coverageProb_eq_cond_mul_classProb`,
  `Papers.«arxiv-2510.18440».coverageProb_eq_integral_exp_randomInterference`,
  `Papers.«arxiv-2510.18440».rayleighCoverageFormula`,
  `Papers.«arxiv-2510.18440».coverageProb_eq_rayleighCoverageFormula`
- `Papers.«arxiv-2510.18440».overallCoverageProb`,
  `Papers.«arxiv-2510.18440».overallCCUCondCoverageProb`,
  `Papers.«arxiv-2510.18440».overallCEUCondCoverageProb`,
  `Papers.«arxiv-2510.18440».overallCoverageProb_eq_add_joint`,
  `Papers.«arxiv-2510.18440».overallCoverageProb_eq_cond_mul_add`,
  `Papers.«arxiv-2510.18440».overallCoverageProb_eq_cond_mul_classProb`

## Source correspondence

- `manuscript.tex`:
  - Section 2.2, Equations (12)–(13) (lines 152–163): `ccuDesiredSignal`, `ceuDesiredSignal`,
    `downlinkDesiredSignal`.
  - Section 2.2, Equation (14) (`\label{ici}`, lines 165–170): `intercellInterference`,
    `intercellInterference_same_power_disjoint`, `pppIntercellInterference`,
    `lintegral_expNeg_pppIntercellInterference`.
  - Section 2.2, Equations (15)–(16) (`\label{SIRc}`, `\label{SIRe}`, lines 172–184):
    `ccuRawSIR`, `ceuRawSIR`, `downlinkSIR`.
  - Section 3, Equations (17)–(19) (lines 186–200): `coverageProb`, `ccuCondCoverageProb`,
    `ceuCondCoverageProb`, `coverageProb_eq_add_joint`, `coverageProb_eq_cond_mul_add`,
    `coverageProb_eq_cond_mul_classProb`, `coverageProb_eq_integral_exp_randomInterference`,
    `coverageProb_eq_rayleighCoverageFormula`, `overallCoverageProb`,
    `overallCoverageProb_eq_add_joint`, `overallCoverageProb_eq_cond_mul_add`,
    `overallCoverageProb_eq_cond_mul_classProb`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_18440

/-! ### Section 2.2: Downlink Desired Signal, Intercell Interference, and SIR -/

/-- Downlink desired signal power `g P L(r_1)` for a cell-center user (CCU) served at transmission
power `P` (Equation 12, line 157). -/
def ccuDesiredSignal (P g Lr₁ : ℝ) : ℝ :=
  g * P * Lr₁

/-- Defining equation for `ccuDesiredSignal`. -/
theorem ccuDesiredSignal_def (P g Lr₁ : ℝ) :
    ccuDesiredSignal P g Lr₁ = g * P * Lr₁ := by
  rfl

/-- Downlink desired signal power `a g P L(r_1)` for a cell-edge user (CEU) served at transmission
power `a P` (Equation 13, line 161). -/
def ceuDesiredSignal (a P g Lr₁ : ℝ) : ℝ :=
  a * g * P * Lr₁

/-- Defining equation for `ceuDesiredSignal`. -/
theorem ceuDesiredSignal_def (a P g Lr₁ : ℝ) :
    ceuDesiredSignal a P g Lr₁ = a * g * P * Lr₁ := by
  rfl

/-- Unified downlink desired signal power random variable: `ceuDesiredSignal a P g (L r₁)` on the
CEU classification event `IsCEUGainRatio L r₁ r₂ T g₁ g₂`, and `ccuDesiredSignal P g (L r₁)`
otherwise (Equations 12–13). -/
def downlinkDesiredSignal (a P : ℝ) (L : ℝ → ℝ) (r₁ r₂ T g g₁ g₂ : ℝ) : ℝ :=
  if IsCEUGainRatio L r₁ r₂ T g₁ g₂ then ceuDesiredSignal a P g (L r₁)
  else ccuDesiredSignal P g (L r₁)

/-- Defining equation for `downlinkDesiredSignal`. -/
theorem downlinkDesiredSignal_def (a P : ℝ) (L : ℝ → ℝ) (r₁ r₂ T g g₁ g₂ : ℝ) :
    downlinkDesiredSignal a P L r₁ r₂ T g g₁ g₂ =
      if IsCEUGainRatio L r₁ r₂ T g₁ g₂ then ceuDesiredSignal a P g (L r₁)
      else ccuDesiredSignal P g (L r₁) := by
  rfl

/-- The downlink desired signal power equals `g * txPowerRV P a L r₁ r₂ T g₁ g₂ * L r₁`. -/
theorem downlinkDesiredSignal_eq_mul_txPowerRV (a P : ℝ) (L : ℝ → ℝ) (r₁ r₂ T g g₁ g₂ : ℝ) :
    downlinkDesiredSignal a P L r₁ r₂ T g g₁ g₂ =
      g * txPowerRV P a L r₁ r₂ T g₁ g₂ * L r₁ := by
  rw [downlinkDesiredSignal_def, txPowerRV_def]
  split_ifs <;> simp [ceuDesiredSignal_def, ccuDesiredSignal_def, mul_left_comm, mul_assoc]

/-- Total intercell interference `I = \sum_{k \in \theta_c} P_c g_k L(r_k) +
\sum_{k \in \theta_e} P_e g_k L(r_k)` from finite sets `\theta_c` and `\theta_e` of interfering
base stations transmitting at CCU and CEU power levels (Equation 14, `\label{ici}`). -/
def intercellInterference {ι : Type*} (Pc Pe : ℝ) (L : ℝ → ℝ) (θc θe : Finset ι)
    (g r : ι → ℝ) : ℝ :=
  (∑ k ∈ θc, Pc * g k * L (r k)) + (∑ k ∈ θe, Pe * g k * L (r k))

/-- Defining equation for `intercellInterference`. -/
theorem intercellInterference_def {ι : Type*} (Pc Pe : ℝ) (L : ℝ → ℝ) (θc θe : Finset ι)
    (g r : ι → ℝ) :
    intercellInterference Pc Pe L θc θe g r =
      (∑ k ∈ θc, Pc * g k * L (r k)) + (∑ k ∈ θe, Pe * g k * L (r k)) := by
  rfl

/-- When both sums use common power `P` as printed in Equation (14) (`\label{ici}`) and `\theta_c`,
`\theta_e` are disjoint, `intercellInterference P P L θc θe g r` combines into the single sum over
`\theta_c \cup \theta_e`. -/
theorem intercellInterference_same_power_disjoint {ι : Type*} [DecidableEq ι]
    (P : ℝ) (L : ℝ → ℝ) {θc θe : Finset ι} (hdisj : Disjoint θc θe) (g r : ι → ℝ) :
    intercellInterference P P L θc θe g r = ∑ k ∈ θc ∪ θe, P * g k * L (r k) := by
  rw [intercellInterference_def, Finset.sum_union hdisj]

/-- Nonnegativity of `intercellInterference` whenever transmission powers, channel gains, and path
losses are nonnegative on `\theta_c` and `\theta_e`. -/
theorem intercellInterference_nonneg {ι : Type*} {Pc Pe : ℝ} {L : ℝ → ℝ}
    {θc θe : Finset ι} {g r : ι → ℝ} (hPc : 0 ≤ Pc) (hPe : 0 ≤ Pe)
    (hg : ∀ k, 0 ≤ g k) (hL : ∀ k, 0 ≤ L (r k)) :
    0 ≤ intercellInterference Pc Pe L θc θe g r := by
  rw [intercellInterference_def]
  exact add_nonneg
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg hPc (hg k)) (hL k))
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg hPe (hg k)) (hL k))

/-- Planar Poisson Point Process marked shot-noise intercell interference
`I = \int P_c g_k L(\|x_k\|) dM_c(x_k, g_k) + \int P_e g_k L(\|x_k\|) dM_e(x_k, g_k)`
for marked point processes `Mc` (CCU-transmitting interferers) and `Me` (CEU-transmitting
interferers) on `Plane2D × ℝ` (infinite-plane PPP form of Equation 14, `\label{ici}`). -/
def pppIntercellInterference {Ω : Type*} (Pc Pe : ℝ) (L : ℝ → ℝ)
    (Mc Me : Ω → Measure (Plane2D × ℝ)) (ω : Ω) : ℝ≥0∞ :=
  ennrealShotNoise Mc (fun q _ ↦ ENNReal.ofReal (Pc * max q.2 0 * L ‖q.1‖)) ω () +
    ennrealShotNoise Me (fun q _ ↦ ENNReal.ofReal (Pe * max q.2 0 * L ‖q.1‖)) ω ()

/-- Defining equation for `pppIntercellInterference`. -/
theorem pppIntercellInterference_def {Ω : Type*} (Pc Pe : ℝ) (L : ℝ → ℝ)
    (Mc Me : Ω → Measure (Plane2D × ℝ)) (ω : Ω) :
    pppIntercellInterference Pc Pe L Mc Me ω =
      ennrealShotNoise Mc (fun q _ ↦ ENNReal.ofReal (Pc * max q.2 0 * L ‖q.1‖)) ω () +
        ennrealShotNoise Me (fun q _ ↦ ENNReal.ofReal (Pe * max q.2 0 * L ‖q.1‖)) ω () := by
  rfl

private lemma measurable_shotKernel (Pow : ℝ) {L : ℝ → ℝ} (hL : Measurable L) :
    Measurable fun q : Plane2D × ℝ ↦ ENNReal.ofReal (Pow * max q.2 0 * L ‖q.1‖) :=
  ENNReal.measurable_ofReal.comp
    (((measurable_const.mul (measurable_snd.max measurable_const)).mul
      (hL.comp (continuous_norm.measurable.comp measurable_fst))))

/-- Measurability of the planar PPP shot-noise intercell interference `pppIntercellInterference`. -/
theorem measurable_pppIntercellInterference {Ω : Type*} [MeasurableSpace Ω]
    (Pc Pe : ℝ) {L : ℝ → ℝ} (hL : Measurable L)
    {Mc Me : Ω → Measure (Plane2D × ℝ)} (hMc : Measurable Mc) (hMe : Measurable Me) :
    Measurable (pppIntercellInterference Pc Pe L Mc Me) := by
  have hrew : pppIntercellInterference Pc Pe L Mc Me = fun ω ↦
      ennrealShotNoise Mc (fun q _ ↦ ENNReal.ofReal (Pc * max q.2 0 * L ‖q.1‖)) ω () +
        ennrealShotNoise Me (fun q _ ↦ ENNReal.ofReal (Pe * max q.2 0 * L ‖q.1‖)) ω () :=
    funext fun ω ↦ pppIntercellInterference_def Pc Pe L Mc Me ω
  rw [hrew]
  exact (measurable_ennrealShotNoise hMc (measurable_shotKernel Pc hL)).add
    (measurable_ennrealShotNoise hMe (measurable_shotKernel Pe hL))

/-- **Laplace Transform of Planar PPP Intercell Interference (Equation 14, `\label{ici}`).**
For independent marked Poisson Point Processes `Mc` and `Me` of intensities `Λc` and `Λe` on
`Plane2D × ℝ` (representing CCU- and CEU-transmitting interferers), measurable path loss `L`, and
any `t : ℝ≥0∞`, the Laplace transform of `pppIntercellInterference Pc Pe L Mc Me` factors as the
product of the Poisson shot-noise Laplace functionals over `Λc` and `Λe`. -/
theorem lintegral_expNeg_pppIntercellInterference {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Mc Me : Ω → Measure (Plane2D × ℝ)} {Λc Λe : Measure (Plane2D × ℝ)}
    (hMc : TauCeti.Probability.IsPoissonRandomMeasure P Mc Λc)
    (hMe : TauCeti.Probability.IsPoissonRandomMeasure P Me Λe)
    (hindep : IndepFun Mc Me P)
    (Pc Pe : ℝ) {L : ℝ → ℝ} (hL : Measurable L) (t : ℝ≥0∞) :
    ∫⁻ ω, (ENNReal.expNeg (t * pppIntercellInterference Pc Pe L Mc Me ω) : ℝ≥0∞) ∂P =
      (ENNReal.expNeg (∫⁻ q,
        1 - (ENNReal.expNeg (t * ENNReal.ofReal (Pc * max q.2 0 * L ‖q.1‖)) : ℝ≥0∞) ∂Λc) :
          ℝ≥0∞) *
      (ENNReal.expNeg (∫⁻ q,
        1 - (ENNReal.expNeg (t * ENNReal.ofReal (Pe * max q.2 0 * L ‖q.1‖)) : ℝ≥0∞) ∂Λe) :
          ℝ≥0∞) := by
  let _ : IsProbabilityMeasure P := hMc.isProbabilityMeasure
  let hc : Plane2D × ℝ → Unit → ℝ≥0∞ :=
    fun q _ ↦ ENNReal.ofReal (Pc * max q.2 0 * L ‖q.1‖)
  let he : Plane2D × ℝ → Unit → ℝ≥0∞ :=
    fun q _ ↦ ENNReal.ofReal (Pe * max q.2 0 * L ‖q.1‖)
  have hhc : Measurable fun q ↦ hc q () := measurable_shotKernel Pc hL
  have hhe : Measurable fun q ↦ he q () := measurable_shotKernel Pe hL
  have hfc_meas : Measurable (fun μ : Measure (Plane2D × ℝ) ↦
      (ENNReal.expNeg (t * ennrealShotNoise id hc μ ()) : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.measurable.comp ENNReal.measurable_expNeg).comp
      (measurable_const.mul (measurable_ennrealShotNoise measurable_id hhc))
  have hfe_meas : Measurable (fun μ : Measure (Plane2D × ℝ) ↦
      (ENNReal.expNeg (t * ennrealShotNoise id he μ ()) : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.measurable.comp ENNReal.measurable_expNeg).comp
      (measurable_const.mul (measurable_ennrealShotNoise measurable_id hhe))
  have hfc_eq : ((fun μ ↦ (ENNReal.expNeg (t * ennrealShotNoise id hc μ ()) : ℝ≥0∞)) ∘ Mc) =
      fun ω ↦ (ENNReal.expNeg (t * ennrealShotNoise Mc hc ω ()) : ℝ≥0∞) := by
    ext ω; simp [Function.comp, ennrealShotNoise_def]
  have hfe_eq : ((fun μ ↦ (ENNReal.expNeg (t * ennrealShotNoise id he μ ()) : ℝ≥0∞)) ∘ Me) =
      fun ω ↦ (ENNReal.expNeg (t * ennrealShotNoise Me he ω ()) : ℝ≥0∞) := by
    ext ω; simp [Function.comp, ennrealShotNoise_def]
  have hrew : (fun ω ↦ (ENNReal.expNeg (t * pppIntercellInterference Pc Pe L Mc Me ω) : ℝ≥0∞)) =
      fun ω ↦ (ENNReal.expNeg (t * ennrealShotNoise Mc hc ω ()) : ℝ≥0∞) *
        (ENNReal.expNeg (t * ennrealShotNoise Me he ω ()) : ℝ≥0∞) := by
    ext ω
    simp only [pppIntercellInterference_def, mul_add, ENNReal.expNeg_add, ENNReal.coe_mul, hc, he]
  have hind_exp : IndepFun
      (fun ω ↦ (ENNReal.expNeg (t * ennrealShotNoise Mc hc ω ()) : ℝ≥0∞))
      (fun ω ↦ (ENNReal.expNeg (t * ennrealShotNoise Me he ω ()) : ℝ≥0∞)) P := by
    rw [← hfc_eq, ← hfe_eq]
    exact hindep.comp hfc_meas hfe_meas
  rw [hrew,
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      (by rw [← hfc_eq]; exact (hfc_meas.comp hMc.measurable).aemeasurable)
      (by rw [← hfe_eq]; exact (hfe_meas.comp hMe.measurable).aemeasurable) hind_exp,
    hMc.lintegral_expNeg_ennrealShotNoise hhc t,
    hMe.lintegral_expNeg_ennrealShotNoise hhe t]

/-- Raw downlink signal-to-interference ratio `g P L(r_1) / I` under CCU transmission power `P`
(unconditioned ratio in Equation 15, `\label{SIRc}`). -/
def ccuRawSIR (P g Lr₁ I : ℝ) : ℝ :=
  g * P * Lr₁ / I

/-- Defining equation for `ccuRawSIR`. -/
theorem ccuRawSIR_def (P g Lr₁ I : ℝ) :
    ccuRawSIR P g Lr₁ I = g * P * Lr₁ / I := by
  rfl

/-- Raw downlink signal-to-interference ratio `a g P L(r_1) / I` under CEU transmission power `a P`
(unconditioned ratio in Equation 16, `\label{SIRe}`). -/
def ceuRawSIR (a P g Lr₁ I : ℝ) : ℝ :=
  a * g * P * Lr₁ / I

/-- Defining equation for `ceuRawSIR`. -/
theorem ceuRawSIR_def (a P g Lr₁ I : ℝ) :
    ceuRawSIR a P g Lr₁ I = a * g * P * Lr₁ / I := by
  rfl

/-- Unified downlink signal-to-interference ratio (SIR) of the typical user:
`ceuRawSIR a P g (L r₁) I` when classified as a CEU (`IsCEUGainRatio L r₁ r₂ T g₁ g₂`), and
`ccuRawSIR P g (L r₁) I` otherwise (Equations 15–16, `\label{SIRc}`, `\label{SIRe}`). -/
def downlinkSIR (a P : ℝ) (L : ℝ → ℝ) (r₁ r₂ T g g₁ g₂ I : ℝ) : ℝ :=
  if IsCEUGainRatio L r₁ r₂ T g₁ g₂ then ceuRawSIR a P g (L r₁) I
  else ccuRawSIR P g (L r₁) I

/-- Defining equation for `downlinkSIR`. -/
theorem downlinkSIR_def (a P : ℝ) (L : ℝ → ℝ) (r₁ r₂ T g g₁ g₂ I : ℝ) :
    downlinkSIR a P L r₁ r₂ T g g₁ g₂ I =
      if IsCEUGainRatio L r₁ r₂ T g₁ g₂ then ceuRawSIR a P g (L r₁) I
      else ccuRawSIR P g (L r₁) I := by
  rfl

/-- `downlinkSIR` is the quotient of `downlinkDesiredSignal` by the intercell interference `I`. -/
theorem downlinkSIR_eq_downlinkDesiredSignal_div (a P : ℝ) (L : ℝ → ℝ)
    (r₁ r₂ T g g₁ g₂ I : ℝ) :
    downlinkSIR a P L r₁ r₂ T g g₁ g₂ I =
      downlinkDesiredSignal a P L r₁ r₂ T g g₁ g₂ / I := by
  rw [downlinkSIR_def, downlinkDesiredSignal_def]
  split_ifs <;> simp [ceuRawSIR_def, ccuRawSIR_def, ceuDesiredSignal_def, ccuDesiredSignal_def]

/-! ### Section 3: Coverage Probability and Bayes' Rule Decomposition (Equations 17–19) -/

/-- Coverage probability `\mathcal{P}(\hat{T}) = \mathbf{P}(SIR > \hat{T})` of the typical user
for a given distance scenario `(r_1, r_2)` (Section 3, Equation 17, line 189). -/
def coverageProb {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    (a P : ℝ) (L : ℝ → ℝ) (r₁ r₂ T T_hat : ℝ) (g g₁ g₂ I : Ω → ℝ) : ℝ :=
  P₀.real {ω | T_hat < downlinkSIR a P L r₁ r₂ T (g ω) (g₁ ω) (g₂ ω) (I ω)}

/-- Defining equation for `coverageProb`. -/
theorem coverageProb_def {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    (a P : ℝ) (L : ℝ → ℝ) (r₁ r₂ T T_hat : ℝ) (g g₁ g₂ I : Ω → ℝ) :
    coverageProb P₀ a P L r₁ r₂ T T_hat g g₁ g₂ I =
      P₀.real {ω | T_hat < downlinkSIR a P L r₁ r₂ T (g ω) (g₁ ω) (g₂ ω) (I ω)} := by
  rfl

/-- Conditional CCU coverage probability
`\mathbf{P}(SIR_c > \hat{T}) =
\mathbf{P}(g P L(r_1) / I > \hat{T} \mid g_1 L(r_1) / (g_2 L(r_2)) > T)`
defined via Mathlib's conditional probability measure `ProbabilityTheory.cond`
(Equations 15 and 18). -/
def ccuCondCoverageProb {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    (P : ℝ) (L : ℝ → ℝ) (r₁ r₂ T T_hat : ℝ) (g g₁ g₂ I : Ω → ℝ) : ℝ :=
  (ProbabilityTheory.cond P₀ {ω | IsCCUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)}).real
    {ω | T_hat < ccuRawSIR P (g ω) (L r₁) (I ω)}

/-- Defining equation for `ccuCondCoverageProb`. -/
theorem ccuCondCoverageProb_def {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    (P : ℝ) (L : ℝ → ℝ) (r₁ r₂ T T_hat : ℝ) (g g₁ g₂ I : Ω → ℝ) :
    ccuCondCoverageProb P₀ P L r₁ r₂ T T_hat g g₁ g₂ I =
      (ProbabilityTheory.cond P₀ {ω | IsCCUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)}).real
        {ω | T_hat < ccuRawSIR P (g ω) (L r₁) (I ω)} := by
  rfl

/-- Conditional CEU coverage probability
`\mathbf{P}(SIR_e > \hat{T}) =
\mathbf{P}(a g P L(r_1) / I > \hat{T} \mid g_1 L(r_1) / (g_2 L(r_2)) < T)`
defined via Mathlib's conditional probability measure `ProbabilityTheory.cond`
(Equations 16 and 18). -/
def ceuCondCoverageProb {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    (a P : ℝ) (L : ℝ → ℝ) (r₁ r₂ T T_hat : ℝ) (g g₁ g₂ I : Ω → ℝ) : ℝ :=
  (ProbabilityTheory.cond P₀ {ω | IsCEUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)}).real
    {ω | T_hat < ceuRawSIR a P (g ω) (L r₁) (I ω)}

/-- Defining equation for `ceuCondCoverageProb`. -/
theorem ceuCondCoverageProb_def {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    (a P : ℝ) (L : ℝ → ℝ) (r₁ r₂ T T_hat : ℝ) (g g₁ g₂ I : Ω → ℝ) :
    ceuCondCoverageProb P₀ a P L r₁ r₂ T T_hat g g₁ g₂ I =
      (ProbabilityTheory.cond P₀ {ω | IsCEUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)}).real
        {ω | T_hat < ceuRawSIR a P (g ω) (L r₁) (I ω)} := by
  rfl

private lemma cond_measureReal_mul {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsFiniteMeasure P₀] {B : Set Ω} (hB_null : NullMeasurableSet B P₀) (A : Set Ω) :
    (ProbabilityTheory.cond P₀ B).real A * P₀.real B = P₀.real (A ∩ B) := by
  rw [measureReal_def, ProbabilityTheory.cond, smul_apply,
    Measure.restrict_apply₀' hB_null, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def]
  by_cases hB : P₀.real B = 0
  · have hB0 : P₀ B = 0 := (measureReal_eq_zero_iff (measure_ne_top P₀ B)).mp hB
    have hAB0 : P₀.real (A ∩ B) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top P₀ _)).mpr
        (measure_mono_null inter_subset_right hB0)
    rw [hB, hAB0, mul_zero]
  · rw [mul_right_comm, inv_mul_cancel₀ hB, one_mul]

private lemma nullMeasurableSet_isCEUGainRatio_preimage {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} {g₁ g₂ : Ω → ℝ}
    (hg₁ : HasLaw g₁ (expMeasure 1) P₀) (hg₂ : HasLaw g₂ (expMeasure 1) P₀)
    (hindep : IndepFun g₁ g₂ P₀) (L : ℝ → ℝ) (r₁ r₂ T : ℝ) :
    NullMeasurableSet {ω | IsCEUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)} P₀ := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsFiniteMeasure P₀ := hg₁.isFiniteMeasure
  have hpair : HasLaw (fun ω ↦ (g₁ ω, g₂ ω)) ((expMeasure 1).prod (expMeasure 1)) P₀ :=
    hindep.hasLaw_prod hg₁ hg₂
  have hS : MeasurableSet {p : ℝ × ℝ | IsCEUGainRatio L r₁ r₂ T p.1 p.2} := by
    simp only [isCEUGainRatio_iff]
    exact measurableSet_lt ((measurable_fst.mul_const (L r₁)).div (measurable_snd.mul_const (L r₂)))
      measurable_const
  exact hpair.aemeasurable.nullMeasurable hS

private lemma nullMeasurableSet_isCCUGainRatio_preimage {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} {g₁ g₂ : Ω → ℝ}
    (hg₁ : HasLaw g₁ (expMeasure 1) P₀) (hg₂ : HasLaw g₂ (expMeasure 1) P₀)
    (hindep : IndepFun g₁ g₂ P₀) (L : ℝ → ℝ) (r₁ r₂ T : ℝ) :
    NullMeasurableSet {ω | IsCCUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)} P₀ := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsFiniteMeasure P₀ := hg₁.isFiniteMeasure
  have hpair : HasLaw (fun ω ↦ (g₁ ω, g₂ ω)) ((expMeasure 1).prod (expMeasure 1)) P₀ :=
    hindep.hasLaw_prod hg₁ hg₂
  have hS : MeasurableSet {p : ℝ × ℝ | IsCCUGainRatio L r₁ r₂ T p.1 p.2} := by
    simp only [isCCUGainRatio_iff]
    exact measurableSet_lt measurable_const
      ((measurable_fst.mul_const (L r₁)).div (measurable_snd.mul_const (L r₂)))
  exact hpair.aemeasurable.nullMeasurable hS

private lemma measure_eq_threshold_zero {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    {g₁ g₂ : Ω → ℝ} (hg₁ : HasLaw g₁ (expMeasure 1) P₀) (hg₂ : HasLaw g₂ (expMeasure 1) P₀)
    (hindep : IndepFun g₁ g₂ P₀) {L : ℝ → ℝ} {r₁ r₂ T : ℝ}
    (hL₁ : 0 < L r₁) (hL₂ : 0 < L r₂) (hT : 0 ≤ T) :
    P₀ {ω | ¬IsCEUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω) ∧
      ¬IsCCUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)} = 0 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure P₀ := hg₁.isProbabilityMeasure
  let Ec : Set Ω := {ω | IsCCUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)}
  let Ee : Set Ω := {ω | IsCEUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)}
  have hEc : NullMeasurableSet Ec P₀ :=
    nullMeasurableSet_isCCUGainRatio_preimage hg₁ hg₂ hindep L r₁ r₂ T
  have hEe : NullMeasurableSet Ee P₀ :=
    nullMeasurableSet_isCEUGainRatio_preimage hg₁ hg₂ hindep L r₁ r₂ T
  have hdisj : Disjoint Ee Ec := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Ee, Ec, mem_ofPred_eq, isCEUGainRatio_iff, isCCUGainRatio_iff] at h1 h2
    exact lt_asymm h1 h2
  have hunion_real : P₀.real (Ee ∪ Ec) = 1 := by
    rw [measureReal_def, measure_union₀ hEc hdisj.aedisjoint,
      ENNReal.toReal_add (measure_ne_top P₀ _) (measure_ne_top P₀ _),
      ← measureReal_def, ← measureReal_def,
      measureReal_isCEUGainRatio_eq hg₁ hg₂ hindep hL₁ hL₂ hT,
      measureReal_isCCUGainRatio_eq hg₁ hg₂ hindep hL₁ hL₂ hT,
      ceuClassProb_add_ccuClassProb (by linarith [mul_nonneg hT hL₂.le])]
  have hcompl_eq : {ω | ¬IsCEUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω) ∧
      ¬IsCCUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)} = (Ee ∪ Ec)ᶜ := by
    ext ω; simp [Ee, Ec]
  have hcompl_real : P₀.real (Ee ∪ Ec)ᶜ = 0 := by
    rw [measureReal_compl₀ (hEe.union hEc), probReal_univ, hunion_real, sub_self]
  rw [hcompl_eq]
  exact (measureReal_eq_zero_iff (measure_ne_top P₀ _)).mp hcompl_real

/-- **Joint-Event Decomposition of Coverage Probability (Section 3, Equation 19).**
For independent unit-mean exponential broadcast channel gains `g₁, g₂` (`expMeasure 1`) on
`(Ω, P₀)`, with `0 < L r₁`, `0 < L r₂`, and `0 ≤ T`,
`\mathcal{P}(\hat{T}) = \mathbf{P}(g P L(r_1) / I > \hat{T} \wedge g_1 L(r_1) / (g_2 L(r_2)) > T) +
\mathbf{P}(a g P L(r_1) / I > \hat{T} \wedge g_1 L(r_1) / (g_2 L(r_2)) < T)`. -/
theorem coverageProb_eq_add_joint {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    {g g₁ g₂ I : Ω → ℝ} (hg₁ : HasLaw g₁ (expMeasure 1) P₀) (hg₂ : HasLaw g₂ (expMeasure 1) P₀)
    (hindep : IndepFun g₁ g₂ P₀) (a P : ℝ) {L : ℝ → ℝ} {r₁ r₂ T : ℝ} (T_hat : ℝ)
    (hL₁ : 0 < L r₁) (hL₂ : 0 < L r₂) (hT : 0 ≤ T) :
    coverageProb P₀ a P L r₁ r₂ T T_hat g g₁ g₂ I =
      P₀.real {ω | T_hat < ccuRawSIR P (g ω) (L r₁) (I ω) ∧
        IsCCUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)} +
      P₀.real {ω | T_hat < ceuRawSIR a P (g ω) (L r₁) (I ω) ∧
        IsCEUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)} := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure P₀ := hg₁.isProbabilityMeasure
  let A : Set Ω := {ω | T_hat < downlinkSIR a P L r₁ r₂ T (g ω) (g₁ ω) (g₂ ω) (I ω)}
  let Ec : Set Ω := {ω | IsCCUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)}
  let Ee : Set Ω := {ω | IsCEUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)}
  let Eb : Set Ω := {ω | ¬IsCEUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω) ∧
    ¬IsCCUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)}
  have hEe : NullMeasurableSet Ee P₀ :=
    nullMeasurableSet_isCEUGainRatio_preimage hg₁ hg₂ hindep L r₁ r₂ T
  have hEb_zero : P₀ Eb = 0 := measure_eq_threshold_zero hg₁ hg₂ hindep hL₁ hL₂ hT
  have hEb_ae : ∀ᵐ ω ∂P₀, ω ∉ Eb := by
    rw [ae_iff]
    simpa [Eb] using hEb_zero
  have hAc_ae : (A ∩ Eeᶜ : Set Ω) =ᵐ[P₀] A ∩ Ec := by
    filter_upwards [hEb_ae] with ω hω
    simp only [mem_inter_iff, mem_compl_iff]
    refine ⟨fun ⟨hA, hnot_e⟩ ↦ ⟨hA, ?_⟩, fun ⟨hA, hEc_ω⟩ ↦ ⟨hA, fun hEe_ω ↦ ?_⟩⟩
    · by_contra hnot_c
      exact hω ⟨hnot_e, hnot_c⟩
    · simp only [Ee, Ec, mem_ofPred_eq, isCEUGainRatio_iff, isCCUGainRatio_iff] at hEe_ω hEc_ω
      exact lt_asymm hEe_ω hEc_ω
  have hsplit : P₀ A = P₀ (A ∩ Eeᶜ) + P₀ (A ∩ Ee) := by
    rw [add_comm, ← Set.sdiff_eq, measure_inter_add_sdiff₀ A hEe]
  have hA_Ec : A ∩ Ec = {ω | T_hat < ccuRawSIR P (g ω) (L r₁) (I ω) ∧
      IsCCUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)} := by
    ext ω
    simp only [A, Ec, mem_inter_iff, mem_ofPred_eq, downlinkSIR_def, isCEUGainRatio_iff,
      isCCUGainRatio_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rw [ite_eq_right (not_lt.mpr h2.le)] at h1
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rw [ite_eq_right (not_lt.mpr h2.le)]
      exact ⟨h1, h2⟩
  have hA_Ee : A ∩ Ee = {ω | T_hat < ceuRawSIR a P (g ω) (L r₁) (I ω) ∧
      IsCEUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)} := by
    ext ω
    simp only [A, Ee, mem_inter_iff, mem_ofPred_eq, downlinkSIR_def]
    constructor
    · rintro ⟨h1, h2⟩
      rw [ite_eq_left h2] at h1
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rw [ite_eq_left h2]
      exact ⟨h1, h2⟩
  rw [coverageProb_def, measureReal_def, hsplit, measure_congr hAc_ae, hA_Ec, hA_Ee,
    ENNReal.toReal_add (measure_ne_top P₀ _) (measure_ne_top P₀ _), ← measureReal_def,
    ← measureReal_def]

/-- **Bayes' Rule Decomposition of Coverage Probability (Section 3, Equation 18).**
For independent unit-mean exponential broadcast channel gains `g₁, g₂` (`expMeasure 1`) on
`(Ω, P₀)` with `0 < L r₁`, `0 < L r₂`, and `0 ≤ T`,
`\mathcal{P}(\hat{T}) = \mathbf{P}(SIR_c > \hat{T}) \mathbf{P}(g_1 L(r_1) / (g_2 L(r_2)) > T) +
\mathbf{P}(SIR_e > \hat{T}) \mathbf{P}(g_1 L(r_1) / (g_2 L(r_2)) < T)`. -/
theorem coverageProb_eq_cond_mul_add {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    {g g₁ g₂ I : Ω → ℝ} (hg₁ : HasLaw g₁ (expMeasure 1) P₀) (hg₂ : HasLaw g₂ (expMeasure 1) P₀)
    (hindep : IndepFun g₁ g₂ P₀) (a P : ℝ) {L : ℝ → ℝ} {r₁ r₂ T : ℝ} (T_hat : ℝ)
    (hL₁ : 0 < L r₁) (hL₂ : 0 < L r₂) (hT : 0 ≤ T) :
    coverageProb P₀ a P L r₁ r₂ T T_hat g g₁ g₂ I =
      ccuCondCoverageProb P₀ P L r₁ r₂ T T_hat g g₁ g₂ I *
        P₀.real {ω | IsCCUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)} +
      ceuCondCoverageProb P₀ a P L r₁ r₂ T T_hat g g₁ g₂ I *
        P₀.real {ω | IsCEUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)} := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure P₀ := hg₁.isProbabilityMeasure
  rw [coverageProb_eq_add_joint hg₁ hg₂ hindep a P T_hat hL₁ hL₂ hT,
    ccuCondCoverageProb_def, ceuCondCoverageProb_def,
    cond_measureReal_mul (nullMeasurableSet_isCCUGainRatio_preimage hg₁ hg₂ hindep L r₁ r₂ T),
    cond_measureReal_mul (nullMeasurableSet_isCEUGainRatio_preimage hg₁ hg₂ hindep L r₁ r₂ T)]
  rfl

/-- **Coverage Probability in Terms of `ccuClassProb` and `ceuClassProb` (Equations 18 and 8).**
Combining Equation (18) with Proposition 1 yields
`\mathcal{P}(\hat{T}) = \mathbf{P}(SIR_c > \hat{T}) p_c + \mathbf{P}(SIR_e > \hat{T}) p_e`. -/
theorem coverageProb_eq_cond_mul_classProb {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    {g g₁ g₂ I : Ω → ℝ} (hg₁ : HasLaw g₁ (expMeasure 1) P₀) (hg₂ : HasLaw g₂ (expMeasure 1) P₀)
    (hindep : IndepFun g₁ g₂ P₀) (a P : ℝ) {L : ℝ → ℝ} {r₁ r₂ T : ℝ} (T_hat : ℝ)
    (hL₁ : 0 < L r₁) (hL₂ : 0 < L r₂) (hT : 0 ≤ T) :
    coverageProb P₀ a P L r₁ r₂ T T_hat g g₁ g₂ I =
      ccuCondCoverageProb P₀ P L r₁ r₂ T T_hat g g₁ g₂ I * ccuClassProb L r₁ r₂ T +
      ceuCondCoverageProb P₀ a P L r₁ r₂ T T_hat g g₁ g₂ I * ceuClassProb L r₁ r₂ T := by
  rw [coverageProb_eq_cond_mul_add hg₁ hg₂ hindep a P T_hat hL₁ hL₂ hT,
    measureReal_isCCUGainRatio_eq hg₁ hg₂ hindep hL₁ hL₂ hT,
    measureReal_isCEUGainRatio_eq hg₁ hg₂ hindep hL₁ hL₂ hT]

private lemma measureReal_exp_gt_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    {g I : Ω → ℝ} (hg : HasLaw g (expMeasure 1) P₀)
    (hI_meas : AEMeasurable I P₀) (hI_nn : 0 ≤ᵐ[P₀] I)
    (hind : IndepFun g I P₀) {c : ℝ} (hc : 0 ≤ c) :
    P₀.real {ω | c * I ω < g ω} = ∫ ω, Real.exp (-(c * I ω)) ∂P₀ := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure P₀ := hg.isProbabilityMeasure
  have hge := measureReal_exp_ge_mul_add_of_indepFun hg hI_meas hI_nn hind hc le_rfl
  simp only [add_zero, mul_zero, neg_zero, Real.exp_zero, one_mul] at hge
  have hpair_law : HasLaw (fun ω ↦ (g ω, I ω)) ((expMeasure 1).prod (P₀.map I)) P₀ := by
    let _ : IsProbabilityMeasure (P₀.map I) :=
      (Measure.isProbabilityMeasure_map_iff hI_meas).mpr ‹_›
    exact hind.hasLaw_prod hg ⟨hI_meas, rfl⟩
  have heq_zero : P₀ {ω | g ω = c * I ω} = 0 := by
    let _ : IsProbabilityMeasure (P₀.map I) :=
      (Measure.isProbabilityMeasure_map_iff hI_meas).mpr ‹_›
    have hS : MeasurableSet {p : ℝ × ℝ | p.1 = c * p.2} :=
      measurableSet_eq_fun measurable_fst (measurable_const.mul measurable_snd)
    have hpre : {ω | g ω = c * I ω} = (fun ω ↦ (g ω, I ω)) ⁻¹' {p : ℝ × ℝ | p.1 = c * p.2} := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hpair_law.aemeasurable hS, hpair_law.map_eq,
      Measure.prod_apply_symm hS]
    have hslice : ∀ y : ℝ,
        (expMeasure 1) ((fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = c * p.2}) = 0 := fun y ↦ by
      have hsing : (fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = c * p.2} = {c * y} := by
        ext x; simp
      rw [hsing, measure_singleton]
    simp_rw [hslice]
    simp
  have hae : ({ω | c * I ω < g ω} : Set Ω) =ᵐ[P₀] {ω | c * I ω ≤ g ω} := by
    have hcompl : ∀ᵐ ω ∂P₀, g ω ≠ c * I ω := by
      rw [ae_iff]; simpa using heq_zero
    filter_upwards [hcompl] with ω hω
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hω.symm⟩
  rw [measureReal_congr hae, hge]

/-- **Random-Interference Rayleigh-Fading Coverage Probability Formula.**
When the data-channel power gain `g` has law `expMeasure 1` independent of the random a.e. strictly
positive intercell interference `I` and the independent unit-mean exponential broadcast channel
gains `(g₁, g₂)`, and `I` is independent of `(g₁, g₂)`, the coverage probability equals the
`p_c` / `p_e`-weighted sum of the interference Laplace transforms at `\hat{T} / (P L(r_1))` and
`\hat{T} / (a P L(r_1))`. -/
theorem coverageProb_eq_integral_exp_randomInterference {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} {g g₁ g₂ I : Ω → ℝ}
    (hg : HasLaw g (expMeasure 1) P₀)
    (hg₁ : HasLaw g₁ (expMeasure 1) P₀) (hg₂ : HasLaw g₂ (expMeasure 1) P₀)
    (hI_meas : AEMeasurable I P₀) (hI_pos : ∀ᵐ ω ∂P₀, 0 < I ω)
    (hindep₁₂ : IndepFun g₁ g₂ P₀)
    (hindep_gI : IndepFun g I P₀)
    (hindep_gI_12 : IndepFun (fun ω ↦ (g ω, I ω)) (fun ω ↦ (g₁ ω, g₂ ω)) P₀)
    {a P : ℝ} (ha : 0 < a) (hP : 0 < P) {L : ℝ → ℝ} {r₁ r₂ T T_hat : ℝ}
    (hL₁ : 0 < L r₁) (hL₂ : 0 < L r₂) (hT : 0 ≤ T) (hThat : 0 ≤ T_hat) :
    coverageProb P₀ a P L r₁ r₂ T T_hat g g₁ g₂ I =
      ccuClassProb L r₁ r₂ T * (∫ ω, Real.exp (-(T_hat * I ω / (P * L r₁))) ∂P₀) +
        ceuClassProb L r₁ r₂ T * (∫ ω, Real.exp (-(T_hat * I ω / (a * P * L r₁))) ∂P₀) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure P₀ := hg.isProbabilityMeasure
  let _ : IsProbabilityMeasure (P₀.map I) := (Measure.isProbabilityMeasure_map_iff hI_meas).mpr ‹_›
  have hPL : 0 < P * L r₁ := mul_pos hP hL₁
  have haPL : 0 < a * P * L r₁ := mul_pos (mul_pos ha hP) hL₁
  have hI_nn : 0 ≤ᵐ[P₀] I := hI_pos.mono fun _ h ↦ h.le
  have hpair_gI : HasLaw (fun ω ↦ (g ω, I ω)) ((expMeasure 1).prod (P₀.map I)) P₀ :=
    hindep_gI.hasLaw_prod hg ⟨hI_meas, rfl⟩
  have hpair₁₂ : HasLaw (fun ω ↦ (g₁ ω, g₂ ω)) ((expMeasure 1).prod (expMeasure 1)) P₀ :=
    hindep₁₂.hasLaw_prod hg₁ hg₂
  have hquad : HasLaw (fun ω ↦ ((g ω, I ω), (g₁ ω, g₂ ω)))
      (((expMeasure 1).prod (P₀.map I)).prod ((expMeasure 1).prod (expMeasure 1))) P₀ :=
    hindep_gI_12.hasLaw_prod hpair_gI hpair₁₂
  rw [coverageProb_eq_add_joint hg₁ hg₂ hindep₁₂ a P T_hat hL₁ hL₂ hT]
  have hjoint (c : ℝ) (hc : 0 ≤ c) (hc_pos : 0 < c) (S₂ : Set (ℝ × ℝ)) (hS₂ : MeasurableSet S₂) :
      P₀.real {ω | T_hat < g ω * c / I ω ∧ (g₁ ω, g₂ ω) ∈ S₂} =
        (∫ ω, Real.exp (-(T_hat * I ω / c)) ∂P₀) *
          ((expMeasure 1).prod (expMeasure 1)).real S₂ := by
    let S₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | (T_hat / c) * p.2 < p.1}
    have hS₁ : MeasurableSet S₁ :=
      measurableSet_lt (measurable_const.mul measurable_snd) measurable_fst
    have hae_set : {ω | T_hat < g ω * c / I ω ∧ (g₁ ω, g₂ ω) ∈ S₂} =ᵐ[P₀]
        ((fun ω ↦ ((g ω, I ω), (g₁ ω, g₂ ω))) ⁻¹' (S₁ ×ˢ S₂)) := by
      filter_upwards [hI_pos] with ω hIω
      simp only [mem_ofPred_eq, mem_preimage, mem_prod, S₁]
      refine and_congr_left fun _ ↦ ?_
      rw [lt_div_iff₀ hIω, div_mul_eq_mul_div, div_lt_iff₀ hc_pos]
    have hpre₁ : {ω | (T_hat / c) * I ω < g ω} = (fun ω ↦ (g ω, I ω)) ⁻¹' S₁ := rfl
    have hS₁_eval : ((expMeasure 1).prod (P₀.map I)).real S₁ =
        ∫ ω, Real.exp (-(T_hat * I ω / c)) ∂P₀ := by
      rw [← hpair_gI.map_eq,
        map_measureReal_apply_of_aemeasurable hpair_gI.aemeasurable hS₁, ← hpre₁,
        measureReal_exp_gt_mul_of_indepFun hg hI_meas hI_nn hindep_gI (div_nonneg hThat hc)]
      congr 1; ext ω; ring_nf
    rw [measureReal_congr hae_set,
      ← map_measureReal_apply_of_aemeasurable hquad.aemeasurable (hS₁.prod hS₂),
      hquad.map_eq, measureReal_prod_prod, hS₁_eval]
  have hS_ccu : MeasurableSet {p : ℝ × ℝ | IsCCUGainRatio L r₁ r₂ T p.1 p.2} := by
    simp only [isCCUGainRatio_iff]
    exact measurableSet_lt measurable_const
      ((measurable_fst.mul_const (L r₁)).div (measurable_snd.mul_const (L r₂)))
  have hS_ceu : MeasurableSet {p : ℝ × ℝ | IsCEUGainRatio L r₁ r₂ T p.1 p.2} := by
    simp only [isCEUGainRatio_iff]
    exact measurableSet_lt ((measurable_fst.mul_const (L r₁)).div (measurable_snd.mul_const (L r₂)))
      measurable_const
  have h1 : {ω | T_hat < ccuRawSIR P (g ω) (L r₁) (I ω) ∧
      IsCCUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)} =
      {ω | T_hat < g ω * (P * L r₁) / I ω ∧
        (g₁ ω, g₂ ω) ∈ {p : ℝ × ℝ | IsCCUGainRatio L r₁ r₂ T p.1 p.2}} := by
    ext ω; simp [ccuRawSIR_def, mul_assoc]
  have h2 : {ω | T_hat < ceuRawSIR a P (g ω) (L r₁) (I ω) ∧
      IsCEUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)} =
      {ω | T_hat < g ω * (a * P * L r₁) / I ω ∧
        (g₁ ω, g₂ ω) ∈ {p : ℝ × ℝ | IsCEUGainRatio L r₁ r₂ T p.1 p.2}} := by
    ext ω; simp only [mem_ofPred_eq, ceuRawSIR_def]; ring_nf
  rw [h1, h2, hjoint (P * L r₁) hPL.le hPL _ hS_ccu, hjoint (a * P * L r₁) haPL.le haPL _ hS_ceu,
    measureReal_isCCUGainRatio_prod_expMeasure hL₁ hL₂ hT,
    measureReal_isCEUGainRatio_prod_expMeasure hL₁ hL₂ hT]
  ring

/-- Closed-form Rayleigh-fading coverage probability
`p_c \exp(-\hat{T} I / (P L(r_1))) + p_e \exp(-\hat{T} I / (a P L(r_1)))` for given distances
`(r_1, r_2)` and deterministic/conditioned positive intercell interference `I`. -/
def rayleighCoverageFormula (a P : ℝ) (L : ℝ → ℝ) (r₁ r₂ T T_hat I : ℝ) : ℝ :=
  ccuClassProb L r₁ r₂ T * Real.exp (-(T_hat * I / (P * L r₁))) +
    ceuClassProb L r₁ r₂ T * Real.exp (-(T_hat * I / (a * P * L r₁)))

/-- Defining equation for `rayleighCoverageFormula`. -/
theorem rayleighCoverageFormula_def (a P : ℝ) (L : ℝ → ℝ) (r₁ r₂ T T_hat I : ℝ) :
    rayleighCoverageFormula a P L r₁ r₂ T T_hat I =
      ccuClassProb L r₁ r₂ T * Real.exp (-(T_hat * I / (P * L r₁))) +
        ceuClassProb L r₁ r₂ T * Real.exp (-(T_hat * I / (a * P * L r₁))) := by
  rfl

/-- **Closed-Form Rayleigh-Fading Coverage Probability Identity (Constant Interference).**
Specializing `coverageProb_eq_integral_exp_randomInterference` to constant positive interference
`I₀ > 0` recovers `rayleighCoverageFormula a P L r₁ r₂ T T_hat I₀`. -/
theorem coverageProb_eq_rayleighCoverageFormula {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    {g g₁ g₂ : Ω → ℝ} (hg : HasLaw g (expMeasure 1) P₀)
    (hg₁ : HasLaw g₁ (expMeasure 1) P₀) (hg₂ : HasLaw g₂ (expMeasure 1) P₀)
    (hindep₁₂ : IndepFun g₁ g₂ P₀) (hindep_g : IndepFun g (fun ω ↦ (g₁ ω, g₂ ω)) P₀)
    {a P : ℝ} (ha : 0 < a) (hP : 0 < P) {L : ℝ → ℝ} {r₁ r₂ T T_hat I₀ : ℝ}
    (hL₁ : 0 < L r₁) (hL₂ : 0 < L r₂) (hT : 0 ≤ T) (hThat : 0 ≤ T_hat) (hI₀ : 0 < I₀) :
    coverageProb P₀ a P L r₁ r₂ T T_hat g g₁ g₂ (fun _ ↦ I₀) =
      rayleighCoverageFormula a P L r₁ r₂ T T_hat I₀ := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure P₀ := hg.isProbabilityMeasure
  have hindep_gI : IndepFun g (fun _ : Ω ↦ I₀) P₀ := indepFun_const_right g I₀
  have hindep_gI_12 : IndepFun (fun ω ↦ (g ω, I₀)) (fun ω ↦ (g₁ ω, g₂ ω)) P₀ :=
    hindep_g.comp (measurable_id.prodMk measurable_const) measurable_id
  rw [coverageProb_eq_integral_exp_randomInterference hg hg₁ hg₂ measurable_const.aemeasurable
    (ae_of_all _ fun _ ↦ hI₀) hindep₁₂ hindep_gI hindep_gI_12 ha hP hL₁ hL₂ hT hThat,
    integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul,
    rayleighCoverageFormula_def]

/-! ### Section 3 (Unconditional Planar PPP): Coverage Probability over Random Distances -/

/-- Unconditional coverage probability `\mathcal{P}(\hat{T}) = \mathbf{P}(SIR > \hat{T})` over a
planar base-station Poisson Point Process `N`, where `r_1 = (nearestBSDist (N ω)).toReal` and
`r_2 = (secondNearestBSDist (N ω)).toReal` (Section 3, Equation 17). -/
def overallCoverageProb {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    (N : Ω → Measure Plane2D) (a P : ℝ) (L : ℝ → ℝ) (T T_hat : ℝ) (g g₁ g₂ I : Ω → ℝ) : ℝ :=
  P₀.real {ω | T_hat < downlinkSIR a P L (nearestBSDist (N ω)).toReal
    (secondNearestBSDist (N ω)).toReal T (g ω) (g₁ ω) (g₂ ω) (I ω)}

/-- Defining equation for `overallCoverageProb`. -/
theorem overallCoverageProb_def {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    (N : Ω → Measure Plane2D) (a P : ℝ) (L : ℝ → ℝ) (T T_hat : ℝ) (g g₁ g₂ I : Ω → ℝ) :
    overallCoverageProb P₀ N a P L T T_hat g g₁ g₂ I =
      P₀.real {ω | T_hat < downlinkSIR a P L (nearestBSDist (N ω)).toReal
        (secondNearestBSDist (N ω)).toReal T (g ω) (g₁ ω) (g₂ ω) (I ω)} := by
  rfl

/-- Unconditional-scenario CCU conditional coverage probability `\mathbf{P}(SIR_c > \hat{T})`
conditioned on the random-distance CCU classification event (Equations 15 and 18). -/
def overallCCUCondCoverageProb {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    (N : Ω → Measure Plane2D) (P : ℝ) (L : ℝ → ℝ) (T T_hat : ℝ) (g g₁ g₂ I : Ω → ℝ) : ℝ :=
  (ProbabilityTheory.cond P₀
    {ω | IsCCUGainRatio L (nearestBSDist (N ω)).toReal
      (secondNearestBSDist (N ω)).toReal T (g₁ ω) (g₂ ω)}).real
    {ω | T_hat < ccuRawSIR P (g ω) (L (nearestBSDist (N ω)).toReal) (I ω)}

/-- Defining equation for `overallCCUCondCoverageProb`. -/
theorem overallCCUCondCoverageProb_def {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    (N : Ω → Measure Plane2D) (P : ℝ) (L : ℝ → ℝ) (T T_hat : ℝ) (g g₁ g₂ I : Ω → ℝ) :
    overallCCUCondCoverageProb P₀ N P L T T_hat g g₁ g₂ I =
      (ProbabilityTheory.cond P₀
        {ω | IsCCUGainRatio L (nearestBSDist (N ω)).toReal
          (secondNearestBSDist (N ω)).toReal T (g₁ ω) (g₂ ω)}).real
        {ω | T_hat < ccuRawSIR P (g ω) (L (nearestBSDist (N ω)).toReal) (I ω)} := by
  rfl

/-- Unconditional-scenario CEU conditional coverage probability `\mathbf{P}(SIR_e > \hat{T})`
conditioned on the random-distance CEU classification event (Equations 16 and 18). -/
def overallCEUCondCoverageProb {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    (N : Ω → Measure Plane2D) (a P : ℝ) (L : ℝ → ℝ) (T T_hat : ℝ) (g g₁ g₂ I : Ω → ℝ) : ℝ :=
  (ProbabilityTheory.cond P₀
    {ω | IsCEUGainRatio L (nearestBSDist (N ω)).toReal
      (secondNearestBSDist (N ω)).toReal T (g₁ ω) (g₂ ω)}).real
    {ω | T_hat < ceuRawSIR a P (g ω) (L (nearestBSDist (N ω)).toReal) (I ω)}

/-- Defining equation for `overallCEUCondCoverageProb`. -/
theorem overallCEUCondCoverageProb_def {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    (N : Ω → Measure Plane2D) (a P : ℝ) (L : ℝ → ℝ) (T T_hat : ℝ) (g g₁ g₂ I : Ω → ℝ) :
    overallCEUCondCoverageProb P₀ N a P L T T_hat g g₁ g₂ I =
      (ProbabilityTheory.cond P₀
        {ω | IsCEUGainRatio L (nearestBSDist (N ω)).toReal
          (secondNearestBSDist (N ω)).toReal T (g₁ ω) (g₂ ω)}).real
        {ω | T_hat < ceuRawSIR a P (g ω) (L (nearestBSDist (N ω)).toReal) (I ω)} := by
  rfl

private lemma measurable_overall_gain_events {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    {N : Ω → Measure Plane2D} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P₀ N
      ((rate : ℝ≥0∞) • (volume : Measure Plane2D)))
    {g₁ g₂ : Ω → ℝ}
    (hg₁ : HasLaw g₁ (expMeasure 1) P₀) (hg₂ : HasLaw g₂ (expMeasure 1) P₀)
    (hindep₁₂ : IndepFun g₁ g₂ P₀)
    {L : ℝ → ℝ} (hL_meas : Measurable L) (T : ℝ) :
    NullMeasurableSet
        {ω | IsCEUGainRatio L (nearestBSDist (N ω)).toReal
          (secondNearestBSDist (N ω)).toReal T (g₁ ω) (g₂ ω)} P₀ ∧
      NullMeasurableSet
        {ω | IsCCUGainRatio L (nearestBSDist (N ω)).toReal
          (secondNearestBSDist (N ω)).toReal T (g₁ ω) (g₂ ω)} P₀ := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure P₀ := hN.isProbabilityMeasure
  have hrad_meas : Measurable (fun x : Plane2D ↦ ‖x‖₊) := continuous_nnNorm.measurable
  have hdist_meas : Measurable
      (fun ω ↦ ((nearestBSDist (N ω)).toReal, (secondNearestBSDist (N ω)).toReal)) := by
    simp_rw [nearestBSDist_def, secondNearestBSDist_def]
    have hmap : Measurable (fun ω ↦ (N ω).map (fun x : Plane2D ↦ ‖x‖₊)) :=
      (Measure.measurable_map _ hrad_meas).comp hN.measurable
    exact (ENNReal.measurable_toReal.comp ((Measure.measurable_occurrenceTime 0).comp hmap)).prodMk
      (ENNReal.measurable_toReal.comp ((Measure.measurable_occurrenceTime 1).comp hmap))
  have hfad_meas : AEMeasurable (fun ω ↦ (g₁ ω, g₂ ω)) P₀ :=
    (hindep₁₂.hasLaw_prod hg₁ hg₂).aemeasurable
  have htot : AEMeasurable
      (fun ω ↦ (((nearestBSDist (N ω)).toReal, (secondNearestBSDist (N ω)).toReal),
        (g₁ ω, g₂ ω))) P₀ :=
    hdist_meas.aemeasurable.prodMk hfad_meas
  have hS_ceu : MeasurableSet
      {q : (ℝ × ℝ) × (ℝ × ℝ) | IsCEUGainRatio L q.1.1 q.1.2 T q.2.1 q.2.2} := by
    simp only [isCEUGainRatio_iff]
    exact measurableSet_lt
      (((measurable_fst.comp measurable_snd).mul
        (hL_meas.comp (measurable_fst.comp measurable_fst))).div
        ((measurable_snd.comp measurable_snd).mul
          (hL_meas.comp (measurable_snd.comp measurable_fst))))
      measurable_const
  have hS_ccu : MeasurableSet
      {q : (ℝ × ℝ) × (ℝ × ℝ) | IsCCUGainRatio L q.1.1 q.1.2 T q.2.1 q.2.2} := by
    simp only [isCCUGainRatio_iff]
    exact measurableSet_lt measurable_const
      (((measurable_fst.comp measurable_snd).mul
        (hL_meas.comp (measurable_fst.comp measurable_fst))).div
        ((measurable_snd.comp measurable_snd).mul
          (hL_meas.comp (measurable_snd.comp measurable_fst))))
  exact ⟨htot.nullMeasurable hS_ceu, htot.nullMeasurable hS_ccu⟩

/-- **Unconditional Joint-Event Coverage Decomposition on a Planar PPP (Section 3, Equation 19).**
For a homogeneous 2D Poisson Point Process `N` of intensity `rate • volume` (`0 < rate`)
independent of independent unit-mean exponential broadcast gains `g₁, g₂`, the unconditional
coverage probability splits into the sum of the CCU and CEU joint coverage probabilities. -/
theorem overallCoverageProb_eq_add_joint {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    {N : Ω → Measure Plane2D} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P₀ N
      ((rate : ℝ≥0∞) • (volume : Measure Plane2D)))
    (hrate : 0 < rate) {g g₁ g₂ I : Ω → ℝ}
    (hg₁ : HasLaw g₁ (expMeasure 1) P₀) (hg₂ : HasLaw g₂ (expMeasure 1) P₀)
    (hindep₁₂ : IndepFun g₁ g₂ P₀) (hindepN : IndepFun N (fun ω ↦ (g₁ ω, g₂ ω)) P₀)
    (a P : ℝ) {L : ℝ → ℝ} (hL_meas : Measurable L) (hL_pos : ∀ r > 0, 0 < L r)
    {T : ℝ} (T_hat : ℝ) (hT : 0 ≤ T) :
    overallCoverageProb P₀ N a P L T T_hat g g₁ g₂ I =
      P₀.real {ω | T_hat < ccuRawSIR P (g ω) (L (nearestBSDist (N ω)).toReal) (I ω) ∧
        IsCCUGainRatio L (nearestBSDist (N ω)).toReal
          (secondNearestBSDist (N ω)).toReal T (g₁ ω) (g₂ ω)} +
      P₀.real {ω | T_hat < ceuRawSIR a P (g ω) (L (nearestBSDist (N ω)).toReal) (I ω) ∧
        IsCEUGainRatio L (nearestBSDist (N ω)).toReal
          (secondNearestBSDist (N ω)).toReal T (g₁ ω) (g₂ ω)} := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure P₀ := hN.isProbabilityMeasure
  let A : Set Ω := {ω | T_hat < downlinkSIR a P L (nearestBSDist (N ω)).toReal
    (secondNearestBSDist (N ω)).toReal T (g ω) (g₁ ω) (g₂ ω) (I ω)}
  let Ec : Set Ω := {ω | IsCCUGainRatio L (nearestBSDist (N ω)).toReal
    (secondNearestBSDist (N ω)).toReal T (g₁ ω) (g₂ ω)}
  let Ee : Set Ω := {ω | IsCEUGainRatio L (nearestBSDist (N ω)).toReal
    (secondNearestBSDist (N ω)).toReal T (g₁ ω) (g₂ ω)}
  obtain ⟨hEe, hEc⟩ := measurable_overall_gain_events hN hg₁ hg₂ hindep₁₂ hL_meas T
  have hdisj : Disjoint Ee Ec := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Ee, Ec, mem_ofPred_eq, isCEUGainRatio_iff, isCCUGainRatio_iff] at h1 h2
    exact lt_asymm h1 h2
  have hunion_real : P₀.real (Ee ∪ Ec) = 1 := by
    rw [measureReal_def, measure_union₀ hEc hdisj.aedisjoint,
      ENNReal.toReal_add (measure_ne_top P₀ _) (measure_ne_top P₀ _),
      ← measureReal_def, ← measureReal_def,
      measureReal_overall_isCEUGainRatio_planar_ppp hN hrate hg₁ hg₂ hindep₁₂ hindepN
        hL_meas hL_pos hT,
      measureReal_overall_isCCUGainRatio_planar_ppp hN hrate hg₁ hg₂ hindep₁₂ hindepN
        hL_meas hL_pos hT,
      overallCEUClassProb_add_overallCCUClassProb]
  have hcompl_zero : P₀ (Ee ∪ Ec)ᶜ = 0 := by
    refine (measureReal_eq_zero_iff (measure_ne_top P₀ _)).mp ?_
    rw [measureReal_compl₀ (hEe.union hEc), probReal_univ, hunion_real, sub_self]
  have hmem_ae : ∀ᵐ ω ∂P₀, ω ∈ Ee ∪ Ec := by
    rw [ae_iff]
    exact hcompl_zero
  have hAc_ae : (A ∩ Eeᶜ : Set Ω) =ᵐ[P₀] A ∩ Ec := by
    filter_upwards [hmem_ae] with ω hω
    simp only [mem_inter_iff, mem_compl_iff]
    refine ⟨fun ⟨hA, hnot_e⟩ ↦ ⟨hA, hω.resolve_left hnot_e⟩,
      fun ⟨hA, hEc_ω⟩ ↦ ⟨hA, fun hEe_ω ↦ Set.disjoint_left.mp hdisj hEe_ω hEc_ω⟩⟩
  have hsplit : P₀ A = P₀ (A ∩ Eeᶜ) + P₀ (A ∩ Ee) := by
    rw [add_comm, ← Set.sdiff_eq, measure_inter_add_sdiff₀ A hEe]
  have hA_Ec : A ∩ Ec = {ω | T_hat < ccuRawSIR P (g ω) (L (nearestBSDist (N ω)).toReal) (I ω) ∧
      IsCCUGainRatio L (nearestBSDist (N ω)).toReal
        (secondNearestBSDist (N ω)).toReal T (g₁ ω) (g₂ ω)} := by
    ext ω
    simp only [A, Ec, mem_inter_iff, mem_ofPred_eq, downlinkSIR_def, isCEUGainRatio_iff,
      isCCUGainRatio_iff]
    constructor
    · rintro ⟨h1, h2⟩; rw [ite_eq_right (not_lt.mpr h2.le)] at h1; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; rw [ite_eq_right (not_lt.mpr h2.le)]; exact ⟨h1, h2⟩
  have hA_Ee : A ∩ Ee = {ω | T_hat < ceuRawSIR a P (g ω) (L (nearestBSDist (N ω)).toReal) (I ω) ∧
      IsCEUGainRatio L (nearestBSDist (N ω)).toReal
        (secondNearestBSDist (N ω)).toReal T (g₁ ω) (g₂ ω)} := by
    ext ω
    simp only [A, Ee, mem_inter_iff, mem_ofPred_eq, downlinkSIR_def]
    constructor
    · rintro ⟨h1, h2⟩; rw [ite_eq_left h2] at h1; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; rw [ite_eq_left h2]; exact ⟨h1, h2⟩
  rw [overallCoverageProb_def, measureReal_def, hsplit, measure_congr hAc_ae, hA_Ec, hA_Ee,
    ENNReal.toReal_add (measure_ne_top P₀ _) (measure_ne_top P₀ _), ← measureReal_def,
    ← measureReal_def]

/-- **Unconditional Bayes' Rule Coverage Decomposition on a Planar PPP (Section 3, Equation 18).**
Expresses `overallCoverageProb` as the conditional CCU and CEU coverage probabilities weighted by
the unconditional CCU and CEU classification event probabilities. -/
theorem overallCoverageProb_eq_cond_mul_add {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    {N : Ω → Measure Plane2D} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P₀ N
      ((rate : ℝ≥0∞) • (volume : Measure Plane2D)))
    (hrate : 0 < rate) {g g₁ g₂ I : Ω → ℝ}
    (hg₁ : HasLaw g₁ (expMeasure 1) P₀) (hg₂ : HasLaw g₂ (expMeasure 1) P₀)
    (hindep₁₂ : IndepFun g₁ g₂ P₀) (hindepN : IndepFun N (fun ω ↦ (g₁ ω, g₂ ω)) P₀)
    (a P : ℝ) {L : ℝ → ℝ} (hL_meas : Measurable L) (hL_pos : ∀ r > 0, 0 < L r)
    {T : ℝ} (T_hat : ℝ) (hT : 0 ≤ T) :
    overallCoverageProb P₀ N a P L T T_hat g g₁ g₂ I =
      overallCCUCondCoverageProb P₀ N P L T T_hat g g₁ g₂ I *
        P₀.real {ω | IsCCUGainRatio L (nearestBSDist (N ω)).toReal
          (secondNearestBSDist (N ω)).toReal T (g₁ ω) (g₂ ω)} +
      overallCEUCondCoverageProb P₀ N a P L T T_hat g g₁ g₂ I *
        P₀.real {ω | IsCEUGainRatio L (nearestBSDist (N ω)).toReal
          (secondNearestBSDist (N ω)).toReal T (g₁ ω) (g₂ ω)} := by
  let _ : IsProbabilityMeasure P₀ := hN.isProbabilityMeasure
  obtain ⟨hEe, hEc⟩ := measurable_overall_gain_events hN hg₁ hg₂ hindep₁₂ hL_meas T
  rw [overallCoverageProb_eq_add_joint hN hrate hg₁ hg₂ hindep₁₂ hindepN a P hL_meas hL_pos
      T_hat hT,
    overallCCUCondCoverageProb_def, overallCEUCondCoverageProb_def,
    cond_measureReal_mul hEc, cond_measureReal_mul hEe]
  rfl

/-- **Unconditional Coverage Probability in Terms of `\overline{p}_c` and `\overline{p}_e`
(Equations 18 and 10).** Combining random-distance Equation (18) with Proposition 2 on the planar
PPP yields `\mathcal{P}(\hat{T}) = \mathbf{P}(SIR_c > \hat{T}) \overline{p}_c +
\mathbf{P}(SIR_e > \hat{T}) \overline{p}_e`. -/
theorem overallCoverageProb_eq_cond_mul_classProb {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    {N : Ω → Measure Plane2D} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P₀ N
      ((rate : ℝ≥0∞) • (volume : Measure Plane2D)))
    (hrate : 0 < rate) {g g₁ g₂ I : Ω → ℝ}
    (hg₁ : HasLaw g₁ (expMeasure 1) P₀) (hg₂ : HasLaw g₂ (expMeasure 1) P₀)
    (hindep₁₂ : IndepFun g₁ g₂ P₀) (hindepN : IndepFun N (fun ω ↦ (g₁ ω, g₂ ω)) P₀)
    (a P : ℝ) {L : ℝ → ℝ} (hL_meas : Measurable L) (hL_pos : ∀ r > 0, 0 < L r)
    {T : ℝ} (T_hat : ℝ) (hT : 0 ≤ T) :
    overallCoverageProb P₀ N a P L T T_hat g g₁ g₂ I =
      overallCCUCondCoverageProb P₀ N P L T T_hat g g₁ g₂ I *
        overallCCUClassProb (rate : ℝ) L T +
      overallCEUCondCoverageProb P₀ N a P L T T_hat g g₁ g₂ I *
        overallCEUClassProb (rate : ℝ) L T := by
  rw [overallCoverageProb_eq_cond_mul_add hN hrate hg₁ hg₂ hindep₁₂ hindepN a P hL_meas hL_pos
      T_hat hT,
    measureReal_overall_isCCUGainRatio_planar_ppp hN hrate hg₁ hg₂ hindep₁₂ hindepN
      hL_meas hL_pos hT,
    measureReal_overall_isCEUGainRatio_planar_ppp hN hrate hg₁ hg₂ hindep₁₂ hindepN
      hL_meas hL_pos hT]

end Papers.arxiv_2510_18440
