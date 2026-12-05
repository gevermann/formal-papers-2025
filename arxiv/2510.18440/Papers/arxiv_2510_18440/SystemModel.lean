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
public import Papers.arxiv_2510_18440.PlanarPPP
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# System Model and Modified Fractional Frequency Reuse Classification

This module formalizes Section 2.1 (`\label{algorithmdis}`, Equations 2–11, Propositions 1–3) of
`arXiv:2510.18440v1` (*Performance of Modified Fractional Frequency Reuse Algorithm in Random Ultra
Dense Networks* by Bach Hung Luu, Samuel Harry Gardner, Sinh Cong Lam, and Trong Minh Hoang), built
directly atop the planar homogeneous Poisson Point Process derivation of Equation (1) in
`Papers.«arxiv-2510.18440».PlanarPPP`:

1. **Broadcast Channel SINR and Modified FFR Classification (Equations 2–4)**:
   - Broadcast-channel received signal-to-interference-plus-noise ratios `broadcastSINR` from the
     nearest and second nearest base stations (Equation 2).
   - Equivalence of the signal-ratio classification criterion `S_1 / S_2 < T` (Equation 3) and the
     channel-gain path-loss ratio criterion `g_1 L(r_1) / (g_2 L(r_2)) < T` (Equation 4) whenever
     `P ≠ 0` and `I + \sigma^2 ≠ 0` (`isCEUSignalRatio_broadcastSINR_iff`).
2. **Scenario Classification Probabilities (Proposition 1, Equations 5–8)**:
   - Closed-form cell-edge user (CEU) and cell-center user (CCU) classification probabilities
     `ceuClassProb` (`p_e = T L(r_2) / (L(r_1) + T L(r_2))`) and `ccuClassProb`
     (`p_c = 1 - p_e = L(r_1) / (L(r_1) + T L(r_2))`) for a given distance realization `(r_1, r_2)`.
   - Full measure-theoretic derivation for independent unit-mean exponential channel power gains
     `g_1, g_2` (`ProbabilityTheory.expMeasure 1`), formalizing each step of the paper's proof
     (Equations 6, 7, and 8), together with the Equation (5) statement-discrepancy witnesses
     (`ceuClassProb_ne_printedEq5_of_ne_one`, `measureReal_isCEUGainRatio_ne_printedEq5`,
     `printedEq5_sum_ne_one_of_ne_one`).
3. **Thinned Base-Station Densities (`\label{BSdens}`, Equation 9)**:
   - Simultaneous CEU- and CCU-transmitting base-station densities `\lambda_e = \lambda p_e` and
     `\lambda_c = \lambda p_c` (`ceuBSDensity`, `ccuBSDensity`, `ceuBSDensity_add_ccuBSDensity`),
     and independent thinning of a homogeneous planar Poisson Point Process into independent
     CEU- and CCU-transmitting planar Poisson Point Processes (`planar_ppp_thinning_ceu_ccu`).
4. **Overall Classification Probabilities across Network Scenarios (Proposition 2,
   `\label{overPe}`, Equation 10)**:
   - Unconditional CEU and CCU classification probabilities `overallCEUClassProb` (`\overline{p}_e`)
     and `overallCCUClassProb` (`\overline{p}_c = 1 - \overline{p}_e`), proved equal to the
     unconditional event probabilities both on the product law
     `jointNearestDistMeasure lam × (expMeasure 1 × expMeasure 1)` and directly for any homogeneous
     2D Poisson Point Process `N` independent of `(g_1, g_2)`
     (`measureReal_overall_isCEUGainRatio_planar_ppp`,
     `measureReal_overall_isCCUGainRatio_planar_ppp`).
5. **Average Base-Station Transmission Power (Proposition 3, Equation 11)**:
   - Random serving transmission power `txPowerRV` (`P` on CCU, `\phi P` on CEU) and proof that its
     expectation equals `\overline{P} = P (p_c + \phi p_e)` (`avgTxPower`,
     `integral_txPowerRV_eq_avgTxPower`) for fixed `(r_1, r_2)`, and
     `P (\overline{p}_c + \phi \overline{p}_e)` (`overallAvgTxPower`,
     `integral_txPowerRV_planar_ppp_eq_overallAvgTxPower`) unconditionally over a planar PPP `N`.

## Main declarations

- `Papers.«arxiv-2510.18440».broadcastSINR`,
  `Papers.«arxiv-2510.18440».IsCEUSignalRatio`,
  `Papers.«arxiv-2510.18440».IsCEUGainRatio`,
  `Papers.«arxiv-2510.18440».IsCCUGainRatio`,
  `Papers.«arxiv-2510.18440».isCEUSignalRatio_broadcastSINR_iff`
- `Papers.«arxiv-2510.18440».ceuClassProb`,
  `Papers.«arxiv-2510.18440».ccuClassProb`,
  `Papers.«arxiv-2510.18440».integral_exp_neg_mul_expMeasure_one`,
  `Papers.«arxiv-2510.18440».one_sub_integral_exp_neg_mul_expMeasure_one`,
  `Papers.«arxiv-2510.18440».measureReal_isCEUGainRatio_eq`,
  `Papers.«arxiv-2510.18440».measureReal_isCCUGainRatio_eq`,
  `Papers.«arxiv-2510.18440».ceuClassProb_ne_printedEq5_of_ne_one`,
  `Papers.«arxiv-2510.18440».measureReal_isCEUGainRatio_ne_printedEq5`,
  `Papers.«arxiv-2510.18440».printedEq5_sum_ne_one_of_ne_one`
- `Papers.«arxiv-2510.18440».ceuBSDensity`,
  `Papers.«arxiv-2510.18440».ccuBSDensity`,
  `Papers.«arxiv-2510.18440».ceuBSDensity_add_ccuBSDensity`,
  `Papers.«arxiv-2510.18440».planar_ppp_thinning_ceu_ccu`
- `Papers.«arxiv-2510.18440».overallCEUClassProb`,
  `Papers.«arxiv-2510.18440».overallCCUClassProb`,
  `Papers.«arxiv-2510.18440».overallCEUClassProb_eq_integral_jointNearestDistMeasure`,
  `Papers.«arxiv-2510.18440».measureReal_overall_isCEUGainRatio_eq`,
  `Papers.«arxiv-2510.18440».measureReal_overall_isCCUGainRatio_eq`,
  `Papers.«arxiv-2510.18440».measureReal_overall_isCEUGainRatio_planar_ppp`,
  `Papers.«arxiv-2510.18440».measureReal_overall_isCCUGainRatio_planar_ppp`
- `Papers.«arxiv-2510.18440».txPowerRV`,
  `Papers.«arxiv-2510.18440».avgTxPower`,
  `Papers.«arxiv-2510.18440».overallAvgTxPower`,
  `Papers.«arxiv-2510.18440».integral_txPowerRV_eq_avgTxPower`,
  `Papers.«arxiv-2510.18440».integral_txPowerRV_planar_ppp_eq_overallAvgTxPower`

## Source correspondence

- `manuscript.tex`:
  - Section 2.1 (`\label{algorithmdis}`, Equations 2–4, lines 71–87): `broadcastSINR`,
    `IsCEUSignalRatio`, `IsCEUGainRatio`, `IsCCUGainRatio`,
    `isCEUSignalRatio_broadcastSINR_iff`.
  - Section 2.1, Proposition 1 and proof (Equations 5–8, lines 89–113): `ceuClassProb`,
    `ccuClassProb`, `integral_exp_neg_mul_expMeasure_one`,
    `one_sub_integral_exp_neg_mul_expMeasure_one`, `measureReal_isCEUGainRatio_eq`,
    `measureReal_isCCUGainRatio_eq`, `ceuClassProb_ne_printedEq5_of_ne_one`,
    `measureReal_isCEUGainRatio_ne_printedEq5`, `printedEq5_sum_ne_one_of_ne_one`.
  - Section 2.1, Equation (9) (`\label{BSdens}`, lines 115–119): `ceuBSDensity`, `ccuBSDensity`,
    `ceuBSDensity_add_ccuBSDensity`, `planar_ppp_thinning_ceu_ccu`.
  - Section 2.1, Proposition 2 (`\label{overPe}`, Equation 10, lines 121–131):
    `overallCEUClassProb`, `overallCCUClassProb`,
    `overallCEUClassProb_eq_integral_jointNearestDistMeasure`,
    `measureReal_overall_isCEUGainRatio_eq`, `measureReal_overall_isCCUGainRatio_eq`,
    `measureReal_overall_isCEUGainRatio_planar_ppp`,
    `measureReal_overall_isCCUGainRatio_planar_ppp`.
  - Section 2.1, Proposition 3 (Equation 11, lines 133–138): `txPowerRV`, `avgTxPower`,
    `overallAvgTxPower`, `integral_txPowerRV_eq_avgTxPower`,
    `integral_txPowerRV_planar_ppp_eq_overallAvgTxPower`.

## Formalization Notes

- In Proposition 1 (`manuscript.tex`, lines 89–95, Equation 5), the displayed formulas write
  `p_e = T L(r_2) / (1 + T L(r_2))` and `p_c = 1 - p_e = L(r_1) / (1 + T L(r_2))` with `1` in the
  first term of the denominator instead of `L(r_1)`, whereas the proof of Proposition 1
  (`manuscript.tex`, line 110, Equation 8) and Proposition 2 (`manuscript.tex`, line 124,
  Equation 10) derive and use `p_e = T L(r_2) / (L(r_1) + T L(r_2))` and
  `p_c = 1 - p_e = L(r_1) / (L(r_1) + T L(r_2))`. Whenever `L(r_1) \neq 1`, the printed expression
  in Equation 5 differs from the probability `P(g_1 L(r_1) / (g_2 L(r_2)) < T)` of independent
  unit-mean exponential channel gains and violates `p_e + p_c = 1`
  (`ceuClassProb_ne_printedEq5_of_ne_one`, `measureReal_isCEUGainRatio_ne_printedEq5`,
  `printedEq5_sum_ne_one_of_ne_one`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_18440

/-! ### Section 2.1: Broadcast Channel SINR and Modified FFR Classification Criterion -/

/-- Broadcast-channel received signal-to-interference-plus-noise ratio (SINR) from a base station at
distance `r` with transmission power `P`, instantaneous channel power gain `g`, path loss `Lr`,
intercell interference `I`, and Gaussian noise standard deviation `\sigma` (Equation 2). -/
def broadcastSINR (P g Lr I σ : ℝ) : ℝ :=
  P * g * Lr / (I + σ ^ 2)

/-- Defining equation for `broadcastSINR`. -/
theorem broadcastSINR_def (P g Lr I σ : ℝ) :
    broadcastSINR P g Lr I σ = P * g * Lr / (I + σ ^ 2) := by
  rfl

/-- Signal-ratio classification predicate `S_1 / S_2 < T` defining a cell-edge user (CEU) in the
Modified Fractional Frequency Reuse scheme (Equation 3). -/
def IsCEUSignalRatio (S₁ S₂ T : ℝ) : Prop :=
  S₁ / S₂ < T

/-- Defining equation for `IsCEUSignalRatio`. -/
@[simp, grind =]
theorem isCEUSignalRatio_iff (S₁ S₂ T : ℝ) :
    IsCEUSignalRatio S₁ S₂ T ↔ S₁ / S₂ < T := by
  rfl

/-- Simplified channel-gain path-loss ratio predicate `g_1 L(r_1) / (g_2 L(r_2)) < T` defining a
cell-edge user (CEU) (Equation 4). -/
def IsCEUGainRatio (L : ℝ → ℝ) (r₁ r₂ T g₁ g₂ : ℝ) : Prop :=
  (g₁ * L r₁) / (g₂ * L r₂) < T

/-- Decidability instance for `IsCEUGainRatio`. -/
instance instDecidableIsCEUGainRatio (L : ℝ → ℝ) (r₁ r₂ T g₁ g₂ : ℝ) :
    Decidable (IsCEUGainRatio L r₁ r₂ T g₁ g₂) :=
  inferInstanceAs (Decidable ((g₁ * L r₁) / (g₂ * L r₂) < T))

/-- Defining equation for `IsCEUGainRatio`. -/
@[simp, grind =]
theorem isCEUGainRatio_iff (L : ℝ → ℝ) (r₁ r₂ T g₁ g₂ : ℝ) :
    IsCEUGainRatio L r₁ r₂ T g₁ g₂ ↔ (g₁ * L r₁) / (g₂ * L r₂) < T := by
  rfl

/-- Strict complementary channel-gain path-loss ratio predicate `g_1 L(r_1) / (g_2 L(r_2)) > T`
defining a cell-center user (CCU) in Equations (12), (15), (18), and (19). -/
def IsCCUGainRatio (L : ℝ → ℝ) (r₁ r₂ T g₁ g₂ : ℝ) : Prop :=
  T < (g₁ * L r₁) / (g₂ * L r₂)

/-- Defining equation for `IsCCUGainRatio`. -/
@[simp, grind =]
theorem isCCUGainRatio_iff (L : ℝ → ℝ) (r₁ r₂ T g₁ g₂ : ℝ) :
    IsCCUGainRatio L r₁ r₂ T g₁ g₂ ↔ T < (g₁ * L r₁) / (g₂ * L r₂) := by
  rfl

/-- **Equivalence of the broadcast SINR ratio and channel-gain ratio criteria (Equations 3 and 4).**
Whenever the broadcast transmission power `P` and total noise-plus-interference power `I + \sigma^2`
are nonzero, the broadcast SINR ratio `S_1 / S_2` equals `g_1 L(r_1) / (g_2 L(r_2))`. -/
theorem broadcastSINR_div_broadcastSINR {P g₁ g₂ I σ : ℝ} (L : ℝ → ℝ) (r₁ r₂ : ℝ)
    (hP : P ≠ 0) (hIσ : I + σ ^ 2 ≠ 0) :
    broadcastSINR P g₁ (L r₁) I σ / broadcastSINR P g₂ (L r₂) I σ =
      (g₁ * L r₁) / (g₂ * L r₂) := by
  simp only [broadcastSINR_def]
  rw [div_div_div_cancel_right₀ hIσ, mul_assoc P g₁ (L r₁), mul_assoc P g₂ (L r₂),
    mul_div_mul_left _ _ hP]

/-- Whenever `P ≠ 0` and `I + \sigma^2 ≠ 0`, the broadcast signal-ratio CEU condition (Equation 3)
is equivalent to the channel-gain path-loss ratio CEU condition (Equation 4). -/
theorem isCEUSignalRatio_broadcastSINR_iff {P g₁ g₂ I σ T : ℝ} (L : ℝ → ℝ) (r₁ r₂ : ℝ)
    (hP : P ≠ 0) (hIσ : I + σ ^ 2 ≠ 0) :
    IsCEUSignalRatio (broadcastSINR P g₁ (L r₁) I σ) (broadcastSINR P g₂ (L r₂) I σ) T ↔
      IsCEUGainRatio L r₁ r₂ T g₁ g₂ := by
  rw [isCEUSignalRatio_iff, isCEUGainRatio_iff, broadcastSINR_div_broadcastSINR L r₁ r₂ hP hIσ]

/-! ### Proposition 1: Scenario CEU and CCU Classification Probabilities -/

/-- Scenario cell-edge user (CEU) classification probability
`p_e = T L(r_2) / (L(r_1) + T L(r_2))` for given nearest and second nearest distances `(r_1, r_2)`
and threshold `T` (Proposition 1 proof, Equation 8, and Proposition 2, Equation 10). -/
def ceuClassProb (L : ℝ → ℝ) (r₁ r₂ T : ℝ) : ℝ :=
  T * L r₂ / (L r₁ + T * L r₂)

/-- Defining equation for `ceuClassProb`. -/
theorem ceuClassProb_def (L : ℝ → ℝ) (r₁ r₂ T : ℝ) :
    ceuClassProb L r₁ r₂ T = T * L r₂ / (L r₁ + T * L r₂) := by
  rfl

/-- Scenario cell-center user (CCU) classification probability
`p_c = L(r_1) / (L(r_1) + T L(r_2))` for given distances `(r_1, r_2)` and threshold `T`
(Proposition 1). -/
def ccuClassProb (L : ℝ → ℝ) (r₁ r₂ T : ℝ) : ℝ :=
  L r₁ / (L r₁ + T * L r₂)

/-- Defining equation for `ccuClassProb`. -/
theorem ccuClassProb_def (L : ℝ → ℝ) (r₁ r₂ T : ℝ) :
    ccuClassProb L r₁ r₂ T = L r₁ / (L r₁ + T * L r₂) := by
  rfl

/-- At threshold `T = 0`, the CEU classification probability vanishes. -/
@[simp]
theorem ceuClassProb_zero (L : ℝ → ℝ) (r₁ r₂ : ℝ) :
    ceuClassProb L r₁ r₂ 0 = 0 := by
  simp [ceuClassProb_def]

/-- At threshold `T = 0` with `L r₁ ≠ 0`, the CCU classification probability equals `1`. -/
theorem ccuClassProb_zero {L : ℝ → ℝ} {r₁ : ℝ} (r₂ : ℝ) (hL₁ : L r₁ ≠ 0) :
    ccuClassProb L r₁ r₂ 0 = 1 := by
  simp [ccuClassProb_def, div_self hL₁]

/-- Whenever `L(r_1) + T L(r_2) \neq 0`, the CEU and CCU classification probabilities sum to `1`. -/
theorem ceuClassProb_add_ccuClassProb {L : ℝ → ℝ} {r₁ r₂ T : ℝ}
    (hden : L r₁ + T * L r₂ ≠ 0) :
    ceuClassProb L r₁ r₂ T + ccuClassProb L r₁ r₂ T = 1 := by
  rw [ceuClassProb_def, ccuClassProb_def, ← add_div, add_comm (T * L r₂) (L r₁), div_self hden]

/-- Whenever `L(r_1) + T L(r_2) \neq 0`, `ccuClassProb L r₁ r₂ T = 1 - ceuClassProb L r₁ r₂ T`. -/
theorem ccuClassProb_eq_one_sub_ceuClassProb {L : ℝ → ℝ} {r₁ r₂ T : ℝ}
    (hden : L r₁ + T * L r₂ ≠ 0) :
    ccuClassProb L r₁ r₂ T = 1 - ceuClassProb L r₁ r₂ T := by
  linarith [ceuClassProb_add_ccuClassProb hden]

/-- For `0 < L r₁`, `0 ≤ L r₂`, and `0 ≤ T`, `ceuClassProb L r₁ r₂ T` is nonnegative. -/
theorem ceuClassProb_nonneg {L : ℝ → ℝ} {r₁ r₂ T : ℝ}
    (hL₁ : 0 < L r₁) (hL₂ : 0 ≤ L r₂) (hT : 0 ≤ T) :
    0 ≤ ceuClassProb L r₁ r₂ T := by
  rw [ceuClassProb_def]
  exact div_nonneg (mul_nonneg hT hL₂) (by linarith [mul_nonneg hT hL₂])

/-- For `0 < L r₁`, `0 ≤ L r₂`, and `0 ≤ T`, `ceuClassProb L r₁ r₂ T < 1`. -/
theorem ceuClassProb_lt_one {L : ℝ → ℝ} {r₁ r₂ T : ℝ}
    (hL₁ : 0 < L r₁) (hL₂ : 0 ≤ L r₂) (hT : 0 ≤ T) :
    ceuClassProb L r₁ r₂ T < 1 := by
  rw [ceuClassProb_def, div_lt_one (by linarith [mul_nonneg hT hL₂])]
  linarith

/-- For `0 < L r₁`, `0 < L r₂`, and `0 < T`, `0 < ceuClassProb L r₁ r₂ T`. -/
theorem ceuClassProb_pos {L : ℝ → ℝ} {r₁ r₂ T : ℝ}
    (hL₁ : 0 < L r₁) (hL₂ : 0 < L r₂) (hT : 0 < T) :
    0 < ceuClassProb L r₁ r₂ T := by
  rw [ceuClassProb_def]
  exact div_pos (mul_pos hT hL₂) (by positivity)

/-- For `0 < L r₁`, `0 ≤ L r₂`, and `0 ≤ T`, `0 < ccuClassProb L r₁ r₂ T`. -/
theorem ccuClassProb_pos {L : ℝ → ℝ} {r₁ r₂ T : ℝ}
    (hL₁ : 0 < L r₁) (hL₂ : 0 ≤ L r₂) (hT : 0 ≤ T) :
    0 < ccuClassProb L r₁ r₂ T := by
  rw [ccuClassProb_def]
  exact div_pos hL₁ (by linarith [mul_nonneg hT hL₂])

/-- For `0 < L r₁`, `0 ≤ L r₂`, and `0 ≤ T`, `ccuClassProb L r₁ r₂ T ≤ 1`. -/
theorem ccuClassProb_le_one {L : ℝ → ℝ} {r₁ r₂ T : ℝ}
    (hL₁ : 0 < L r₁) (hL₂ : 0 ≤ L r₂) (hT : 0 ≤ T) :
    ccuClassProb L r₁ r₂ T ≤ 1 := by
  rw [ccuClassProb_def, div_le_one (by linarith [mul_nonneg hT hL₂])]
  linarith [mul_nonneg hT hL₂]

/-- For `0 < L r₁` and `0 < L r₂`, `ceuClassProb L r₁ r₂` is strictly increasing in `T` on
`[0, \infty)`. -/
theorem ceuClassProb_strictMonoOn {L : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hL₁ : 0 < L r₁) (hL₂ : 0 < L r₂) :
    StrictMonoOn (ceuClassProb L r₁ r₂) (Ici 0) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  have h1 : 0 ≤ T₁ := mem_Ici.mp hT₁
  have h2 : 0 ≤ T₂ := mem_Ici.mp hT₂
  have hden₁ : 0 < L r₁ + T₁ * L r₂ := by positivity
  have hden₂ : 0 < L r₁ + T₂ * L r₂ := by positivity
  have hprod : 0 < (T₂ - T₁) * L r₁ * L r₂ :=
    mul_pos (mul_pos (sub_pos.mpr hlt) hL₁) hL₂
  rw [ceuClassProb_def, ceuClassProb_def, div_lt_div_iff₀ hden₁ hden₂]
  linarith

/-- **Laplace transform of the unit-mean exponential distribution (`expMeasure 1`).** For `0 ≤ s`,
`\mathbf{E}[\exp(-g s)] = 1 / (1 + s)` under `expMeasure 1` (used in Proposition 1, Equation 8). -/
theorem integral_exp_neg_mul_expMeasure_one {s : ℝ} (hs : 0 ≤ s) :
    ∫ g : ℝ, Real.exp (-(g * s)) ∂expMeasure 1 = 1 / (1 + s) := by
  have hrew : (fun g : ℝ ↦ Real.exp (-(g * s))) = fun g : ℝ ↦ Real.exp (-s * g) := by
    ext g; ring_nf
  rw [hrew]
  change mgf id (expMeasure 1) (-s) = 1 / (1 + s)
  rw [TauCeti.Probability.mgf_id_expMeasure one_pos (by linarith : -s < 1)]
  ring

/-- **Intermediate expectation identity in the proof of Proposition 1 (Equations 7 and 8).**
For any random variable `g₂` with law `expMeasure 1`, `0 < L r₁`, `0 ≤ L r₂`, and `0 ≤ T`,
`1 - \mathbf{E}[\exp(-g_2 T L(r_2) / L(r_1))] = T L(r_2) / (L(r_1) + T L(r_2))`. -/
theorem one_sub_integral_exp_neg_mul_expMeasure_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g₂ : Ω → ℝ} (hg₂ : HasLaw g₂ (expMeasure 1) P)
    {L : ℝ → ℝ} {r₁ r₂ T : ℝ} (hL₁ : 0 < L r₁) (hL₂ : 0 ≤ L r₂) (hT : 0 ≤ T) :
    1 - (∫ ω, Real.exp (-(g₂ ω * (T * L r₂ / L r₁))) ∂P) = ceuClassProb L r₁ r₂ T := by
  have hs : 0 ≤ T * L r₂ / L r₁ := div_nonneg (mul_nonneg hT hL₂) hL₁.le
  have hden : 0 < L r₁ + T * L r₂ := by linarith [mul_nonneg hT hL₂]
  have hcomp := hg₂.integral_comp (f := fun x : ℝ ↦ Real.exp (-(x * (T * L r₂ / L r₁))))
    (by fun_prop)
  dsimp only [Function.comp_def] at hcomp
  rw [hcomp, integral_exp_neg_mul_expMeasure_one hs, ceuClassProb_def]
  field_simp [hL₁.ne', hden.ne']
  ring

private lemma measurableSet_isCEUGainRatio (L : ℝ → ℝ) (r₁ r₂ T : ℝ) :
    MeasurableSet {p : ℝ × ℝ | IsCEUGainRatio L r₁ r₂ T p.1 p.2} := by
  simp only [isCEUGainRatio_iff]
  exact measurableSet_lt ((measurable_fst.mul_const (L r₁)).div (measurable_snd.mul_const (L r₂)))
    measurable_const

private lemma measurableSet_isCCUGainRatio (L : ℝ → ℝ) (r₁ r₂ T : ℝ) :
    MeasurableSet {p : ℝ × ℝ | IsCCUGainRatio L r₁ r₂ T p.1 p.2} := by
  simp only [isCCUGainRatio_iff]
  exact measurableSet_lt measurable_const
    ((measurable_fst.mul_const (L r₁)).div (measurable_snd.mul_const (L r₂)))

/-- **Proposition 1 on the canonical product exponential space `(expMeasure 1).prod (expMeasure 1)`
(CEU classification probability).** For `0 < L r₁`, `0 < L r₂`, and `0 ≤ T`, the probability of
`{p | g_1 L(r_1) / (g_2 L(r_2)) < T}` under `(expMeasure 1).prod (expMeasure 1)` is
`ceuClassProb L r₁ r₂ T = T L(r_2) / (L(r_1) + T L(r_2))`. -/
theorem measureReal_isCEUGainRatio_prod_expMeasure {L : ℝ → ℝ} {r₁ r₂ T : ℝ}
    (hL₁ : 0 < L r₁) (hL₂ : 0 < L r₂) (hT : 0 ≤ T) :
    ((expMeasure 1).prod (expMeasure 1)).real
      {p : ℝ × ℝ | IsCEUGainRatio L r₁ r₂ T p.1 p.2} = ceuClassProb L r₁ r₂ T := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hS : MeasurableSet {p : ℝ × ℝ | IsCEUGainRatio L r₁ r₂ T p.1 p.2} :=
    measurableSet_isCEUGainRatio L r₁ r₂ T
  set s : ℝ := T * L r₂ / L r₁
  have hs : 0 ≤ s := div_nonneg (mul_nonneg hT hL₂.le) hL₁.le
  have hslice : (fun g₂ : ℝ ↦
      (expMeasure 1) ((fun g₁ : ℝ ↦ (g₁, g₂)) ⁻¹'
        {p : ℝ × ℝ | IsCEUGainRatio L r₁ r₂ T p.1 p.2})) =ᵐ[expMeasure 1]
      fun g₂ : ℝ ↦ ENNReal.ofReal (1 - Real.exp (-(g₂ * s))) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with g₂ hg₂
    have hpre : (fun g₁ : ℝ ↦ (g₁, g₂)) ⁻¹' {p : ℝ × ℝ | IsCEUGainRatio L r₁ r₂ T p.1 p.2} =
        Iio (g₂ * s) := by
      ext g₁
      simp only [mem_preimage, mem_ofPred_eq, isCEUGainRatio_iff, mem_Iio, s]
      rw [div_lt_iff₀ (mul_pos hg₂ hL₂), ← lt_div_iff₀ hL₁]
      ring_nf
    have hIio : (expMeasure 1) (Iio (g₂ * s)) = (expMeasure 1) (Iic (g₂ * s)) := by
      rw [← Iio_union_right,
        measure_union (disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton _),
        measure_singleton, add_zero]
    have hgs : 0 ≤ g₂ * s := mul_nonneg hg₂.le hs
    rw [hpre, hIio, ← ENNReal.ofReal_toReal (measure_ne_top (expMeasure 1) _),
      ← measureReal_def, ← cdf_eq_real, cdf_expMeasure_eq one_pos, ite_eq_left hgs, one_mul]
  have hprod : ((expMeasure 1).prod (expMeasure 1))
      {p : ℝ × ℝ | IsCEUGainRatio L r₁ r₂ T p.1 p.2} =
      ∫⁻ g₂, ENNReal.ofReal (1 - Real.exp (-(g₂ * s))) ∂expMeasure 1 := by
    rw [Measure.prod_apply_symm hS]
    exact lintegral_congr_ae hslice
  have hint_exp : Integrable (fun g₂ : ℝ ↦ Real.exp (-(g₂ * s))) (expMeasure 1) := by
    have hrew : (fun g₂ : ℝ ↦ Real.exp (-(g₂ * s))) = fun g₂ : ℝ ↦ Real.exp (-s * g₂) := by
      ext g₂; ring_nf
    rw [hrew, TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos]
    linarith
  have hint : Integrable (fun g₂ : ℝ ↦ 1 - Real.exp (-(g₂ * s))) (expMeasure 1) :=
    (integrable_const (1 : ℝ)).sub hint_exp
  have hnn : ∀ᵐ g₂ ∂expMeasure 1, 0 ≤ 1 - Real.exp (-(g₂ * s)) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with g₂ hg₂
    have hle : Real.exp (-(g₂ * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  rw [measureReal_def, hprod, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_sub (integrable_const 1) hint_exp, integral_const, probReal_univ, smul_eq_mul,
    mul_one, integral_exp_neg_mul_expMeasure_one hs]
  have hInt_nonneg : 0 ≤ 1 - 1 / (1 + s) := by
    rw [one_sub_div (by linarith)]
    exact div_nonneg (by linarith) (by linarith)
  rw [ENNReal.toReal_ofReal hInt_nonneg, ceuClassProb_def]
  have hden : 0 < L r₁ + T * L r₂ := by positivity
  have h1s : 1 + s ≠ 0 := by linarith
  dsimp only [s]
  field_simp [hL₁.ne', hden.ne']
  ring

/-- **Proposition 1 on the canonical product exponential space `(expMeasure 1).prod (expMeasure 1)`
(CCU classification probability).** For `0 < L r₁`, `0 < L r₂`, and `0 ≤ T`, the probability of
`{p | g_1 L(r_1) / (g_2 L(r_2)) > T}` under `(expMeasure 1).prod (expMeasure 1)` is
`ccuClassProb L r₁ r₂ T = L(r_1) / (L(r_1) + T L(r_2))`. -/
theorem measureReal_isCCUGainRatio_prod_expMeasure {L : ℝ → ℝ} {r₁ r₂ T : ℝ}
    (hL₁ : 0 < L r₁) (hL₂ : 0 < L r₂) (hT : 0 ≤ T) :
    ((expMeasure 1).prod (expMeasure 1)).real
      {p : ℝ × ℝ | IsCCUGainRatio L r₁ r₂ T p.1 p.2} = ccuClassProb L r₁ r₂ T := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hS : MeasurableSet {p : ℝ × ℝ | IsCCUGainRatio L r₁ r₂ T p.1 p.2} :=
    measurableSet_isCCUGainRatio L r₁ r₂ T
  set s : ℝ := T * L r₂ / L r₁
  have hs : 0 ≤ s := div_nonneg (mul_nonneg hT hL₂.le) hL₁.le
  have hslice : (fun g₂ : ℝ ↦
      (expMeasure 1) ((fun g₁ : ℝ ↦ (g₁, g₂)) ⁻¹'
        {p : ℝ × ℝ | IsCCUGainRatio L r₁ r₂ T p.1 p.2})) =ᵐ[expMeasure 1]
      fun g₂ : ℝ ↦ ENNReal.ofReal (Real.exp (-(g₂ * s))) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with g₂ hg₂
    have hpre : (fun g₁ : ℝ ↦ (g₁, g₂)) ⁻¹' {p : ℝ × ℝ | IsCCUGainRatio L r₁ r₂ T p.1 p.2} =
        Ioi (g₂ * s) := by
      ext g₁
      simp only [mem_preimage, mem_ofPred_eq, isCCUGainRatio_iff, mem_Ioi, s]
      rw [lt_div_iff₀ (mul_pos hg₂ hL₂), ← div_lt_iff₀ hL₁]
      ring_nf
    have hgs : 0 ≤ g₂ * s := mul_nonneg hg₂.le hs
    rw [hpre, TauCeti.Probability.measure_Ioi_expMeasure one_pos, ite_eq_left hgs, one_mul]
  have hprod : ((expMeasure 1).prod (expMeasure 1))
      {p : ℝ × ℝ | IsCCUGainRatio L r₁ r₂ T p.1 p.2} =
      ∫⁻ g₂, ENNReal.ofReal (Real.exp (-(g₂ * s))) ∂expMeasure 1 := by
    rw [Measure.prod_apply_symm hS]
    exact lintegral_congr_ae hslice
  have hint_exp : Integrable (fun g₂ : ℝ ↦ Real.exp (-(g₂ * s))) (expMeasure 1) := by
    have hrew : (fun g₂ : ℝ ↦ Real.exp (-(g₂ * s))) = fun g₂ : ℝ ↦ Real.exp (-s * g₂) := by
      ext g₂; ring_nf
    rw [hrew, TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos]
    linarith
  rw [measureReal_def, hprod,
    ← ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    integral_exp_neg_mul_expMeasure_one hs,
    ENNReal.toReal_ofReal (div_nonneg zero_le_one (by linarith)), ccuClassProb_def]
  have hden : 0 < L r₁ + T * L r₂ := by positivity
  dsimp only [s]
  field_simp [hL₁.ne', hden.ne']

/-- **Proposition 1 (CEU Classification Probability on an Arbitrary Probability Space).**
For independent unit-mean exponential channel power gains `g₁, g₂` (`expMeasure 1`) on `(Ω, P)`,
with `0 < L r₁`, `0 < L r₂`, and `0 ≤ T`, the probability that the typical user is classified as a
CEU (`g₁ L(r₁) / (g₂ L(r₂)) < T`) equals `ceuClassProb L r₁ r₂ T = T L(r₂) / (L(r₁) + T L(r₂))`. -/
theorem measureReal_isCEUGainRatio_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g₁ g₂ : Ω → ℝ} (hg₁ : HasLaw g₁ (expMeasure 1) P) (hg₂ : HasLaw g₂ (expMeasure 1) P)
    (hindep : IndepFun g₁ g₂ P) {L : ℝ → ℝ} {r₁ r₂ T : ℝ}
    (hL₁ : 0 < L r₁) (hL₂ : 0 < L r₂) (hT : 0 ≤ T) :
    P.real {ω | IsCEUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)} = ceuClassProb L r₁ r₂ T := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsFiniteMeasure P := hg₁.isFiniteMeasure
  have hpair : HasLaw (fun ω ↦ (g₁ ω, g₂ ω)) ((expMeasure 1).prod (expMeasure 1)) P :=
    hindep.hasLaw_prod hg₁ hg₂
  have hpre : {ω | IsCEUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)} =
      (fun ω ↦ (g₁ ω, g₂ ω)) ⁻¹' {p : ℝ × ℝ | IsCEUGainRatio L r₁ r₂ T p.1 p.2} := rfl
  rw [hpre,
    ← map_measureReal_apply_of_aemeasurable hpair.aemeasurable
      (measurableSet_isCEUGainRatio L r₁ r₂ T),
    hpair.map_eq, measureReal_isCEUGainRatio_prod_expMeasure hL₁ hL₂ hT]

/-- **Proposition 1 (CCU Classification Probability on an Arbitrary Probability Space).**
For independent unit-mean exponential channel power gains `g₁, g₂` (`expMeasure 1`) on `(Ω, P)`,
with `0 < L r₁`, `0 < L r₂`, and `0 ≤ T`, the probability that the typical user is classified as a
CCU (`g₁ L(r₁) / (g₂ L(r₂)) > T`) equals
`ccuClassProb L r₁ r₂ T = 1 - ceuClassProb L r₁ r₂ T = L(r₁) / (L(r₁) + T L(r₂))`. -/
theorem measureReal_isCCUGainRatio_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g₁ g₂ : Ω → ℝ} (hg₁ : HasLaw g₁ (expMeasure 1) P) (hg₂ : HasLaw g₂ (expMeasure 1) P)
    (hindep : IndepFun g₁ g₂ P) {L : ℝ → ℝ} {r₁ r₂ T : ℝ}
    (hL₁ : 0 < L r₁) (hL₂ : 0 < L r₂) (hT : 0 ≤ T) :
    P.real {ω | IsCCUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)} = ccuClassProb L r₁ r₂ T := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsFiniteMeasure P := hg₁.isFiniteMeasure
  have hpair : HasLaw (fun ω ↦ (g₁ ω, g₂ ω)) ((expMeasure 1).prod (expMeasure 1)) P :=
    hindep.hasLaw_prod hg₁ hg₂
  have hpre : {ω | IsCCUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)} =
      (fun ω ↦ (g₁ ω, g₂ ω)) ⁻¹' {p : ℝ × ℝ | IsCCUGainRatio L r₁ r₂ T p.1 p.2} := rfl
  rw [hpre,
    ← map_measureReal_apply_of_aemeasurable hpair.aemeasurable
      (measurableSet_isCCUGainRatio L r₁ r₂ T),
    hpair.map_eq, measureReal_isCCUGainRatio_prod_expMeasure hL₁ hL₂ hT]

/-- **Discrepancy witness for Proposition 1, Equation (5) (`README.md#formalization-notes`).**
Whenever `0 < L r₁`,
`0 < L r₂`, `0 < T`, and `L r₁ ≠ 1`, the true CEU classification probability
`ceuClassProb L r₁ r₂ T = T L(r₂) / (L(r₁) + T L(r₂))` derived in Equation (8) of the proof of
Proposition 1 differs from the printed expression `T L(r₂) / (1 + T L(r₂))` in Equation (5). -/
theorem ceuClassProb_ne_printedEq5_of_ne_one {L : ℝ → ℝ} {r₁ r₂ T : ℝ}
    (hL₁ : 0 < L r₁) (hL₂ : 0 < L r₂) (hT : 0 < T) (hne : L r₁ ≠ 1) :
    ceuClassProb L r₁ r₂ T ≠ T * L r₂ / (1 + T * L r₂) := by
  rw [ceuClassProb_def]
  have hden₁ : 0 < L r₁ + T * L r₂ := by positivity
  have hden₂ : 0 < 1 + T * L r₂ := by positivity
  intro heq
  rw [div_eq_div_iff hden₁.ne' hden₂.ne'] at heq
  have hTL : 0 < T * L r₂ := mul_pos hT hL₂
  have h1 : 1 + T * L r₂ = L r₁ + T * L r₂ := mul_left_cancel₀ hTL.ne' heq
  exact hne (by linarith)

/-- **Measure-theoretic discrepancy witness for Proposition 1, Equation (5)
(`README.md#formalization-notes`).**
For independent unit-mean exponential channel gains `g₁, g₂`, whenever `0 < L r₁`, `0 < L r₂`,
`0 < T`, and `L r₁ ≠ 1`, the actual CEU classification probability
`P.real {ω | g₁ L(r₁) / (g₂ L(r₂)) < T}` differs from the printed formula `T L(r₂) / (1 + T L(r₂))`
in Equation (5). -/
theorem measureReal_isCEUGainRatio_ne_printedEq5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g₁ g₂ : Ω → ℝ} (hg₁ : HasLaw g₁ (expMeasure 1) P) (hg₂ : HasLaw g₂ (expMeasure 1) P)
    (hindep : IndepFun g₁ g₂ P) {L : ℝ → ℝ} {r₁ r₂ T : ℝ}
    (hL₁ : 0 < L r₁) (hL₂ : 0 < L r₂) (hT : 0 < T) (hne : L r₁ ≠ 1) :
    P.real {ω | IsCEUGainRatio L r₁ r₂ T (g₁ ω) (g₂ ω)} ≠ T * L r₂ / (1 + T * L r₂) := by
  rw [measureReal_isCEUGainRatio_eq hg₁ hg₂ hindep hL₁ hL₂ hT.le]
  exact ceuClassProb_ne_printedEq5_of_ne_one hL₁ hL₂ hT hne

/-- **Discrepancy witness for Proposition 1, Equation (5) sum (`README.md#formalization-notes`).**
Whenever `0 < L r₂`,
`0 ≤ T`, and `L r₁ ≠ 1`, the printed expressions `p_e = T L(r₂) / (1 + T L(r₂))` and
`p_c = L(r₁) / (1 + T L(r₂))` in Proposition 1 do not sum to `1` (so `p_c ≠ 1 - p_e`). -/
theorem printedEq5_sum_ne_one_of_ne_one {L : ℝ → ℝ} {r₁ r₂ T : ℝ}
    (hL₂ : 0 < L r₂) (hT : 0 ≤ T) (hne : L r₁ ≠ 1) :
    T * L r₂ / (1 + T * L r₂) + L r₁ / (1 + T * L r₂) ≠ 1 := by
  have hden : 0 < 1 + T * L r₂ := by linarith [mul_nonneg hT hL₂.le]
  rw [← add_div, ne_eq, div_eq_one_iff_eq hden.ne']
  intro h
  exact hne (by linarith)

/-! ### Equation (9): Base-Station Densities `\lambda_e` and `\lambda_c` (`\label{BSdens}`) -/

/-- Density `\lambda_e = \lambda p_e` of base stations simultaneously transmitting at the CEU power
level (Equation 9, `\label{BSdens}`). -/
def ceuBSDensity (lam : ℝ) (L : ℝ → ℝ) (r₁ r₂ T : ℝ) : ℝ :=
  lam * ceuClassProb L r₁ r₂ T

/-- Defining equation for `ceuBSDensity`. -/
theorem ceuBSDensity_def (lam : ℝ) (L : ℝ → ℝ) (r₁ r₂ T : ℝ) :
    ceuBSDensity lam L r₁ r₂ T = lam * ceuClassProb L r₁ r₂ T := by
  rfl

/-- Density `\lambda_c = \lambda p_c` of base stations simultaneously transmitting at the CCU power
level (Equation 9, `\label{BSdens}`). -/
def ccuBSDensity (lam : ℝ) (L : ℝ → ℝ) (r₁ r₂ T : ℝ) : ℝ :=
  lam * ccuClassProb L r₁ r₂ T

/-- Defining equation for `ccuBSDensity`. -/
theorem ccuBSDensity_def (lam : ℝ) (L : ℝ → ℝ) (r₁ r₂ T : ℝ) :
    ccuBSDensity lam L r₁ r₂ T = lam * ccuClassProb L r₁ r₂ T := by
  rfl

/-- The CEU and CCU transmitting base-station densities partition the total base-station density
`\lambda`: `\lambda_e + \lambda_c = \lambda`. -/
theorem ceuBSDensity_add_ccuBSDensity (lam : ℝ) {L : ℝ → ℝ} {r₁ r₂ T : ℝ}
    (hden : L r₁ + T * L r₂ ≠ 0) :
    ceuBSDensity lam L r₁ r₂ T + ccuBSDensity lam L r₁ r₂ T = lam := by
  rw [ceuBSDensity_def, ccuBSDensity_def, ← mul_add, ceuClassProb_add_ccuClassProb hden, mul_one]

/-- **Independent Thinning of the Planar Base-Station PPP (Equation 9, `\label{BSdens}`).**
Given a marked homogeneous planar Poisson Point Process `M` on `Plane2D × ℝ` of intensity
`(ENNReal.ofReal lam • volume).prod (volume.restrict (Icc 0 1))`, independently classifying each
base station as CEU-transmitting with probability `p_e = ceuClassProb L r₁ r₂ T` splits the
base-station point process `(M ω).map Prod.fst` into two independent homogeneous planar Poisson
Point Processes `N_e` and `N_c` with intensities
`ENNReal.ofReal (ceuBSDensity lam L r₁ r₂ T) • volume` and
`ENNReal.ofReal (ccuBSDensity lam L r₁ r₂ T) • volume`, summing pathwise to `(M ω).map Prod.fst`.
-/
theorem planar_ppp_thinning_ceu_ccu {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (Plane2D × ℝ)} {lam : ℝ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure Plane2D)).prod
        ((volume : Measure ℝ).restrict (Icc 0 1))))
    {L : ℝ → ℝ} {r₁ r₂ T : ℝ} (hL₁ : 0 < L r₁) (hL₂ : 0 ≤ L r₂) (hT : 0 ≤ T) :
    let Ne : Ω → Measure Plane2D :=
      fun ω ↦ ((M ω).restrict {q : Plane2D × ℝ | q.2 ≤ ceuClassProb L r₁ r₂ T}).map Prod.fst
    let Nc : Ω → Measure Plane2D :=
      fun ω ↦ ((M ω).restrict {q : Plane2D × ℝ | ceuClassProb L r₁ r₂ T < q.2}).map Prod.fst
    IndepFun Ne Nc P ∧
      TauCeti.Probability.IsPoissonRandomMeasure P Ne
        (ENNReal.ofReal (ceuBSDensity lam L r₁ r₂ T) • (volume : Measure Plane2D)) ∧
      TauCeti.Probability.IsPoissonRandomMeasure P Nc
        (ENNReal.ofReal (ccuBSDensity lam L r₁ r₂ T) • (volume : Measure Plane2D)) ∧
      ∀ ω, Ne ω + Nc ω = (M ω).map Prod.fst := by
  have hpe_nn : 0 ≤ ceuClassProb L r₁ r₂ T := ceuClassProb_nonneg hL₁ hL₂ hT
  have hpe_le : ceuClassProb L r₁ r₂ T ≤ 1 := (ceuClassProb_lt_one hL₁ hL₂ hT).le
  have hden : L r₁ + T * L r₂ ≠ 0 := by linarith [mul_nonneg hT hL₂]
  have hthin := hM.thinning_of_prod_restrict_Icc
    (p := fun _ : Plane2D ↦ ceuClassProb L r₁ r₂ T) measurable_const
    (fun _ ↦ hpe_nn) (fun _ ↦ hpe_le)
  have hΛe : (ENNReal.ofReal lam • (volume : Measure Plane2D)).withDensity
      (fun _ : Plane2D ↦ ENNReal.ofReal (ceuClassProb L r₁ r₂ T)) =
      ENNReal.ofReal (ceuBSDensity lam L r₁ r₂ T) • (volume : Measure Plane2D) := by
    rw [withDensity_const, smul_smul, ← ENNReal.ofReal_mul hpe_nn, mul_comm, ceuBSDensity_def]
  have hΛc : (ENNReal.ofReal lam • (volume : Measure Plane2D)).withDensity
      (fun _ : Plane2D ↦ ENNReal.ofReal (1 - ceuClassProb L r₁ r₂ T)) =
      ENNReal.ofReal (ccuBSDensity lam L r₁ r₂ T) • (volume : Measure Plane2D) := by
    rw [← ccuClassProb_eq_one_sub_ceuClassProb hden, withDensity_const, smul_smul,
      ← ENNReal.ofReal_mul (ccuClassProb_pos hL₁ hL₂ hT).le, mul_comm, ccuBSDensity_def]
  refine ⟨hthin.1, ?_, ?_, hthin.2.2.2⟩
  · simpa only [hΛe] using hthin.2.1
  · simpa only [hΛc] using hthin.2.2.1

/-! ### Proposition 2: Overall CEU and CCU Classification Probabilities (`\label{overPe}`) -/

/-- Unconditional CEU classification probability `\overline{p}_e` over all network scenarios
(Proposition 2, Equation 10, `\label{overPe}`):
`\int_0^\infty \int_{r_1}^\infty (T L(r_2) / (L(r_1) + T L(r_2))) f(r_1, r_2) dr_2 dr_1`. -/
def overallCEUClassProb (lam : ℝ) (L : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ r₁ in Ioi (0 : ℝ), ∫ r₂ in Ioi r₁,
    ceuClassProb L r₁ r₂ T * jointNearestDistRawPDF lam r₁ r₂

/-- Defining equation for `overallCEUClassProb`. -/
theorem overallCEUClassProb_def (lam : ℝ) (L : ℝ → ℝ) (T : ℝ) :
    overallCEUClassProb lam L T =
      ∫ r₁ in Ioi (0 : ℝ), ∫ r₂ in Ioi r₁,
        ceuClassProb L r₁ r₂ T * jointNearestDistRawPDF lam r₁ r₂ := by
  rfl

/-- Unconditional CCU classification probability `\overline{p}_c = 1 - \overline{p}_e` over all
network scenarios (Proposition 2, line 127). -/
def overallCCUClassProb (lam : ℝ) (L : ℝ → ℝ) (T : ℝ) : ℝ :=
  1 - overallCEUClassProb lam L T

/-- Defining equation for `overallCCUClassProb`. -/
theorem overallCCUClassProb_def (lam : ℝ) (L : ℝ → ℝ) (T : ℝ) :
    overallCCUClassProb lam L T = 1 - overallCEUClassProb lam L T := by
  rfl

/-- The overall CEU and CCU classification probabilities sum to `1`. -/
theorem overallCEUClassProb_add_overallCCUClassProb (lam : ℝ) (L : ℝ → ℝ) (T : ℝ) :
    overallCEUClassProb lam L T + overallCCUClassProb lam L T = 1 := by
  rw [overallCCUClassProb_def]
  ring

/-- At threshold `T = 0`, the overall CEU classification probability vanishes. -/
@[simp]
theorem overallCEUClassProb_zero (lam : ℝ) (L : ℝ → ℝ) :
    overallCEUClassProb lam L 0 = 0 := by
  simp [overallCEUClassProb_def]

/-- At threshold `T = 0`, the overall CCU classification probability equals `1`. -/
@[simp]
theorem overallCCUClassProb_zero (lam : ℝ) (L : ℝ → ℝ) :
    overallCCUClassProb lam L 0 = 1 := by
  simp [overallCCUClassProb_def]

private lemma integrable_ceuClassProb_mul_jointNearestDistPDF
    {lam : ℝ} (hlam : 0 < lam) {L : ℝ → ℝ} (hL_meas : Measurable L)
    (hL_pos : ∀ r > 0, 0 < L r) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun p : ℝ × ℝ ↦ ceuClassProb L p.1 p.2 T * jointNearestDistPDF lam p.1 p.2)
      volume := by
  have hpdf_int : Integrable (fun p : ℝ × ℝ ↦ jointNearestDistPDF lam p.1 p.2) volume := by
    refine ⟨(measurable_jointNearestDistPDF lam).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal
        (ae_of_all _ fun p : ℝ × ℝ ↦ jointNearestDistPDF_nonneg lam p.1 p.2)).mpr ?_⟩
    rw [lintegral_jointNearestDistPDF_eq_one hlam]
    exact ENNReal.one_lt_top
  refine hpdf_int.mono' ?_ (ae_of_all _ fun p ↦ ?_)
  · have hpe_meas : Measurable (fun p : ℝ × ℝ ↦ ceuClassProb L p.1 p.2 T) := by
      simp_rw [ceuClassProb_def]
      exact ((hL_meas.comp measurable_snd).const_mul T).div
        ((hL_meas.comp measurable_fst).add ((hL_meas.comp measurable_snd).const_mul T))
    exact (hpe_meas.mul (measurable_jointNearestDistPDF lam)).aestronglyMeasurable
  · by_cases hp : 0 < p.1 ∧ p.1 < p.2
    · have hpe_nn : 0 ≤ ceuClassProb L p.1 p.2 T :=
        ceuClassProb_nonneg (hL_pos p.1 hp.1) (hL_pos p.2 (hp.1.trans hp.2)).le hT
      have hpe_le : ceuClassProb L p.1 p.2 T ≤ 1 :=
        (ceuClassProb_lt_one (hL_pos p.1 hp.1) (hL_pos p.2 (hp.1.trans hp.2)).le hT).le
      have hpdf_nn := jointNearestDistPDF_nonneg lam p.1 p.2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpe_nn hpdf_nn)]
      exact mul_le_of_le_one_left hpdf_nn hpe_le
    · simp [jointNearestDistPDF_of_not_lt hp]

/-- **Proposition 2 (Expectation Representation of `\overline{p}_e`, `\label{overPe}`).**
For `0 < lam`, any measurable positive path-loss function `L` (`\forall r > 0, 0 < L(r)`), and
`0 ≤ T`, the iterated integral `overallCEUClassProb lam L T` in Equation (10) equals the expectation
of the scenario CEU classification probability `ceuClassProb L p.1 p.2 T` with respect to
`jointNearestDistMeasure lam`. -/
theorem overallCEUClassProb_eq_integral_jointNearestDistMeasure
    {lam : ℝ} (hlam : 0 < lam) {L : ℝ → ℝ} (hL_meas : Measurable L)
    (hL_pos : ∀ r > 0, 0 < L r) {T : ℝ} (hT : 0 ≤ T) :
    overallCEUClassProb lam L T =
      ∫ p : ℝ × ℝ, ceuClassProb L p.1 p.2 T ∂jointNearestDistMeasure lam := by
  rw [jointNearestDistMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_jointNearestDistPDF lam).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsmul : (fun p : ℝ × ℝ ↦
      (ENNReal.ofReal (jointNearestDistPDF lam p.1 p.2)).toReal • ceuClassProb L p.1 p.2 T) =
      fun p : ℝ × ℝ ↦ ceuClassProb L p.1 p.2 T * jointNearestDistPDF lam p.1 p.2 := by
    ext p
    rw [ENNReal.toReal_ofReal (jointNearestDistPDF_nonneg lam p.1 p.2), smul_eq_mul, mul_comm]
  have hint_prod : Integrable
      (fun p : ℝ × ℝ ↦ ceuClassProb L p.1 p.2 T * jointNearestDistPDF lam p.1 p.2)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_ceuClassProb_mul_jointNearestDistPDF hlam hL_meas hL_pos hT
  rw [hsmul, Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_prod]
  have hinner (r₁ : ℝ) :
      (∫ r₂ : ℝ, ceuClassProb L r₁ r₂ T * jointNearestDistPDF lam r₁ r₂) =
        (Ioi (0 : ℝ)).indicator
          (fun r₁ ↦ ∫ r₂ in Ioi r₁, ceuClassProb L r₁ r₂ T * jointNearestDistRawPDF lam r₁ r₂)
          r₁ := by
    by_cases hr₁ : 0 < r₁
    · have hrew : (fun r₂ : ℝ ↦ ceuClassProb L r₁ r₂ T * jointNearestDistPDF lam r₁ r₂) =
          (Ioi r₁).indicator
            (fun r₂ ↦ ceuClassProb L r₁ r₂ T * jointNearestDistRawPDF lam r₁ r₂) := by
        ext r₂
        by_cases hr₁₂ : r₁ < r₂
        · simp [jointNearestDistPDF_of_lt hr₁ hr₁₂, hr₁₂]
        · simp [jointNearestDistPDF_of_not_lt (not_and_of_not_right _ hr₁₂), hr₁₂]
      rw [hrew, integral_indicator measurableSet_Ioi, indicator_of_mem (mem_Ioi.mpr hr₁)]
    · have hzero : (fun r₂ : ℝ ↦ ceuClassProb L r₁ r₂ T * jointNearestDistPDF lam r₁ r₂) =
          fun _ ↦ 0 := by
        ext r₂
        simp [jointNearestDistPDF_of_not_lt (not_and_of_not_left _ hr₁)]
      rw [hzero, integral_zero, indicator_of_notMem hr₁]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioi, overallCEUClassProb_def]

/-- **Proposition 2 (Expectation Representation of `\overline{p}_c`).**
Under the same hypotheses, `overallCCUClassProb lam L T = 1 - overallCEUClassProb lam L T` equals
the expectation of `ccuClassProb L p.1 p.2 T` under `jointNearestDistMeasure lam`. -/
theorem overallCCUClassProb_eq_integral_jointNearestDistMeasure
    {lam : ℝ} (hlam : 0 < lam) {L : ℝ → ℝ} (hL_meas : Measurable L)
    (hL_pos : ∀ r > 0, 0 < L r) {T : ℝ} (hT : 0 ≤ T) :
    overallCCUClassProb lam L T =
      ∫ p : ℝ × ℝ, ccuClassProb L p.1 p.2 T ∂jointNearestDistMeasure lam := by
  let _ : IsProbabilityMeasure (jointNearestDistMeasure lam) :=
    isProbabilityMeasure_jointNearestDistMeasure hlam
  have hpe_meas : Measurable (fun p : ℝ × ℝ ↦ ceuClassProb L p.1 p.2 T) := by
    simp_rw [ceuClassProb_def]
    exact ((hL_meas.comp measurable_snd).const_mul T).div
      ((hL_meas.comp measurable_fst).add ((hL_meas.comp measurable_snd).const_mul T))
  have hpe_int : Integrable (fun p : ℝ × ℝ ↦ ceuClassProb L p.1 p.2 T)
      (jointNearestDistMeasure lam) := by
    refine (integrable_const (1 : ℝ)).mono' hpe_meas.aestronglyMeasurable ?_
    filter_upwards [ae_lt_jointNearestDistMeasure lam] with p ⟨hp₁, hp₁₂⟩
    have hL₁ : 0 < L p.1 := hL_pos p.1 hp₁
    have hL₂ : 0 < L p.2 := hL_pos p.2 (hp₁.trans hp₁₂)
    rw [Real.norm_eq_abs, abs_of_nonneg (ceuClassProb_nonneg hL₁ hL₂.le hT)]
    exact (ceuClassProb_lt_one hL₁ hL₂.le hT).le
  have hae : (fun p : ℝ × ℝ ↦ ccuClassProb L p.1 p.2 T) =ᵐ[jointNearestDistMeasure lam]
      fun p : ℝ × ℝ ↦ 1 - ceuClassProb L p.1 p.2 T := by
    filter_upwards [ae_lt_jointNearestDistMeasure lam] with p ⟨hp₁, hp₁₂⟩
    have hL₁ : 0 < L p.1 := hL_pos p.1 hp₁
    have hL₂ : 0 < L p.2 := hL_pos p.2 (hp₁.trans hp₁₂)
    exact ccuClassProb_eq_one_sub_ceuClassProb (by linarith [mul_nonneg hT hL₂.le])
  rw [integral_congr_ae hae, integral_sub (integrable_const 1) hpe_int, integral_const,
    probReal_univ, smul_eq_mul, one_mul,
    ← overallCEUClassProb_eq_integral_jointNearestDistMeasure hlam hL_meas hL_pos hT,
    overallCCUClassProb_def]

private lemma measurableSet_overall_isCEUGainRatio {L : ℝ → ℝ} (hL_meas : Measurable L) (T : ℝ) :
    MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) | IsCEUGainRatio L q.1.1 q.1.2 T q.2.1 q.2.2} := by
  simp only [isCEUGainRatio_iff]
  exact measurableSet_lt
    (((measurable_fst.comp measurable_snd).mul
      (hL_meas.comp (measurable_fst.comp measurable_fst))).div
      ((measurable_snd.comp measurable_snd).mul
        (hL_meas.comp (measurable_snd.comp measurable_fst))))
    measurable_const

private lemma measurableSet_overall_isCCUGainRatio {L : ℝ → ℝ} (hL_meas : Measurable L) (T : ℝ) :
    MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) | IsCCUGainRatio L q.1.1 q.1.2 T q.2.1 q.2.2} := by
  simp only [isCCUGainRatio_iff]
  exact measurableSet_lt measurable_const
    (((measurable_fst.comp measurable_snd).mul
      (hL_meas.comp (measurable_fst.comp measurable_fst))).div
      ((measurable_snd.comp measurable_snd).mul
        (hL_meas.comp (measurable_snd.comp measurable_fst))))

/-- **Proposition 2 (Full Joint Scenario-and-Fading CEU Probability Identity, `\label{overPe}`).**
Under `(jointNearestDistMeasure lam).prod ((expMeasure 1).prod (expMeasure 1))`, for `0 < lam`,
measurable positive path loss `L`, and `0 ≤ T`, the unconditional probability of the CEU event
`{((r₁, r₂), (g₁, g₂)) | g₁ L(r₁) / (g₂ L(r₂)) < T}` equals `overallCEUClassProb lam L T`. -/
theorem measureReal_overall_isCEUGainRatio_eq
    {lam : ℝ} (hlam : 0 < lam) {L : ℝ → ℝ} (hL_meas : Measurable L)
    (hL_pos : ∀ r > 0, 0 < L r) {T : ℝ} (hT : 0 ≤ T) :
    ((jointNearestDistMeasure lam).prod ((expMeasure 1).prod (expMeasure 1))).real
      {q : (ℝ × ℝ) × (ℝ × ℝ) | IsCEUGainRatio L q.1.1 q.1.2 T q.2.1 q.2.2} =
      overallCEUClassProb lam L T := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (jointNearestDistMeasure lam) :=
    isProbabilityMeasure_jointNearestDistMeasure hlam
  have hE := measurableSet_overall_isCEUGainRatio hL_meas T
  have hslice : (fun p : ℝ × ℝ ↦
      ((expMeasure 1).prod (expMeasure 1))
        (Prod.mk p ⁻¹' {q : (ℝ × ℝ) × (ℝ × ℝ) | IsCEUGainRatio L q.1.1 q.1.2 T q.2.1 q.2.2}))
      =ᵐ[jointNearestDistMeasure lam]
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (ceuClassProb L p.1 p.2 T) := by
    filter_upwards [ae_lt_jointNearestDistMeasure lam] with p ⟨hp₁, hp₁₂⟩
    have hL₁ : 0 < L p.1 := hL_pos p.1 hp₁
    have hL₂ : 0 < L p.2 := hL_pos p.2 (hp₁.trans hp₁₂)
    have hpre : Prod.mk p ⁻¹'
        {q : (ℝ × ℝ) × (ℝ × ℝ) | IsCEUGainRatio L q.1.1 q.1.2 T q.2.1 q.2.2} =
        {g : ℝ × ℝ | IsCEUGainRatio L p.1 p.2 T g.1 g.2} := rfl
    rw [hpre, ← measureReal_isCEUGainRatio_prod_expMeasure hL₁ hL₂ hT, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hpe_meas : Measurable (fun p : ℝ × ℝ ↦ ceuClassProb L p.1 p.2 T) := by
    simp_rw [ceuClassProb_def]
    exact ((hL_meas.comp measurable_snd).const_mul T).div
      ((hL_meas.comp measurable_fst).add ((hL_meas.comp measurable_snd).const_mul T))
  have hpe_int : Integrable (fun p : ℝ × ℝ ↦ ceuClassProb L p.1 p.2 T)
      (jointNearestDistMeasure lam) := by
    refine (integrable_const (1 : ℝ)).mono' hpe_meas.aestronglyMeasurable ?_
    filter_upwards [ae_lt_jointNearestDistMeasure lam] with p ⟨hp₁, hp₁₂⟩
    have hL₁ : 0 < L p.1 := hL_pos p.1 hp₁
    have hL₂ : 0 < L p.2 := hL_pos p.2 (hp₁.trans hp₁₂)
    rw [Real.norm_eq_abs, abs_of_nonneg (ceuClassProb_nonneg hL₁ hL₂.le hT)]
    exact (ceuClassProb_lt_one hL₁ hL₂.le hT).le
  have hpe_nn : ∀ᵐ p ∂jointNearestDistMeasure lam, 0 ≤ ceuClassProb L p.1 p.2 T := by
    filter_upwards [ae_lt_jointNearestDistMeasure lam] with p ⟨hp₁, hp₁₂⟩
    exact ceuClassProb_nonneg (hL_pos p.1 hp₁) (hL_pos p.2 (hp₁.trans hp₁₂)).le hT
  rw [measureReal_def, Measure.prod_apply hE, lintegral_congr_ae hslice,
    ← ofReal_integral_eq_lintegral_ofReal hpe_int hpe_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hpe_nn),
    ← overallCEUClassProb_eq_integral_jointNearestDistMeasure hlam hL_meas hL_pos hT]

/-- **Proposition 2 (Full Joint Scenario-and-Fading CCU Probability Identity).**
Under `(jointNearestDistMeasure lam).prod ((expMeasure 1).prod (expMeasure 1))`, for `0 < lam`,
measurable positive path loss `L`, and `0 ≤ T`, the unconditional probability of the CCU event
`{((r₁, r₂), (g₁, g₂)) | g₁ L(r₁) / (g₂ L(r₂)) > T}` equals
`overallCCUClassProb lam L T = 1 - overallCEUClassProb lam L T`. -/
theorem measureReal_overall_isCCUGainRatio_eq
    {lam : ℝ} (hlam : 0 < lam) {L : ℝ → ℝ} (hL_meas : Measurable L)
    (hL_pos : ∀ r > 0, 0 < L r) {T : ℝ} (hT : 0 ≤ T) :
    ((jointNearestDistMeasure lam).prod ((expMeasure 1).prod (expMeasure 1))).real
      {q : (ℝ × ℝ) × (ℝ × ℝ) | IsCCUGainRatio L q.1.1 q.1.2 T q.2.1 q.2.2} =
      overallCCUClassProb lam L T := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (jointNearestDistMeasure lam) :=
    isProbabilityMeasure_jointNearestDistMeasure hlam
  have hE := measurableSet_overall_isCCUGainRatio hL_meas T
  have hslice : (fun p : ℝ × ℝ ↦
      ((expMeasure 1).prod (expMeasure 1))
        (Prod.mk p ⁻¹' {q : (ℝ × ℝ) × (ℝ × ℝ) | IsCCUGainRatio L q.1.1 q.1.2 T q.2.1 q.2.2}))
      =ᵐ[jointNearestDistMeasure lam]
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (ccuClassProb L p.1 p.2 T) := by
    filter_upwards [ae_lt_jointNearestDistMeasure lam] with p ⟨hp₁, hp₁₂⟩
    have hL₁ : 0 < L p.1 := hL_pos p.1 hp₁
    have hL₂ : 0 < L p.2 := hL_pos p.2 (hp₁.trans hp₁₂)
    have hpre : Prod.mk p ⁻¹'
        {q : (ℝ × ℝ) × (ℝ × ℝ) | IsCCUGainRatio L q.1.1 q.1.2 T q.2.1 q.2.2} =
        {g : ℝ × ℝ | IsCCUGainRatio L p.1 p.2 T g.1 g.2} := rfl
    rw [hpre, ← measureReal_isCCUGainRatio_prod_expMeasure hL₁ hL₂ hT, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hpc_meas : Measurable (fun p : ℝ × ℝ ↦ ccuClassProb L p.1 p.2 T) := by
    simp_rw [ccuClassProb_def]
    exact (hL_meas.comp measurable_fst).div
      ((hL_meas.comp measurable_fst).add ((hL_meas.comp measurable_snd).const_mul T))
  have hpc_int : Integrable (fun p : ℝ × ℝ ↦ ccuClassProb L p.1 p.2 T)
      (jointNearestDistMeasure lam) := by
    refine (integrable_const (1 : ℝ)).mono' hpc_meas.aestronglyMeasurable ?_
    filter_upwards [ae_lt_jointNearestDistMeasure lam] with p ⟨hp₁, hp₁₂⟩
    have hL₁ : 0 < L p.1 := hL_pos p.1 hp₁
    have hL₂ : 0 < L p.2 := hL_pos p.2 (hp₁.trans hp₁₂)
    rw [Real.norm_eq_abs, abs_of_nonneg (ccuClassProb_pos hL₁ hL₂.le hT).le]
    exact ccuClassProb_le_one hL₁ hL₂.le hT
  have hpc_nn : ∀ᵐ p ∂jointNearestDistMeasure lam, 0 ≤ ccuClassProb L p.1 p.2 T := by
    filter_upwards [ae_lt_jointNearestDistMeasure lam] with p ⟨hp₁, hp₁₂⟩
    exact (ccuClassProb_pos (hL_pos p.1 hp₁) (hL_pos p.2 (hp₁.trans hp₁₂)).le hT).le
  rw [measureReal_def, Measure.prod_apply hE, lintegral_congr_ae hslice,
    ← ofReal_integral_eq_lintegral_ofReal hpc_int hpc_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hpc_nn),
    ← overallCCUClassProb_eq_integral_jointNearestDistMeasure hlam hL_meas hL_pos hT]

private lemma hasLaw_planar_ppp_and_fading {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure Plane2D} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure Plane2D)))
    (hrate : 0 < rate) {g₁ g₂ : Ω → ℝ}
    (hg₁ : HasLaw g₁ (expMeasure 1) P) (hg₂ : HasLaw g₂ (expMeasure 1) P)
    (hindep₁₂ : IndepFun g₁ g₂ P)
    (hindepN : IndepFun N (fun ω ↦ (g₁ ω, g₂ ω)) P) :
    HasLaw
      (fun ω ↦ (((nearestBSDist (N ω)).toReal, (secondNearestBSDist (N ω)).toReal),
        (g₁ ω, g₂ ω)))
      ((jointNearestDistMeasure (rate : ℝ)).prod ((expMeasure 1).prod (expMeasure 1))) P := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let _ : IsProbabilityMeasure (jointNearestDistMeasure (rate : ℝ)) :=
    isProbabilityMeasure_jointNearestDistMeasure (NNReal.coe_pos.mpr hrate)
  have hdist_law := hasLaw_nearestBSDist_secondNearestBSDist hN hrate
  have hfad_law : HasLaw (fun ω ↦ (g₁ ω, g₂ ω)) ((expMeasure 1).prod (expMeasure 1)) P :=
    hindep₁₂.hasLaw_prod hg₁ hg₂
  have hrad_meas : Measurable (fun x : Plane2D ↦ ‖x‖₊) := continuous_nnNorm.measurable
  have hdist_of_meas : Measurable
      (fun μ : Measure Plane2D ↦ ((nearestBSDist μ).toReal, (secondNearestBSDist μ).toReal)) := by
    simp_rw [nearestBSDist_def, secondNearestBSDist_def]
    have hmap : Measurable (fun μ : Measure Plane2D ↦ μ.map (fun x : Plane2D ↦ ‖x‖₊)) :=
      Measure.measurable_map _ hrad_meas
    exact (ENNReal.measurable_toReal.comp ((Measure.measurable_occurrenceTime 0).comp hmap)).prodMk
      (ENNReal.measurable_toReal.comp ((Measure.measurable_occurrenceTime 1).comp hmap))
  have hindep_dist : IndepFun
      (fun ω ↦ ((nearestBSDist (N ω)).toReal, (secondNearestBSDist (N ω)).toReal))
      (fun ω ↦ (g₁ ω, g₂ ω)) P :=
    hindepN.comp hdist_of_meas measurable_id
  exact hindep_dist.hasLaw_prod hdist_law hfad_law

/-- **Proposition 2 on a Genuine Planar Poisson Point Process (CEU, `\label{overPe}`).**
On any probability space `(Ω, P)` carrying a homogeneous 2D Poisson Point Process `N` of intensity
`rate • volume` (`0 < rate`) and independent unit-mean exponential channel gains `g₁, g₂`
independent of `N`, the unconditional CEU classification probability equals
`overallCEUClassProb (rate : ℝ) L T`. -/
theorem measureReal_overall_isCEUGainRatio_planar_ppp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure Plane2D} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure Plane2D)))
    (hrate : 0 < rate) {g₁ g₂ : Ω → ℝ}
    (hg₁ : HasLaw g₁ (expMeasure 1) P) (hg₂ : HasLaw g₂ (expMeasure 1) P)
    (hindep₁₂ : IndepFun g₁ g₂ P) (hindepN : IndepFun N (fun ω ↦ (g₁ ω, g₂ ω)) P)
    {L : ℝ → ℝ} (hL_meas : Measurable L) (hL_pos : ∀ r > 0, 0 < L r) {T : ℝ} (hT : 0 ≤ T) :
    P.real {ω | IsCEUGainRatio L (nearestBSDist (N ω)).toReal
        (secondNearestBSDist (N ω)).toReal T (g₁ ω) (g₂ ω)} =
      overallCEUClassProb (rate : ℝ) L T := by
  have hlaw := hasLaw_planar_ppp_and_fading hN hrate hg₁ hg₂ hindep₁₂ hindepN
  have hpre : {ω | IsCEUGainRatio L (nearestBSDist (N ω)).toReal
        (secondNearestBSDist (N ω)).toReal T (g₁ ω) (g₂ ω)} =
      (fun ω ↦ (((nearestBSDist (N ω)).toReal, (secondNearestBSDist (N ω)).toReal),
        (g₁ ω, g₂ ω))) ⁻¹'
        {q : (ℝ × ℝ) × (ℝ × ℝ) | IsCEUGainRatio L q.1.1 q.1.2 T q.2.1 q.2.2} := rfl
  rw [hpre,
    ← map_measureReal_apply_of_aemeasurable hlaw.aemeasurable
      (measurableSet_overall_isCEUGainRatio hL_meas T),
    hlaw.map_eq,
    measureReal_overall_isCEUGainRatio_eq (NNReal.coe_pos.mpr hrate) hL_meas hL_pos hT]

/-- **Proposition 2 on a Genuine Planar Poisson Point Process (CCU).**
Under the same hypotheses, the unconditional CCU classification probability equals
`overallCCUClassProb (rate : ℝ) L T = 1 - overallCEUClassProb (rate : ℝ) L T`. -/
theorem measureReal_overall_isCCUGainRatio_planar_ppp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure Plane2D} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure Plane2D)))
    (hrate : 0 < rate) {g₁ g₂ : Ω → ℝ}
    (hg₁ : HasLaw g₁ (expMeasure 1) P) (hg₂ : HasLaw g₂ (expMeasure 1) P)
    (hindep₁₂ : IndepFun g₁ g₂ P) (hindepN : IndepFun N (fun ω ↦ (g₁ ω, g₂ ω)) P)
    {L : ℝ → ℝ} (hL_meas : Measurable L) (hL_pos : ∀ r > 0, 0 < L r) {T : ℝ} (hT : 0 ≤ T) :
    P.real {ω | IsCCUGainRatio L (nearestBSDist (N ω)).toReal
        (secondNearestBSDist (N ω)).toReal T (g₁ ω) (g₂ ω)} =
      overallCCUClassProb (rate : ℝ) L T := by
  have hlaw := hasLaw_planar_ppp_and_fading hN hrate hg₁ hg₂ hindep₁₂ hindepN
  have hpre : {ω | IsCCUGainRatio L (nearestBSDist (N ω)).toReal
        (secondNearestBSDist (N ω)).toReal T (g₁ ω) (g₂ ω)} =
      (fun ω ↦ (((nearestBSDist (N ω)).toReal, (secondNearestBSDist (N ω)).toReal),
        (g₁ ω, g₂ ω))) ⁻¹'
        {q : (ℝ × ℝ) × (ℝ × ℝ) | IsCCUGainRatio L q.1.1 q.1.2 T q.2.1 q.2.2} := rfl
  rw [hpre,
    ← map_measureReal_apply_of_aemeasurable hlaw.aemeasurable
      (measurableSet_overall_isCCUGainRatio hL_meas T),
    hlaw.map_eq,
    measureReal_overall_isCCUGainRatio_eq (NNReal.coe_pos.mpr hrate) hL_meas hL_pos hT]

/-- For `0 < lam`, positive path loss `L`, and `0 ≤ T`, the overall CEU classification probability
satisfies `0 ≤ overallCEUClassProb lam L T ≤ 1`. -/
theorem overallCEUClassProb_bounds {lam : ℝ} (hlam : 0 < lam) {L : ℝ → ℝ}
    (hL_meas : Measurable L) (hL_pos : ∀ r > 0, 0 < L r) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ overallCEUClassProb lam L T ∧ overallCEUClassProb lam L T ≤ 1 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (jointNearestDistMeasure lam) :=
    isProbabilityMeasure_jointNearestDistMeasure hlam
  rw [← measureReal_overall_isCEUGainRatio_eq hlam hL_meas hL_pos hT]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- For `0 < lam` and positive path loss `L`, `overallCEUClassProb lam L` is nondecreasing in the
threshold `T` on `[0, \infty)`. -/
theorem overallCEUClassProb_monoOn {lam : ℝ} (hlam : 0 < lam) {L : ℝ → ℝ}
    (hL_meas : Measurable L) (hL_pos : ∀ r > 0, 0 < L r) :
    MonotoneOn (overallCEUClassProb lam L) (Ici 0) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (jointNearestDistMeasure lam) :=
    isProbabilityMeasure_jointNearestDistMeasure hlam
  intro T₁ hT₁ T₂ hT₂ hle
  rw [← measureReal_overall_isCEUGainRatio_eq hlam hL_meas hL_pos (mem_Ici.mp hT₁),
    ← measureReal_overall_isCEUGainRatio_eq hlam hL_meas hL_pos (mem_Ici.mp hT₂)]
  exact measureReal_mono fun q hq ↦ lt_of_lt_of_le hq hle

/-! ### Proposition 3: Average Base-Station Transmission Power -/

/-- Serving base-station transmission power random variable: `P` when the user is classified as a
CCU, and `\phi P` when the user is classified as a CEU (`IsCEUGainRatio L r₁ r₂ T g₁ g₂`). -/
def txPowerRV (P φ : ℝ) (L : ℝ → ℝ) (r₁ r₂ T g₁ g₂ : ℝ) : ℝ :=
  if IsCEUGainRatio L r₁ r₂ T g₁ g₂ then φ * P else P

/-- Defining equation for `txPowerRV`. -/
theorem txPowerRV_def (P φ : ℝ) (L : ℝ → ℝ) (r₁ r₂ T g₁ g₂ : ℝ) :
    txPowerRV P φ L r₁ r₂ T g₁ g₂ =
      if IsCEUGainRatio L r₁ r₂ T g₁ g₂ then φ * P else P := by
  rfl

/-- Closed-form average serving base-station transmission power `\overline{P} = P (p_c + \phi p_e)`
for a given distance scenario `(r_1, r_2)` (Proposition 3, Equation 11). -/
def avgTxPower (P φ : ℝ) (L : ℝ → ℝ) (r₁ r₂ T : ℝ) : ℝ :=
  P * (ccuClassProb L r₁ r₂ T + φ * ceuClassProb L r₁ r₂ T)

/-- Defining equation for `avgTxPower`. -/
theorem avgTxPower_def (P φ : ℝ) (L : ℝ → ℝ) (r₁ r₂ T : ℝ) :
    avgTxPower P φ L r₁ r₂ T = P * (ccuClassProb L r₁ r₂ T + φ * ceuClassProb L r₁ r₂ T) := by
  rfl

/-- Unconditional average serving base-station transmission power
`P (\overline{p}_c + \phi \overline{p}_e)` averaged over all planar PPP network scenarios. -/
def overallAvgTxPower (P φ lam : ℝ) (L : ℝ → ℝ) (T : ℝ) : ℝ :=
  P * (overallCCUClassProb lam L T + φ * overallCEUClassProb lam L T)

/-- Defining equation for `overallAvgTxPower`. -/
theorem overallAvgTxPower_def (P φ lam : ℝ) (L : ℝ → ℝ) (T : ℝ) :
    overallAvgTxPower P φ lam L T =
      P * (overallCCUClassProb lam L T + φ * overallCEUClassProb lam L T) := by
  rfl

/-- **Proposition 3 (Average BS Transmission Power, Equation 11).**
For independent unit-mean exponential channel gains `g₁, g₂` (`expMeasure 1`) on `(Ω, P₀)` with
`0 < L r₁`, `0 < L r₂`, and `0 ≤ T`, the expected serving transmission power
`\mathbf{E}[\mathrm{txPowerRV}\;P\;\phi\;L\;r_1\;r_2\;T\;g_1\;g_2]` equals
`avgTxPower P φ L r₁ r₂ T = P (p_c + \phi p_e)`. -/
theorem integral_txPowerRV_eq_avgTxPower {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    {g₁ g₂ : Ω → ℝ} (hg₁ : HasLaw g₁ (expMeasure 1) P₀) (hg₂ : HasLaw g₂ (expMeasure 1) P₀)
    (hindep : IndepFun g₁ g₂ P₀) (P φ : ℝ) {L : ℝ → ℝ} {r₁ r₂ T : ℝ}
    (hL₁ : 0 < L r₁) (hL₂ : 0 < L r₂) (hT : 0 ≤ T) :
    (∫ ω, txPowerRV P φ L r₁ r₂ T (g₁ ω) (g₂ ω) ∂P₀) = avgTxPower P φ L r₁ r₂ T := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure P₀ := hg₁.isProbabilityMeasure
  let μ : Measure (ℝ × ℝ) := (expMeasure 1).prod (expMeasure 1)
  have hpair : HasLaw (fun ω ↦ (g₁ ω, g₂ ω)) μ P₀ := hindep.hasLaw_prod hg₁ hg₂
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | IsCEUGainRatio L r₁ r₂ T p.1 p.2}
  have hE : MeasurableSet E := measurableSet_isCEUGainRatio L r₁ r₂ T
  have hrew : (fun p : ℝ × ℝ ↦ txPowerRV P φ L r₁ r₂ T p.1 p.2) =
      fun p ↦ P + E.indicator (fun _ ↦ (φ - 1) * P) p := by
    ext p
    by_cases hp : p ∈ E
    · simp only [txPowerRV_def, E, mem_ofPred_eq] at hp ⊢
      rw [ite_eq_left hp, indicator_of_mem hp]; ring
    · simp only [txPowerRV_def, E, mem_ofPred_eq] at hp ⊢
      rw [ite_eq_right hp, indicator_of_notMem hp]; ring
  have htx_meas : Measurable (fun p : ℝ × ℝ ↦ txPowerRV P φ L r₁ r₂ T p.1 p.2) := by
    rw [hrew]
    exact measurable_const.add (measurable_const.indicator hE)
  have hcomp := hpair.integral_comp htx_meas.aestronglyMeasurable
  dsimp only [Function.comp_def] at hcomp
  rw [hcomp]
  have hint_ind : Integrable (E.indicator (fun _ : ℝ × ℝ ↦ (φ - 1) * P)) μ :=
    (integrable_const ((φ - 1) * P)).indicator hE
  rw [hrew, integral_add (integrable_const P) hint_ind, integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_indicator hE, integral_const, Measure.real,
    Measure.restrict_apply_univ, smul_eq_mul, ← measureReal_def,
    measureReal_isCEUGainRatio_prod_expMeasure hL₁ hL₂ hT]
  have hden : L r₁ + T * L r₂ ≠ 0 := by linarith [mul_nonneg hT hL₂.le]
  rw [avgTxPower_def, ccuClassProb_eq_one_sub_ceuClassProb hden]
  ring

/-- **Proposition 3 on a Genuine Planar Poisson Point Process.**
Averaging the serving base-station transmission power `txPowerRV` over both a homogeneous 2D
Poisson Point Process `N` of intensity `rate • volume` (`0 < rate`) and independent unit-mean
exponential channel gains `g₁, g₂` independent of `N` yields
`overallAvgTxPower P φ (rate : ℝ) L T = P (\overline{p}_c + \phi \overline{p}_e)`. -/
theorem integral_txPowerRV_planar_ppp_eq_overallAvgTxPower {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} {N : Ω → Measure Plane2D} {rate : ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P₀ N
      ((rate : ℝ≥0∞) • (volume : Measure Plane2D)))
    (hrate : 0 < rate) {g₁ g₂ : Ω → ℝ}
    (hg₁ : HasLaw g₁ (expMeasure 1) P₀) (hg₂ : HasLaw g₂ (expMeasure 1) P₀)
    (hindep₁₂ : IndepFun g₁ g₂ P₀) (hindepN : IndepFun N (fun ω ↦ (g₁ ω, g₂ ω)) P₀)
    (P φ : ℝ) {L : ℝ → ℝ} (hL_meas : Measurable L) (hL_pos : ∀ r > 0, 0 < L r)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ ω, txPowerRV P φ L (nearestBSDist (N ω)).toReal
        (secondNearestBSDist (N ω)).toReal T (g₁ ω) (g₂ ω) ∂P₀) =
      overallAvgTxPower P φ (rate : ℝ) L T := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (jointNearestDistMeasure (rate : ℝ)) :=
    isProbabilityMeasure_jointNearestDistMeasure (NNReal.coe_pos.mpr hrate)
  let μ : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (jointNearestDistMeasure (rate : ℝ)).prod ((expMeasure 1).prod (expMeasure 1))
  have hlaw := hasLaw_planar_ppp_and_fading hN hrate hg₁ hg₂ hindep₁₂ hindepN
  let E : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {q : (ℝ × ℝ) × (ℝ × ℝ) | IsCEUGainRatio L q.1.1 q.1.2 T q.2.1 q.2.2}
  have hE : MeasurableSet E := measurableSet_overall_isCEUGainRatio hL_meas T
  have hrew : (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ txPowerRV P φ L q.1.1 q.1.2 T q.2.1 q.2.2) =
      fun q ↦ P + E.indicator (fun _ ↦ (φ - 1) * P) q := by
    ext q
    by_cases hq : q ∈ E
    · simp only [txPowerRV_def, E, mem_ofPred_eq] at hq ⊢
      rw [ite_eq_left hq, indicator_of_mem hq]; ring
    · simp only [txPowerRV_def, E, mem_ofPred_eq] at hq ⊢
      rw [ite_eq_right hq, indicator_of_notMem hq]; ring
  have htx_meas : Measurable
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ txPowerRV P φ L q.1.1 q.1.2 T q.2.1 q.2.2) := by
    rw [hrew]
    exact measurable_const.add (measurable_const.indicator hE)
  have hcomp := hlaw.integral_comp htx_meas.aestronglyMeasurable
  dsimp only [Function.comp_def] at hcomp
  rw [hcomp]
  have hint_ind : Integrable (E.indicator (fun _ : (ℝ × ℝ) × (ℝ × ℝ) ↦ (φ - 1) * P)) μ :=
    (integrable_const ((φ - 1) * P)).indicator hE
  rw [hrew, integral_add (integrable_const P) hint_ind, integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_indicator hE, integral_const, Measure.real,
    Measure.restrict_apply_univ, smul_eq_mul, ← measureReal_def,
    measureReal_overall_isCEUGainRatio_eq (NNReal.coe_pos.mpr hrate) hL_meas hL_pos hT,
    overallAvgTxPower_def, overallCCUClassProb_def]
  ring

end Papers.arxiv_2510_18440
