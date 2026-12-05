module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrushaly Shinglot, John Zweck, "Floquet
   Stability of Periodically Stationary Pulses in a Short-Pulse Fiber Laser", arXiv:2508.02735,
   https://arxiv.org/abs/2508.02735, DOI: https://doi.org/10.1137/23m1598106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02735.Carriers
public import Papers.arxiv_2508_02735.Model
public import Papers.arxiv_2508_02735.PoincareMap
public import Papers.arxiv_2508_02735.SplitStep
public import Papers.arxiv_2508_02735.SplitStepAdjoint
public import Papers.arxiv_2508_02735.Spectrum
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-! # Simulation Error Metrics, Fornberg Spectral Differentiation, Nonlinear HME Link & Kim Laser

Formalizes compiled Section 7 (`arXiv:2508.02735v1`) together with the
direct nonlinear-to-linearized derivative bridge connecting the HME/NLSE PDE spatial operators
(`\eqref{eq:fiber amplifier}`, `\eqref{eq:SMF_JZ}`, `\eqref{eq:fiber amplifier new}`) to
`hmeLinearizedOp`:
- **Error metrics (`eqs. (7.1)–(7.2)`)**: `absError` and `relError`, $L^2$ integral identity,
  invariance under phase rotation `rotOp` and fast-time translation `translatePulse`.
- **Gaussian pulse (`eq. (7.3)`)**: `gaussianSigma`, `gaussianPulseSchwartz`, `gaussianPulseH2`,
  `gaussianPulse`, peak power $P_0$, half-amplitude $\sqrt{P_0}/2$ at $x = \mathrm{FWHM}/2$, and
  nonvanishing in $L^2(\mathbb{R}, \mathbb{R}^2)$.
- **Fornberg Cauchy–DFT spectral differentiation (`eqs. (7.4)–(7.6)`)**: exact Cauchy integral
  derivative theorem via `circleIntegral` and exact discrete $M$-point DFT derivative on all
  complex polynomials of degree $< M$ (including $M = 4$ cubics).
- **Nonlinear HME/NLSE directional derivative & Kim laser verification**: `hmeNonlinearOp`,
  `nlseNonlinearOp`, `hasDerivAt_hmeNonlinearOp`, concrete Kim dispersion-managed laser
  constants (`kimRoundTripDispersion = -1`), and `kimLaser_joint_verification`. -/

public section
noncomputable section

namespace Papers.arxiv_2508_02735

open MeasureTheory Filter Topology ContinuousLinearMap Polynomial
open scoped ENNReal NNReal Real InnerProductSpace BesselPotentialSpace

private theorem coeFn_h1ToPulse_ae_eq_zeroAtInfty (ψ : H^{1}(ℝ, ℂ)) :
    (h1ToPulse ψ : ℝ → RealVec2) =ᵐ[volume]
      fun x ↦ complexToRealVec (h1ToZeroAtInfty ψ x) := by
  rw [h1ToPulse_def]
  filter_upwards [coeFn_scalarToVecPulse _,
    BesselPotentialSpace.inclusion_toLp_ae_eq_toZeroAtInftyCLM
      (by simp : (Module.finrank ℝ ℝ : ℝ) < 2 * 1) (by norm_num : (0 : ℝ) ≤ 1) ψ]
    with x h1 h2
  rw [h1, h2]

private theorem norm_h1ToPulse_ae_le_zeroAtInfty (ψ : H^{1}(ℝ, ℂ)) :
    ∀ᵐ x ∂volume, ‖h1ToPulse ψ x‖ ≤ ‖h1ToZeroAtInfty ψ‖ := by
  filter_upwards [coeFn_h1ToPulse_ae_eq_zeroAtInfty ψ] with x hx
  rw [hx, complexToRealVec.norm_map]
  exact ZeroAtInftyContinuousMap.norm_coe_le_norm (h1ToZeroAtInfty ψ) x

private theorem h1ToPulse_smul' (r : ℝ) (ψ : H^{1}(ℝ, ℂ)) :
    h1ToPulse (r • ψ) = r • h1ToPulse ψ := by
  rw [← h1ToPulseCLM_apply, ← h1ToPulseCLM_apply, map_smul]

private def h2ToPulseCLM' : H^{2}(ℝ, ℂ) →L[ℝ] PulseL2 :=
  (scalarToVecPulse.toLinearIsometry.toContinuousLinearMap).comp
    ((((BesselPotentialSpace.toLpₗᵢ ℝ ℂ 0 2).toContinuousLinearEquiv :
        H^{0}(ℝ, ℂ) →L[ℂ] ScalarPulseL2).comp
      (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2))).restrictScalars ℝ)

private theorem h2ToPulseCLM'_apply (ψ : H^{2}(ℝ, ℂ)) : h2ToPulseCLM' ψ = h2ToPulse ψ := by
  dsimp only [h2ToPulseCLM', comp_apply]
  change scalarToVecPulse
    ((BesselPotentialSpace.toLpₗᵢ ℝ ℂ 0 2) (BesselPotentialSpace.inclusion _ ψ)) = _
  rw [BesselPotentialSpace.toLpₗᵢ_apply, h2ToPulse_def]

private def h2SecondDerivPulseCLM' : H^{2}(ℝ, ℂ) →L[ℝ] PulseL2 :=
  (scalarToVecPulse.toLinearIsometry.toContinuousLinearMap).comp
    ((((BesselPotentialSpace.toLpₗᵢ ℝ ℂ (1 - 1) 2).toContinuousLinearEquiv :
        H^{1 - 1}(ℝ, ℂ) →L[ℂ] ScalarPulseL2).comp
      ((BesselPotentialSpace.derivCLM 1).comp
        ((BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2 - 1)).comp
          (BesselPotentialSpace.derivCLM 2)))).restrictScalars ℝ)

private theorem h2SecondDerivPulseCLM'_apply (ψ : H^{2}(ℝ, ℂ)) :
    h2SecondDerivPulseCLM' ψ = h2SecondDerivPulse ψ := by
  dsimp only [h2SecondDerivPulseCLM', comp_apply]
  change scalarToVecPulse ((BesselPotentialSpace.toLpₗᵢ ℝ ℂ (1 - 1) 2)
    (BesselPotentialSpace.derivCLM 1 (BesselPotentialSpace.inclusion _
      (BesselPotentialSpace.derivCLM 2 ψ)))) = _
  rw [BesselPotentialSpace.toLpₗᵢ_apply, h2SecondDerivPulse_def]

private theorem h2ToPulse_add' (a b : H^{2}(ℝ, ℂ)) :
    h2ToPulse (a + b) = h2ToPulse a + h2ToPulse b := by
  rw [← h2ToPulseCLM'_apply, ← h2ToPulseCLM'_apply, ← h2ToPulseCLM'_apply, map_add]

private theorem h2ToPulse_smul' (r : ℝ) (a : H^{2}(ℝ, ℂ)) :
    h2ToPulse (r • a) = r • h2ToPulse a := by
  rw [← h2ToPulseCLM'_apply, ← h2ToPulseCLM'_apply, map_smul]

private theorem filterOpK_add' {Ω : ℝ} (hΩ : Ω ≠ 0) (a b : H^{2}(ℝ, ℂ)) :
    filterOpK Ω (a + b) = filterOpK Ω a + filterOpK Ω b := by
  have hs : h2SecondDerivPulse (a + b) = h2SecondDerivPulse a + h2SecondDerivPulse b := by
    rw [← h2SecondDerivPulseCLM'_apply, ← h2SecondDerivPulseCLM'_apply,
      ← h2SecondDerivPulseCLM'_apply, map_add]
  simp only [filterOpK_def hΩ, h2ToPulse_add', hs, smul_add]; module

private theorem filterOpK_smul' {Ω : ℝ} (hΩ : Ω ≠ 0) (r : ℝ) (a : H^{2}(ℝ, ℂ)) :
    filterOpK Ω (r • a) = r • filterOpK Ω a := by
  have hs : h2SecondDerivPulse (r • a) = r • h2SecondDerivPulse a := by
    rw [← h2SecondDerivPulseCLM'_apply, ← h2SecondDerivPulseCLM'_apply, map_smul]
  simp only [filterOpK_def hΩ, h2ToPulse_smul', hs]; module

private theorem dispOpL_add' (β : ℝ) (a b : H^{2}(ℝ, ℂ)) :
    dispOpL β (a + b) = dispOpL β a + dispOpL β b := by
  have hs : h2SecondDerivPulse (a + b) = h2SecondDerivPulse a + h2SecondDerivPulse b := by
    rw [← h2SecondDerivPulseCLM'_apply, ← h2SecondDerivPulseCLM'_apply,
      ← h2SecondDerivPulseCLM'_apply, map_add]
  simp only [dispOpL_def, hs, map_add, smul_add]

private theorem dispOpL_smul' (β r : ℝ) (a : H^{2}(ℝ, ℂ)) :
    dispOpL β (r • a) = r • dispOpL β a := by
  have hs : h2SecondDerivPulse (r • a) = r • h2SecondDerivPulse a := by
    rw [← h2SecondDerivPulseCLM'_apply, ← h2SecondDerivPulseCLM'_apply, map_smul]
  simp only [dispOpL_def, hs, map_smul]; rw [smul_comm]

private theorem h2ToH1_add' (a b : H^{2}(ℝ, ℂ)) : h2ToH1 (a + b) = h2ToH1 a + h2ToH1 b := by
  rw [h2ToH1_def, h2ToH1_def, h2ToH1_def, map_add]

private theorem h2ToH1_smul' (r : ℝ) (a : H^{2}(ℝ, ℂ)) : h2ToH1 (r • a) = r • h2ToH1 a := by
  rw [h2ToH1_def, h2ToH1_def]
  exact ((BesselPotentialSpace.inclusion (by norm_num : (1 : ℝ) ≤ 2)).restrictScalars ℝ).map_smul
    r a

/-! ### 1. Section 7 Error Metrics (`eqs. (7.1)–(7.2)`) -/
section ErrorMetrics

/-- Absolute $L^2(\mathbb{R}, \mathbb{R}^2)$ error metric
$\mathcal{E}_{\mathrm{abs}}(\boldsymbol{\psi}_{\mathrm{approx}},
\boldsymbol{\psi}_{\mathrm{exact}}) = \|\boldsymbol{\psi}_{\mathrm{approx}} -
\boldsymbol{\psi}_{\mathrm{exact}}\|_{L^2}$. -/
def absError (ψ_approx ψ_exact : PulseL2) : ℝ := ‖ψ_approx - ψ_exact‖

theorem absError_def (ψ_approx ψ_exact : PulseL2) :
    absError ψ_approx ψ_exact = ‖ψ_approx - ψ_exact‖ := by rfl

theorem absError_nonneg (ψ_approx ψ_exact : PulseL2) : 0 ≤ absError ψ_approx ψ_exact :=
  norm_nonneg _

@[simp] theorem absError_self (ψ : PulseL2) : absError ψ ψ = 0 := by
  simp [absError_def]

@[simp] theorem absError_eq_zero_iff (ψ_approx ψ_exact : PulseL2) :
    absError ψ_approx ψ_exact = 0 ↔ ψ_approx = ψ_exact :=
  norm_sub_eq_zero_iff

theorem absError_eq_sqrt_integral (ψ_approx ψ_exact : PulseL2) :
    absError ψ_approx ψ_exact = Real.sqrt (∫ x : ℝ, ‖ψ_approx x - ψ_exact x‖ ^ 2) := by
  rw [absError_def, ← Real.sqrt_sq (norm_nonneg _), ← pulseEnergy_def, pulseEnergy_eq_integral]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub ψ_approx ψ_exact] with x hx
  rw [hx, Pi.sub_apply]

@[simp] theorem absError_rotOp (θ : ℝ) (ψ_approx ψ_exact : PulseL2) :
    absError (rotOp θ ψ_approx) (rotOp θ ψ_exact) = absError ψ_approx ψ_exact := by
  rw [absError_def, absError_def, ← map_sub, (rotOp θ).norm_map]

@[simp] theorem absError_translatePulse (a : ℝ) (ψ_approx ψ_exact : PulseL2) :
    absError (translatePulse a ψ_approx) (translatePulse a ψ_exact) = absError ψ_approx ψ_exact :=
  by rw [absError_def, absError_def, ← map_sub, (translatePulse a).norm_map]

theorem absError_sq_eq_two_mul_poincareFunctional_zero (ψ_approx ψ_exact : PulseL2) :
    absError ψ_approx ψ_exact ^ 2 = 2 * poincareFunctional (fun _ ↦ ψ_approx) ψ_exact 0 := by
  rw [absError_def, poincareFunctional_def, rotOp_zero, LinearIsometryEquiv.coe_refl, id_eq]; ring

/-- Relative $L^2(\mathbb{R}, \mathbb{R}^2)$ error metric
$\mathcal{E}_{\mathrm{rel}}(\boldsymbol{\psi}_{\mathrm{approx}},
\boldsymbol{\psi}_{\mathrm{exact}}) =
\mathcal{E}_{\mathrm{abs}} / E(\boldsymbol{\psi}_{\mathrm{exact}})^{1/2}$
(zero when $\boldsymbol{\psi}_{\mathrm{exact}} = 0$). -/
def relError (ψ_approx ψ_exact : PulseL2) : ℝ :=
  absError ψ_approx ψ_exact / Real.sqrt (pulseEnergy ψ_exact)

theorem relError_def (ψ_approx ψ_exact : PulseL2) :
    relError ψ_approx ψ_exact = absError ψ_approx ψ_exact / Real.sqrt (pulseEnergy ψ_exact) := by
  rfl

theorem relError_eq_div_norm (ψ_approx ψ_exact : PulseL2) :
    relError ψ_approx ψ_exact = absError ψ_approx ψ_exact / ‖ψ_exact‖ := by
  rw [relError_def, pulseEnergy_def, Real.sqrt_sq (norm_nonneg _)]

theorem relError_nonneg (ψ_approx ψ_exact : PulseL2) : 0 ≤ relError ψ_approx ψ_exact :=
  div_nonneg (absError_nonneg _ _) (Real.sqrt_nonneg _)

theorem relError_eq_zero_iff (ψ_approx : PulseL2) {ψ_exact : PulseL2} (hψ : ψ_exact ≠ 0) :
    relError ψ_approx ψ_exact = 0 ↔ ψ_approx = ψ_exact := by
  rw [relError_eq_div_norm, div_eq_zero_iff, norm_eq_zero, absError_eq_zero_iff]
  exact or_iff_left hψ

@[simp] theorem relError_rotOp (θ : ℝ) (ψ_approx ψ_exact : PulseL2) :
    relError (rotOp θ ψ_approx) (rotOp θ ψ_exact) = relError ψ_approx ψ_exact := by
  simp only [relError_def, absError_rotOp, pulseEnergy_rotOp]

@[simp] theorem relError_translatePulse (a : ℝ) (ψ_approx ψ_exact : PulseL2) :
    relError (translatePulse a ψ_approx) (translatePulse a ψ_exact) =
      relError ψ_approx ψ_exact := by
  simp only [relError_def, absError_translatePulse, pulseEnergy_translatePulse]

end ErrorMetrics

/-! ### 2. Gaussian Initial Pulse (`eq. (7.3)`) -/
section GaussianPulse

/-- Gaussian width parameter $\sigma = \mathrm{FWHM} / (2\sqrt{\log 2})$. -/
def gaussianSigma (fwhm : ℝ) : ℝ := fwhm / (2 * Real.sqrt (Real.log 2))

theorem gaussianSigma_def (fwhm : ℝ) :
    gaussianSigma fwhm = fwhm / (2 * Real.sqrt (Real.log 2)) := by rfl

theorem gaussianSigma_pos {fwhm : ℝ} (hfwhm : 0 < fwhm) : 0 < gaussianSigma fwhm := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [gaussianSigma_def]; positivity

private theorem gaussianRate_re_pos_aux {fwhm : ℝ} (hfwhm : 0 < fwhm) :
    0 < (((gaussianSigma fwhm) ^ 2 : ℝ)⁻¹ : ℂ).re := by
  rw [← Complex.ofReal_inv, Complex.ofReal_re]
  exact inv_pos.mpr (sq_pos_of_pos (gaussianSigma_pos hfwhm))

/-- Schwartz-class Gaussian initial pulse $g(x) = \sqrt{P_0} \exp(-(x/\sigma)^2)$ (guarded to `0`
when `fwhm ≤ 0`). -/
def gaussianPulseSchwartz (P₀ fwhm : ℝ) : SchwartzMap ℝ ℂ :=
  if h : 0 < fwhm then
    (Real.sqrt P₀ : ℂ) •
      SchwartzMap.gaussian (V := ℝ) (b := (((gaussianSigma fwhm) ^ 2 : ℝ)⁻¹ : ℂ))
        (gaussianRate_re_pos_aux h)
  else 0

/-- Pointwise formula $g(x) = \sqrt{P_0} \exp(-(x/\sigma)^2)$ when `0 < fwhm`. -/
theorem gaussianPulseSchwartz_apply {P₀ fwhm : ℝ} (hfwhm : 0 < fwhm) (x : ℝ) :
    gaussianPulseSchwartz P₀ fwhm x =
      (Real.sqrt P₀ : ℂ) * Complex.exp (-((x / gaussianSigma fwhm : ℝ) ^ 2 : ℂ)) := by
  simp only [gaussianPulseSchwartz, hfwhm, ↓reduceDIte, smul_apply, smul_eq_mul,
    SchwartzMap.gaussian_apply]
  congr 2; rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]; push_cast; ring

/-- Peak squared amplitude of the Gaussian pulse at $x = 0$ equals $P_0$. -/
theorem norm_sq_gaussianPulseSchwartz_zero {P₀ fwhm : ℝ} (hP₀ : 0 ≤ P₀) (hfwhm : 0 < fwhm) :
    ‖gaussianPulseSchwartz P₀ fwhm 0‖ ^ 2 = P₀ := by
  rw [gaussianPulseSchwartz_apply hfwhm 0]
  simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero,
    neg_zero, Complex.exp_zero, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hP₀]

/-- At $x = \mathrm{FWHM}/2$, the Gaussian pulse equals $\sqrt{P_0}/2$. -/
theorem gaussianPulseSchwartz_half_fwhm {P₀ fwhm : ℝ} (hfwhm : 0 < fwhm) :
    gaussianPulseSchwartz P₀ fwhm (fwhm / 2) = ((Real.sqrt P₀ / 2 : ℝ) : ℂ) := by
  rw [gaussianPulseSchwartz_apply hfwhm]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hsig : fwhm / 2 / gaussianSigma fwhm = Real.sqrt (Real.log 2) := by
    rw [gaussianSigma_def]; field_simp [hfwhm.ne']
  rw [hsig, ← Complex.ofReal_pow, Real.sq_sqrt hlog.le, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    ← Complex.ofReal_mul, div_eq_mul_inv]

/-- At $x = \mathrm{FWHM}/2$, the instantaneous power equals $P_0 / 4$. -/
theorem norm_sq_gaussianPulseSchwartz_half_fwhm {P₀ fwhm : ℝ} (hP₀ : 0 ≤ P₀)
    (hfwhm : 0 < fwhm) : ‖gaussianPulseSchwartz P₀ fwhm (fwhm / 2)‖ ^ 2 = P₀ / 4 := by
  rw [gaussianPulseSchwartz_half_fwhm hfwhm, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num)), div_pow, Real.sq_sqrt hP₀]
  norm_num

/-- Sobolev $H^2(\mathbb{R}, \mathbb{C})$ embedding of the Gaussian pulse. -/
def gaussianPulseH2 (P₀ fwhm : ℝ) : H^{2}(ℝ, ℂ) :=
  SchwartzMap.toBesselPotentialSpaceCLM 2 2 (gaussianPulseSchwartz P₀ fwhm)

/-- Sobolev $H^1(\mathbb{R}, \mathbb{C})$ embedding of the Gaussian pulse. -/
def gaussianPulseH1 (P₀ fwhm : ℝ) : H^{1}(ℝ, ℂ) :=
  h2ToH1 (gaussianPulseH2 P₀ fwhm)

/-- Real two-component $L^2(\mathbb{R}, \mathbb{R}^2)$ embedding of the Gaussian pulse. -/
def gaussianPulse (P₀ fwhm : ℝ) : PulseL2 :=
  h2ToPulse (gaussianPulseH2 P₀ fwhm)

/-- Compatibility between `gaussianPulse` (`H^2` embedding) and `gaussianPulseH1` (`H^1`
embedding). -/
theorem gaussianPulse_eq_h1ToPulse (P₀ fwhm : ℝ) :
    gaussianPulse P₀ fwhm = h1ToPulse (gaussianPulseH1 P₀ fwhm) :=
  (h1ToPulse_h2ToH1 (gaussianPulseH2 P₀ fwhm)).symm

/-- Any Gaussian pulse with `0 < P₀` and `0 < fwhm` is nonzero in $L^2(\mathbb{R}, \mathbb{R}^2)$.
-/
theorem gaussianPulse_ne_zero {P₀ fwhm : ℝ} (hP₀ : 0 < P₀) (hfwhm : 0 < fwhm) :
    gaussianPulse P₀ fwhm ≠ 0 := by
  intro h0
  rw [gaussianPulse_eq_h1ToPulse] at h0
  have hae : (h1ToZeroAtInfty (gaussianPulseH1 P₀ fwhm) : ℝ → ℂ) =ᵐ[volume] (0 : ℝ → ℂ) := by
    filter_upwards [coeFn_h1ToPulse_ae_eq_zeroAtInfty (gaussianPulseH1 P₀ fwhm),
      h0 ▸ Lp.coeFn_zero RealVec2 2 volume] with x h1 h2
    exact complexToRealVec.injective (h1.symm.trans (h2.trans (map_zero _).symm))
  have hpt := congrFun ((Continuous.ae_eq_iff_eq volume
    (h1ToZeroAtInfty (gaussianPulseH1 P₀ fwhm)).continuous continuous_const).1 hae) 0
  have hinc : h1ToZeroAtInfty (gaussianPulseH1 P₀ fwhm) 0 =
      BesselPotentialSpace.toZeroAtInftyCLM
        (by simp only [Module.finrank_self, Nat.cast_one]; norm_num :
          (Module.finrank ℝ ℝ : ℝ) < 2 * 2)
        (gaussianPulseH2 P₀ fwhm) 0 := by
    rw [← BesselPotentialSpace.toZeroAtInftyCLM_inclusion
      (by simp : (Module.finrank ℝ ℝ : ℝ) < 2 * 1)
      (by norm_num : (1 : ℝ) ≤ 2) (gaussianPulseH2 P₀ fwhm), ← h2ToH1_def]
    rfl
  change (h1ToZeroAtInfty (gaussianPulseH1 P₀ fwhm)) 0 = 0 at hpt
  rw [hinc, gaussianPulseH2, BesselPotentialSpace.toZeroAtInftyCLM_toBesselPotentialSpaceCLM,
    gaussianPulseSchwartz_apply hfwhm 0] at hpt
  simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero,
    neg_zero, Complex.exp_zero, mul_one, Complex.ofReal_eq_zero] at hpt
  exact (Real.sqrt_pos.mpr hP₀).ne' hpt

end GaussianPulse

/-! ### 3. Fornberg Cauchy–DFT Spectral Differentiation (`eqs. (7.4)–(7.6)`) -/
section FornbergSpectralDiff

/-- Continuous Cauchy circle-integral derivative formula
$\frac{1}{2\pi r} \int_0^{2\pi} f(z_0 + r e^{i\theta}) e^{-i\theta}\,d\theta$. -/
def fornbergIntegral (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) : ℂ :=
  ((2 * Real.pi * r : ℝ) : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (z₀ + (r : ℂ) * Complex.exp (Complex.I * θ)) *
      Complex.exp (-Complex.I * θ)

theorem fornbergIntegral_def (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) :
    fornbergIntegral f z₀ r = ((2 * Real.pi * r : ℝ) : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (z₀ + (r : ℂ) * Complex.exp (Complex.I * θ)) *
        Complex.exp (-Complex.I * θ) := by rfl

/-- Exact equality `fornbergIntegral f z₀ r = deriv f z₀` for any function
`DiffContOnCl ℂ f (Metric.ball z₀ r)` with `0 < r`. -/
theorem fornbergIntegral_eq_deriv {f : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ f (Metric.ball z₀ r)) : fornbergIntegral f z₀ r = deriv f z₀ := by
  have hc := hf.deriv_eq_smul_circleIntegral hr
  rw [circleIntegral] at hc
  have hint :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap z₀ r) θ • ((1 / (circleMap z₀ r θ - z₀) ^ 2) • f (circleMap z₀ r θ))) =
      (Complex.I / (r : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          f (z₀ + (r : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (-Complex.I * θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [(hasDerivAt_circleMap z₀ r θ).deriv]
    simp only [circleMap, zero_add, add_sub_cancel_left, smul_eq_mul, one_div]
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    rw [show Complex.exp (-Complex.I * (θ : ℂ)) = (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ by
      rw [← Complex.exp_neg]; congr 1; ring]
    rw [show Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp ((θ : ℂ) * Complex.I) by
      congr 1; ring]
    field_simp [hr', hexp]
  rw [hint] at hc
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hmul := congrArg (fun z : ℂ ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ * z) hc
  rw [smul_eq_mul, ← mul_assoc _ _ (deriv f z₀), inv_mul_cancel₀ hpi, one_mul] at hmul
  rw [fornbergIntegral_def, ← hmul, ← mul_assoc]
  congr 1
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  field_simp [hr', Real.pi_ne_zero, Complex.I_ne_zero]

/-- Specialization of `fornbergIntegral_eq_deriv` to functions differentiable on
`Metric.closedBall z₀ r`. -/
theorem fornbergIntegral_eq_deriv_of_differentiableOn {f : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.closedBall z₀ r)) :
    fornbergIntegral f z₀ r = deriv f z₀ :=
  fornbergIntegral_eq_deriv hr
    ⟨hf.mono Metric.ball_subset_closedBall,
      hf.continuousOn.mono Metric.closure_ball_subset_closedBall⟩

/-- Discrete $M$-point Fornberg DFT approximation:
$\frac{1}{rM} \sum_{m=0}^{M-1} f(z_0 + r w^m) w^{-m}$ where $w = e^{i 2\pi / M}$. -/
def fornbergDFT (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (M : ℕ) : ℂ :=
  ((r * M : ℝ) : ℂ)⁻¹ * ∑ m : Fin M,
    f (z₀ + (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / M)) *
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) / M)

theorem fornbergDFT_def (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (M : ℕ) :
    fornbergDFT f z₀ r M = ((r * M : ℝ) : ℂ)⁻¹ * ∑ m : Fin M,
      f (z₀ + (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / M)) *
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) / M) := by rfl

/-- Additivity of `fornbergDFT` in the integrand. -/
theorem fornbergDFT_add (f g : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (M : ℕ) :
    fornbergDFT (fun z ↦ f z + g z) z₀ r M = fornbergDFT f z₀ r M + fornbergDFT g z₀ r M := by
  simp only [fornbergDFT_def, add_mul, Finset.sum_add_distrib, mul_add]

/-- Complex scalar homogeneity of `fornbergDFT` in the integrand. -/
theorem fornbergDFT_const_mul (c : ℂ) (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (M : ℕ) :
    fornbergDFT (fun z ↦ c * f z) z₀ r M = c * fornbergDFT f z₀ r M := by
  simp only [fornbergDFT_def, mul_assoc, ← Finset.mul_sum]; ring

/-- Finite-sum linearity of `fornbergDFT`. -/
theorem fornbergDFT_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z₀ : ℂ) (r : ℝ)
    (M : ℕ) :
    fornbergDFT (fun z ↦ ∑ i ∈ s, f i z) z₀ r M = ∑ i ∈ s, fornbergDFT (f i) z₀ r M := by
  simp only [fornbergDFT_def, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Discrete orthogonality of the $M$-point Fornberg DFT on shifted monomials $(z - z_0)^k$
for $k < M$ (`2 ≤ M`, `r ≠ 0`). -/
theorem fornbergDFT_pow_sub_center {z₀ : ℂ} {r : ℝ} (hr : r ≠ 0) {M : ℕ} (hM : 2 ≤ M)
    {k : ℕ} (hk : k < M) :
    fornbergDFT (fun z ↦ (z - z₀) ^ k) z₀ r M = if k = 1 then 1 else 0 := by
  have hM0 : M ≠ 0 := by omega
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)
  have hw : IsPrimitiveRoot w M := Complex.isPrimitiveRoot_exp M hM0
  have hw_m (m : ℕ) : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / M) = w ^ m := by
    dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hw_neg_m (m : ℕ) : Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) / M) =
      (w ^ (M - 1)) ^ m := by
    have hpow : Complex.exp (-2 * Real.pi * Complex.I / M) = w ^ (M - 1) := by
      have hm1 : Complex.exp (-2 * Real.pi * Complex.I / M) * w = 1 := by
        dsimp only [w]
        calc Complex.exp (-2 * Real.pi * Complex.I / M) *
              Complex.exp (2 * Real.pi * Complex.I / M)
            = Complex.exp 0 := by rw [← Complex.exp_add]; congr 1; ring
          _ = 1 := Complex.exp_zero
      have hm2 : w ^ (M - 1) * w = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), hw.pow_eq_one]
      exact mul_right_cancel₀ (hw.ne_zero hM0) (hm1.trans hm2.symm)
    rw [← hpow, ← Complex.exp_nat_mul]; congr 1; ring
  let ζ : ℂ := w ^ (k + M - 1)
  have hsum_eq : ∑ m : Fin M,
      (z₀ + (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / M) - z₀) ^ k *
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) / M) =
      (r : ℂ) ^ k * ∑ m ∈ Finset.range M, ζ ^ m := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [add_sub_cancel_left, hw_m m, hw_neg_m m, mul_pow, mul_assoc, ← pow_mul, ← pow_mul,
      ← pow_add, ← pow_mul, mul_comm (m : ℕ) k, ← add_mul, ← Nat.add_sub_assoc (by omega)]
  rw [fornbergDFT_def, hsum_eq]
  split_ifs with hk1
  · subst hk1
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]; rw [show 1 + M - 1 = M by omega, hw.pow_eq_one]
    simp only [hζ1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, pow_one]
    have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM0
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    push_cast; field_simp [hr', hM']
  · have hndvd : ¬ M ∣ (k + M - 1) := by
      intro hd
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have := Nat.le_of_dvd (by omega) hd; omega
      · have hle := Nat.le_of_dvd (by omega) hd
        have hd2 : M ∣ (k + M - 1 - M) := Nat.dvd_sub hd (dvd_refl M)
        have : k + M - 1 - M = k - 1 := by omega
        rw [this] at hd2
        exact absurd (Nat.le_of_dvd (by omega) hd2) (by omega)
    have hζ_ne : ζ ≠ 1 := by
      dsimp only [ζ]; exact (hw.pow_eq_one_iff_dvd (k + M - 1)).not.mpr hndvd
    have hζ_pow : ζ ^ M = 1 := by
      dsimp only [ζ]; rw [← pow_mul, mul_comm, pow_mul, hw.pow_eq_one, one_pow]
    have hgeom : ∑ m ∈ Finset.range M, ζ ^ m = 0 := by
      rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]
    rw [hgeom, mul_zero, mul_zero]

/-- Exact $M$-point Fornberg DFT differentiation formula for every complex polynomial `P` with
`P.natDegree < M` (`2 ≤ M`, `r ≠ 0`). -/
theorem fornbergDFT_eq_deriv_polynomial {P : Polynomial ℂ} {M : ℕ} (hM : 2 ≤ M)
    (hdeg : P.natDegree < M) (z₀ : ℂ) {r : ℝ} (hr : r ≠ 0) :
    fornbergDFT (fun z ↦ P.eval z) z₀ r M = deriv (fun z ↦ P.eval z) z₀ := by
  let Q := P.taylor z₀
  have hQdeg : Q.natDegree < M := by simp only [Q, Polynomial.natDegree_taylor]; exact hdeg
  have hP : (fun z ↦ P.eval z) =
      fun z ↦ ∑ k ∈ Finset.range M, Q.coeff k * (z - z₀) ^ k := by
    funext z
    rw [← P.taylor_eval_sub z₀ z]
    exact Q.eval_eq_sum_range' hQdeg (z - z₀)
  rw [hP, fornbergDFT_finset_sum]
  calc ∑ k ∈ Finset.range M, fornbergDFT (fun z ↦ Q.coeff k * (z - z₀) ^ k) z₀ r M
      = ∑ k ∈ Finset.range M, Q.coeff k * (if k = 1 then 1 else 0) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [fornbergDFT_const_mul, fornbergDFT_pow_sub_center hr hM (Finset.mem_range.mp hk)]
    _ = Q.coeff 1 := by
        simp [Finset.mem_range.mpr (by omega : 1 < M)]
    _ = deriv (fun z ↦ ∑ k ∈ Finset.range M, Q.coeff k * (z - z₀) ^ k) z₀ := by
        rw [← hP, (P.hasDerivAt z₀).deriv]; dsimp only [Q]; rw [Polynomial.taylor_coeff_one]

/-- Special case (`M = 4`): the 4-point Fornberg DFT is exact for every polynomial of degree at
most 3. -/
theorem fornbergDFT_four_eq_deriv_cubic {P : Polynomial ℂ} (hdeg : P.natDegree ≤ 3) (z₀ : ℂ)
    {r : ℝ} (hr : r ≠ 0) :
    fornbergDFT (fun z ↦ P.eval z) z₀ r 4 = deriv (fun z ↦ P.eval z) z₀ :=
  fornbergDFT_eq_deriv_polynomial (by norm_num) (by omega) z₀ hr

end FornbergSpectralDiff

/-! ### 4. Nonlinear HME (`\eqref{eq:fiber amplifier}`, `\eqref{eq:fiber amplifier new}`), NLSE
(`\eqref{eq:SMF_JZ}`), and Direct Linearization (`\eqref{eq:FA linearized equation}`) -/
section NonlinearPDEBridge

/-- Pointwise cubic Kerr nonlinearity $\gamma \|\mathbf{y}\|^2 \mathbf{J}\mathbf{y}$. -/
def kerrNonlinearPointwise (γ : ℝ) (y : RealVec2) : RealVec2 := (γ * ‖y‖ ^ 2) • planarJ y

theorem kerrNonlinearPointwise_def (γ : ℝ) (y : RealVec2) :
    kerrNonlinearPointwise γ y = (γ * ‖y‖ ^ 2) • planarJ y := by rfl

private theorem norm_planarJ_vec' (y : RealVec2) : ‖planarJ y‖ = ‖y‖ := by
  obtain ⟨z, rfl⟩ := complexToRealVec.surjective y; simp [planarJ_complexToRealVec]

private theorem continuous_kerrNonlinearPointwise (γ : ℝ) :
    Continuous (kerrNonlinearPointwise γ) :=
  (by fun_prop : Continuous fun y : RealVec2 ↦ (γ * ‖y‖ ^ 2) • planarJ y)

/-- Square-integrability of the pointwise Kerr nonlinearity on $H^1(\mathbb{R}, \mathbb{C})$. -/
theorem memLp_kerrNonlinearOp (γ : ℝ) (ψ : H^{1}(ℝ, ℂ)) :
    MemLp (fun x ↦ kerrNonlinearPointwise γ (h1ToPulse ψ x)) 2 volume := by
  refine (Lp.memLp (h1ToPulse ψ)).norm.const_mul (|γ| * ‖h1ToZeroAtInfty ψ‖ ^ 2) |>.mono'
    ((continuous_kerrNonlinearPointwise γ).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (h1ToPulse ψ))) ?_
  filter_upwards [norm_h1ToPulse_ae_le_zeroAtInfty ψ] with x hx
  rw [kerrNonlinearPointwise_def, norm_smul, Real.norm_eq_abs, abs_mul, abs_sq, norm_planarJ_vec']
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (abs_nonneg _))
    (norm_nonneg _)

/-- Full $L^2(\mathbb{R}, \mathbb{R}^2)$ Kerr nonlinear operator on
$H^1(\mathbb{R}, \mathbb{C})$. -/
def kerrNonlinearOp (γ : ℝ) (ψ : H^{1}(ℝ, ℂ)) : PulseL2 :=
  (memLp_kerrNonlinearOp γ ψ).toLp (fun x ↦ kerrNonlinearPointwise γ (h1ToPulse ψ x))

/-- Almost-everywhere pointwise representation of `kerrNonlinearOp`. -/
theorem coeFn_kerrNonlinearOp (γ : ℝ) (ψ : H^{1}(ℝ, ℂ)) :
    (kerrNonlinearOp γ ψ : ℝ → RealVec2) =ᵐ[volume]
      fun x ↦ kerrNonlinearPointwise γ (h1ToPulse ψ x) :=
  (memLp_kerrNonlinearOp γ ψ).coeFn_toLp

private theorem kerrNonlinearPointwise_taylor (γ ε : ℝ) (y v : RealVec2) :
    kerrNonlinearPointwise γ (y + ε • v) - kerrNonlinearPointwise γ y -
        ε • ((γ * ‖y‖ ^ 2) • planarJ v + (2 * γ * ⟪y, v⟫_ℝ) • planarJ y) =
      ε ^ 2 • ((2 * γ * ⟪y, v⟫_ℝ) • planarJ v + (γ * ‖v‖ ^ 2) • planarJ y) +
        ε ^ 3 • ((γ * ‖v‖ ^ 2) • planarJ v) := by
  have hnorm : ‖y + ε • v‖ ^ 2 = ‖y‖ ^ 2 + 2 * ε * ⟪y, v⟫_ℝ + ε ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp only [kerrNonlinearPointwise_def, hnorm, map_add, map_smul]
  module

/-- Exact $H^1 \to L^2$ directional derivative of `kerrNonlinearOp` equals
`kerrLinM1 + kerrLinM2`. -/
theorem hasDerivAt_kerrNonlinearOp (γ : ℝ) (ψ u : H^{1}(ℝ, ℂ)) :
    HasDerivAt (fun ε : ℝ ↦ kerrNonlinearOp γ (ψ + ε • u))
      (kerrLinM1 γ ψ (h1ToPulse u) + kerrLinM2 γ ψ (h1ToPulse u)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro δ hδ
  set Mψ := ‖h1ToZeroAtInfty ψ‖
  set Mu := ‖h1ToZeroAtInfty u‖
  set C₁ : ℝ := 3 * |γ| * Mψ * Mu * ‖h1ToPulse u‖
  set C₂ : ℝ := |γ| * Mu ^ 2 * ‖h1ToPulse u‖
  have hε0 : ∀ᶠ ε : ℝ in 𝓝[≠] 0, |ε| * (C₁ + |ε| * C₂) < δ := by
    have ht : Tendsto (fun ε : ℝ ↦ |ε| * (C₁ + |ε| * C₂)) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mul
        (tendsto_const_nhds.add ((continuous_abs.tendsto (0 : ℝ)).mul_const C₂))
    exact (ht.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hδ)
  filter_upwards [self_mem_nhdsWithin, hε0] with ε hε hlt
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hlt
  have hzero : kerrNonlinearOp γ (ψ + (0 : ℝ) • u) = kerrNonlinearOp γ ψ := by
    rw [show ψ + (0 : ℝ) • u = ψ from
      by apply BesselPotentialSpace.ext; ext φ; simp]
  rw [zero_add, hzero]
  let rem1 : PulseL2 := (3 * |γ| * Mψ * Mu) • h1ToPulse u
  let rem2 : PulseL2 := (|γ| * Mu ^ 2) • h1ToPulse u
  have hle : ‖ε⁻¹ • (kerrNonlinearOp γ (ψ + ε • u) - kerrNonlinearOp γ ψ) -
      (kerrLinM1 γ ψ (h1ToPulse u) + kerrLinM2 γ ψ (h1ToPulse u))‖ ≤
      |ε| * (‖rem1‖ + |ε| * ‖rem2‖) := by
    have hadd (s : ℝ) : h1ToPulse (ψ + s • u) = h1ToPulse ψ + s • h1ToPulse u := by
      rw [← h1ToPulseCLM_apply, ← h1ToPulseCLM_apply, ← h1ToPulseCLM_apply, map_add, map_smul]
    have hdiff_le : ‖ε⁻¹ • (kerrNonlinearOp γ (ψ + ε • u) - kerrNonlinearOp γ ψ) -
        (kerrLinM1 γ ψ (h1ToPulse u) + kerrLinM2 γ ψ (h1ToPulse u))‖ ≤
        ‖|ε| • rem1 + |ε| ^ 2 • rem2‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [Lp.coeFn_sub
          (ε⁻¹ • (kerrNonlinearOp γ (ψ + ε • u) - kerrNonlinearOp γ ψ))
          (kerrLinM1 γ ψ (h1ToPulse u) + kerrLinM2 γ ψ (h1ToPulse u)),
        Lp.coeFn_smul ε⁻¹ (kerrNonlinearOp γ (ψ + ε • u) - kerrNonlinearOp γ ψ),
        Lp.coeFn_sub (kerrNonlinearOp γ (ψ + ε • u)) (kerrNonlinearOp γ ψ),
        coeFn_kerrNonlinearOp γ (ψ + ε • u), coeFn_kerrNonlinearOp γ ψ,
        Lp.coeFn_add (kerrLinM1 γ ψ (h1ToPulse u)) (kerrLinM2 γ ψ (h1ToPulse u)),
        coeFn_kerrLinM1 γ ψ (h1ToPulse u), coeFn_kerrLinM2 γ ψ (h1ToPulse u),
        Lp.coeFn_add (|ε| • rem1) (|ε| ^ 2 • rem2), Lp.coeFn_smul |ε| rem1,
        Lp.coeFn_smul (|ε| ^ 2) rem2, Lp.coeFn_smul (3 * |γ| * Mψ * Mu) (h1ToPulse u),
        Lp.coeFn_smul (|γ| * Mu ^ 2) (h1ToPulse u),
        Lp.coeFn_add (h1ToPulse ψ) (ε • h1ToPulse u), Lp.coeFn_smul ε (h1ToPulse u),
        norm_h1ToPulse_ae_le_zeroAtInfty ψ, norm_h1ToPulse_ae_le_zeroAtInfty u] with
        x hs1 hs2 hs3 hk1 hk2 ha1 hm1 hm2 hra hrs1 hrs2 hr1 hr2 hpa hps hψx hux
      rw [hs1, Pi.sub_apply, hs2, Pi.smul_apply, hs3, Pi.sub_apply, hk1, hadd ε, hpa, Pi.add_apply,
        hps, Pi.smul_apply, hk2, ha1, Pi.add_apply, hm1, hm2]
      rw [hra, Pi.add_apply, hrs1, hrs2, Pi.smul_apply, Pi.smul_apply, hr1, hr2, Pi.smul_apply,
        Pi.smul_apply]
      set y := h1ToPulse ψ x
      set v := h1ToPulse u x
      have hsub_eq : ε⁻¹ • (kerrNonlinearPointwise γ (y + ε • v) - kerrNonlinearPointwise γ y) -
          ((γ * ‖y‖ ^ 2) • planarJ v + (2 * γ * ⟪y, v⟫_ℝ) • planarJ y) =
          ε • ((2 * γ * ⟪y, v⟫_ℝ) • planarJ v + (γ * ‖v‖ ^ 2) • planarJ y) +
            ε ^ 2 • ((γ * ‖v‖ ^ 2) • planarJ v) := by
        have htay := congrArg (ε⁻¹ • ·) (kerrNonlinearPointwise_taylor γ ε y v)
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hε, one_smul, smul_add, smul_smul, smul_smul]
          at htay
        rwa [show ε⁻¹ * ε ^ 2 = ε by field_simp [hε],
          show ε⁻¹ * ε ^ 3 = ε ^ 2 by field_simp [hε]] at htay
      rw [hsub_eq, smul_smul |ε|, smul_smul (|ε| ^ 2), ← add_smul, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
      have ht1 : ‖(2 * γ * ⟪y, v⟫_ℝ) • planarJ v + (γ * ‖v‖ ^ 2) • planarJ y‖ ≤
          3 * |γ| * Mψ * Mu * ‖v‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, norm_planarJ_vec', norm_planarJ_vec', Real.norm_eq_abs,
          Real.norm_eq_abs, abs_mul, abs_mul, abs_two, abs_mul, abs_sq]
        have ha : 2 * |γ| * |⟪y, v⟫_ℝ| * ‖v‖ ≤ 2 * |γ| * Mψ * Mu * ‖v‖ := by
          have := abs_real_inner_le_norm y v
          calc 2 * |γ| * |⟪y, v⟫_ℝ| * ‖v‖ ≤ 2 * |γ| * (‖y‖ * ‖v‖) * ‖v‖ := by gcongr
            _ ≤ 2 * |γ| * (Mψ * Mu) * ‖v‖ := by gcongr
            _ = _ := by ring
        have hb : |γ| * ‖v‖ ^ 2 * ‖y‖ ≤ |γ| * Mψ * Mu * ‖v‖ := by
          calc |γ| * ‖v‖ ^ 2 * ‖y‖ = |γ| * ‖y‖ * ‖v‖ * ‖v‖ := by ring
            _ ≤ |γ| * Mψ * Mu * ‖v‖ := by gcongr
        linarith
      have ht2 : ‖(γ * ‖v‖ ^ 2) • planarJ v‖ ≤ |γ| * Mu ^ 2 * ‖v‖ := by
        rw [norm_smul, norm_planarJ_vec', Real.norm_eq_abs, abs_mul, abs_sq]
        gcongr
      calc |ε| * ‖(2 * γ * ⟪y, v⟫_ℝ) • planarJ v + (γ * ‖v‖ ^ 2) • planarJ y‖ +
            |ε| ^ 2 * ‖(γ * ‖v‖ ^ 2) • planarJ v‖
          ≤ |ε| * (3 * |γ| * Mψ * Mu * ‖v‖) + |ε| ^ 2 * (|γ| * Mu ^ 2 * ‖v‖) := by gcongr
        _ = (|ε| * (3 * |γ| * Mψ * Mu) + |ε| ^ 2 * (|γ| * Mu ^ 2)) * ‖v‖ := by ring
    refine hdiff_le.trans ((norm_add_le _ _).trans ?_)
    rw [norm_smul |ε| rem1, norm_smul (|ε| ^ 2) rem2,
      Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    linarith [show |ε| ^ 2 * ‖rem2‖ = |ε| * (|ε| * ‖rem2‖) by ring]
  refine hle.trans_eq ?_
  dsimp only [rem1, rem2, C₁, C₂]
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]

/-- Nonlinear Haus master equation spatial operator
$\bigl(g(\boldsymbol{\psi})\mathcal{K} + \mathcal{L}\bigr)\boldsymbol{\psi} +
\gamma\|\boldsymbol{\psi}\|^2 \mathbf{J}\boldsymbol{\psi}$ on $H^2(\mathbb{R}, \mathbb{C})$. -/
def hmeNonlinearOp (g₀ E_sat Ω_g β γ : ℝ) (ψ : H^{2}(ℝ, ℂ)) : PulseL2 :=
  saturableGain g₀ E_sat (h2ToPulse ψ) • filterOpK Ω_g ψ + dispOpL β ψ +
    kerrNonlinearOp γ (h2ToH1 ψ)

theorem hmeNonlinearOp_def (g₀ E_sat Ω_g β γ : ℝ) (ψ : H^{2}(ℝ, ℂ)) :
    hmeNonlinearOp g₀ E_sat Ω_g β γ ψ =
      saturableGain g₀ E_sat (h2ToPulse ψ) • filterOpK Ω_g ψ + dispOpL β ψ +
        kerrNonlinearOp γ (h2ToH1 ψ) := by rfl

/-- Nonlinear Schrödinger equation (NLSE) spatial operator, obtained from
`hmeNonlinearOp` with $g_0 = 0$. -/
def nlseNonlinearOp (β γ : ℝ) (ψ : H^{2}(ℝ, ℂ)) : PulseL2 :=
  hmeNonlinearOp 0 1 1 β γ ψ

@[simp] theorem nlseNonlinearOp_eq (β γ : ℝ) (ψ : H^{2}(ℝ, ℂ)) :
    nlseNonlinearOp β γ ψ = dispOpL β ψ + kerrNonlinearOp γ (h2ToH1 ψ) := by
  simp [nlseNonlinearOp, hmeNonlinearOp_def]

/-- Exact directional derivative of the nonlinear HME spatial operator `hmeNonlinearOp` at any
$\psi \in H^2(\mathbb{R}, \mathbb{C})$ equals `hmeLinearizedOp`. -/
theorem hasDerivAt_hmeNonlinearOp {g₀ E_sat Ω_g β γ : ℝ} (hE : 0 < E_sat) (hΩ : Ω_g ≠ 0)
    (ψ u : H^{2}(ℝ, ℂ)) :
    HasDerivAt (fun ε : ℝ ↦ hmeNonlinearOp g₀ E_sat Ω_g β γ (ψ + ε • u))
      (hmeLinearizedOp g₀ E_sat Ω_g β γ ψ u) 0 := by
  have hg : HasDerivAt (fun ε : ℝ ↦ saturableGain g₀ E_sat (h2ToPulse (ψ + ε • u)))
      ((-2 * g₀ / (E_sat * (1 + pulseEnergy (h2ToPulse ψ) / E_sat) ^ 2)) *
        ⟪h2ToPulse ψ, h2ToPulse u⟫_ℝ) 0 :=
    (hasDerivAt_saturableGain hE (h2ToPulse ψ) (h2ToPulse u)).congr_of_eventuallyEq
      (.of_forall fun ε ↦ by dsimp only; rw [h2ToPulse_add', h2ToPulse_smul'])
  have hK : HasDerivAt (fun ε : ℝ ↦ filterOpK Ω_g (ψ + ε • u)) (filterOpK Ω_g u) 0 := by
    have hl : HasDerivAt (fun ε : ℝ ↦ filterOpK Ω_g ψ + ε • filterOpK Ω_g u)
        (filterOpK Ω_g u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (filterOpK Ω_g u)).const_add
        (filterOpK Ω_g ψ)
    exact hl.congr_of_eventuallyEq (.of_forall fun ε ↦ by
      dsimp only; rw [filterOpK_add' hΩ, filterOpK_smul' hΩ])
  have hL : HasDerivAt (fun ε : ℝ ↦ dispOpL β (ψ + ε • u)) (dispOpL β u) 0 := by
    have hl : HasDerivAt (fun ε : ℝ ↦ dispOpL β ψ + ε • dispOpL β u) (dispOpL β u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dispOpL β u)).const_add (dispOpL β ψ)
    exact hl.congr_of_eventuallyEq (.of_forall fun ε ↦ by
      dsimp only; rw [dispOpL_add', dispOpL_smul'])
  have hN : HasDerivAt (fun ε : ℝ ↦ kerrNonlinearOp γ (h2ToH1 (ψ + ε • u)))
      (kerrLinM1 γ (h2ToH1 ψ) (h2ToPulse u) + kerrLinM2 γ (h2ToH1 ψ) (h2ToPulse u)) 0 :=
    ((hasDerivAt_kerrNonlinearOp γ (h2ToH1 ψ) (h2ToH1 u)).congr_of_eventuallyEq
      (.of_forall fun ε ↦ by dsimp only; rw [h2ToH1_add', h2ToH1_smul'])).congr_deriv
      (by rw [h1ToPulse_h2ToH1])
  have h0g : h2ToPulse (ψ + (0 : ℝ) • u) = h2ToPulse ψ := by
    rw [h2ToPulse_add', h2ToPulse_smul', zero_smul, add_zero]
  have h0K : filterOpK Ω_g (ψ + (0 : ℝ) • u) = filterOpK Ω_g ψ := by
    rw [filterOpK_add' hΩ, filterOpK_smul' hΩ, zero_smul, add_zero]
  refine (((hg.smul hK).add hL).add hN).congr_of_eventuallyEq (.of_forall fun ε ↦
    (hmeNonlinearOp_def g₀ E_sat Ω_g β γ _).symm) |>.congr_deriv ?_
  rw [h0g, h0K, hmeLinearizedOp_def, nonlocalGainOpP_apply]
  module

/-- Exact directional derivative of the NLSE spatial operator `nlseNonlinearOp` (`g₀ = 0`). -/
theorem hasDerivAt_nlseNonlinearOp (β γ : ℝ) (ψ u : H^{2}(ℝ, ℂ)) :
    HasDerivAt (fun ε : ℝ ↦ nlseNonlinearOp β γ (ψ + ε • u))
      (dispOpL β u + kerrLinM1 γ (h2ToH1 ψ) (h2ToPulse u) +
        kerrLinM2 γ (h2ToH1 ψ) (h2ToPulse u)) 0 := by
  simpa only [nlseNonlinearOp, hmeLinearizedOp_zero_gain] using
    hasDerivAt_hmeNonlinearOp (g₀ := 0) (E_sat := 1) (Ω_g := 1) (β := β) (γ := γ)
      zero_lt_one one_ne_zero ψ u

end NonlinearPDEBridge

/-! ### 5. Concrete Kim Stretched-Pulse Fiber Laser Parameters & Joint Verification -/
section KimLaserVerification

/-- Saturable absorber unsaturated loss $\ell_0 = 0.2$ for the Kim laser parameters. -/
def kimSALoss₀ : ℝ := 1 / 5
/-- Saturable absorber saturation power $P_{\mathrm{sat}} = 50\text{ W}$ for the Kim laser
parameters. -/
def kimSAPsat : ℝ := 50
/-- Single-mode fiber Kerr coefficient $\gamma_{\mathrm{SMF}} = 2 \times 10^{-3}$ per Wm. -/
def kimGammaSMF : ℝ := 2 / 1000
/-- Single-mode fiber GVD coefficient $\beta_{\mathrm{SMF}} = 10\text{ kfs}^2/\text{m}$. -/
def kimBetaSMF : ℝ := 10
/-- First SMF segment length $L_{\mathrm{SMF1}} = 0.32\text{ m}$. -/
def kimLenSMF1 : ℝ := 32 / 100
/-- Fiber amplifier unsaturated gain $g_0 = 6\text{ m}^{-1}$. -/
def kimG₀ : ℝ := 6
/-- Fiber amplifier saturation energy $E_{\mathrm{sat}} = 200\text{ pJ}$. -/
def kimESat : ℝ := 200
/-- Fiber amplifier Gaussian gain bandwidth $\Omega_g = 50\text{ THz}$. -/
def kimOmegaG : ℝ := 50
/-- Fiber amplifier Kerr coefficient $\gamma_{\mathrm{FA}} = 4.4 \times 10^{-3}$ per Wm. -/
def kimGammaFA : ℝ := 44 / 10000
/-- Fiber amplifier GVD coefficient $\beta_{\mathrm{FA}} = 25\text{ kfs}^2/\text{m}$. -/
def kimBetaFA : ℝ := 25
/-- Fiber amplifier length $L_{\mathrm{FA}} = 0.22\text{ m}$. -/
def kimLenFA : ℝ := 22 / 100
/-- Second SMF segment length $L_{\mathrm{SMF2}} = 0.11\text{ m}$. -/
def kimLenSMF2 : ℝ := 11 / 100
/-- Dispersion-compensating fiber net dispersion $\beta_{\mathrm{DCF}} = -10.8\text{ kfs}^2$. -/
def kimBetaDCF : ℝ := -108 / 10
/-- Output coupler amplitude transmission coefficient $\ell_{\mathrm{OC}} = \sqrt{0.5}$. -/
def kimOutputCouplerCoeff : ℝ := Real.sqrt (1 / 2)
/-- Baseline fourth-order split-step step size $\Delta t = 10^{-2}$. -/
def kimStepSize : ℝ := 1 / 100

/-- Net round-trip dispersion $\beta_{\mathrm{RT}}$ of the Kim stretched-pulse cavity. -/
def kimRoundTripDispersion : ℝ :=
  kimBetaSMF * kimLenSMF1 + kimBetaFA * kimLenFA + kimBetaSMF * kimLenSMF2 + kimBetaDCF

/-- Net round-trip dispersion equals $-1\text{ kfs}^2$. -/
theorem kimRoundTripDispersion_eq : kimRoundTripDispersion = -1 := by
  simp only [kimRoundTripDispersion, kimBetaSMF, kimLenSMF1, kimBetaFA, kimLenFA, kimLenSMF2,
    kimBetaDCF]
  norm_num

/-- Power coupling fraction $\ell_{\mathrm{OC}}^2 = 1/2$ at the 50\% output coupler. -/
theorem kimOutputCouplerCoeff_sq : kimOutputCouplerCoeff ^ 2 = 1 / 2 := by
  rw [kimOutputCouplerCoeff, Real.sq_sqrt (by norm_num)]

/-- Initial Gaussian pulse for the Kim laser verification (`P₀ = 400 W`, `FWHM = 300 fs`). -/
def kimInitialGaussianH2 : H^{2}(ℝ, ℂ) := gaussianPulseH2 400 300

/-- Optimization gradient-test Gaussian pulse (`P₀ = 200 W`, `FWHM = 50 fs`). -/
def kimOptTestPulseH2 : H^{2}(ℝ, ℂ) := gaussianPulseH2 200 50

/-- The initial Kim Gaussian pulse is nonzero in $L^2(\mathbb{R}, \mathbb{R}^2)$. -/
theorem kimInitialGaussian_ne_zero : h2ToPulse kimInitialGaussianH2 ≠ 0 :=
  gaussianPulse_ne_zero (by norm_num) (by norm_num)

/-- The optimization test Gaussian pulse is nonzero in $L^2(\mathbb{R}, \mathbb{R}^2)$. -/
theorem kimOptTestPulse_ne_zero : h2ToPulse kimOptTestPulseH2 ≠ 0 :=
  gaussianPulse_ne_zero (by norm_num) (by norm_num)

private theorem kim_half_fwhm_sq :
    ‖gaussianPulseSchwartz 400 300 150‖ ^ 2 = 100 := by
  have h := norm_sq_gaussianPulseSchwartz_half_fwhm (P₀ := 400) (fwhm := 300)
    (by norm_num) (by norm_num)
  rw [show (300 : ℝ) / 2 = 150 by norm_num] at h
  exact h.trans (by norm_num)

private theorem kim_fornberg_cubic :
    fornbergDFT
      (fun z ↦ (Polynomial.C (2 : ℂ) * Polynomial.X ^ 3 - Polynomial.X : Polynomial ℂ).eval z)
      1 (2⁻¹ ^ 10) 4 = 5 := by
  let P : Polynomial ℂ := Polynomial.C (2 : ℂ) * Polynomial.X ^ 3 - Polynomial.X
  have hdeg : P.natDegree ≤ 3 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  rw [fornbergDFT_four_eq_deriv_cubic hdeg 1 (by norm_num)]
  have hd : HasDerivAt (fun z : ℂ ↦ P.eval z) 5 1 := by
    have h1 := ((hasDerivAt_id (1 : ℂ)).pow 3).const_mul (2 : ℂ)
    have h2 := h1.sub (hasDerivAt_id (1 : ℂ))
    refine (h2.congr_of_eventuallyEq (.of_forall fun z ↦ by
      simp [P])).congr_deriv (by norm_num)
  exact hd.deriv

private theorem kimLaser_joint_core (ψ₀ : H^{2}(ℝ, ℂ)) (G₁ : ℝ) (hψ₀ : h2ToPulse ψ₀ ≠ 0) :
    h2ToPulse ψ₀ ≠ 0 ∧
      0 < pulseEnergy (h2ToPulse ψ₀) ∧
      ‖gaussianPulseSchwartz 400 300 0‖ ^ 2 = 400 ∧
      ‖gaussianPulseSchwartz 400 300 150‖ ^ 2 = 100 ∧
      kimRoundTripDispersion = -1 ∧
      HasDerivAt (fun ε : ℝ ↦ hmeNonlinearOp kimG₀ kimESat kimOmegaG kimBetaFA kimGammaFA
        (ψ₀ + ε • ψ₀)) (hmeLinearizedOp kimG₀ kimESat kimOmegaG kimBetaFA kimGammaFA ψ₀ ψ₀) 0 ∧
      ⟪hmeLinearizedOp kimG₀ kimESat kimOmegaG kimBetaFA kimGammaFA ψ₀ ψ₀, h2ToPulse ψ₀⟫_ℝ =
        ⟪h2ToPulse ψ₀, hmeAdjointOp kimG₀ kimESat kimOmegaG kimBetaFA kimGammaFA ψ₀ ψ₀⟫_ℝ ∧
      (linStrangStep G₁ G₁ kimGammaFA kimStepSize kimOmegaG kimBetaFA
          (dGduApprox kimG₀ kimESat kimOmegaG kimStepSize ψ₀)
          (dGduApprox kimG₀ kimESat kimOmegaG kimStepSize ψ₀) ψ₀ (h2ToH1 ψ₀) ψ₀).adjoint =
        adjointLinStrangStep G₁ G₁ kimGammaFA kimStepSize kimOmegaG kimBetaFA
          (gradGApprox kimG₀ kimESat kimOmegaG kimStepSize ψ₀)
          (gradGApprox kimG₀ kimESat kimOmegaG kimStepSize ψ₀) ψ₀ (h2ToH1 ψ₀) ψ₀ ∧
      LinearIndependent ℂ ![embedRealPulse (phaseEigenfunction (h2ToPulse ψ₀)),
        embedRealPulse (translationEigenfunction (h2ToH1 ψ₀))] ∧
      essentialSpectrum ℂ (asymptoticModifiedMonodromy kimOutputCouplerCoeff kimSALoss₀
        kimOmegaG (kimLenFA * saturableGain kimG₀ kimESat (h2ToPulse ψ₀))
        kimRoundTripDispersion 0) =
        essSpecSpiralSet kimOutputCouplerCoeff kimSALoss₀ kimOmegaG
          (kimLenFA * saturableGain kimG₀ kimESat (h2ToPulse ψ₀)) kimRoundTripDispersion 0 ∧
      fornbergDFT (fun z ↦ (Polynomial.C (2 : ℂ) * Polynomial.X ^ 3 -
        Polynomial.X : Polynomial ℂ).eval z) 1 (2⁻¹ ^ 10) 4 = 5 := by
  have hE : (0 : ℝ) < kimESat := by rw [kimESat]; norm_num
  have hL : (0 : ℝ) < kimLenFA := by rw [kimLenFA]; norm_num
  have hg₀ : (0 : ℝ) < kimG₀ := by rw [kimG₀]; norm_num
  have hΩ : kimOmegaG ≠ 0 := by rw [kimOmegaG]; norm_num
  have h2 : 0 < pulseEnergy (h2ToPulse ψ₀) :=
    lt_of_le_of_ne (pulseEnergy_nonneg (h2ToPulse ψ₀))
      (Ne.symm ((pulseEnergy_eq_zero_iff (h2ToPulse ψ₀)).not.mpr hψ₀))
  have h3 : ‖gaussianPulseSchwartz 400 300 0‖ ^ 2 = 400 :=
    norm_sq_gaussianPulseSchwartz_zero (by norm_num) (by norm_num)
  have h4 : ‖gaussianPulseSchwartz 400 300 150‖ ^ 2 = 100 := kim_half_fwhm_sq
  have h5 : kimRoundTripDispersion = -1 := kimRoundTripDispersion_eq
  have h6 := hasDerivAt_hmeNonlinearOp (g₀ := kimG₀) (E_sat := kimESat) (Ω_g := kimOmegaG)
    (β := kimBetaFA) (γ := kimGammaFA) hE hΩ ψ₀ ψ₀
  have h7 := inner_hmeLinearizedOp_eq_hmeAdjointOp kimG₀ kimESat kimOmegaG kimBetaFA kimGammaFA
    ψ₀ hΩ ψ₀ ψ₀
  have h8 := adjoint_linStrangStep_dGduApprox G₁ G₁ kimGammaFA kimStepSize kimG₀ kimESat
    kimOmegaG kimBetaFA ψ₀ (h2ToH1 ψ₀) ψ₀
  have hψ1 : h1ToPulse (h2ToH1 ψ₀) ≠ 0 := by rwa [h1ToPulse_h2ToH1]
  have h9 := linearIndependent_phase_translation_complex hψ1
  rw [h1ToPulse_h2ToH1] at h9
  have hg_pos : 0 < kimLenFA * saturableGain kimG₀ kimESat (h2ToPulse ψ₀) :=
    mul_pos hL (saturableGain_pos hg₀ hE (h2ToPulse ψ₀))
  have h10 := essentialSpectrum_asymptoticModifiedMonodromy kimOutputCouplerCoeff kimSALoss₀
    kimOmegaG (kimLenFA * saturableGain kimG₀ kimESat (h2ToPulse ψ₀)) kimRoundTripDispersion 0
    hg_pos hΩ
  have h11 := kim_fornberg_cubic
  exact ⟨hψ₀, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- **Joint Verification Theorem on the Kim Laser System**: instantiates the cavity, linearized,
adjoint, spectral, and Fornberg DFT results simultaneously on the nonzero Kim Gaussian pulse
`ψ₀ = kimInitialGaussianH2` under standard Lean axioms. -/
theorem kimLaser_joint_verification :
    let ψ₀ := kimInitialGaussianH2
    let G₁ := gainStepApprox kimG₀ kimESat kimOmegaG kimBetaFA ψ₀ kimStepSize
    h2ToPulse ψ₀ ≠ 0 ∧
      0 < pulseEnergy (h2ToPulse ψ₀) ∧
      ‖gaussianPulseSchwartz 400 300 0‖ ^ 2 = 400 ∧
      ‖gaussianPulseSchwartz 400 300 150‖ ^ 2 = 100 ∧
      kimRoundTripDispersion = -1 ∧
      HasDerivAt (fun ε : ℝ ↦ hmeNonlinearOp kimG₀ kimESat kimOmegaG kimBetaFA kimGammaFA
        (ψ₀ + ε • ψ₀)) (hmeLinearizedOp kimG₀ kimESat kimOmegaG kimBetaFA kimGammaFA ψ₀ ψ₀) 0 ∧
      ⟪hmeLinearizedOp kimG₀ kimESat kimOmegaG kimBetaFA kimGammaFA ψ₀ ψ₀, h2ToPulse ψ₀⟫_ℝ =
        ⟪h2ToPulse ψ₀, hmeAdjointOp kimG₀ kimESat kimOmegaG kimBetaFA kimGammaFA ψ₀ ψ₀⟫_ℝ ∧
      (linStrangStep G₁ G₁ kimGammaFA kimStepSize kimOmegaG kimBetaFA
          (dGduApprox kimG₀ kimESat kimOmegaG kimStepSize ψ₀)
          (dGduApprox kimG₀ kimESat kimOmegaG kimStepSize ψ₀) ψ₀ (h2ToH1 ψ₀) ψ₀).adjoint =
        adjointLinStrangStep G₁ G₁ kimGammaFA kimStepSize kimOmegaG kimBetaFA
          (gradGApprox kimG₀ kimESat kimOmegaG kimStepSize ψ₀)
          (gradGApprox kimG₀ kimESat kimOmegaG kimStepSize ψ₀) ψ₀ (h2ToH1 ψ₀) ψ₀ ∧
      LinearIndependent ℂ ![embedRealPulse (phaseEigenfunction (h2ToPulse ψ₀)),
        embedRealPulse (translationEigenfunction (h2ToH1 ψ₀))] ∧
      essentialSpectrum ℂ (asymptoticModifiedMonodromy kimOutputCouplerCoeff kimSALoss₀
        kimOmegaG (kimLenFA * saturableGain kimG₀ kimESat (h2ToPulse ψ₀))
        kimRoundTripDispersion 0) =
        essSpecSpiralSet kimOutputCouplerCoeff kimSALoss₀ kimOmegaG
          (kimLenFA * saturableGain kimG₀ kimESat (h2ToPulse ψ₀)) kimRoundTripDispersion 0 ∧
      fornbergDFT (fun z ↦ (Polynomial.C (2 : ℂ) * Polynomial.X ^ 3 -
        Polynomial.X : Polynomial ℂ).eval z) 1 (2⁻¹ ^ 10) 4 = 5 :=
  kimLaser_joint_core kimInitialGaussianH2
    (gainStepApprox kimG₀ kimESat kimOmegaG kimBetaFA kimInitialGaussianH2 kimStepSize)
    kimInitialGaussian_ne_zero

end KimLaserVerification

end Papers.arxiv_2508_02735
