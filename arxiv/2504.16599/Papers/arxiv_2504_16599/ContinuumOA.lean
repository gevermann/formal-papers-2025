module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, Gourab Kumar Sar, Timoteo
   Carletti, Dibakar Ghosh, "A Two-Dimensional Swarmalator Model with Higher-Order
   Interactions", arXiv:2504.16599, https://arxiv.org/abs/2504.16599, DOI:
   https://doi.org/10.1137/24m1707912. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.OttAntonsen
public import Mathlib.Analysis.Complex.Poisson
public import Papers.arxiv_2504_16599.Model

import TauCeti.Analysis.Complex.Poisson.Series
import TauCeti.Probability.Distributions.Cauchy.Affine

/-!
# Continuum Ott–Antonsen Reduction and 3D Lorentzian Calculus for 2D Swarmalators

Continuum sum-difference coordinates, product-of-Poisson-kernels Ott–Antonsen (OA) ansatz,
Fourier-projected continuity equation and unit-torus submanifold closure, and 3D Lorentzian
(Cauchy) expectation identities for nonidentical 2D swarmalators with higher-order phase coupling
(Section 4 intro and Appendix C of Anwar–Sar–Carletti–Ghosh, `arXiv:2504.16599`).

## Main declarations

- `Papers.arxiv_2504_16599.oaCouplingHPlus`, `oaCouplingHMinus`, `oaCouplingG`,
  `sumDiffVelXPlus`..`sumDiffVelYMinus`, `velX_add_velTheta_eq_sumDiffVelXPlus`..
  `velY_sub_velTheta_eq_sumDiffVelYMinus`, `velX_eq_half_sumDiffVel`..
  `velTheta_eq_half_sub_sumDiffVelX`.
- `Papers.arxiv_2504_16599.oaPoissonFactor`, `hasSum_oaPoissonFactor`,
  `oaPoisson_zero_index_erratum_counterexample`, `integral_oaPoissonFactor_eq_one`,
  `phaseAverage_oaPoissonFactor`, `integral_oaPoissonFactor_mul_exp_I`,
  `integral_oaPoissonFactor_mul_exp_two_I`, `oaProductDensity`, `integral_oaProductDensity_eq_one`,
  `integral_oaProductDensity_exp_xPlus`..`integral_oaProductDensity_exp_two_yMinus`.
- `Papers.arxiv_2504_16599.oaVelAlphaX`..`oaVelBetaY`, `IsOAFixedPoint`, `IsOASolution`,
  `oaFourierCoeff`, `oaProductFourierCoeff`, `continuityFourierResidual`,
  `continuityFourierResidual_unmixed_xPlus`..`continuityFourierResidual_unmixed_yMinus`,
  `oaVelAlphaY_drift_erratum_counterexample`, `continuityFourierResidual_eq_zero_of_unit_torus`,
  `continuityFourierResidual_one_one_zero_zero`,
  `continuityFourierResidual_one_one_zero_zero_eq_zero_iff`.
- `Papers.arxiv_2504_16599.lorentzian3DMeasure`, `standardLorentzian3DMeasure`,
  `map_linear_lorentzian3DMeasure`, `integral_star_ottAntonsenRoot_linear_lorentzian3DMeasure`,
  `integral_exp_I_linear_lorentzian3DMeasure`.

## Source correspondence

- Section 4, Eqs. (10a)–(10d), (11a)–(11b): `oaCouplingHPlus`..`oaCouplingG`,
  `sumDiffVelXPlus`..`sumDiffVelYMinus`, `velX_add_velTheta_eq_sumDiffVelXPlus`..
  `velY_sub_velTheta_eq_sumDiffVelYMinus`.
- Section 4, Eqs. (12)–(13) and Appendix `\label{appendixb}`, `\label{op1}`:
  `oaPoissonFactor`, `hasSum_oaPoissonFactor`, `oaProductDensity`,
  `integral_oaProductDensity_exp_xPlus`..`integral_oaProductDensity_exp_two_yMinus`.
- Section 4, `\label{cont}` and Appendix `\label{appendixb}`, `\label{alpha-beta}`:
  `oaVelAlphaX`..`oaVelBetaY`, `IsOAFixedPoint`, `IsOASolution`, `continuityFourierResidual`,
  `continuityFourierResidual_eq_zero_of_unit_torus`,
  `continuityFourierResidual_one_one_zero_zero_eq_zero_iff`.
- Section 4, `\label{op}`: `lorentzian3DMeasure`, `standardLorentzian3DMeasure`,
  `map_linear_lorentzian3DMeasure`, `integral_star_ottAntonsenRoot_linear_lorentzian3DMeasure`,
  `integral_exp_I_linear_lorentzian3DMeasure`.

## Formalization Notes

- Section 4 Eq. (12) and Appendix `\label{appendixb}` start the Poisson-kernel sum at $n = 0$,
  giving `3` instead of `1` at $\alpha = 0$; `hasSum_oaPoissonFactor` proves the $n \ge 1$ series,
  and `oaPoisson_zero_index_erratum_counterexample` refutes $n = 0$.
- Appendix `\label{appendixb}`, `\label{alpha-beta}` prints `-i u_+ \alpha_y` and `-i u_- \beta_y`
  instead of `-i v_+ \alpha_y` and `-i v_- \beta_y`; `oaVelAlphaY` and `oaVelBetaY` use $v_\pm$,
  and `oaVelAlphaY_drift_erratum_counterexample` proves that $u_+$ leaves residual $-i(u_+ - v_+)$.
-/

@[expose] public section

namespace Papers.arxiv_2504_16599

open Dynamics Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

/-! ### 1. Sum-Difference Coordinates and Complex Coupling Functions -/

section SumDifference

/-- Co-rotating complex coupling $H_+(z_1, z_2) = \frac{J + K_1}{2} z_1 + \frac{K_2}{2} z_2
\overline{z_1}$. -/
noncomputable def oaCouplingHPlus (J K₁ K₂ : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  (((J + K₁) / 2 : ℝ) : ℂ) * z₁ + ((K₂ / 2 : ℝ) : ℂ) * z₂ * star z₁
/-- Counter-rotating complex coupling $H_-(z_1, z_2) = \frac{J - K_1}{2} z_1 - \frac{K_2}{2} z_2
\overline{z_1}$. -/
noncomputable def oaCouplingHMinus (J K₁ K₂ : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  (((J - K₁) / 2 : ℝ) : ℂ) * z₁ - ((K₂ / 2 : ℝ) : ℂ) * z₂ * star z₁
/-- Cross-coordinate coupling $G(z_1, z_2) = \frac{K_1}{2} z_1 + \frac{K_2}{2} z_2 \overline{z_1}$.
-/
noncomputable def oaCouplingG (K₁ K₂ : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  ((K₁ / 2 : ℝ) : ℂ) * z₁ + ((K₂ / 2 : ℝ) : ℂ) * z₂ * star z₁

theorem oaCouplingHPlus_def (J K₁ K₂ : ℝ) (z₁ z₂ : ℂ) : oaCouplingHPlus J K₁ K₂ z₁ z₂ =
    (((J + K₁) / 2 : ℝ) : ℂ) * z₁ + ((K₂ / 2 : ℝ) : ℂ) * z₂ * star z₁ := rfl
theorem oaCouplingHMinus_def (J K₁ K₂ : ℝ) (z₁ z₂ : ℂ) : oaCouplingHMinus J K₁ K₂ z₁ z₂ =
    (((J - K₁) / 2 : ℝ) : ℂ) * z₁ - ((K₂ / 2 : ℝ) : ℂ) * z₂ * star z₁ := rfl
theorem oaCouplingG_def (K₁ K₂ : ℝ) (z₁ z₂ : ℂ) : oaCouplingG K₁ K₂ z₁ z₂ =
    ((K₁ / 2 : ℝ) : ℂ) * z₁ + ((K₂ / 2 : ℝ) : ℂ) * z₂ * star z₁ := rfl

@[simp, grind =] theorem oaCouplingHPlus_zero_left (J K₁ K₂ : ℝ) (z₂ : ℂ) :
    oaCouplingHPlus J K₁ K₂ 0 z₂ = 0 := by simp [oaCouplingHPlus_def]
@[simp, grind =] theorem oaCouplingHMinus_zero_left (J K₁ K₂ : ℝ) (z₂ : ℂ) :
    oaCouplingHMinus J K₁ K₂ 0 z₂ = 0 := by simp [oaCouplingHMinus_def]
@[simp, grind =] theorem oaCouplingG_zero_left (K₁ K₂ : ℝ) (z₂ : ℂ) :
    oaCouplingG K₁ K₂ 0 z₂ = 0 := by simp [oaCouplingG_def]
@[simp] theorem oaCouplingHPlus_zero_couplings (z₁ z₂ : ℂ) :
    oaCouplingHPlus 0 0 0 z₁ z₂ = 0 := by simp [oaCouplingHPlus_def]
@[simp] theorem oaCouplingHMinus_zero_couplings (z₁ z₂ : ℂ) :
    oaCouplingHMinus 0 0 0 z₁ z₂ = 0 := by simp [oaCouplingHMinus_def]
@[simp] theorem oaCouplingG_zero_couplings (z₁ z₂ : ℂ) :
    oaCouplingG 0 0 z₁ z₂ = 0 := by simp [oaCouplingG_def]
@[simp] theorem oaCouplingHPlus_ofReal (J K₁ K₂ r₁ r₂ : ℝ) :
    oaCouplingHPlus J K₁ K₂ (r₁ : ℂ) (r₂ : ℂ) =
      ((((J + K₁) / 2) * r₁ + (K₂ / 2) * r₂ * r₁ : ℝ) : ℂ) := by simp [oaCouplingHPlus_def]
@[simp] theorem oaCouplingHMinus_ofReal (J K₁ K₂ r₁ r₂ : ℝ) :
    oaCouplingHMinus J K₁ K₂ (r₁ : ℂ) (r₂ : ℂ) =
      ((((J - K₁) / 2) * r₁ - (K₂ / 2) * r₂ * r₁ : ℝ) : ℂ) := by simp [oaCouplingHMinus_def]
@[simp] theorem oaCouplingG_ofReal (K₁ K₂ r₁ r₂ : ℝ) : oaCouplingG K₁ K₂ (r₁ : ℂ) (r₂ : ℂ) =
    (((K₁ / 2) * r₁ + (K₂ / 2) * r₂ * r₁ : ℝ) : ℂ) := by simp [oaCouplingG_def]
@[simp] theorem oaCouplingHPlus_ofReal_sq (J K₁ K₂ S : ℝ) :
    oaCouplingHPlus J K₁ K₂ (S : ℂ) ((S : ℂ) ^ 2) =
      ((((J + K₁ + K₂ * S ^ 2) / 2) * S : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow, oaCouplingHPlus_ofReal]; push_cast; ring
@[simp] theorem oaCouplingHMinus_ofReal_sq (J K₁ K₂ S : ℝ) :
    oaCouplingHMinus J K₁ K₂ (S : ℂ) ((S : ℂ) ^ 2) =
      ((((J - K₁ - K₂ * S ^ 2) / 2) * S : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow, oaCouplingHMinus_ofReal]; push_cast; ring
@[simp] theorem oaCouplingG_ofReal_sq (K₁ K₂ S : ℝ) : oaCouplingG K₁ K₂ (S : ℂ) ((S : ℂ) ^ 2) =
    ((((K₁ + K₂ * S ^ 2) / 2) * S : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow, oaCouplingG_ofReal]; push_cast; ring

section SumDiffDefs
variable (J K₁ K₂ : ℝ)

/-- Continuum sum-coordinate velocity $v_{x_+}$ in $(x_\pm, y_\pm)$ coordinates. -/
noncomputable def sumDiffVelXPlus (uPlus : ℝ) (w1p w2p w1m w2m z1p z2p z1m z2m : ℂ)
    (xPlus xMinus yPlus yMinus : ℝ) : ℝ :=
  let hP := oaCouplingHPlus J K₁ K₂; let hM := oaCouplingHMinus J K₁ K₂; let g := oaCouplingG K₁ K₂
  uPlus + (hP w1p w2p * Complex.exp (-Complex.I * (xPlus : ℂ)) +
    hM w1m w2m * Complex.exp (-Complex.I * (xMinus : ℂ)) +
    g z1p z2p * Complex.exp (-Complex.I * (yPlus : ℂ)) -
    g z1m z2m * Complex.exp (-Complex.I * (yMinus : ℂ))).im
/-- Continuum difference-coordinate velocity $v_{x_-}$ in $(x_\pm, y_\pm)$ coordinates. -/
noncomputable def sumDiffVelXMinus (uMinus : ℝ) (w1p w2p w1m w2m z1p z2p z1m z2m : ℂ)
    (xPlus xMinus yPlus yMinus : ℝ) : ℝ :=
  let hP := oaCouplingHPlus J K₁ K₂; let hM := oaCouplingHMinus J K₁ K₂; let g := oaCouplingG K₁ K₂
  uMinus + (hM w1p w2p * Complex.exp (-Complex.I * (xPlus : ℂ)) +
    hP w1m w2m * Complex.exp (-Complex.I * (xMinus : ℂ)) -
    g z1p z2p * Complex.exp (-Complex.I * (yPlus : ℂ)) +
    g z1m z2m * Complex.exp (-Complex.I * (yMinus : ℂ))).im
/-- Continuum sum-coordinate velocity $v_{y_+}$ in $(x_\pm, y_\pm)$ coordinates. -/
noncomputable def sumDiffVelYPlus (vPlus : ℝ) (w1p w2p w1m w2m z1p z2p z1m z2m : ℂ)
    (xPlus xMinus yPlus yMinus : ℝ) : ℝ :=
  let hP := oaCouplingHPlus J K₁ K₂; let hM := oaCouplingHMinus J K₁ K₂; let g := oaCouplingG K₁ K₂
  vPlus + (g w1p w2p * Complex.exp (-Complex.I * (xPlus : ℂ)) -
    g w1m w2m * Complex.exp (-Complex.I * (xMinus : ℂ)) +
    hP z1p z2p * Complex.exp (-Complex.I * (yPlus : ℂ)) +
    hM z1m z2m * Complex.exp (-Complex.I * (yMinus : ℂ))).im
/-- Continuum difference-coordinate velocity $v_{y_-}$ in $(x_\pm, y_\pm)$ coordinates. -/
noncomputable def sumDiffVelYMinus (vMinus : ℝ) (w1p w2p w1m w2m z1p z2p z1m z2m : ℂ)
    (xPlus xMinus yPlus yMinus : ℝ) : ℝ :=
  let hP := oaCouplingHPlus J K₁ K₂; let hM := oaCouplingHMinus J K₁ K₂; let g := oaCouplingG K₁ K₂
  vMinus + (-g w1p w2p * Complex.exp (-Complex.I * (xPlus : ℂ)) +
    g w1m w2m * Complex.exp (-Complex.I * (xMinus : ℂ)) +
    hM z1p z2p * Complex.exp (-Complex.I * (yPlus : ℂ)) +
    hP z1m z2m * Complex.exp (-Complex.I * (yMinus : ℂ))).im

theorem sumDiffVelXPlus_def (uPlus : ℝ) (w1p w2p w1m w2m z1p z2p z1m z2m : ℂ)
    (xPlus xMinus yPlus yMinus : ℝ) :
    sumDiffVelXPlus J K₁ K₂ uPlus w1p w2p w1m w2m z1p z2p z1m z2m xPlus xMinus yPlus yMinus =
      let hP := oaCouplingHPlus J K₁ K₂; let hM := oaCouplingHMinus J K₁ K₂
      let g := oaCouplingG K₁ K₂
      uPlus + (hP w1p w2p * Complex.exp (-Complex.I * (xPlus : ℂ)) +
        hM w1m w2m * Complex.exp (-Complex.I * (xMinus : ℂ)) +
        g z1p z2p * Complex.exp (-Complex.I * (yPlus : ℂ)) -
        g z1m z2m * Complex.exp (-Complex.I * (yMinus : ℂ))).im := rfl
theorem sumDiffVelXMinus_def (uMinus : ℝ) (w1p w2p w1m w2m z1p z2p z1m z2m : ℂ)
    (xPlus xMinus yPlus yMinus : ℝ) :
    sumDiffVelXMinus J K₁ K₂ uMinus w1p w2p w1m w2m z1p z2p z1m z2m xPlus xMinus yPlus yMinus =
      let hP := oaCouplingHPlus J K₁ K₂; let hM := oaCouplingHMinus J K₁ K₂
      let g := oaCouplingG K₁ K₂
      uMinus + (hM w1p w2p * Complex.exp (-Complex.I * (xPlus : ℂ)) +
        hP w1m w2m * Complex.exp (-Complex.I * (xMinus : ℂ)) -
        g z1p z2p * Complex.exp (-Complex.I * (yPlus : ℂ)) +
        g z1m z2m * Complex.exp (-Complex.I * (yMinus : ℂ))).im := rfl
theorem sumDiffVelYPlus_def (vPlus : ℝ) (w1p w2p w1m w2m z1p z2p z1m z2m : ℂ)
    (xPlus xMinus yPlus yMinus : ℝ) :
    sumDiffVelYPlus J K₁ K₂ vPlus w1p w2p w1m w2m z1p z2p z1m z2m xPlus xMinus yPlus yMinus =
      let hP := oaCouplingHPlus J K₁ K₂; let hM := oaCouplingHMinus J K₁ K₂
      let g := oaCouplingG K₁ K₂
      vPlus + (g w1p w2p * Complex.exp (-Complex.I * (xPlus : ℂ)) -
        g w1m w2m * Complex.exp (-Complex.I * (xMinus : ℂ)) +
        hP z1p z2p * Complex.exp (-Complex.I * (yPlus : ℂ)) +
        hM z1m z2m * Complex.exp (-Complex.I * (yMinus : ℂ))).im := rfl
theorem sumDiffVelYMinus_def (vMinus : ℝ) (w1p w2p w1m w2m z1p z2p z1m z2m : ℂ)
    (xPlus xMinus yPlus yMinus : ℝ) :
    sumDiffVelYMinus J K₁ K₂ vMinus w1p w2p w1m w2m z1p z2p z1m z2m xPlus xMinus yPlus yMinus =
      let hP := oaCouplingHPlus J K₁ K₂; let hM := oaCouplingHMinus J K₁ K₂
      let g := oaCouplingG K₁ K₂
      vMinus + (-g w1p w2p * Complex.exp (-Complex.I * (xPlus : ℂ)) +
        g w1m w2m * Complex.exp (-Complex.I * (xMinus : ℂ)) +
        hM z1p z2p * Complex.exp (-Complex.I * (yPlus : ℂ)) +
        hP z1m z2m * Complex.exp (-Complex.I * (yMinus : ℂ))).im := rfl

end SumDiffDefs

private lemma im_oaCouplingHPlus_mul (J K₁ K₂ : ℝ) (z₁ z₂ e : ℂ) :
    (oaCouplingHPlus J K₁ K₂ z₁ z₂ * e).im =
      ((J + K₁) / 2) * (z₁ * e).im + (K₂ / 2) * (z₂ * star z₁ * e).im := by
  rw [oaCouplingHPlus_def, add_mul, mul_assoc (((J + K₁) / 2 : ℝ) : ℂ),
    mul_assoc ((K₂ / 2 : ℝ) : ℂ), mul_assoc ((K₂ / 2 : ℝ) : ℂ), Complex.add_im,
    Complex.im_ofReal_mul, Complex.im_ofReal_mul]
private lemma im_oaCouplingHMinus_mul (J K₁ K₂ : ℝ) (z₁ z₂ e : ℂ) :
    (oaCouplingHMinus J K₁ K₂ z₁ z₂ * e).im =
      ((J - K₁) / 2) * (z₁ * e).im - (K₂ / 2) * (z₂ * star z₁ * e).im := by
  rw [oaCouplingHMinus_def, sub_mul, mul_assoc (((J - K₁) / 2 : ℝ) : ℂ),
    mul_assoc ((K₂ / 2 : ℝ) : ℂ), mul_assoc ((K₂ / 2 : ℝ) : ℂ), Complex.sub_im,
    Complex.im_ofReal_mul, Complex.im_ofReal_mul]
private lemma im_oaCouplingG_mul (K₁ K₂ : ℝ) (z₁ z₂ e : ℂ) :
    (oaCouplingG K₁ K₂ z₁ z₂ * e).im =
      (K₁ / 2) * (z₁ * e).im + (K₂ / 2) * (z₂ * star z₁ * e).im := by
  rw [oaCouplingG_def, add_mul, mul_assoc ((K₁ / 2 : ℝ) : ℂ),
    mul_assoc ((K₂ / 2 : ℝ) : ℂ), mul_assoc ((K₂ / 2 : ℝ) : ℂ), Complex.add_im,
    Complex.im_ofReal_mul, Complex.im_ofReal_mul]

section FiniteEnsemble
variable {N : ℕ} (J K₁ K₂ : ℝ)

/-- Exact sum-coordinate velocity identity $\dot{x}_i + \dot{\theta}_i = v_{x_+}$. -/
theorem velX_add_velTheta_eq_sumDiffVelXPlus (u ω x y θ : Fin N → ℝ) (i : Fin N) :
    velX J u x θ i + velTheta K₁ K₂ ω x y θ i =
      sumDiffVelXPlus J K₁ K₂ (u i + ω i) (rainbowWPlus N 1 x θ) (rainbowWPlus N 2 x θ)
        (rainbowWMinus N 1 x θ) (rainbowWMinus N 2 x θ) (rainbowZPlus N 1 y θ)
        (rainbowZPlus N 2 y θ) (rainbowZMinus N 1 y θ) (rainbowZMinus N 2 y θ)
        (x i + θ i) (x i - θ i) (y i + θ i) (y i - θ i) := by
  rw [velX_eq_rainbowOrderParam, velTheta_eq_rainbowOrderParam, sumDiffVelXPlus_def]
  simp only [Complex.sub_im, Complex.add_im, im_oaCouplingHPlus_mul, im_oaCouplingHMinus_mul,
    im_oaCouplingG_mul]; ring
/-- Exact difference-coordinate velocity identity $\dot{x}_i - \dot{\theta}_i = v_{x_-}$. -/
theorem velX_sub_velTheta_eq_sumDiffVelXMinus (u ω x y θ : Fin N → ℝ) (i : Fin N) :
    velX J u x θ i - velTheta K₁ K₂ ω x y θ i =
      sumDiffVelXMinus J K₁ K₂ (u i - ω i) (rainbowWPlus N 1 x θ) (rainbowWPlus N 2 x θ)
        (rainbowWMinus N 1 x θ) (rainbowWMinus N 2 x θ) (rainbowZPlus N 1 y θ)
        (rainbowZPlus N 2 y θ) (rainbowZMinus N 1 y θ) (rainbowZMinus N 2 y θ)
        (x i + θ i) (x i - θ i) (y i + θ i) (y i - θ i) := by
  rw [velX_eq_rainbowOrderParam, velTheta_eq_rainbowOrderParam, sumDiffVelXMinus_def]
  simp only [Complex.sub_im, Complex.add_im, im_oaCouplingHPlus_mul, im_oaCouplingHMinus_mul,
    im_oaCouplingG_mul]; ring
/-- Exact sum-coordinate velocity identity $\dot{y}_i + \dot{\theta}_i = v_{y_+}$. -/
theorem velY_add_velTheta_eq_sumDiffVelYPlus (v ω x y θ : Fin N → ℝ) (i : Fin N) :
    velY J v y θ i + velTheta K₁ K₂ ω x y θ i =
      sumDiffVelYPlus J K₁ K₂ (v i + ω i) (rainbowWPlus N 1 x θ) (rainbowWPlus N 2 x θ)
        (rainbowWMinus N 1 x θ) (rainbowWMinus N 2 x θ) (rainbowZPlus N 1 y θ)
        (rainbowZPlus N 2 y θ) (rainbowZMinus N 1 y θ) (rainbowZMinus N 2 y θ)
        (x i + θ i) (x i - θ i) (y i + θ i) (y i - θ i) := by
  rw [velY_eq_rainbowOrderParam, velTheta_eq_rainbowOrderParam, sumDiffVelYPlus_def]
  simp only [Complex.sub_im, Complex.add_im, im_oaCouplingHPlus_mul, im_oaCouplingHMinus_mul,
    im_oaCouplingG_mul]; ring
/-- Exact difference-coordinate velocity identity $\dot{y}_i - \dot{\theta}_i = v_{y_-}$. -/
theorem velY_sub_velTheta_eq_sumDiffVelYMinus (v ω x y θ : Fin N → ℝ) (i : Fin N) :
    velY J v y θ i - velTheta K₁ K₂ ω x y θ i =
      sumDiffVelYMinus J K₁ K₂ (v i - ω i) (rainbowWPlus N 1 x θ) (rainbowWPlus N 2 x θ)
        (rainbowWMinus N 1 x θ) (rainbowWMinus N 2 x θ) (rainbowZPlus N 1 y θ)
        (rainbowZPlus N 2 y θ) (rainbowZMinus N 1 y θ) (rainbowZMinus N 2 y θ)
        (x i + θ i) (x i - θ i) (y i + θ i) (y i - θ i) := by
  rw [velY_eq_rainbowOrderParam, velTheta_eq_rainbowOrderParam, sumDiffVelYMinus_def]
  dsimp only
  rw [neg_mul (oaCouplingG K₁ K₂ (rainbowWPlus N 1 x θ) (rainbowWPlus N 2 x θ))]
  simp only [Complex.neg_im, Complex.add_im, im_oaCouplingHPlus_mul, im_oaCouplingHMinus_mul,
    im_oaCouplingG_mul]; ring

/-- Inverse coordinate transformation recovering `velX` as $(v_{x_+} + v_{x_-}) / 2$. -/
theorem velX_eq_half_sumDiffVel (u ω x y θ : Fin N → ℝ) (i : Fin N) : velX J u x θ i =
    (sumDiffVelXPlus J K₁ K₂ (u i + ω i) (rainbowWPlus N 1 x θ) (rainbowWPlus N 2 x θ)
        (rainbowWMinus N 1 x θ) (rainbowWMinus N 2 x θ) (rainbowZPlus N 1 y θ)
        (rainbowZPlus N 2 y θ) (rainbowZMinus N 1 y θ) (rainbowZMinus N 2 y θ)
        (x i + θ i) (x i - θ i) (y i + θ i) (y i - θ i) +
      sumDiffVelXMinus J K₁ K₂ (u i - ω i) (rainbowWPlus N 1 x θ) (rainbowWPlus N 2 x θ)
        (rainbowWMinus N 1 x θ) (rainbowWMinus N 2 x θ) (rainbowZPlus N 1 y θ)
        (rainbowZPlus N 2 y θ) (rainbowZMinus N 1 y θ) (rainbowZMinus N 2 y θ)
        (x i + θ i) (x i - θ i) (y i + θ i) (y i - θ i)) / 2 := by
  rw [← velX_add_velTheta_eq_sumDiffVelXPlus, ← velX_sub_velTheta_eq_sumDiffVelXMinus]; ring
/-- Inverse coordinate transformation recovering `velY` as $(v_{y_+} + v_{y_-}) / 2$. -/
theorem velY_eq_half_sumDiffVel (v ω x y θ : Fin N → ℝ) (i : Fin N) : velY J v y θ i =
    (sumDiffVelYPlus J K₁ K₂ (v i + ω i) (rainbowWPlus N 1 x θ) (rainbowWPlus N 2 x θ)
        (rainbowWMinus N 1 x θ) (rainbowWMinus N 2 x θ) (rainbowZPlus N 1 y θ)
        (rainbowZPlus N 2 y θ) (rainbowZMinus N 1 y θ) (rainbowZMinus N 2 y θ)
        (x i + θ i) (x i - θ i) (y i + θ i) (y i - θ i) +
      sumDiffVelYMinus J K₁ K₂ (v i - ω i) (rainbowWPlus N 1 x θ) (rainbowWPlus N 2 x θ)
        (rainbowWMinus N 1 x θ) (rainbowWMinus N 2 x θ) (rainbowZPlus N 1 y θ)
        (rainbowZPlus N 2 y θ) (rainbowZMinus N 1 y θ) (rainbowZMinus N 2 y θ)
        (x i + θ i) (x i - θ i) (y i + θ i) (y i - θ i)) / 2 := by
  rw [← velY_add_velTheta_eq_sumDiffVelYPlus, ← velY_sub_velTheta_eq_sumDiffVelYMinus]; ring
/-- Inverse coordinate transformation recovering `velTheta` as $(v_{x_+} - v_{x_-}) / 2$. -/
theorem velTheta_eq_half_sub_sumDiffVelX (u ω x y θ : Fin N → ℝ) (i : Fin N) :
    velTheta K₁ K₂ ω x y θ i = (sumDiffVelXPlus J K₁ K₂ (u i + ω i) (rainbowWPlus N 1 x θ)
        (rainbowWPlus N 2 x θ) (rainbowWMinus N 1 x θ) (rainbowWMinus N 2 x θ)
        (rainbowZPlus N 1 y θ) (rainbowZPlus N 2 y θ) (rainbowZMinus N 1 y θ)
        (rainbowZMinus N 2 y θ) (x i + θ i) (x i - θ i) (y i + θ i) (y i - θ i) -
      sumDiffVelXMinus J K₁ K₂ (u i - ω i) (rainbowWPlus N 1 x θ) (rainbowWPlus N 2 x θ)
        (rainbowWMinus N 1 x θ) (rainbowWMinus N 2 x θ) (rainbowZPlus N 1 y θ)
        (rainbowZPlus N 2 y θ) (rainbowZMinus N 1 y θ) (rainbowZMinus N 2 y θ)
        (x i + θ i) (x i - θ i) (y i + θ i) (y i - θ i)) / 2 := by
  rw [← velX_add_velTheta_eq_sumDiffVelXPlus, ← velX_sub_velTheta_eq_sumDiffVelXMinus]; ring

end FiniteEnsemble
end SumDifference

/-! ### 2. Product-of-Poisson-Kernels OA Ansatz and Integral Reductions -/

section PoissonAnsatz

/-- Single-angle $2\pi$-periodic Ott–Antonsen Poisson kernel factor
$P(\alpha, \varphi) = (1 - \|\alpha\|^2) / \|e^{i\varphi} - \overline{\alpha}\|^2$. -/
noncomputable def oaPoissonFactor (α : ℂ) (φ : ℝ) : ℝ :=
  poissonKernel 0 (star α) (Complex.exp (Complex.I * (φ : ℂ)))

theorem oaPoissonFactor_def (α : ℂ) (φ : ℝ) : oaPoissonFactor α φ =
    poissonKernel 0 (star α) (Complex.exp (Complex.I * (φ : ℂ))) := rfl
@[simp] theorem oaPoissonFactor_zero (φ : ℝ) : oaPoissonFactor 0 φ = 1 := by
  simp [oaPoissonFactor_def, poissonKernel_def, mul_comm Complex.I]

/-- Exact Fourier series $1 + \sum_{n=1}^\infty (\alpha^n e^{i n \varphi} +
\overline{\alpha}^n e^{-i n \varphi}) = P(\alpha, \varphi)$ for $\|\alpha\| < 1$. -/
theorem hasSum_oaPoissonFactor {α : ℂ} (hα : ‖α‖ < 1) (φ : ℝ) :
    HasSum (fun n : ℕ ↦ α ^ (n + 1) * Complex.exp (Complex.I * (((n + 1 : ℕ) : ℝ) * φ : ℂ)) +
      star α ^ (n + 1) * Complex.exp (-Complex.I * (((n + 1 : ℕ) : ℝ) * φ : ℂ)))
      ((oaPoissonFactor α φ : ℂ) - 1) := by
  set z : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hz : ‖z‖ = 1 := by simp [z, mul_comm Complex.I]
  have hreal := Complex.ofRealCLM.hasSum (TauCeti.hasSum_poissonKernel
    (show ‖star α - 0‖ < ‖z - 0‖ by simpa [hz] using hα))
  rw [← oaPoissonFactor_def, Complex.ofRealCLM_apply, Complex.ofReal_sub,
    Complex.ofReal_one] at hreal
  refine hreal.congr_fun fun n ↦ ?_
  have hpow : ((star α - 0) / (z - 0)) ^ (n + 1) =
      star α ^ (n + 1) * Complex.exp (-Complex.I * (((n + 1 : ℕ) : ℝ) * φ : ℂ)) := by
    rw [sub_zero, sub_zero, div_eq_mul_inv, ← Complex.exp_neg, neg_mul, mul_pow,
      ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  have hconj : star (star α ^ (n + 1) * Complex.exp (-Complex.I * (((n + 1 : ℕ) : ℝ) * φ : ℂ))) =
      α ^ (n + 1) * Complex.exp (Complex.I * (((n + 1 : ℕ) : ℝ) * φ : ℂ)) := by
    rw [star_mul', star_pow, star_star, Complex.star_def, ← Complex.exp_conj]
    simp [Complex.conj_I, Complex.conj_ofReal]
  change (α ^ (n + 1) * Complex.exp (Complex.I * (((n + 1 : ℕ) : ℝ) * φ : ℂ)) +
      star α ^ (n + 1) * Complex.exp (-Complex.I * (((n + 1 : ℕ) : ℝ) * φ : ℂ))) =
    Complex.ofRealCLM (2 * (((star α - 0) / (z - 0)) ^ (n + 1)).re)
  rw [hpow, ← hconj, Complex.star_def, add_comm, Complex.add_conj]; simp

/-- Erratum counterexample refuting summation from $n = 0$: at $\alpha = 0$, the $n = 0$ series
evaluates to $3 \neq 1$, giving phase average $3 \neq 1$ and four-angle product integral $81$. -/
theorem oaPoisson_zero_index_erratum_counterexample (φ : ℝ) :
    let zeroIndexed (ψ : ℝ) : ℂ := 1 + ∑' n : ℕ,
      ((0 : ℂ) ^ n * Complex.exp (Complex.I * ((n : ℝ) * ψ : ℂ)) +
        star (0 : ℂ) ^ n * Complex.exp (-Complex.I * ((n : ℝ) * ψ : ℂ)))
    zeroIndexed φ = 3 ∧ zeroIndexed φ ≠ (oaPoissonFactor 0 φ : ℂ) ∧
      (2 * Real.pi)⁻¹ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (zeroIndexed ψ).re) = 3 ∧
      (16 * Real.pi ^ 4)⁻¹ * (∫ xP in (0 : ℝ)..(2 * Real.pi), ∫ xM in (0 : ℝ)..(2 * Real.pi),
        ∫ yP in (0 : ℝ)..(2 * Real.pi), ∫ yM in (0 : ℝ)..(2 * Real.pi),
          (zeroIndexed xP * zeroIndexed xM * zeroIndexed yP * zeroIndexed yM).re) = 81 := by
  intro zeroIndexed
  have hval : ∀ ψ : ℝ, zeroIndexed ψ = 3 := fun ψ ↦ by
    have hsum : HasSum (fun n : ℕ ↦ (0 : ℂ) ^ n * Complex.exp (Complex.I * ((n : ℝ) * ψ : ℂ)) +
        star (0 : ℂ) ^ n * Complex.exp (-Complex.I * ((n : ℝ) * ψ : ℂ))) 2 :=
      (hasSum_ite_eq (0 : ℕ) (2 : ℂ)).congr_fun fun n ↦ by
        rcases n with _ | n <;> simp [one_add_one_eq_two]
    change 1 + ∑' n : ℕ, ((0 : ℂ) ^ n * Complex.exp (Complex.I * ((n : ℝ) * ψ : ℂ)) +
      star (0 : ℂ) ^ n * Complex.exp (-Complex.I * ((n : ℝ) * ψ : ℂ))) = 3
    rw [hsum.tsum_eq]; norm_num
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨hval φ, by rw [hval φ, oaPoissonFactor_zero]; norm_num, ?_, ?_⟩ <;> simp_rw [hval]
  · simp only [Complex.re_ofNat, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hpi]
  · simp only [(by norm_num : ((3 : ℂ) * 3 * 3 * 3).re = 81), intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]; field_simp [hpi]; ring

/-- General harmonic moment identity $(2\pi)^{-1} \int_0^{2\pi} P(\alpha, \varphi) e^{i m \varphi}
\, d\varphi = \overline{\alpha}^m$ for $\|\alpha\| < 1$ and $m \in \mathbb{N}$. -/
theorem integral_oaPoissonFactor_mul_exp_nat {α : ℂ} (hα : ‖α‖ < 1) (m : ℕ) :
    (2 * Real.pi)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (oaPoissonFactor α φ : ℂ) * Complex.exp (Complex.I * (((m : ℝ) * φ : ℝ) : ℂ))) =
      star α ^ m := by
  have hw : star α ∈ Metric.ball (0 : ℂ) 1 := by simpa using hα
  have hf : DiffContOnCl ℂ (fun z : ℂ ↦ z ^ m) (Metric.ball 0 1) :=
    (differentiable_id.pow m).diffContOnCl
  have hca' : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (poissonKernel 0 (star α) (circleMap 0 1 φ) : ℂ) * circleMap 0 1 φ ^ m) = star α ^ m := by
    simpa [Real.circleAverage_def, Complex.real_smul] using hf.circleAverage_poissonKernel_smul hw
  refine Eq.trans (congrArg ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ·)
    (intervalIntegral.integral_congr fun φ _ ↦ ?_)) hca'
  have hcm : circleMap 0 1 φ = Complex.exp (Complex.I * (φ : ℂ)) := by
    simp [circleMap, mul_comm Complex.I]
  rw [hcm, ← oaPoissonFactor_def, ← Complex.exp_nat_mul]; congr 2; push_cast; ring

/-- Unit normalization $(2\pi)^{-1} \int_0^{2\pi} P(\alpha, \varphi)\,d\varphi = 1$ for
$\|\alpha\| < 1$. -/
theorem integral_oaPoissonFactor_eq_one {α : ℂ} (hα : ‖α‖ < 1) :
    (2 * Real.pi)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi), oaPoissonFactor α φ) = 1 := by
  have h0 := congrArg Complex.re (integral_oaPoissonFactor_mul_exp_nat hα 0)
  simp only [Nat.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    pow_zero, Complex.one_re] at h0
  rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re] at h0; exact h0
@[simp] theorem phaseAverage_oaPoissonFactor {α : ℂ} (hα : ‖α‖ < 1) :
    phaseAverage (oaPoissonFactor α) = 1 := by
  rw [phaseAverage_def]; exact integral_oaPoissonFactor_eq_one hα

/-- Fundamental harmonic projection $(2\pi)^{-1} \int_0^{2\pi} P(\alpha, \varphi) e^{i\varphi}\,
d\varphi = \overline{\alpha}$ for $\|\alpha\| < 1$. -/
theorem integral_oaPoissonFactor_mul_exp_I {α : ℂ} (hα : ‖α‖ < 1) :
    (2 * Real.pi)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (oaPoissonFactor α φ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) = star α := by
  simpa using integral_oaPoissonFactor_mul_exp_nat hα 1
/-- Second harmonic projection $(2\pi)^{-1} \int_0^{2\pi} P(\alpha, \varphi) e^{2 i \varphi}\,
d\varphi = \overline{\alpha}^2$ for $\|\alpha\| < 1$. -/
theorem integral_oaPoissonFactor_mul_exp_two_I {α : ℂ} (hα : ‖α‖ < 1) :
    (2 * Real.pi)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (oaPoissonFactor α φ : ℂ) * Complex.exp (Complex.I * ((2 : ℝ) * φ : ℂ))) = star α ^ 2 := by
  simpa using integral_oaPoissonFactor_mul_exp_nat hα 2

/-- Four-angle conditional Ott–Antonsen Poisson-kernel product density on $[0, 2\pi]^4$. -/
noncomputable def oaProductDensity (αx βx αy βy : ℂ) (xPlus xMinus yPlus yMinus : ℝ) : ℝ :=
  (16 * Real.pi ^ 4)⁻¹ * oaPoissonFactor αx xPlus * oaPoissonFactor βx xMinus *
    oaPoissonFactor αy yPlus * oaPoissonFactor βy yMinus

theorem oaProductDensity_def (αx βx αy βy : ℂ) (xPlus xMinus yPlus yMinus : ℝ) :
    oaProductDensity αx βx αy βy xPlus xMinus yPlus yMinus =
      (16 * Real.pi ^ 4)⁻¹ * oaPoissonFactor αx xPlus * oaPoissonFactor βx xMinus *
        oaPoissonFactor αy yPlus * oaPoissonFactor βy yMinus := rfl

private lemma integral_oaPoissonFactor_raw {α : ℂ} (hα : ‖α‖ < 1) (m : ℕ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (oaPoissonFactor α φ : ℂ) * Complex.exp (Complex.I * (((m : ℝ) * φ : ℝ) : ℂ))) =
      (2 * Real.pi : ℂ) * star α ^ m := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← integral_oaPoissonFactor_mul_exp_nat hα m]; push_cast; field_simp [h2pi]

section Moments
variable {αx βx αy βy : ℂ} (hαx : ‖αx‖ < 1) (hβx : ‖βx‖ < 1) (hαy : ‖αy‖ < 1) (hβy : ‖βy‖ < 1)
include hαx hβx hαy hβy

/-- General four-angle joint harmonic moment of `oaProductDensity` over $[0, 2\pi]^4$. -/
theorem integral_oaProductDensity_harmonics (n m l p : ℕ) :
    (∫ xP in (0 : ℝ)..(2 * Real.pi), ∫ xM in (0 : ℝ)..(2 * Real.pi),
      ∫ yP in (0 : ℝ)..(2 * Real.pi), ∫ yM in (0 : ℝ)..(2 * Real.pi),
        (oaProductDensity αx βx αy βy xP xM yP yM : ℂ) * Complex.exp (Complex.I *
          ((((n : ℝ) * xP + (m : ℝ) * xM + (l : ℝ) * yP + (p : ℝ) * yM : ℝ)) : ℂ))) =
      star αx ^ n * star βx ^ m * star αy ^ l * star βy ^ p := by
  have hfactor : ∀ xP xM yP yM : ℝ,
      (oaProductDensity αx βx αy βy xP xM yP yM : ℂ) * Complex.exp (Complex.I *
          ((((n : ℝ) * xP + (m : ℝ) * xM + (l : ℝ) * yP + (p : ℝ) * yM : ℝ)) : ℂ)) =
        (((16 * Real.pi ^ 4)⁻¹ : ℝ) : ℂ) *
          ((oaPoissonFactor αx xP : ℂ) * Complex.exp (Complex.I * (((n : ℝ) * xP : ℝ) : ℂ))) *
          ((oaPoissonFactor βx xM : ℂ) * Complex.exp (Complex.I * (((m : ℝ) * xM : ℝ) : ℂ))) *
          ((oaPoissonFactor αy yP : ℂ) * Complex.exp (Complex.I * (((l : ℝ) * yP : ℝ) : ℂ))) *
          ((oaPoissonFactor βy yM : ℂ) * Complex.exp (Complex.I * (((p : ℝ) * yM : ℝ) : ℂ))) := by
    intro xP xM yP yM; rw [oaProductDensity_def]; push_cast
    rw [show Complex.I * ((n : ℂ) * xP + (m : ℂ) * xM + (l : ℂ) * yP + (p : ℂ) * yM) =
        Complex.I * ((n : ℂ) * xP) + Complex.I * ((m : ℂ) * xM) +
          Complex.I * ((l : ℂ) * yP) + Complex.I * ((p : ℂ) * yM) by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_add]; ring
  simp_rw [hfactor, intervalIntegral.integral_const_mul, integral_oaPoissonFactor_raw hβy p]
  simp_rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  rw [integral_oaPoissonFactor_raw hαy l]
  simp_rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  rw [integral_oaPoissonFactor_raw hβx m]
  simp_rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  rw [integral_oaPoissonFactor_raw hαx n]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]; ring

/-- Normalization of the four-angle OA conditional density over $[0, 2\pi]^4$. -/
theorem integral_oaProductDensity_eq_one : (∫ xP in (0 : ℝ)..(2 * Real.pi),
    ∫ xM in (0 : ℝ)..(2 * Real.pi), ∫ yP in (0 : ℝ)..(2 * Real.pi), ∫ yM in (0 : ℝ)..(2 * Real.pi),
      (oaProductDensity αx βx αy βy xP xM yP yM : ℂ)) = 1 := by
  simpa using integral_oaProductDensity_harmonics hαx hβx hαy hβy 0 0 0 0
/-- First $x_+$ rainbow moment of `oaProductDensity` over $[0, 2\pi]^4$. -/
theorem integral_oaProductDensity_exp_xPlus : (∫ xP in (0 : ℝ)..(2 * Real.pi),
    ∫ xM in (0 : ℝ)..(2 * Real.pi), ∫ yP in (0 : ℝ)..(2 * Real.pi), ∫ yM in (0 : ℝ)..(2 * Real.pi),
      (oaProductDensity αx βx αy βy xP xM yP yM : ℂ) * Complex.exp (Complex.I * (xP : ℂ))) =
    star αx := by simpa using integral_oaProductDensity_harmonics hαx hβx hαy hβy 1 0 0 0
/-- First $x_-$ rainbow moment of `oaProductDensity` over $[0, 2\pi]^4$. -/
theorem integral_oaProductDensity_exp_xMinus : (∫ xP in (0 : ℝ)..(2 * Real.pi),
    ∫ xM in (0 : ℝ)..(2 * Real.pi), ∫ yP in (0 : ℝ)..(2 * Real.pi), ∫ yM in (0 : ℝ)..(2 * Real.pi),
      (oaProductDensity αx βx αy βy xP xM yP yM : ℂ) * Complex.exp (Complex.I * (xM : ℂ))) =
    star βx := by simpa using integral_oaProductDensity_harmonics hαx hβx hαy hβy 0 1 0 0
/-- First $y_+$ rainbow moment of `oaProductDensity` over $[0, 2\pi]^4$. -/
theorem integral_oaProductDensity_exp_yPlus : (∫ xP in (0 : ℝ)..(2 * Real.pi),
    ∫ xM in (0 : ℝ)..(2 * Real.pi), ∫ yP in (0 : ℝ)..(2 * Real.pi), ∫ yM in (0 : ℝ)..(2 * Real.pi),
      (oaProductDensity αx βx αy βy xP xM yP yM : ℂ) * Complex.exp (Complex.I * (yP : ℂ))) =
    star αy := by simpa using integral_oaProductDensity_harmonics hαx hβx hαy hβy 0 0 1 0
/-- First $y_-$ rainbow moment of `oaProductDensity` over $[0, 2\pi]^4$. -/
theorem integral_oaProductDensity_exp_yMinus : (∫ xP in (0 : ℝ)..(2 * Real.pi),
    ∫ xM in (0 : ℝ)..(2 * Real.pi), ∫ yP in (0 : ℝ)..(2 * Real.pi), ∫ yM in (0 : ℝ)..(2 * Real.pi),
      (oaProductDensity αx βx αy βy xP xM yP yM : ℂ) * Complex.exp (Complex.I * (yM : ℂ))) =
    star βy := by simpa using integral_oaProductDensity_harmonics hαx hβx hαy hβy 0 0 0 1
/-- Second $x_+$ rainbow moment of `oaProductDensity` over $[0, 2\pi]^4$. -/
theorem integral_oaProductDensity_exp_two_xPlus : (∫ xP in (0 : ℝ)..(2 * Real.pi),
    ∫ xM in (0 : ℝ)..(2 * Real.pi), ∫ yP in (0 : ℝ)..(2 * Real.pi), ∫ yM in (0 : ℝ)..(2 * Real.pi),
      (oaProductDensity αx βx αy βy xP xM yP yM : ℂ) *
        Complex.exp (Complex.I * ((2 : ℝ) * xP : ℂ))) = star αx ^ 2 := by
  simpa using integral_oaProductDensity_harmonics hαx hβx hαy hβy 2 0 0 0
/-- Second $x_-$ rainbow moment of `oaProductDensity` over $[0, 2\pi]^4$. -/
theorem integral_oaProductDensity_exp_two_xMinus : (∫ xP in (0 : ℝ)..(2 * Real.pi),
    ∫ xM in (0 : ℝ)..(2 * Real.pi), ∫ yP in (0 : ℝ)..(2 * Real.pi), ∫ yM in (0 : ℝ)..(2 * Real.pi),
      (oaProductDensity αx βx αy βy xP xM yP yM : ℂ) *
        Complex.exp (Complex.I * ((2 : ℝ) * xM : ℂ))) = star βx ^ 2 := by
  simpa using integral_oaProductDensity_harmonics hαx hβx hαy hβy 0 2 0 0
/-- Second $y_+$ rainbow moment of `oaProductDensity` over $[0, 2\pi]^4$. -/
theorem integral_oaProductDensity_exp_two_yPlus : (∫ xP in (0 : ℝ)..(2 * Real.pi),
    ∫ xM in (0 : ℝ)..(2 * Real.pi), ∫ yP in (0 : ℝ)..(2 * Real.pi), ∫ yM in (0 : ℝ)..(2 * Real.pi),
      (oaProductDensity αx βx αy βy xP xM yP yM : ℂ) *
        Complex.exp (Complex.I * ((2 : ℝ) * yP : ℂ))) = star αy ^ 2 := by
  simpa using integral_oaProductDensity_harmonics hαx hβx hαy hβy 0 0 2 0
/-- Second $y_-$ rainbow moment of `oaProductDensity` over $[0, 2\pi]^4$. -/
theorem integral_oaProductDensity_exp_two_yMinus : (∫ xP in (0 : ℝ)..(2 * Real.pi),
    ∫ xM in (0 : ℝ)..(2 * Real.pi), ∫ yP in (0 : ℝ)..(2 * Real.pi), ∫ yM in (0 : ℝ)..(2 * Real.pi),
      (oaProductDensity αx βx αy βy xP xM yP yM : ℂ) *
        Complex.exp (Complex.I * ((2 : ℝ) * yM : ℂ))) = star βy ^ 2 := by
  simpa using integral_oaProductDensity_harmonics hαx hβx hαy hβy 0 0 0 2

end Moments
end PoissonAnsatz

/-! ### 3. Ott–Antonsen Amplitude Equations and Unit-Torus Submanifold Closure -/

section SubmanifoldClosure

section OAVelocities
variable (J K₁ K₂ : ℝ)
include J K₁ K₂

/-- Ott–Antonsen complex amplitude velocity $\dot{\alpha}_x$ for mode $x_+$. -/
noncomputable def oaVelAlphaX (uPlus : ℝ) (w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy : ℂ) : ℂ :=
  -Complex.I * (uPlus : ℂ) * αx + (1 / 2) * (star (oaCouplingHPlus J K₁ K₂ w1p w2p) -
    oaCouplingHPlus J K₁ K₂ w1p w2p * αx ^ 2) + (αx / 2) * (star (oaCouplingHMinus J K₁ K₂ w1m w2m)
    * star βx - oaCouplingHMinus J K₁ K₂ w1m w2m * βx) + (αx / 2) *
    (star (oaCouplingG K₁ K₂ z1p z2p) * star αy - oaCouplingG K₁ K₂ z1p z2p * αy +
      oaCouplingG K₁ K₂ z1m z2m * βy - star (oaCouplingG K₁ K₂ z1m z2m) * star βy)
/-- Ott–Antonsen complex amplitude velocity $\dot{\beta}_x$ for mode $x_-$. -/
noncomputable def oaVelBetaX (uMinus : ℝ) (w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy : ℂ) : ℂ :=
  -Complex.I * (uMinus : ℂ) * βx + (1 / 2) * (star (oaCouplingHPlus J K₁ K₂ w1m w2m) -
    oaCouplingHPlus J K₁ K₂ w1m w2m * βx ^ 2) + (βx / 2) * (star (oaCouplingHMinus J K₁ K₂ w1p w2p)
    * star αx - oaCouplingHMinus J K₁ K₂ w1p w2p * αx) + (βx / 2) *
    (-star (oaCouplingG K₁ K₂ z1p z2p) * star αy + oaCouplingG K₁ K₂ z1p z2p * αy -
      oaCouplingG K₁ K₂ z1m z2m * βy + star (oaCouplingG K₁ K₂ z1m z2m) * star βy)
/-- Ott–Antonsen complex amplitude velocity $\dot{\alpha}_y$ for mode $y_+$ with drift $v_+$. -/
noncomputable def oaVelAlphaY (vPlus : ℝ) (w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy : ℂ) : ℂ :=
  -Complex.I * (vPlus : ℂ) * αy + (1 / 2) * (star (oaCouplingHPlus J K₁ K₂ z1p z2p) -
    oaCouplingHPlus J K₁ K₂ z1p z2p * αy ^ 2) + (αy / 2) * (star (oaCouplingHMinus J K₁ K₂ z1m z2m)
    * star βy - oaCouplingHMinus J K₁ K₂ z1m z2m * βy) + (αy / 2) *
    (star (oaCouplingG K₁ K₂ w1p w2p) * star αx - oaCouplingG K₁ K₂ w1p w2p * αx +
      oaCouplingG K₁ K₂ w1m w2m * βx - star (oaCouplingG K₁ K₂ w1m w2m) * star βx)
/-- Ott–Antonsen complex amplitude velocity $\dot{\beta}_y$ for mode $y_-$ with drift $v_-$. -/
noncomputable def oaVelBetaY (vMinus : ℝ) (w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy : ℂ) : ℂ :=
  -Complex.I * (vMinus : ℂ) * βy + (1 / 2) * (star (oaCouplingHPlus J K₁ K₂ z1m z2m) -
    oaCouplingHPlus J K₁ K₂ z1m z2m * βy ^ 2) + (βy / 2) * (star (oaCouplingHMinus J K₁ K₂ z1p z2p)
    * star αy - oaCouplingHMinus J K₁ K₂ z1p z2p * αy) + (βy / 2) *
    (-star (oaCouplingG K₁ K₂ w1p w2p) * star αx + oaCouplingG K₁ K₂ w1p w2p * αx -
      oaCouplingG K₁ K₂ w1m w2m * βx + star (oaCouplingG K₁ K₂ w1m w2m) * star βx)

theorem oaVelAlphaX_def (uPlus : ℝ) (w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy : ℂ) :
    oaVelAlphaX J K₁ K₂ uPlus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy =
      -Complex.I * (uPlus : ℂ) * αx + (1 / 2) * (star (oaCouplingHPlus J K₁ K₂ w1p w2p) -
        oaCouplingHPlus J K₁ K₂ w1p w2p * αx ^ 2) + (αx / 2) *
        (star (oaCouplingHMinus J K₁ K₂ w1m w2m) * star βx -
          oaCouplingHMinus J K₁ K₂ w1m w2m * βx) + (αx / 2) *
        (star (oaCouplingG K₁ K₂ z1p z2p) * star αy - oaCouplingG K₁ K₂ z1p z2p * αy +
          oaCouplingG K₁ K₂ z1m z2m * βy - star (oaCouplingG K₁ K₂ z1m z2m) * star βy) := rfl
theorem oaVelBetaX_def (uMinus : ℝ) (w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy : ℂ) :
    oaVelBetaX J K₁ K₂ uMinus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy =
      -Complex.I * (uMinus : ℂ) * βx + (1 / 2) * (star (oaCouplingHPlus J K₁ K₂ w1m w2m) -
        oaCouplingHPlus J K₁ K₂ w1m w2m * βx ^ 2) + (βx / 2) *
        (star (oaCouplingHMinus J K₁ K₂ w1p w2p) * star αx -
          oaCouplingHMinus J K₁ K₂ w1p w2p * αx) + (βx / 2) *
        (-star (oaCouplingG K₁ K₂ z1p z2p) * star αy + oaCouplingG K₁ K₂ z1p z2p * αy -
          oaCouplingG K₁ K₂ z1m z2m * βy + star (oaCouplingG K₁ K₂ z1m z2m) * star βy) := rfl
theorem oaVelAlphaY_def (vPlus : ℝ) (w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy : ℂ) :
    oaVelAlphaY J K₁ K₂ vPlus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy =
      -Complex.I * (vPlus : ℂ) * αy + (1 / 2) * (star (oaCouplingHPlus J K₁ K₂ z1p z2p) -
        oaCouplingHPlus J K₁ K₂ z1p z2p * αy ^ 2) + (αy / 2) *
        (star (oaCouplingHMinus J K₁ K₂ z1m z2m) * star βy -
          oaCouplingHMinus J K₁ K₂ z1m z2m * βy) + (αy / 2) *
        (star (oaCouplingG K₁ K₂ w1p w2p) * star αx - oaCouplingG K₁ K₂ w1p w2p * αx +
          oaCouplingG K₁ K₂ w1m w2m * βx - star (oaCouplingG K₁ K₂ w1m w2m) * star βx) := rfl
theorem oaVelBetaY_def (vMinus : ℝ) (w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy : ℂ) :
    oaVelBetaY J K₁ K₂ vMinus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy =
      -Complex.I * (vMinus : ℂ) * βy + (1 / 2) * (star (oaCouplingHPlus J K₁ K₂ z1m z2m) -
        oaCouplingHPlus J K₁ K₂ z1m z2m * βy ^ 2) + (βy / 2) *
        (star (oaCouplingHMinus J K₁ K₂ z1p z2p) * star αy -
          oaCouplingHMinus J K₁ K₂ z1p z2p * αy) + (βy / 2) *
        (-star (oaCouplingG K₁ K₂ w1p w2p) * star αx + oaCouplingG K₁ K₂ w1p w2p * αx -
          oaCouplingG K₁ K₂ w1m w2m * βx + star (oaCouplingG K₁ K₂ w1m w2m) * star βx) := rfl

@[simp] theorem oaVelAlphaX_zero_orderParams (uPlus : ℝ) (w2p w2m z2p z2m αx βx αy βy : ℂ) :
    oaVelAlphaX J K₁ K₂ uPlus 0 w2p 0 w2m 0 z2p 0 z2m αx βx αy βy = -Complex.I * (uPlus : ℂ) * αx :=
  by simp [oaVelAlphaX_def]
@[simp] theorem oaVelBetaX_zero_orderParams (uMinus : ℝ) (w2p w2m z2p z2m αx βx αy βy : ℂ) :
    oaVelBetaX J K₁ K₂ uMinus 0 w2p 0 w2m 0 z2p 0 z2m αx βx αy βy =
      -Complex.I * (uMinus : ℂ) * βx := by simp [oaVelBetaX_def]
@[simp] theorem oaVelAlphaY_zero_orderParams (vPlus : ℝ) (w2p w2m z2p z2m αx βx αy βy : ℂ) :
    oaVelAlphaY J K₁ K₂ vPlus 0 w2p 0 w2m 0 z2p 0 z2m αx βx αy βy = -Complex.I * (vPlus : ℂ) * αy :=
  by simp [oaVelAlphaY_def]
@[simp] theorem oaVelBetaY_zero_orderParams (vMinus : ℝ) (w2p w2m z2p z2m αx βx αy βy : ℂ) :
    oaVelBetaY J K₁ K₂ vMinus 0 w2p 0 w2m 0 z2p 0 z2m αx βx αy βy =
      -Complex.I * (vMinus : ℂ) * βy := by simp [oaVelBetaY_def]

/-- Simultaneous fixed-point predicate $\dot{\alpha}_x = \dot{\beta}_x = \dot{\alpha}_y =
\dot{\beta}_y = 0$ for the four Ott–Antonsen amplitudes. -/
def IsOAFixedPoint (uPlus uMinus vPlus vMinus : ℝ)
    (w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy : ℂ) : Prop :=
  oaVelAlphaX J K₁ K₂ uPlus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy = 0 ∧
    oaVelBetaX J K₁ K₂ uMinus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy = 0 ∧
    oaVelAlphaY J K₁ K₂ vPlus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy = 0 ∧
    oaVelBetaY J K₁ K₂ vMinus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy = 0
@[simp, grind =] theorem isOAFixedPoint_iff (uPlus uMinus vPlus vMinus : ℝ)
    (w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy : ℂ) :
    IsOAFixedPoint J K₁ K₂ uPlus uMinus vPlus vMinus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy ↔
      oaVelAlphaX J K₁ K₂ uPlus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy = 0 ∧
      oaVelBetaX J K₁ K₂ uMinus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy = 0 ∧
      oaVelAlphaY J K₁ K₂ vPlus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy = 0 ∧
      oaVelBetaY J K₁ K₂ vMinus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy = 0 := Iff.rfl

/-- Time-dependent trajectory predicate for the four Ott–Antonsen complex mode equations. -/
def IsOASolution (uPlus uMinus vPlus vMinus : ℝ)
    (w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy : ℝ → ℂ) : Prop := ∀ t : ℝ,
  HasDerivAt αx (oaVelAlphaX J K₁ K₂ uPlus (w1p t) (w2p t) (w1m t) (w2m t) (z1p t) (z2p t)
    (z1m t) (z2m t) (αx t) (βx t) (αy t) (βy t)) t ∧
  HasDerivAt βx (oaVelBetaX J K₁ K₂ uMinus (w1p t) (w2p t) (w1m t) (w2m t) (z1p t) (z2p t)
    (z1m t) (z2m t) (αx t) (βx t) (αy t) (βy t)) t ∧
  HasDerivAt αy (oaVelAlphaY J K₁ K₂ vPlus (w1p t) (w2p t) (w1m t) (w2m t) (z1p t) (z2p t)
    (z1m t) (z2m t) (αx t) (βx t) (αy t) (βy t)) t ∧
  HasDerivAt βy (oaVelBetaY J K₁ K₂ vMinus (w1p t) (w2p t) (w1m t) (w2m t) (z1p t) (z2p t)
    (z1m t) (z2m t) (αx t) (βx t) (αy t) (βy t)) t
@[simp, grind =] theorem isOASolution_iff (uPlus uMinus vPlus vMinus : ℝ)
    (w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy : ℝ → ℂ) :
    IsOASolution J K₁ K₂ uPlus uMinus vPlus vMinus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy ↔
      ∀ t : ℝ,
        HasDerivAt αx (oaVelAlphaX J K₁ K₂ uPlus (w1p t) (w2p t) (w1m t) (w2m t) (z1p t) (z2p t)
          (z1m t) (z2m t) (αx t) (βx t) (αy t) (βy t)) t ∧
        HasDerivAt βx (oaVelBetaX J K₁ K₂ uMinus (w1p t) (w2p t) (w1m t) (w2m t) (z1p t) (z2p t)
          (z1m t) (z2m t) (αx t) (βx t) (αy t) (βy t)) t ∧
        HasDerivAt αy (oaVelAlphaY J K₁ K₂ vPlus (w1p t) (w2p t) (w1m t) (w2m t) (z1p t) (z2p t)
          (z1m t) (z2m t) (αx t) (βx t) (αy t) (βy t)) t ∧
        HasDerivAt βy (oaVelBetaY J K₁ K₂ vMinus (w1p t) (w2p t) (w1m t) (w2m t) (z1p t) (z2p t)
          (z1m t) (z2m t) (αx t) (βx t) (αy t) (βy t)) t := Iff.rfl

end OAVelocities

/-- Every Ott–Antonsen fixed point defines a stationary trajectory solution under constant order
parameters. -/
theorem IsOAFixedPoint.isOASolution_const {J K₁ K₂ uPlus uMinus vPlus vMinus : ℝ}
    {w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy : ℂ}
    (h : IsOAFixedPoint J K₁ K₂ uPlus uMinus vPlus vMinus w1p w2p w1m w2m z1p z2p z1m z2m
      αx βx αy βy) :
    IsOASolution J K₁ K₂ uPlus uMinus vPlus vMinus (fun _ ↦ w1p) (fun _ ↦ w2p) (fun _ ↦ w1m)
      (fun _ ↦ w2m) (fun _ ↦ z1p) (fun _ ↦ z2p) (fun _ ↦ z1m) (fun _ ↦ z2m)
      (fun _ ↦ αx) (fun _ ↦ βx) (fun _ ↦ αy) (fun _ ↦ βy) := fun _ ↦ by
  rcases h with ⟨h1, h2, h3, h4⟩
  exact ⟨by simp [h1, hasDerivAt_const], by simp [h2, hasDerivAt_const],
    by simp [h3, hasDerivAt_const], by simp [h4, hasDerivAt_const]⟩

/-- Positive and negative witnesses showing `IsOAFixedPoint` is nontrivial on $\mathbb{C}^4$. -/
theorem exists_isOAFixedPoint_and_not_isOAFixedPoint :
    (∃ αx : ℂ, IsOAFixedPoint 0 0 0 1 1 1 1 0 0 0 0 0 0 0 0 αx 0 0 0) ∧
    (∃ αx : ℂ, ¬ IsOAFixedPoint 0 0 0 1 1 1 1 0 0 0 0 0 0 0 0 αx 0 0 0) :=
  ⟨⟨0, by simp⟩, ⟨1, by simp [Complex.I_ne_zero]⟩⟩
/-- Positive and negative witnesses showing `IsOASolution` is nontrivial on $(\mathbb{R} \to
\mathbb{C})^4$. -/
theorem exists_isOASolution_and_not_isOASolution :
    (∃ αx : ℝ → ℂ, IsOASolution 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 αx 0 0 0) ∧
    (∃ αx : ℝ → ℂ, ¬ IsOASolution 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 αx 0 0 0) := by
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ by simp [hasDerivAt_const]⟩, ⟨fun _ ↦ 1, fun h ↦ ?_⟩⟩
  have h0 := (h 0).1
  simp only [Pi.zero_apply, oaVelAlphaX_zero_orderParams, Complex.ofReal_one, mul_one] at h0
  exact Complex.I_ne_zero (neg_eq_zero.mp ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).unique h0).symm)

/-- Signed single-angle Fourier coefficient $f(\alpha, k)$ of `oaPoissonFactor α`: $\alpha^k$ for
$k \ge 0$ and $\overline{\alpha}^{-k}$ for $k < 0$. -/
noncomputable def oaFourierCoeff (α : ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k then α ^ k.toNat else star α ^ (-k).toNat

theorem oaFourierCoeff_def (α : ℂ) (k : ℤ) : oaFourierCoeff α k =
    if 0 ≤ k then α ^ k.toNat else star α ^ (-k).toNat := rfl
@[simp] theorem oaFourierCoeff_natCast (α : ℂ) (n : ℕ) : oaFourierCoeff α (n : ℤ) = α ^ n := by
  simp [oaFourierCoeff_def]
@[simp] theorem oaFourierCoeff_zero (α : ℂ) : oaFourierCoeff α 0 = 1 := by simp [oaFourierCoeff_def]
@[simp] theorem oaFourierCoeff_one (α : ℂ) : oaFourierCoeff α 1 = α := by simp [oaFourierCoeff_def]
@[simp] theorem oaFourierCoeff_two (α : ℂ) : oaFourierCoeff α 2 = α ^ 2 := by
  simp [oaFourierCoeff_def]
@[simp] theorem oaFourierCoeff_neg_one (α : ℂ) : oaFourierCoeff α (-1) = star α := by
  simp [oaFourierCoeff_def]
@[simp] theorem oaFourierCoeff_natCast_add_one (α : ℂ) (n : ℕ) :
    oaFourierCoeff α ((n : ℤ) + 1) = α ^ n * α := by
  rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, oaFourierCoeff_natCast, pow_succ]
theorem oaFourierCoeff_natCast_sub_one_of_norm_eq_one {α : ℂ} (hα : ‖α‖ = 1) (n : ℕ) :
    oaFourierCoeff α ((n : ℤ) - 1) = α ^ n * star α := by
  rcases n with _ | n
  · simp
  · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, oaFourierCoeff_natCast, pow_succ,
      mul_assoc, Complex.star_def, Complex.mul_conj', hα, Complex.ofReal_one, one_pow, mul_one]

/-- Four-angle Fourier coefficient $c(k_1, k_2, k_3, k_4) = f(\alpha_x, k_1) f(\beta_x, k_2)
f(\alpha_y, k_3) f(\beta_y, k_4)$ of the product-of-Poisson-kernels ansatz. -/
noncomputable def oaProductFourierCoeff (αx βx αy βy : ℂ) (k₁ k₂ k₃ k₄ : ℤ) : ℂ :=
  oaFourierCoeff αx k₁ * oaFourierCoeff βx k₂ * oaFourierCoeff αy k₃ * oaFourierCoeff βy k₄

theorem oaProductFourierCoeff_def (αx βx αy βy : ℂ) (k₁ k₂ k₃ k₄ : ℤ) :
    oaProductFourierCoeff αx βx αy βy k₁ k₂ k₃ k₄ = oaFourierCoeff αx k₁ * oaFourierCoeff βx k₂ *
      oaFourierCoeff αy k₃ * oaFourierCoeff βy k₄ := rfl
@[simp] theorem oaProductFourierCoeff_natCast (αx βx αy βy : ℂ) (n m l p : ℕ) :
    oaProductFourierCoeff αx βx αy βy n m l p = αx ^ n * βx ^ m * αy ^ l * βy ^ p := by
  simp [oaProductFourierCoeff_def]

section Residual
variable (J K₁ K₂ uPlus uMinus vPlus vMinus : ℝ) (w1p w2p w1m w2m z1p z2p z1m z2m : ℂ)

/-- Formal $(n, m, l, p)$ Fourier coefficient residual of $\partial_t \rho + \nabla \cdot (v \rho)
= 0$ for the Poisson-kernel product ansatz under candidate mode velocities `(dαx, dβx, dαy, dβy)`.
-/
noncomputable def continuityFourierResidual (αx βx αy βy dαx dβx dαy dβy : ℂ) (n m l p : ℕ) : ℂ :=
  let c := oaProductFourierCoeff αx βx αy βy; let i := Complex.I
  let hP := oaCouplingHPlus J K₁ K₂; let hM := oaCouplingHMinus J K₁ K₂; let g := oaCouplingG K₁ K₂
  let dx (A : ℂ) := A * c ((n : ℤ) + 1) m l p - star A * c ((n : ℤ) - 1) m l p
  let dm (A : ℂ) := A * c n ((m : ℤ) + 1) l p - star A * c n ((m : ℤ) - 1) l p
  let dl (A : ℂ) := A * c n m ((l : ℤ) + 1) p - star A * c n m ((l : ℤ) - 1) p
  let dp (A : ℂ) := A * c n m l ((p : ℤ) + 1) - star A * c n m l ((p : ℤ) - 1)
  (((n : ℂ) * αx ^ (n - 1) * dαx) * βx ^ m * αy ^ l * βy ^ p +
      αx ^ n * ((m : ℂ) * βx ^ (m - 1) * dβx) * αy ^ l * βy ^ p +
      αx ^ n * βx ^ m * ((l : ℂ) * αy ^ (l - 1) * dαy) * βy ^ p +
      αx ^ n * βx ^ m * αy ^ l * ((p : ℂ) * βy ^ (p - 1) * dβy)) +
    (i * n * uPlus * c n m l p + ((n : ℂ) / 2) *
      (dx (hP w1p w2p) + dm (hM w1m w2m) + dl (g z1p z2p) - dp (g z1m z2m))) +
    (i * m * uMinus * c n m l p + ((m : ℂ) / 2) *
      (dx (hM w1p w2p) + dm (hP w1m w2m) - dl (g z1p z2p) + dp (g z1m z2m))) +
    (i * l * vPlus * c n m l p + ((l : ℂ) / 2) *
      (dx (g w1p w2p) - dm (g w1m w2m) + dl (hP z1p z2p) + dp (hM z1m z2m))) +
    (i * p * vMinus * c n m l p + ((p : ℂ) / 2) *
      (-dx (g w1p w2p) + dm (g w1m w2m) + dl (hM z1p z2p) + dp (hP z1m z2m)))

theorem continuityFourierResidual_def (αx βx αy βy dαx dβx dαy dβy : ℂ) (n m l p : ℕ) :
    continuityFourierResidual J K₁ K₂ uPlus uMinus vPlus vMinus w1p w2p w1m w2m z1p z2p z1m z2m
        αx βx αy βy dαx dβx dαy dβy n m l p =
      let c := oaProductFourierCoeff αx βx αy βy; let i := Complex.I
      let hP := oaCouplingHPlus J K₁ K₂; let hM := oaCouplingHMinus J K₁ K₂
      let g := oaCouplingG K₁ K₂
      let dx (A : ℂ) := A * c ((n : ℤ) + 1) m l p - star A * c ((n : ℤ) - 1) m l p
      let dm (A : ℂ) := A * c n ((m : ℤ) + 1) l p - star A * c n ((m : ℤ) - 1) l p
      let dl (A : ℂ) := A * c n m ((l : ℤ) + 1) p - star A * c n m ((l : ℤ) - 1) p
      let dp (A : ℂ) := A * c n m l ((p : ℤ) + 1) - star A * c n m l ((p : ℤ) - 1)
      (((n : ℂ) * αx ^ (n - 1) * dαx) * βx ^ m * αy ^ l * βy ^ p +
          αx ^ n * ((m : ℂ) * βx ^ (m - 1) * dβx) * αy ^ l * βy ^ p +
          αx ^ n * βx ^ m * ((l : ℂ) * αy ^ (l - 1) * dαy) * βy ^ p +
          αx ^ n * βx ^ m * αy ^ l * ((p : ℂ) * βy ^ (p - 1) * dβy)) +
        (i * n * uPlus * c n m l p + ((n : ℂ) / 2) *
          (dx (hP w1p w2p) + dm (hM w1m w2m) + dl (g z1p z2p) - dp (g z1m z2m))) +
        (i * m * uMinus * c n m l p + ((m : ℂ) / 2) *
          (dx (hM w1p w2p) + dm (hP w1m w2m) - dl (g z1p z2p) + dp (g z1m z2m))) +
        (i * l * vPlus * c n m l p + ((l : ℂ) / 2) *
          (dx (g w1p w2p) - dm (g w1m w2m) + dl (hP z1p z2p) + dp (hM z1m z2m))) +
        (i * p * vMinus * c n m l p + ((p : ℂ) / 2) *
          (-dx (g w1p w2p) + dm (g w1m w2m) + dl (hM z1p z2p) + dp (hP z1m z2m))) := rfl

private lemma own_mode_deriv_expand (u : ℝ) (H C₁ C₂ α : ℂ) (k : ℕ) :
    (k : ℂ) * α ^ (k - 1) * (-Complex.I * (u : ℂ) * α + (1 / 2) * (star H - H * α ^ 2) +
      (α / 2) * C₁ + (α / 2) * C₂) = -Complex.I * (k : ℂ) * (u : ℂ) * α ^ k +
      ((k : ℂ) / 2) * (star H * oaFourierCoeff α ((k : ℤ) - 1) -
        H * oaFourierCoeff α ((k : ℤ) + 1) + α ^ k * (C₁ + C₂)) := by
  rcases k with _ | k
  · simp
  · simp only [oaFourierCoeff_natCast_add_one,
      show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by push_cast; ring, oaFourierCoeff_natCast,
      Nat.add_sub_cancel]; ring

/-- Exact vanishing of the continuity residual on all unmixed $x_+$ harmonics $(n, 0, 0, 0)$. -/
theorem continuityFourierResidual_unmixed_xPlus (αx βx αy βy : ℂ) (n : ℕ) :
    continuityFourierResidual J K₁ K₂ uPlus uMinus vPlus vMinus w1p w2p w1m w2m z1p z2p z1m z2m
      αx βx αy βy (oaVelAlphaX J K₁ K₂ uPlus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy)
      (oaVelBetaX J K₁ K₂ uMinus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy)
      (oaVelAlphaY J K₁ K₂ vPlus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy)
      (oaVelBetaY J K₁ K₂ vMinus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy) n 0 0 0 = 0 := by
  rw [continuityFourierResidual_def, oaVelAlphaX_def, own_mode_deriv_expand]
  simp only [oaProductFourierCoeff_def, Nat.cast_zero, zero_mul, mul_zero, zero_div, pow_zero,
    mul_one, zero_add, zero_sub, oaFourierCoeff_zero, oaFourierCoeff_one, oaFourierCoeff_neg_one,
    oaFourierCoeff_natCast]; ring
/-- Exact vanishing of the continuity residual on all unmixed $x_-$ harmonics $(0, m, 0, 0)$. -/
theorem continuityFourierResidual_unmixed_xMinus (αx βx αy βy : ℂ) (m : ℕ) :
    continuityFourierResidual J K₁ K₂ uPlus uMinus vPlus vMinus w1p w2p w1m w2m z1p z2p z1m z2m
      αx βx αy βy (oaVelAlphaX J K₁ K₂ uPlus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy)
      (oaVelBetaX J K₁ K₂ uMinus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy)
      (oaVelAlphaY J K₁ K₂ vPlus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy)
      (oaVelBetaY J K₁ K₂ vMinus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy) 0 m 0 0 = 0 := by
  rw [continuityFourierResidual_def, oaVelBetaX_def, own_mode_deriv_expand]
  simp only [oaProductFourierCoeff_def, Nat.cast_zero, zero_mul, mul_zero, zero_div, pow_zero,
    one_mul, mul_one, zero_add, zero_sub, oaFourierCoeff_zero, oaFourierCoeff_one,
    oaFourierCoeff_neg_one, oaFourierCoeff_natCast]; ring
/-- Exact vanishing of the continuity residual on all unmixed $y_+$ harmonics $(0, 0, l, 0)$. -/
theorem continuityFourierResidual_unmixed_yPlus (αx βx αy βy : ℂ) (l : ℕ) :
    continuityFourierResidual J K₁ K₂ uPlus uMinus vPlus vMinus w1p w2p w1m w2m z1p z2p z1m z2m
      αx βx αy βy (oaVelAlphaX J K₁ K₂ uPlus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy)
      (oaVelBetaX J K₁ K₂ uMinus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy)
      (oaVelAlphaY J K₁ K₂ vPlus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy)
      (oaVelBetaY J K₁ K₂ vMinus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy) 0 0 l 0 = 0 := by
  rw [continuityFourierResidual_def, oaVelAlphaY_def, own_mode_deriv_expand]
  simp only [oaProductFourierCoeff_def, Nat.cast_zero, zero_mul, mul_zero, zero_div, pow_zero,
    one_mul, mul_one, zero_add, zero_sub, oaFourierCoeff_zero, oaFourierCoeff_one,
    oaFourierCoeff_neg_one, oaFourierCoeff_natCast]; ring
/-- Exact vanishing of the continuity residual on all unmixed $y_-$ harmonics $(0, 0, 0, p)$. -/
theorem continuityFourierResidual_unmixed_yMinus (αx βx αy βy : ℂ) (p : ℕ) :
    continuityFourierResidual J K₁ K₂ uPlus uMinus vPlus vMinus w1p w2p w1m w2m z1p z2p z1m z2m
      αx βx αy βy (oaVelAlphaX J K₁ K₂ uPlus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy)
      (oaVelBetaX J K₁ K₂ uMinus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy)
      (oaVelAlphaY J K₁ K₂ vPlus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy)
      (oaVelBetaY J K₁ K₂ vMinus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy) 0 0 0 p = 0 := by
  rw [continuityFourierResidual_def, oaVelBetaY_def, own_mode_deriv_expand]
  simp only [oaProductFourierCoeff_def, Nat.cast_zero, zero_mul, mul_zero, zero_div, pow_zero,
    one_mul, zero_add, zero_sub, oaFourierCoeff_zero, oaFourierCoeff_one, oaFourierCoeff_neg_one,
    oaFourierCoeff_natCast]; ring

/-- **Unit-torus submanifold closure theorem**: on $\|\alpha_x\| = \|\beta_x\| = \|\alpha_y\| =
\|\beta_y\| = 1$, every mixed harmonic $(n, m, l, p) \in \mathbb{N}^4$ has zero continuity
residual under the Ott–Antonsen amplitude equations. -/
theorem continuityFourierResidual_eq_zero_of_unit_torus {αx βx αy βy : ℂ}
    (hαx : ‖αx‖ = 1) (hβx : ‖βx‖ = 1) (hαy : ‖αy‖ = 1) (hβy : ‖βy‖ = 1) (n m l p : ℕ) :
    continuityFourierResidual J K₁ K₂ uPlus uMinus vPlus vMinus w1p w2p w1m w2m z1p z2p z1m z2m
      αx βx αy βy (oaVelAlphaX J K₁ K₂ uPlus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy)
      (oaVelBetaX J K₁ K₂ uMinus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy)
      (oaVelAlphaY J K₁ K₂ vPlus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy)
      (oaVelBetaY J K₁ K₂ vMinus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy) n m l p = 0 := by
  rw [continuityFourierResidual_def, oaVelAlphaX_def, own_mode_deriv_expand, oaVelBetaX_def,
    own_mode_deriv_expand, oaVelAlphaY_def, own_mode_deriv_expand, oaVelBetaY_def,
    own_mode_deriv_expand]
  simp only [oaProductFourierCoeff_def, oaFourierCoeff_natCast, oaFourierCoeff_natCast_add_one,
    oaFourierCoeff_natCast_sub_one_of_norm_eq_one hαx,
    oaFourierCoeff_natCast_sub_one_of_norm_eq_one hβx,
    oaFourierCoeff_natCast_sub_one_of_norm_eq_one hαy,
    oaFourierCoeff_natCast_sub_one_of_norm_eq_one hβy]; ring

/-- Exact off-submanifold discrepancy formula for mixed harmonic $(1, 1, 0, 0)$. -/
theorem continuityFourierResidual_one_one_zero_zero (αx βx αy βy : ℂ) :
    continuityFourierResidual J K₁ K₂ uPlus uMinus vPlus vMinus w1p w2p w1m w2m z1p z2p z1m z2m
      αx βx αy βy (oaVelAlphaX J K₁ K₂ uPlus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy)
      (oaVelBetaX J K₁ K₂ uMinus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy)
      (oaVelAlphaY J K₁ K₂ vPlus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy)
      (oaVelBetaY J K₁ K₂ vMinus w1p w2p w1m w2m z1p z2p z1m z2m αx βx αy βy) 1 1 0 0 =
      (1 / 2) * (star (oaCouplingHMinus J K₁ K₂ w1m w2m) * αx * (star βx * βx - 1) +
        star (oaCouplingHMinus J K₁ K₂ w1p w2p) * βx * (star αx * αx - 1)) := by
  simp only [continuityFourierResidual_def, oaProductFourierCoeff_def, Nat.cast_one, Nat.cast_zero,
    Nat.sub_self, pow_zero, pow_one, mul_one, one_mul, zero_mul, mul_zero, zero_div, add_zero,
    zero_add, sub_self, one_add_one_eq_two, oaFourierCoeff_zero, oaFourierCoeff_one,
    oaFourierCoeff_two, zero_sub, oaFourierCoeff_neg_one, oaVelAlphaX_def, oaVelBetaX_def]; ring

end Residual

/-- Erratum counterexample for the $\dot{\alpha}_y$ drift typo: at zero coupling with $\alpha_y = 1$
and $u_+ \neq v_+$, substituting $-i u_+ \alpha_y$ into mode $(0, 0, 1, 0)$ yields $-i(u_+ - v_+)
\neq 0$. -/
theorem oaVelAlphaY_drift_erratum_counterexample {uPlus vPlus : ℝ} (huv : uPlus ≠ vPlus)
    (uMinus vMinus : ℝ) (αx βx βy : ℂ) :
    let res := continuityFourierResidual 0 0 0 uPlus uMinus vPlus vMinus 0 0 0 0 0 0 0 0
      αx βx 1 βy (-Complex.I * (uPlus : ℂ) * αx) (-Complex.I * (uMinus : ℂ) * βx)
      (-Complex.I * (uPlus : ℂ) * 1) (-Complex.I * (vMinus : ℂ) * βy) 0 0 1 0
    res = -Complex.I * ((uPlus - vPlus : ℝ) : ℂ) ∧ res ≠ 0 := by
  intro res
  have hres : res = -Complex.I * ((uPlus - vPlus : ℝ) : ℂ) := by
    simp only [res, continuityFourierResidual_def, oaProductFourierCoeff_def,
      oaCouplingHPlus_zero_couplings, oaCouplingHMinus_zero_couplings, oaCouplingG_zero_couplings,
      star_zero, zero_mul, sub_zero, add_zero, mul_zero, Nat.cast_zero, zero_div, Nat.cast_one,
      Nat.sub_self, pow_zero, pow_one, oaFourierCoeff_zero, oaFourierCoeff_one]
    push_cast; ring
  exact ⟨hres, hres ▸ mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr huv))⟩

/-- Sharpness of unit-torus closure: for mixed harmonic $(1, 1, 0, 0)$ with $W_1^+ = W_2^+ = 0$,
$\alpha_x \neq 0$, and $H_-(W_1^-, W_2^-) \neq 0$, the residual vanishes iff $\|\beta_x\| = 1$. -/
theorem continuityFourierResidual_one_one_zero_zero_eq_zero_iff
    {J K₁ K₂ : ℝ} (uPlus uMinus vPlus vMinus : ℝ) {w1m w2m : ℂ} (z1p z2p z1m z2m : ℂ)
    {αx βx : ℂ} (αy βy : ℂ) (hαx : αx ≠ 0) (hH : oaCouplingHMinus J K₁ K₂ w1m w2m ≠ 0) :
    continuityFourierResidual J K₁ K₂ uPlus uMinus vPlus vMinus 0 0 w1m w2m z1p z2p z1m z2m
      αx βx αy βy (oaVelAlphaX J K₁ K₂ uPlus 0 0 w1m w2m z1p z2p z1m z2m αx βx αy βy)
      (oaVelBetaX J K₁ K₂ uMinus 0 0 w1m w2m z1p z2p z1m z2m αx βx αy βy)
      (oaVelAlphaY J K₁ K₂ vPlus 0 0 w1m w2m z1p z2p z1m z2m αx βx αy βy)
      (oaVelBetaY J K₁ K₂ vMinus 0 0 w1m w2m z1p z2p z1m z2m αx βx αy βy) 1 1 0 0 = 0 ↔
      ‖βx‖ = 1 := by
  rw [continuityFourierResidual_one_one_zero_zero, oaCouplingHMinus_zero_left, star_zero, zero_mul,
    zero_mul, add_zero]
  have h12 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hprod : star (oaCouplingHMinus J K₁ K₂ w1m w2m) * αx ≠ 0 :=
    mul_ne_zero (star_ne_zero.mpr hH) hαx
  rw [mul_eq_zero, or_iff_right h12, mul_eq_zero, or_iff_right hprod, Complex.star_def,
    Complex.conj_mul', sub_eq_zero, ← Complex.ofReal_pow, ← Complex.ofReal_one, Complex.ofReal_inj]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg βx], fun h ↦ by rw [h, one_pow]⟩

end SubmanifoldClosure

/-! ### 4. 3D Lorentzian Product Measure and Linear-Combination OA Expectations -/

section Lorentzian3D

/-- Joint three-dimensional centred Lorentzian (Cauchy) product probability measure on $(u, v, w)$
with half-widths $(\Delta_u, \Delta_v, \Delta_w)$. -/
noncomputable def lorentzian3DMeasure (Δu Δv Δw : ℝ≥0) : Measure (ℝ × ℝ × ℝ) :=
  (ProbabilityTheory.cauchyMeasure 0 Δu).prod
    ((ProbabilityTheory.cauchyMeasure 0 Δv).prod (ProbabilityTheory.cauchyMeasure 0 Δw))
/-- Standard unit-width 3D Lorentzian product measure ($\Delta_u = \Delta_v = \Delta_w = 1$). -/
noncomputable def standardLorentzian3DMeasure : Measure (ℝ × ℝ × ℝ) := lorentzian3DMeasure 1 1 1

theorem lorentzian3DMeasure_def (Δu Δv Δw : ℝ≥0) : lorentzian3DMeasure Δu Δv Δw =
    (ProbabilityTheory.cauchyMeasure 0 Δu).prod
      ((ProbabilityTheory.cauchyMeasure 0 Δv).prod (ProbabilityTheory.cauchyMeasure 0 Δw)) := rfl
theorem standardLorentzian3DMeasure_def :
    standardLorentzian3DMeasure = lorentzian3DMeasure 1 1 1 := rfl

/-- `lorentzian3DMeasure` is a probability measure for all nonnegative half-widths. -/
scoped instance instIsProbabilityMeasureLorentzian3DMeasure (Δu Δv Δw : ℝ≥0) :
    IsProbabilityMeasure (lorentzian3DMeasure Δu Δv Δw) := by
  rw [lorentzian3DMeasure_def]; infer_instance
/-- `standardLorentzian3DMeasure` is a probability measure on $\mathbb{R} \times \mathbb{R}
\times \mathbb{R}$. -/
scoped instance instIsProbabilityMeasureStandardLorentzian3DMeasure :
    IsProbabilityMeasure standardLorentzian3DMeasure := by
  rw [standardLorentzian3DMeasure_def]; infer_instance

/-- Exact pushforward law of a linear combination $a u + b v + d w$ under `lorentzian3DMeasure`:
a centred Cauchy distribution with scale $|a|\Delta_u + |b|\Delta_v + |d|\Delta_w$. -/
theorem map_linear_lorentzian3DMeasure (Δu Δv Δw : ℝ≥0) (a b d : ℝ) :
    (lorentzian3DMeasure Δu Δv Δw).map (fun p : ℝ × ℝ × ℝ ↦ a * p.1 + b * p.2.1 + d * p.2.2) =
      ProbabilityTheory.cauchyMeasure 0 (‖a‖₊ * Δu + ‖b‖₊ * Δv + ‖d‖₊ * Δw) := by
  have hcomp : (fun p : ℝ × ℝ × ℝ ↦ a * p.1 + b * p.2.1 + d * p.2.2) =
      (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ Prod.map id (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘
        Prod.map (fun u ↦ 0 + a * u) (Prod.map (fun v ↦ 0 + b * v) (fun w ↦ 0 + d * w)) := by
    funext p; simp [add_assoc]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), lorentzian3DMeasure_def,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_id,
    TauCeti.Probability.cauchyMeasure_map_affine, TauCeti.Probability.cauchyMeasure_map_affine,
    TauCeti.Probability.cauchyMeasure_map_affine]
  simp only [mul_zero, add_zero]
  change ProbabilityTheory.cauchyMeasure 0 (‖a‖₊ * Δu) ∗
    (ProbabilityTheory.cauchyMeasure 0 (‖b‖₊ * Δv) ∗ ProbabilityTheory.cauchyMeasure 0 (‖d‖₊ * Δw))
    = _
  rw [TauCeti.Probability.cauchyMeasure_conv_cauchyMeasure,
    TauCeti.Probability.cauchyMeasure_conv_cauchyMeasure]; simp [add_assoc]

/-- Exact 3D Lorentzian Ott–Antonsen expectation of $\overline{\alpha(a u + b v + d w)}$. -/
theorem integral_star_ottAntonsenRoot_linear_lorentzian3DMeasure (Δu Δv Δw : ℝ≥0) (a b d : ℝ) :
    ∫ p : ℝ × ℝ × ℝ, star (Dynamics.ottAntonsenRoot (a * p.1 + b * p.2.1 + d * p.2.2))
        ∂(lorentzian3DMeasure Δu Δv Δw) =
      (Dynamics.lorentzianOrderMap (|a| * Δu + |b| * Δv + |d| * Δw) : ℂ) := by
  have hmap := MeasureTheory.integral_map (μ := lorentzian3DMeasure Δu Δv Δw)
    (φ := fun p : ℝ × ℝ × ℝ ↦ a * p.1 + b * p.2.1 + d * p.2.2) (by fun_prop)
    ((continuous_star.comp Dynamics.continuous_ottAntonsenRoot).aestronglyMeasurable)
  dsimp only [Function.comp_apply] at hmap
  rw [← hmap, map_linear_lorentzian3DMeasure,
    Dynamics.integral_star_ottAntonsenRoot_cauchyMeasure]; simp [coe_nnNorm, Real.norm_eq_abs]
/-- Unit-width specialization of `integral_star_ottAntonsenRoot_linear_lorentzian3DMeasure`. -/
theorem integral_star_ottAntonsenRoot_linear_standardLorentzian3DMeasure (a b d : ℝ) :
    ∫ p : ℝ × ℝ × ℝ, star (Dynamics.ottAntonsenRoot (a * p.1 + b * p.2.1 + d * p.2.2))
        ∂standardLorentzian3DMeasure = (Dynamics.lorentzianOrderMap (|a| + |b| + |d|) : ℂ) := by
  rw [standardLorentzian3DMeasure_def, integral_star_ottAntonsenRoot_linear_lorentzian3DMeasure]
  simp

/-- Exact 3D Lorentzian oscillatory integral of $e^{i (a u + b v + d w) t}$ giving exponential mode
damping $e^{-(|a|\Delta_u + |b|\Delta_v + |d|\Delta_w) |t|}$. -/
theorem integral_exp_I_linear_lorentzian3DMeasure (Δu Δv Δw : ℝ≥0) (a b d t : ℝ) :
    ∫ p : ℝ × ℝ × ℝ,
        Complex.exp (Complex.I * (((a * p.1 + b * p.2.1 + d * p.2.2) * t : ℝ) : ℂ))
        ∂(lorentzian3DMeasure Δu Δv Δw) =
      (Real.exp (-((|a| * Δu + |b| * Δv + |d| * Δw) * |t|)) : ℂ) := by
  have hmap := MeasureTheory.integral_map (μ := lorentzian3DMeasure Δu Δv Δw)
    (φ := fun p : ℝ × ℝ × ℝ ↦ a * p.1 + b * p.2.1 + d * p.2.2) (by fun_prop)
    ((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * ((x * t : ℝ) : ℂ))).aestronglyMeasurable)
  have hfun : (fun p : ℝ × ℝ × ℝ ↦
      Complex.exp (Complex.I * (((a * p.1 + b * p.2.1 + d * p.2.2) * t : ℝ) : ℂ))) =
    fun p ↦ (fun x : ℝ ↦ Complex.exp (Complex.I * ((x * t : ℝ) : ℂ)))
      (a * p.1 + b * p.2.1 + d * p.2.2) := rfl
  rw [hfun, ← hmap, map_linear_lorentzian3DMeasure]
  set γ : ℝ≥0 := ‖a‖₊ * Δu + ‖b‖₊ * Δv + ‖d‖₊ * Δw
  have hcf := TauCeti.Probability.charFun_cauchyMeasure 0 γ t
  rw [MeasureTheory.charFun_apply_real] at hcf
  have heq : (∫ x : ℝ, Complex.exp (Complex.I * ((x * t : ℝ) : ℂ))
      ∂ProbabilityTheory.cauchyMeasure 0 γ) =
    ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂ProbabilityTheory.cauchyMeasure 0 γ :=
    integral_congr_ae (.of_forall fun x ↦ by
      dsimp only
      rw [show Complex.I * ((x * t : ℝ) : ℂ) = (t : ℂ) * (x : ℂ) * Complex.I by push_cast; ring])
  rw [heq, hcf]; simp [γ, coe_nnNorm, Real.norm_eq_abs]

/-- Unit-width specialization of `integral_exp_I_linear_lorentzian3DMeasure`. -/
theorem integral_exp_I_linear_standardLorentzian3DMeasure (a b d t : ℝ) :
    ∫ p : ℝ × ℝ × ℝ,
        Complex.exp (Complex.I * (((a * p.1 + b * p.2.1 + d * p.2.2) * t : ℝ) : ℂ))
        ∂standardLorentzian3DMeasure = (Real.exp (-((|a| + |b| + |d|) * |t|)) : ℂ) := by
  rw [standardLorentzian3DMeasure_def, integral_exp_I_linear_lorentzian3DMeasure]; simp

end Lorentzian3D

end Papers.arxiv_2504_16599
