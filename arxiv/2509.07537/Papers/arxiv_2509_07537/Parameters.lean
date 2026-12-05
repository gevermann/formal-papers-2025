module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Adrian Pacheco-Pozo,
   Agnieszka Wyłomańska, Krzysztof Burnecki, Diego Krapf, "Two-dimensional fractional Brownian
   motion: Analysis in time and frequency domains", arXiv:2509.07537,
   https://arxiv.org/abs/2509.07537, DOI: https://doi.org/10.1088/1751-8121/ae59d1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Normalization Constants, Cross-Covariance Parameters, and Spectral Matrices for 2D fBm

This module defines the normalization constants, cross-correlation and asymmetry parameters, and
spectral matrices for causal and well-balanced two-dimensional fractional Brownian motion (2D fBm)
under standard Lean axioms.

## Main declarations

* `causalConstSq`, `causalConst`, `wbConstSq`, `wbConst`, `wbConstSqPaper`: normalization
  constants ensuring unit variance at `t = 1`, together with positivity, Gamma-reflection
  identities, and evaluation at `H = 1 / 2`.
* `rho12Causal`, `rho12WB`, `eta12Causal`, `eta12Paper`, `rhoCausalMat`, `rhoWBMat`,
  `etaCausalMat`, `wParam`: covariance correlation and asymmetry parameters and matrices,
  including both `H₁ + H₂ ≠ 1` and the logarithmic `H₁ + H₂ = 1` branch.
* `cCausal`, `cWB`, `cWBPaper`, `b1Coeff`, `b2Coeff`: spectral matrices, Hermitian symmetries,
  conversion coefficients, and the `2 / π` vs `1 / (2π)` discrepancy witness.
-/

public section

namespace Papers.arxiv_2509_07537

open Set

/-! ### Normalization Constants -/

/-- Squared normalization constant `a_H^2` for causal fBm. -/
noncomputable def causalConstSq (H : ℝ) : ℝ :=
  Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H) / (Real.Gamma (H + 1 / 2)) ^ 2

/-- Normalization constant `a_H` for causal fBm. -/
noncomputable def causalConst (H : ℝ) : ℝ :=
  Real.sqrt (causalConstSq H)

/-- Squared normalization constant `a_H^{*2}` for well-balanced fBm. -/
noncomputable def wbConstSq (H : ℝ) : ℝ :=
  Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H) /
    (4 * (Real.Gamma (H + 1 / 2)) ^ 2 * (Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2)

/-- Normalization constant `a_H^*` for well-balanced fBm. -/
noncomputable def wbConst (H : ℝ) : ℝ :=
  Real.sqrt (wbConstSq H)

/-- Alternate rational-Gamma form of `a_H^{*2}` with a removable singularity at `H = 1 / 2`. -/
noncomputable def wbConstSqPaper (H : ℝ) : ℝ :=
  2 * H * (1 - 2 * H) * Real.pi /
    (8 * Real.Gamma (2 - 2 * H) * Real.cos (H * Real.pi) *
      (Real.Gamma (H + 1 / 2)) ^ 2 * (Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2)

theorem causalConstSq_def (H : ℝ) :
    causalConstSq H =
      Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H) / (Real.Gamma (H + 1 / 2)) ^ 2 := by
  rfl

theorem causalConst_def (H : ℝ) : causalConst H = Real.sqrt (causalConstSq H) := by rfl

theorem wbConstSq_def (H : ℝ) :
    wbConstSq H =
      Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H) /
        (4 * (Real.Gamma (H + 1 / 2)) ^ 2 * (Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2) := by
  rfl

theorem wbConst_def (H : ℝ) : wbConst H = Real.sqrt (wbConstSq H) := by rfl

theorem wbConstSqPaper_def (H : ℝ) :
    wbConstSqPaper H =
      2 * H * (1 - 2 * H) * Real.pi /
        (8 * Real.Gamma (2 - 2 * H) * Real.cos (H * Real.pi) *
          (Real.Gamma (H + 1 / 2)) ^ 2 * (Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2) := by
  rfl

theorem cos_half_hurst_pos {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) :
    0 < Real.cos (Real.pi * (H - 1 / 2) / 2) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos, hH.1, hH.2]

private theorem sin_pi_hurst_pos {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) :
    0 < Real.sin (Real.pi * H) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hH.1) (by nlinarith [Real.pi_pos, hH.2])

theorem causalConstSq_pos {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) : 0 < causalConstSq H := by
  rw [causalConstSq_def]
  have hG1 : 0 < Real.Gamma (2 * H + 1) := Real.Gamma_pos_of_pos (by linarith [hH.1])
  have hG2 : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith [hH.1])
  exact div_pos (mul_pos hG1 (sin_pi_hurst_pos hH)) (sq_pos_of_pos hG2)

theorem causalConst_pos {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) : 0 < causalConst H :=
  Real.sqrt_pos.mpr (causalConstSq_pos hH)

theorem causalConst_sq {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) :
    (causalConst H) ^ 2 = causalConstSq H :=
  Real.sq_sqrt (causalConstSq_pos hH).le

theorem wbConstSq_pos {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) : 0 < wbConstSq H := by
  rw [wbConstSq_def]
  have hG1 : 0 < Real.Gamma (2 * H + 1) := Real.Gamma_pos_of_pos (by linarith [hH.1])
  have hG2 : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith [hH.1])
  have hC : 0 < Real.cos (Real.pi * (H - 1 / 2) / 2) := cos_half_hurst_pos hH
  exact div_pos (mul_pos hG1 (sin_pi_hurst_pos hH))
    (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hG2)) (sq_pos_of_pos hC))

theorem wbConst_pos {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) : 0 < wbConst H :=
  Real.sqrt_pos.mpr (wbConstSq_pos hH)

theorem wbConst_sq {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) :
    (wbConst H) ^ 2 = wbConstSq H :=
  Real.sq_sqrt (wbConstSq_pos hH).le

theorem wbConstSq_eq_causalConstSq_div (H : ℝ) :
    wbConstSq H = causalConstSq H / (4 * (Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2) := by
  rw [wbConstSq_def, causalConstSq_def, div_div]
  ring_nf

theorem wbConst_eq_causalConst_div {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) :
    wbConst H = causalConst H / (2 * Real.cos (Real.pi * (H - 1 / 2) / 2)) := by
  have hC : 0 < Real.cos (Real.pi * (H - 1 / 2) / 2) := cos_half_hurst_pos hH
  rw [wbConst_def, wbConstSq_eq_causalConstSq_div, causalConst_def,
    Real.sqrt_div (causalConstSq_pos hH).le]
  have hsq : 4 * (Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2 =
      (2 * Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by linarith)]

theorem causalConstSq_half : causalConstSq (1 / 2) = 1 := by
  rw [causalConstSq_def]
  have h1 : (2 : ℝ) * (1 / 2) + 1 = 2 := by norm_num
  have h2 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have h3 : Real.pi * (1 / 2) = Real.pi / 2 := by ring
  rw [h1, h2, h3, Real.Gamma_two, Real.Gamma_one, Real.sin_pi_div_two]
  norm_num

theorem causalConst_half : causalConst (1 / 2) = 1 := by
  rw [causalConst_def, causalConstSq_half, Real.sqrt_one]

theorem wbConstSq_half : wbConstSq (1 / 2) = 1 / 4 := by
  rw [wbConstSq_eq_causalConstSq_div, causalConstSq_half]
  simp

theorem wbConst_half : wbConst (1 / 2) = 1 / 2 := by
  rw [wbConst_def, wbConstSq_half, Real.sqrt_div (by norm_num), Real.sqrt_one,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem cos_hurst_pi_ne_zero {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) (hhalf : H ≠ 1 / 2) :
    Real.cos (H * Real.pi) ≠ 0 := by
  rcases lt_or_gt_of_ne hhalf with h | h
  · exact (Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [Real.pi_pos, hH.1], by nlinarith [Real.pi_pos]⟩).ne'
  · have hpos : 0 < Real.cos (Real.pi - H * Real.pi) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hH.2], by nlinarith [Real.pi_pos]⟩
    rw [Real.cos_pi_sub] at hpos
    linarith

theorem gamma_reflection_two_hurst {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) (hhalf : H ≠ 1 / 2) :
    Real.Gamma (2 - 2 * H) * Real.Gamma (2 * H + 1) *
        (Real.sin (H * Real.pi) * Real.cos (H * Real.pi)) =
      H * (1 - 2 * H) * Real.pi := by
  have h2H : (2 * H : ℝ) ≠ 0 := by linarith [hH.1]
  have h12H : (1 - 2 * H : ℝ) ≠ 0 := by intro h; apply hhalf; linarith
  have hsinH : Real.sin (H * Real.pi) ≠ 0 := by rw [mul_comm]; exact (sin_pi_hurst_pos hH).ne'
  have hcosH : Real.cos (H * Real.pi) ≠ 0 := cos_hurst_pi_ne_zero hH hhalf
  have hG_rec1 : Real.Gamma (2 * H + 1) = (2 * H) * Real.Gamma (2 * H) :=
    Real.Gamma_add_one h2H
  have hG_rec2 : Real.Gamma (2 - 2 * H) = (1 - 2 * H) * Real.Gamma (1 - 2 * H) := by
    have heq : (2 - 2 * H : ℝ) = (1 - 2 * H) + 1 := by ring
    rw [heq, Real.Gamma_add_one h12H]
  have hrefl : Real.Gamma (2 * H) * Real.Gamma (1 - 2 * H) =
      Real.pi / Real.sin (Real.pi * (2 * H)) :=
    Real.Gamma_mul_Gamma_one_sub (2 * H)
  have hsin_eq :
      Real.sin (Real.pi * (2 * H)) = 2 * Real.sin (H * Real.pi) * Real.cos (H * Real.pi) := by
    have heq : Real.pi * (2 * H) = 2 * (H * Real.pi) := by ring
    rw [heq, Real.sin_two_mul]
  have hsin2 : Real.sin (Real.pi * (2 * H)) ≠ 0 := by
    rw [hsin_eq]; exact mul_ne_zero (mul_ne_zero two_ne_zero hsinH) hcosH
  have hkey :
      Real.Gamma (2 * H) * Real.Gamma (1 - 2 * H) * Real.sin (Real.pi * (2 * H)) = Real.pi := by
    rw [hrefl, div_mul_cancel₀ _ hsin2]
  rw [hG_rec1, hG_rec2]
  calc
    (1 - 2 * H) * Real.Gamma (1 - 2 * H) * (2 * H * Real.Gamma (2 * H)) *
        (Real.sin (H * Real.pi) * Real.cos (H * Real.pi))
      = H * (1 - 2 * H) * (Real.Gamma (2 * H) * Real.Gamma (1 - 2 * H) *
          (2 * Real.sin (H * Real.pi) * Real.cos (H * Real.pi))) := by ring
    _ = H * (1 - 2 * H) * Real.pi := by rw [← hsin_eq, hkey]

/-- Away from `H = 1 / 2`, the closed-form and reflection-form expressions for `a_H^{*2}` agree. -/
theorem wbConstSq_eq_wbConstSqPaper {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) (hH_half : H ≠ 1 / 2) :
    wbConstSq H = wbConstSqPaper H := by
  rw [wbConstSq_def, wbConstSqPaper_def]
  have hG2 : Real.Gamma (2 - 2 * H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hH.2])).ne'
  have hGh : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hH.1])).ne'
  have hC : Real.cos (Real.pi * (H - 1 / 2) / 2) ≠ 0 := (cos_half_hurst_pos hH).ne'
  have hcos : Real.cos (H * Real.pi) ≠ 0 := cos_hurst_pi_ne_zero hH hH_half
  have hden1 : 4 * (Real.Gamma (H + 1 / 2)) ^ 2 * (Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hGh)) (pow_ne_zero 2 hC)
  have hden2 :
      8 * Real.Gamma (2 - 2 * H) * Real.cos (H * Real.pi) *
          (Real.Gamma (H + 1 / 2)) ^ 2 * (Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hG2) hcos)
      (pow_ne_zero 2 hGh)) (pow_ne_zero 2 hC)
  have hrefl := gamma_reflection_two_hurst hH hH_half
  rw [mul_comm Real.pi H, div_eq_div_iff hden1 hden2]
  linear_combination
    8 * (Real.Gamma (H + 1 / 2)) ^ 2 * (Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2 * hrefl

/-- At `H = 1 / 2`, the unsimplified reflection formula totalizes to `0` (`0 / 0`). -/
theorem wbConstSqPaper_half : wbConstSqPaper (1 / 2) = 0 := by
  rw [wbConstSqPaper_def]
  norm_num

/-! ### 2D Covariance Parameters and Spectral Matrices -/

/-- Cross-correlation parameter `ρ_{12}` for causal 2D fBm. -/
noncomputable def rho12Causal (H₁ H₂ ρ : ℝ) : ℝ :=
  ρ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
      Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi)) /
    (Real.Gamma (H₁ + H₂ + 1) * Real.sin ((H₁ + H₂) / 2 * Real.pi)) *
    Real.cos ((H₂ - H₁) * Real.pi / 2)

/-- Cross-correlation parameter `ρ_{12}` for well-balanced 2D fBm. -/
noncomputable def rho12WB (H₁ H₂ ρ : ℝ) : ℝ :=
  ρ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
      Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi)) /
    (Real.Gamma (H₁ + H₂ + 1) * Real.sin ((H₁ + H₂) / 2 * Real.pi))

/-- Asymmetry parameter `η_{12}` for causal 2D fBm, including the logarithmic `H₁ + H₂ = 1`
branch. -/
noncomputable def eta12Causal (H₁ H₂ ρ : ℝ) : ℝ :=
  if H₁ + H₂ ≠ 1 then
    ρ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
        Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi)) /
      (Real.Gamma (H₁ + H₂ + 1) * Real.cos ((H₁ + H₂) / 2 * Real.pi)) *
      Real.sin ((H₁ - H₂) * Real.pi / 2)
  else
    ρ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
        Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi)) /
      (Real.Gamma (H₁ + H₂ + 1) * (Real.pi / 2)) *
      Real.sin ((H₂ - H₁) * Real.pi / 2)

/-- Literal formula for `η_{12}` printed in the paper's main covariance theorem. -/
noncomputable def eta12Paper (H₁ H₂ ρ : ℝ) : ℝ :=
  ρ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
      Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi)) /
    (Real.Gamma (H₁ + H₂ + 1) * Real.cos ((H₁ + H₂) / 2 * Real.pi)) *
    Real.sin ((H₂ - H₁) * Real.pi / 2)

/-- `2 × 2` correlation matrix `(ρ_{jk})` for causal 2D fBm. -/
noncomputable def rhoCausalMat (H₁ H₂ ρ : ℝ) (j k : Fin 2) : ℝ :=
  if j = k then 1 else rho12Causal H₁ H₂ ρ

/-- `2 × 2` correlation matrix `(ρ_{jk})` for well-balanced 2D fBm. -/
noncomputable def rhoWBMat (H₁ H₂ ρ : ℝ) (j k : Fin 2) : ℝ :=
  if j = k then 1 else rho12WB H₁ H₂ ρ

/-- `2 × 2` antisymmetric asymmetry matrix `(η_{jk})` for causal 2D fBm. -/
noncomputable def etaCausalMat (H₁ H₂ ρ : ℝ) (j k : Fin 2) : ℝ :=
  if j = k then 0 else if j = 0 then eta12Causal H₁ H₂ ρ else -eta12Causal H₁ H₂ ρ

/-- Covariance weight function `w_{jk}(u)` switching between power and logarithmic regimes. -/
noncomputable def wParam (ρVal ηVal Hsum u : ℝ) : ℝ :=
  if Hsum ≠ 1 then ρVal - ηVal * Real.sign u
  else ρVal - ηVal * Real.sign u * Real.log |u|

/-- Spectral matrix `C_c` for causal 2D fBm. -/
noncomputable def cCausal (H₁ H₂ σ₁ σ₂ ρ : ℝ) (j k : Fin 2) : ℂ :=
  let Hj : ℝ := if j = 0 then H₁ else H₂
  let Hk : ℝ := if k = 0 then H₁ else H₂
  let σj : ℝ := if j = 0 then σ₁ else σ₂
  let σk : ℝ := if k = 0 then σ₁ else σ₂
  if j = k then
    ((1 / (2 * Real.pi) * σj ^ 2 * (Real.Gamma (Hj + 1 / 2)) ^ 2 * causalConstSq Hj : ℝ) : ℂ)
  else
    ((1 / (2 * Real.pi) * ρ * σj * σk * Real.Gamma (Hj + 1 / 2) * Real.Gamma (Hk + 1 / 2) *
      causalConst Hj * causalConst Hk : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.pi / 2 * (Hj - Hk) : ℝ) : ℂ))

/-- Spectral matrix `C_wb` for well-balanced 2D fBm with the true `2 / π` prefactor. -/
noncomputable def cWB (H₁ H₂ σ₁ σ₂ ρ : ℝ) (j k : Fin 2) : ℂ :=
  let Hj : ℝ := if j = 0 then H₁ else H₂
  let Hk : ℝ := if k = 0 then H₁ else H₂
  let σj : ℝ := if j = 0 then σ₁ else σ₂
  let σk : ℝ := if k = 0 then σ₁ else σ₂
  if j = k then
    ((2 / Real.pi * σj ^ 2 * (Real.cos ((Hj - 1 / 2) * Real.pi / 2)) ^ 2 *
      (Real.Gamma (Hj + 1 / 2)) ^ 2 * wbConstSq Hj : ℝ) : ℂ)
  else
    ((2 / Real.pi * ρ * σj * σk *
      Real.cos ((Hj - 1 / 2) * Real.pi / 2) * Real.cos ((Hk - 1 / 2) * Real.pi / 2) *
      Real.Gamma (Hj + 1 / 2) * Real.Gamma (Hk + 1 / 2) * wbConst Hj * wbConst Hk : ℝ) : ℂ)

/-- Spectral matrix `C_wb` using the `1 / (2π)` off-diagonal prefactor printed in the increments
theorem. -/
noncomputable def cWBPaper (H₁ H₂ σ₁ σ₂ ρ : ℝ) (j k : Fin 2) : ℂ :=
  let Hj : ℝ := if j = 0 then H₁ else H₂
  let Hk : ℝ := if k = 0 then H₁ else H₂
  let σj : ℝ := if j = 0 then σ₁ else σ₂
  let σk : ℝ := if k = 0 then σ₁ else σ₂
  if j = k then
    ((2 / Real.pi * σj ^ 2 * (Real.cos ((Hj - 1 / 2) * Real.pi / 2)) ^ 2 *
      (Real.Gamma (Hj + 1 / 2)) ^ 2 * wbConstSq Hj : ℝ) : ℂ)
  else
    ((1 / (2 * Real.pi) * ρ * σj * σk *
      Real.cos ((Hj - 1 / 2) * Real.pi / 2) * Real.cos ((Hk - 1 / 2) * Real.pi / 2) *
      Real.Gamma (Hj + 1 / 2) * Real.Gamma (Hk + 1 / 2) * wbConst Hj * wbConst Hk : ℝ) : ℂ)

/-- Real spectral-to-covariance conversion factor `b_1(H)`. -/
noncomputable def b1Coeff (H : ℝ) : ℝ :=
  if H ≠ 1 / 2 then Real.Gamma (2 - 2 * H) * Real.cos (H * Real.pi) / (2 * H * (1 - 2 * H))
  else Real.pi / 2

/-- Imaginary spectral-to-covariance conversion factor `b_2(H)`. -/
noncomputable def b2Coeff (H : ℝ) : ℝ :=
  Real.Gamma (2 - 2 * H) * Real.sin (H * Real.pi) / (2 * H * (1 - 2 * H))

theorem rho12Causal_def (H₁ H₂ ρ : ℝ) :
    rho12Causal H₁ H₂ ρ =
      ρ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
          Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi)) /
        (Real.Gamma (H₁ + H₂ + 1) * Real.sin ((H₁ + H₂) / 2 * Real.pi)) *
        Real.cos ((H₂ - H₁) * Real.pi / 2) := by rfl

theorem rho12WB_def (H₁ H₂ ρ : ℝ) :
    rho12WB H₁ H₂ ρ =
      ρ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
          Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi)) /
        (Real.Gamma (H₁ + H₂ + 1) * Real.sin ((H₁ + H₂) / 2 * Real.pi)) := by rfl

theorem eta12Causal_def (H₁ H₂ ρ : ℝ) :
    eta12Causal H₁ H₂ ρ =
      if H₁ + H₂ ≠ 1 then
        ρ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
            Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi)) /
          (Real.Gamma (H₁ + H₂ + 1) * Real.cos ((H₁ + H₂) / 2 * Real.pi)) *
          Real.sin ((H₁ - H₂) * Real.pi / 2)
      else
        ρ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
            Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi)) /
          (Real.Gamma (H₁ + H₂ + 1) * (Real.pi / 2)) *
          Real.sin ((H₂ - H₁) * Real.pi / 2) := by rfl

theorem eta12Paper_def (H₁ H₂ ρ : ℝ) :
    eta12Paper H₁ H₂ ρ =
      ρ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
          Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi)) /
        (Real.Gamma (H₁ + H₂ + 1) * Real.cos ((H₁ + H₂) / 2 * Real.pi)) *
        Real.sin ((H₂ - H₁) * Real.pi / 2) := by rfl

theorem wParam_def (ρVal ηVal Hsum u : ℝ) :
    wParam ρVal ηVal Hsum u =
      if Hsum ≠ 1 then ρVal - ηVal * Real.sign u
      else ρVal - ηVal * Real.sign u * Real.log |u| := by rfl

theorem b1Coeff_def (H : ℝ) :
    b1Coeff H =
      if H ≠ 1 / 2 then Real.Gamma (2 - 2 * H) * Real.cos (H * Real.pi) / (2 * H * (1 - 2 * H))
      else Real.pi / 2 := by rfl

theorem b2Coeff_def (H : ℝ) :
    b2Coeff H = Real.Gamma (2 - 2 * H) * Real.sin (H * Real.pi) / (2 * H * (1 - 2 * H)) := by rfl

@[simp]
theorem cCausal_diag (H₁ H₂ σ₁ σ₂ ρ : ℝ) (j : Fin 2) :
    cCausal H₁ H₂ σ₁ σ₂ ρ j j =
      let Hj : ℝ := if j = 0 then H₁ else H₂
      let σj : ℝ := if j = 0 then σ₁ else σ₂
      ((1 / (2 * Real.pi) * σj ^ 2 * (Real.Gamma (Hj + 1 / 2)) ^ 2 * causalConstSq Hj : ℝ) : ℂ) :=
  by simp [cCausal]

theorem cCausal_offdiag (H₁ H₂ σ₁ σ₂ ρ : ℝ) {j k : Fin 2} (hjk : j ≠ k) :
    cCausal H₁ H₂ σ₁ σ₂ ρ j k =
      let Hj : ℝ := if j = 0 then H₁ else H₂
      let Hk : ℝ := if k = 0 then H₁ else H₂
      let σj : ℝ := if j = 0 then σ₁ else σ₂
      let σk : ℝ := if k = 0 then σ₁ else σ₂
      ((1 / (2 * Real.pi) * ρ * σj * σk * Real.Gamma (Hj + 1 / 2) * Real.Gamma (Hk + 1 / 2) *
        causalConst Hj * causalConst Hk : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi / 2 * (Hj - Hk) : ℝ) : ℂ)) := by
  simp [cCausal, hjk]

@[simp]
theorem cCausal_zero_one (H₁ H₂ σ₁ σ₂ ρ : ℝ) :
    cCausal H₁ H₂ σ₁ σ₂ ρ 0 1 =
      ((1 / (2 * Real.pi) * ρ * σ₁ * σ₂ * Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2) *
        causalConst H₁ * causalConst H₂ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi / 2 * (H₁ - H₂) : ℝ) : ℂ)) := by
  simp [cCausal]

@[simp]
theorem cCausal_one_zero (H₁ H₂ σ₁ σ₂ ρ : ℝ) :
    cCausal H₁ H₂ σ₁ σ₂ ρ 1 0 =
      ((1 / (2 * Real.pi) * ρ * σ₂ * σ₁ * Real.Gamma (H₂ + 1 / 2) * Real.Gamma (H₁ + 1 / 2) *
        causalConst H₂ * causalConst H₁ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi / 2 * (H₂ - H₁) : ℝ) : ℂ)) := by
  simp [cCausal]

@[simp]
theorem cWB_diag (H₁ H₂ σ₁ σ₂ ρ : ℝ) (j : Fin 2) :
    cWB H₁ H₂ σ₁ σ₂ ρ j j =
      let Hj : ℝ := if j = 0 then H₁ else H₂
      let σj : ℝ := if j = 0 then σ₁ else σ₂
      ((2 / Real.pi * σj ^ 2 * (Real.cos ((Hj - 1 / 2) * Real.pi / 2)) ^ 2 *
        (Real.Gamma (Hj + 1 / 2)) ^ 2 * wbConstSq Hj : ℝ) : ℂ) := by
  simp [cWB]

theorem cWB_offdiag (H₁ H₂ σ₁ σ₂ ρ : ℝ) {j k : Fin 2} (hjk : j ≠ k) :
    cWB H₁ H₂ σ₁ σ₂ ρ j k =
      let Hj : ℝ := if j = 0 then H₁ else H₂
      let Hk : ℝ := if k = 0 then H₁ else H₂
      let σj : ℝ := if j = 0 then σ₁ else σ₂
      let σk : ℝ := if k = 0 then σ₁ else σ₂
      ((2 / Real.pi * ρ * σj * σk *
        Real.cos ((Hj - 1 / 2) * Real.pi / 2) * Real.cos ((Hk - 1 / 2) * Real.pi / 2) *
        Real.Gamma (Hj + 1 / 2) * Real.Gamma (Hk + 1 / 2) * wbConst Hj * wbConst Hk : ℝ) : ℂ) := by
  simp [cWB, hjk]

@[simp]
theorem cWB_zero_one (H₁ H₂ σ₁ σ₂ ρ : ℝ) :
    cWB H₁ H₂ σ₁ σ₂ ρ 0 1 =
      ((2 / Real.pi * ρ * σ₁ * σ₂ *
        Real.cos ((H₁ - 1 / 2) * Real.pi / 2) * Real.cos ((H₂ - 1 / 2) * Real.pi / 2) *
        Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2) * wbConst H₁ * wbConst H₂ : ℝ) : ℂ) := by
  simp [cWB]

@[simp]
theorem cWB_one_zero (H₁ H₂ σ₁ σ₂ ρ : ℝ) :
    cWB H₁ H₂ σ₁ σ₂ ρ 1 0 =
      ((2 / Real.pi * ρ * σ₂ * σ₁ *
        Real.cos ((H₂ - 1 / 2) * Real.pi / 2) * Real.cos ((H₁ - 1 / 2) * Real.pi / 2) *
        Real.Gamma (H₂ + 1 / 2) * Real.Gamma (H₁ + 1 / 2) * wbConst H₂ * wbConst H₁ : ℝ) : ℂ) := by
  simp [cWB]

@[simp]
theorem cWBPaper_diag (H₁ H₂ σ₁ σ₂ ρ : ℝ) (j : Fin 2) :
    cWBPaper H₁ H₂ σ₁ σ₂ ρ j j =
      let Hj : ℝ := if j = 0 then H₁ else H₂
      let σj : ℝ := if j = 0 then σ₁ else σ₂
      ((2 / Real.pi * σj ^ 2 * (Real.cos ((Hj - 1 / 2) * Real.pi / 2)) ^ 2 *
        (Real.Gamma (Hj + 1 / 2)) ^ 2 * wbConstSq Hj : ℝ) : ℂ) := by
  simp [cWBPaper]

theorem cWBPaper_offdiag (H₁ H₂ σ₁ σ₂ ρ : ℝ) {j k : Fin 2} (hjk : j ≠ k) :
    cWBPaper H₁ H₂ σ₁ σ₂ ρ j k =
      let Hj : ℝ := if j = 0 then H₁ else H₂
      let Hk : ℝ := if k = 0 then H₁ else H₂
      let σj : ℝ := if j = 0 then σ₁ else σ₂
      let σk : ℝ := if k = 0 then σ₁ else σ₂
      ((1 / (2 * Real.pi) * ρ * σj * σk *
        Real.cos ((Hj - 1 / 2) * Real.pi / 2) * Real.cos ((Hk - 1 / 2) * Real.pi / 2) *
        Real.Gamma (Hj + 1 / 2) * Real.Gamma (Hk + 1 / 2) * wbConst Hj * wbConst Hk : ℝ) : ℂ) := by
  simp [cWBPaper, hjk]

@[simp]
theorem cWBPaper_zero_one (H₁ H₂ σ₁ σ₂ ρ : ℝ) :
    cWBPaper H₁ H₂ σ₁ σ₂ ρ 0 1 =
      ((1 / (2 * Real.pi) * ρ * σ₁ * σ₂ *
        Real.cos ((H₁ - 1 / 2) * Real.pi / 2) * Real.cos ((H₂ - 1 / 2) * Real.pi / 2) *
        Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2) * wbConst H₁ * wbConst H₂ : ℝ) : ℂ) := by
  simp [cWBPaper]

@[simp]
theorem cWBPaper_one_zero (H₁ H₂ σ₁ σ₂ ρ : ℝ) :
    cWBPaper H₁ H₂ σ₁ σ₂ ρ 1 0 =
      ((1 / (2 * Real.pi) * ρ * σ₂ * σ₁ *
        Real.cos ((H₂ - 1 / 2) * Real.pi / 2) * Real.cos ((H₁ - 1 / 2) * Real.pi / 2) *
        Real.Gamma (H₂ + 1 / 2) * Real.Gamma (H₁ + 1 / 2) * wbConst H₂ * wbConst H₁ : ℝ) : ℂ) := by
  simp [cWBPaper]

theorem rho12Causal_eq_rho12WB_mul_cos (H₁ H₂ ρ : ℝ) :
    rho12Causal H₁ H₂ ρ = rho12WB H₁ H₂ ρ * Real.cos ((H₂ - H₁) * Real.pi / 2) := by rfl

theorem rho12WB_comm (H₁ H₂ ρ : ℝ) : rho12WB H₁ H₂ ρ = rho12WB H₂ H₁ ρ := by
  rw [rho12WB_def, rho12WB_def]
  have h1 : Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
      Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi) =
      Real.Gamma (2 * H₂ + 1) * Real.Gamma (2 * H₁ + 1) *
      Real.sin (H₂ * Real.pi) * Real.sin (H₁ * Real.pi) := by ring
  rw [h1, add_comm H₁ H₂]

theorem rho12Causal_comm (H₁ H₂ ρ : ℝ) : rho12Causal H₁ H₂ ρ = rho12Causal H₂ H₁ ρ := by
  rw [rho12Causal_eq_rho12WB_mul_cos, rho12Causal_eq_rho12WB_mul_cos, rho12WB_comm]
  have h : (H₂ - H₁) * Real.pi / 2 = -((H₁ - H₂) * Real.pi / 2) := by ring
  rw [h, Real.cos_neg]

theorem rho12WB_self {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) (ρ : ℝ) : rho12WB H H ρ = ρ := by
  rw [rho12WB_def]
  have hG : 0 < Real.Gamma (2 * H + 1) := Real.Gamma_pos_of_pos (by linarith [hH.1])
  have hS : 0 < Real.sin (H * Real.pi) := by rw [mul_comm]; exact sin_pi_hurst_pos hH
  have hmul : Real.Gamma (2 * H + 1) * Real.Gamma (2 * H + 1) *
      Real.sin (H * Real.pi) * Real.sin (H * Real.pi) =
      (Real.Gamma (2 * H + 1) * Real.sin (H * Real.pi)) ^ 2 := by ring
  have hadd : H + H + 1 = 2 * H + 1 := by ring
  have hhalf : (H + H) / 2 * Real.pi = H * Real.pi := by ring
  rw [hmul, Real.sqrt_sq (mul_pos hG hS).le, hadd, hhalf]
  exact mul_div_cancel_right₀ ρ (mul_pos hG hS).ne'

theorem rho12Causal_self {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) (ρ : ℝ) : rho12Causal H H ρ = ρ := by
  rw [rho12Causal_eq_rho12WB_mul_cos, rho12WB_self hH]
  simp

theorem eta12Causal_comm (H₁ H₂ ρ : ℝ) : eta12Causal H₁ H₂ ρ = -eta12Causal H₂ H₁ ρ := by
  rw [eta12Causal_def, eta12Causal_def]
  have h1 : Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
      Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi) =
      Real.Gamma (2 * H₂ + 1) * Real.Gamma (2 * H₁ + 1) *
      Real.sin (H₂ * Real.pi) * Real.sin (H₁ * Real.pi) := by ring
  rw [h1, add_comm H₂ H₁]
  split_ifs
  · have h : (H₁ - H₂) * Real.pi / 2 = -((H₂ - H₁) * Real.pi / 2) := by ring
    rw [h, Real.sin_neg]; ring
  · have h : (H₂ - H₁) * Real.pi / 2 = -((H₁ - H₂) * Real.pi / 2) := by ring
    rw [h, Real.sin_neg]; ring

@[simp]
theorem eta12Causal_self (H ρ : ℝ) : eta12Causal H H ρ = 0 := by
  rw [eta12Causal_def]
  split_ifs <;> simp

/-- Away from `H₁ + H₂ = 1`, the paper's literal `η_{12}` has the opposite sign from the true
causal asymmetry parameter. -/
theorem eta12Paper_eq_neg_eta12Causal {H₁ H₂ : ℝ} (hsum : H₁ + H₂ ≠ 1) (ρ : ℝ) :
    eta12Paper H₁ H₂ ρ = -eta12Causal H₁ H₂ ρ := by
  rw [eta12Paper_def, eta12Causal_def, ite_eq_left_iff.mpr fun h ↦ absurd hsum h]
  have h : (H₁ - H₂) * Real.pi / 2 = -((H₂ - H₁) * Real.pi / 2) := by ring
  rw [h, Real.sin_neg]
  ring

/-- At `H₁ + H₂ = 1`, the paper's literal `η_{12}` totalizes to `0` (`div_zero`). -/
theorem eta12Paper_sum_one_eq_zero {H₁ H₂ : ℝ} (hsum : H₁ + H₂ = 1) (ρ : ℝ) :
    eta12Paper H₁ H₂ ρ = 0 := by
  rw [eta12Paper_def, hsum]
  have hcos : Real.cos ((1 : ℝ) / 2 * Real.pi) = 0 := by
    rw [one_div_mul_eq_div]; exact Real.cos_pi_div_two
  rw [hcos, mul_zero, div_zero, zero_mul]

@[simp]
theorem rhoCausalMat_diag (H₁ H₂ ρ : ℝ) (j : Fin 2) : rhoCausalMat H₁ H₂ ρ j j = 1 := by
  simp [rhoCausalMat]

@[simp]
theorem rhoCausalMat_offdiag (H₁ H₂ ρ : ℝ) {j k : Fin 2} (h : j ≠ k) :
    rhoCausalMat H₁ H₂ ρ j k = rho12Causal H₁ H₂ ρ := by
  simp [rhoCausalMat, h]

theorem rhoCausalMat_symm (H₁ H₂ ρ : ℝ) (j k : Fin 2) :
    rhoCausalMat H₁ H₂ ρ k j = rhoCausalMat H₁ H₂ ρ j k := by
  simp only [rhoCausalMat, eq_comm]

@[simp]
theorem rhoWBMat_diag (H₁ H₂ ρ : ℝ) (j : Fin 2) : rhoWBMat H₁ H₂ ρ j j = 1 := by
  simp [rhoWBMat]

@[simp]
theorem rhoWBMat_offdiag (H₁ H₂ ρ : ℝ) {j k : Fin 2} (h : j ≠ k) :
    rhoWBMat H₁ H₂ ρ j k = rho12WB H₁ H₂ ρ := by
  simp [rhoWBMat, h]

theorem rhoWBMat_symm (H₁ H₂ ρ : ℝ) (j k : Fin 2) :
    rhoWBMat H₁ H₂ ρ k j = rhoWBMat H₁ H₂ ρ j k := by
  simp only [rhoWBMat, eq_comm]

@[simp]
theorem etaCausalMat_diag (H₁ H₂ ρ : ℝ) (j : Fin 2) : etaCausalMat H₁ H₂ ρ j j = 0 := by
  simp [etaCausalMat]

@[simp]
theorem etaCausalMat_zero_one (H₁ H₂ ρ : ℝ) :
    etaCausalMat H₁ H₂ ρ 0 1 = eta12Causal H₁ H₂ ρ := by
  simp [etaCausalMat]

@[simp]
theorem etaCausalMat_one_zero (H₁ H₂ ρ : ℝ) :
    etaCausalMat H₁ H₂ ρ 1 0 = -eta12Causal H₁ H₂ ρ := by
  simp [etaCausalMat]

theorem etaCausalMat_antisymm (H₁ H₂ ρ : ℝ) (j k : Fin 2) :
    etaCausalMat H₁ H₂ ρ k j = -etaCausalMat H₁ H₂ ρ j k := by
  fin_cases j <;> fin_cases k <;> simp [etaCausalMat]

@[simp]
theorem wParam_zero_eta (ρVal Hsum u : ℝ) : wParam ρVal 0 Hsum u = ρVal := by
  rw [wParam_def]; split_ifs <;> simp

@[simp]
theorem wParam_zero_arg (ρVal ηVal Hsum : ℝ) : wParam ρVal ηVal Hsum 0 = ρVal := by
  rw [wParam_def]; split_ifs <;> simp

theorem wParam_neg (ρVal ηVal Hsum u : ℝ) :
    wParam ρVal ηVal Hsum (-u) = wParam ρVal (-ηVal) Hsum u := by
  rw [wParam_def, wParam_def, Real.sign_neg, abs_neg]
  split_ifs <;> ring

theorem cCausal_hermitian (H₁ H₂ σ₁ σ₂ ρ : ℝ) (j k : Fin 2) :
    star (cCausal H₁ H₂ σ₁ σ₂ ρ j k) = cCausal H₁ H₂ σ₁ σ₂ ρ k j := by
  revert j k
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp only [cCausal_diag, Complex.star_def, Complex.conj_ofReal]
  · simp only [cCausal_zero_one, cCausal_one_zero, star_mul', Complex.star_def,
      Complex.conj_ofReal, ← Complex.exp_conj]
    have h1 : (1 / (2 * Real.pi) * ρ * σ₁ * σ₂ * Real.Gamma (H₁ + 1 / 2) *
        Real.Gamma (H₂ + 1 / 2) * causalConst H₁ * causalConst H₂) =
        (1 / (2 * Real.pi) * ρ * σ₂ * σ₁ * Real.Gamma (H₂ + 1 / 2) *
        Real.Gamma (H₁ + 1 / 2) * causalConst H₂ * causalConst H₁) := by ring
    have h2 : (starRingEnd ℂ) (-Complex.I * ↑(Real.pi / 2 * (H₁ - H₂))) =
        -Complex.I * ↑(Real.pi / 2 * (H₂ - H₁)) := by
      rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    rw [h1, h2]
  · simp only [cCausal_zero_one, cCausal_one_zero, star_mul', Complex.star_def,
      Complex.conj_ofReal, ← Complex.exp_conj]
    have h1 : (1 / (2 * Real.pi) * ρ * σ₂ * σ₁ * Real.Gamma (H₂ + 1 / 2) *
        Real.Gamma (H₁ + 1 / 2) * causalConst H₂ * causalConst H₁) =
        (1 / (2 * Real.pi) * ρ * σ₁ * σ₂ * Real.Gamma (H₁ + 1 / 2) *
        Real.Gamma (H₂ + 1 / 2) * causalConst H₁ * causalConst H₂) := by ring
    have h2 : (starRingEnd ℂ) (-Complex.I * ↑(Real.pi / 2 * (H₂ - H₁))) =
        -Complex.I * ↑(Real.pi / 2 * (H₁ - H₂)) := by
      rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    rw [h1, h2]
  · simp only [cCausal_diag, Complex.star_def, Complex.conj_ofReal]

theorem cWB_im (H₁ H₂ σ₁ σ₂ ρ : ℝ) (j k : Fin 2) :
    (cWB H₁ H₂ σ₁ σ₂ ρ j k).im = 0 := by
  revert j k
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp only [cWB_diag, Complex.ofReal_im]
  · simp only [cWB_zero_one, Complex.ofReal_im]
  · simp only [cWB_one_zero, Complex.ofReal_im]
  · simp only [cWB_diag, Complex.ofReal_im]

theorem cWB_hermitian (H₁ H₂ σ₁ σ₂ ρ : ℝ) (j k : Fin 2) :
    star (cWB H₁ H₂ σ₁ σ₂ ρ j k) = cWB H₁ H₂ σ₁ σ₂ ρ k j := by
  revert j k
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp only [cWB_diag, Complex.star_def, Complex.conj_ofReal]
  · simp only [cWB_zero_one, cWB_one_zero, Complex.star_def, Complex.conj_ofReal]
    congr 1; ring
  · simp only [cWB_zero_one, cWB_one_zero, Complex.star_def, Complex.conj_ofReal]
    congr 1; ring
  · simp only [cWB_diag, Complex.star_def, Complex.conj_ofReal]

/-- The printed off-diagonal prefactor `1 / (2π)` in `cWBPaper` is `1 / 4` of the true `2 / π`
prefactor in `cWB`. -/
theorem cWB_paper_offdiag (H₁ H₂ σ₁ σ₂ ρ : ℝ) {j k : Fin 2} (hjk : j ≠ k) :
    cWBPaper H₁ H₂ σ₁ σ₂ ρ j k = (1 / 4 : ℂ) * cWB H₁ H₂ σ₁ σ₂ ρ j k := by
  rw [cWBPaper_offdiag _ _ _ _ _ hjk, cWB_offdiag _ _ _ _ _ hjk]
  push_cast
  ring

theorem cWBPaper_offdiag_ne_cWB {H₁ H₂ σ₁ σ₂ ρ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (hρ : ρ ≠ 0) {j k : Fin 2} (hjk : j ≠ k) :
    cWBPaper H₁ H₂ σ₁ σ₂ ρ j k ≠ cWB H₁ H₂ σ₁ σ₂ ρ j k := by
  suffices h : ∀ j k : Fin 2, j ≠ k →
      cWBPaper H₁ H₂ σ₁ σ₂ ρ j k ≠ cWB H₁ H₂ σ₁ σ₂ ρ j k from h j k hjk
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · intro hjk; exact absurd rfl hjk
  · intro hjk heq
    rw [cWB_paper_offdiag H₁ H₂ σ₁ σ₂ ρ hjk] at heq
    have hc0 : cWB H₁ H₂ σ₁ σ₂ ρ 0 1 = 0 := by
      have hsub : (1 - 1 / 4 : ℂ) * cWB H₁ H₂ σ₁ σ₂ ρ 0 1 = 0 := by linear_combination -heq
      exact (mul_eq_zero.mp hsub).resolve_left (by norm_num)
    have hre : (cWB H₁ H₂ σ₁ σ₂ ρ 0 1).re = 0 := by rw [hc0]; simp
    rw [cWB_zero_one, Complex.ofReal_re] at hre
    have hne : 2 / Real.pi * ρ * σ₁ * σ₂ *
        Real.cos ((H₁ - 1 / 2) * Real.pi / 2) * Real.cos ((H₂ - 1 / 2) * Real.pi / 2) *
        Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2) * wbConst H₁ * wbConst H₂ ≠ 0 := by
      have hC1 : Real.cos ((H₁ - 1 / 2) * Real.pi / 2) ≠ 0 := by
        rw [mul_comm (H₁ - 1 / 2)]; exact (cos_half_hurst_pos hH₁).ne'
      have hC2 : Real.cos ((H₂ - 1 / 2) * Real.pi / 2) ≠ 0 := by
        rw [mul_comm (H₂ - 1 / 2)]; exact (cos_half_hurst_pos hH₂).ne'
      have hG1 : Real.Gamma (H₁ + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hH₁.1])).ne'
      have hG2 : Real.Gamma (H₂ + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hH₂.1])).ne'
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero two_ne_zero Real.pi_ne_zero) hρ)
          hσ₁) hσ₂) hC1) hC2) hG1) hG2) (wbConst_pos hH₁).ne') (wbConst_pos hH₂).ne'
    exact hne hre
  · intro hjk heq
    rw [cWB_paper_offdiag H₁ H₂ σ₁ σ₂ ρ hjk] at heq
    have hc0 : cWB H₁ H₂ σ₁ σ₂ ρ 1 0 = 0 := by
      have hsub : (1 - 1 / 4 : ℂ) * cWB H₁ H₂ σ₁ σ₂ ρ 1 0 = 0 := by linear_combination -heq
      exact (mul_eq_zero.mp hsub).resolve_left (by norm_num)
    have hre : (cWB H₁ H₂ σ₁ σ₂ ρ 1 0).re = 0 := by rw [hc0]; simp
    rw [cWB_one_zero, Complex.ofReal_re] at hre
    have hne : 2 / Real.pi * ρ * σ₂ * σ₁ *
        Real.cos ((H₂ - 1 / 2) * Real.pi / 2) * Real.cos ((H₁ - 1 / 2) * Real.pi / 2) *
        Real.Gamma (H₂ + 1 / 2) * Real.Gamma (H₁ + 1 / 2) * wbConst H₂ * wbConst H₁ ≠ 0 := by
      have hC1 : Real.cos ((H₁ - 1 / 2) * Real.pi / 2) ≠ 0 := by
        rw [mul_comm (H₁ - 1 / 2)]; exact (cos_half_hurst_pos hH₁).ne'
      have hC2 : Real.cos ((H₂ - 1 / 2) * Real.pi / 2) ≠ 0 := by
        rw [mul_comm (H₂ - 1 / 2)]; exact (cos_half_hurst_pos hH₂).ne'
      have hG1 : Real.Gamma (H₁ + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hH₁.1])).ne'
      have hG2 : Real.Gamma (H₂ + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hH₂.1])).ne'
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero two_ne_zero Real.pi_ne_zero) hρ)
          hσ₂) hσ₁) hC2) hC1) hG2) hG1) (wbConst_pos hH₂).ne') (wbConst_pos hH₁).ne'
    exact hne hre
  · intro hjk; exact absurd rfl hjk

end Papers.arxiv_2509_07537
