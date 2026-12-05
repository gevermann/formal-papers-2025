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

public import Papers.arxiv_2509_07537.Parameters

/-!
# Algebraic `b₁` / `b₂` Spectral-to-Covariance Identities for 2D fBm

This module proves the algebraic conversion identities relating the spectral matrices `cCausal` and
`cWB` via `b1Coeff` and `b2Coeff` to the covariance matrices `rhoCausalMat`, `rhoWBMat`, and
`etaCausalMat`, including the logarithmic `H₁ + H₂ = 1` branch and the tangent identity for
`eta12Causal`. All results hold under standard Lean axioms.

## Main declarations

* `four_mul_b1Coeff_mul_cCausal_re`, `four_mul_b1Coeff_mul_cWB_re`: real spectral-to-covariance
  identities.
* `four_mul_b2Coeff_mul_cCausal_im_eq_paper`, `neg_four_mul_b2Coeff_mul_cCausal_im`,
  `four_mul_cCausal_im_of_sum_one`: imaginary spectral-to-covariance identities across both
  `H_j + H_k ≠ 1` and `H₁ + H₂ = 1`.
* `eta12Causal_eq_neg_rho12Causal_mul_tan`: tangent identity connecting `η_{12}` and `ρ_{12}`.
-/

public section

namespace Papers.arxiv_2509_07537

open Set

/-! ### Algebraic `b₁`, `b₂` Identities Connecting `C` to `(ρ_{jk}, η_{jk})` -/

private theorem sin_pi_hurst_pos {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) :
    0 < Real.sin (Real.pi * H) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hH.1) (by nlinarith [Real.pi_pos, hH.2])

private theorem b1Coeff_eq_pi_div {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) :
    b1Coeff H = Real.pi / (2 * Real.Gamma (2 * H + 1) * Real.sin (H * Real.pi)) := by
  rw [b1Coeff_def]
  by_cases hhalf : H = 1 / 2
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd hhalf h, hhalf]
    have h1 : (2 : ℝ) * (1 / 2) + 1 = 1 + 1 := by norm_num
    have h2 : (1 / 2 : ℝ) * Real.pi = Real.pi / 2 := by ring
    rw [h1, h2, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, Real.sin_pi_div_two]
    ring
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hhalf h]
    have h2H : (2 * H : ℝ) ≠ 0 := by linarith [hH.1]
    have h12H : (1 - 2 * H : ℝ) ≠ 0 := by intro h; apply hhalf; linarith
    have hsinH : Real.sin (H * Real.pi) ≠ 0 := by rw [mul_comm]; exact (sin_pi_hurst_pos hH).ne'
    have hG2H1 : Real.Gamma (2 * H + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [hH.1])).ne'
    have hrefl := gamma_reflection_two_hurst hH hhalf
    rw [div_eq_div_iff (mul_ne_zero h2H h12H) (mul_ne_zero (mul_ne_zero two_ne_zero hG2H1) hsinH)]
    linear_combination 2 * hrefl

private theorem b2Coeff_eq_pi_div {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) (hhalf : H ≠ 1 / 2) :
    b2Coeff H = Real.pi / (2 * Real.Gamma (2 * H + 1) * Real.cos (H * Real.pi)) := by
  rw [b2Coeff_def]
  have h2H : (2 * H : ℝ) ≠ 0 := by linarith [hH.1]
  have h12H : (1 - 2 * H : ℝ) ≠ 0 := by intro h; apply hhalf; linarith
  have hcosH : Real.cos (H * Real.pi) ≠ 0 := cos_hurst_pi_ne_zero hH hhalf
  have hG2H1 : Real.Gamma (2 * H + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [hH.1])).ne'
  have hrefl := gamma_reflection_two_hurst hH hhalf
  rw [div_eq_div_iff (mul_ne_zero h2H h12H) (mul_ne_zero (mul_ne_zero two_ne_zero hG2H1) hcosH)]
  linear_combination 2 * hrefl

theorem gamma_mul_causalConst {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) :
    Real.Gamma (H + 1 / 2) * causalConst H =
      Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (H * Real.pi)) := by
  have hGh : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith [hH.1])
  rw [causalConst_def, causalConstSq_def, Real.sqrt_div (mul_pos
    (Real.Gamma_pos_of_pos (by linarith [hH.1])) (sin_pi_hurst_pos hH)).le,
    Real.sqrt_sq hGh.le, mul_div_cancel₀ _ hGh.ne', mul_comm Real.pi H]

theorem cos_mul_gamma_mul_wbConst {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) :
    Real.cos ((H - 1 / 2) * Real.pi / 2) * Real.Gamma (H + 1 / 2) * wbConst H =
      Real.sqrt (Real.Gamma (2 * H + 1) * Real.sin (H * Real.pi)) / 2 := by
  have hC : 0 < Real.cos (Real.pi * (H - 1 / 2) / 2) := cos_half_hurst_pos hH
  rw [wbConst_eq_causalConst_div hH, mul_comm (H - 1 / 2) Real.pi]
  have h1 : Real.cos (Real.pi * (H - 1 / 2) / 2) * Real.Gamma (H + 1 / 2) *
      (causalConst H / (2 * Real.cos (Real.pi * (H - 1 / 2) / 2))) =
      (Real.Gamma (H + 1 / 2) * causalConst H) / 2 := by
    calc
      Real.cos (Real.pi * (H - 1 / 2) / 2) * Real.Gamma (H + 1 / 2) *
          (causalConst H / (2 * Real.cos (Real.pi * (H - 1 / 2) / 2)))
        = (Real.Gamma (H + 1 / 2) * causalConst H / 2) *
            (Real.cos (Real.pi * (H - 1 / 2) / 2) / Real.cos (Real.pi * (H - 1 / 2) / 2)) := by
          ring
      _ = (Real.Gamma (H + 1 / 2) * causalConst H) / 2 := by rw [div_self hC.ne', mul_one]
  rw [h1, gamma_mul_causalConst hH]

private theorem gamma_mul_causalConst_prod {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) :
    Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2) * causalConst H₁ * causalConst H₂ =
      Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
        Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi)) := by
  have h1 : 0 < Real.Gamma (2 * H₁ + 1) * Real.sin (H₁ * Real.pi) :=
    mul_pos (Real.Gamma_pos_of_pos (by linarith [hH₁.1]))
      (by rw [mul_comm]; exact sin_pi_hurst_pos hH₁)
  calc
    Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2) * causalConst H₁ * causalConst H₂
      = (Real.Gamma (H₁ + 1 / 2) * causalConst H₁) *
          (Real.Gamma (H₂ + 1 / 2) * causalConst H₂) := by ring
    _ = Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (H₁ * Real.pi)) *
          Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (H₂ * Real.pi)) := by
        rw [gamma_mul_causalConst hH₁, gamma_mul_causalConst hH₂]
    _ = _ := by rw [← Real.sqrt_mul h1.le]; congr 1; ring

private theorem cos_mul_gamma_mul_wbConst_prod {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) :
    Real.cos ((H₁ - 1 / 2) * Real.pi / 2) * Real.cos ((H₂ - 1 / 2) * Real.pi / 2) *
        Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2) * wbConst H₁ * wbConst H₂ =
      Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
        Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi)) / 4 := by
  have h1 : 0 < Real.Gamma (2 * H₁ + 1) * Real.sin (H₁ * Real.pi) :=
    mul_pos (Real.Gamma_pos_of_pos (by linarith [hH₁.1]))
      (by rw [mul_comm]; exact sin_pi_hurst_pos hH₁)
  calc
    Real.cos ((H₁ - 1 / 2) * Real.pi / 2) * Real.cos ((H₂ - 1 / 2) * Real.pi / 2) *
        Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2) * wbConst H₁ * wbConst H₂
      = (Real.cos ((H₁ - 1 / 2) * Real.pi / 2) * Real.Gamma (H₁ + 1 / 2) * wbConst H₁) *
          (Real.cos ((H₂ - 1 / 2) * Real.pi / 2) * Real.Gamma (H₂ + 1 / 2) * wbConst H₂) := by ring
    _ = (Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.sin (H₁ * Real.pi)) / 2) *
          (Real.sqrt (Real.Gamma (2 * H₂ + 1) * Real.sin (H₂ * Real.pi)) / 2) := by
        rw [cos_mul_gamma_mul_wbConst hH₁, cos_mul_gamma_mul_wbConst hH₂]
    _ = _ := by
        rw [div_mul_div_comm, ← Real.sqrt_mul h1.le, show (2 : ℝ) * 2 = 4 by norm_num]
        congr 2; ring

private theorem cexp_neg_I_pi_re (a b : ℝ) :
    (Complex.exp (-Complex.I * ↑(Real.pi / 2 * (a - b)))).re =
      Real.cos ((b - a) * Real.pi / 2) := by
  have harg : -Complex.I * (↑(Real.pi / 2 * (a - b)) : ℂ) =
      ↑((b - a) * Real.pi / 2) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private theorem cexp_neg_I_pi_im (a b : ℝ) :
    (Complex.exp (-Complex.I * ↑(Real.pi / 2 * (a - b)))).im =
      Real.sin ((b - a) * Real.pi / 2) := by
  have harg : -Complex.I * (↑(Real.pi / 2 * (a - b)) : ℂ) =
      ↑((b - a) * Real.pi / 2) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private theorem diag_b1_causal_aux {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) (σ : ℝ) :
    4 * b1Coeff ((H + H) / 2) *
        (1 / (2 * Real.pi) * σ ^ 2 * (Real.Gamma (H + 1 / 2)) ^ 2 * causalConstSq H) =
      σ ^ 2 := by
  have havg : (H + H) / 2 = H := by ring
  rw [havg, b1Coeff_eq_pi_div hH, causalConstSq_def, mul_comm Real.pi H]
  have hGh : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hH.1])).ne'
  have hG1 : Real.Gamma (2 * H + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hH.1])).ne'
  have hS1 : Real.sin (H * Real.pi) ≠ 0 := by rw [mul_comm]; exact (sin_pi_hurst_pos hH).ne'
  calc
    4 * (Real.pi / (2 * Real.Gamma (2 * H + 1) * Real.sin (H * Real.pi))) *
        (1 / (2 * Real.pi) * σ ^ 2 * (Real.Gamma (H + 1 / 2)) ^ 2 *
          (Real.Gamma (2 * H + 1) * Real.sin (H * Real.pi) / (Real.Gamma (H + 1 / 2)) ^ 2))
      = σ ^ 2 * ((4 * Real.pi) / (4 * Real.pi)) *
          ((Real.Gamma (H + 1 / 2)) ^ 2 / (Real.Gamma (H + 1 / 2)) ^ 2) *
          ((Real.Gamma (2 * H + 1) * Real.sin (H * Real.pi)) /
            (Real.Gamma (2 * H + 1) * Real.sin (H * Real.pi))) := by ring
    _ = σ ^ 2 := by
      rw [div_self (by positivity), div_self (pow_ne_zero 2 hGh),
        div_self (mul_ne_zero hG1 hS1)]; ring

private theorem diag_b1_wb_aux {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1) (σ : ℝ) :
    4 * b1Coeff ((H + H) / 2) *
        (2 / Real.pi * σ ^ 2 * (Real.cos ((H - 1 / 2) * Real.pi / 2)) ^ 2 *
          (Real.Gamma (H + 1 / 2)) ^ 2 * wbConstSq H) =
      σ ^ 2 := by
  have havg : (H + H) / 2 = H := by ring
  rw [havg, b1Coeff_eq_pi_div hH, wbConstSq_def, mul_comm Real.pi H,
    mul_comm (H - 1 / 2) Real.pi]
  have hGh : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hH.1])).ne'
  have hG1 : Real.Gamma (2 * H + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hH.1])).ne'
  have hS1 : Real.sin (H * Real.pi) ≠ 0 := by rw [mul_comm]; exact (sin_pi_hurst_pos hH).ne'
  have hC1 : Real.cos (Real.pi * (H - 1 / 2) / 2) ≠ 0 := (cos_half_hurst_pos hH).ne'
  calc
    4 * (Real.pi / (2 * Real.Gamma (2 * H + 1) * Real.sin (H * Real.pi))) *
        (2 / Real.pi * σ ^ 2 * (Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2 *
          (Real.Gamma (H + 1 / 2)) ^ 2 *
          (Real.Gamma (2 * H + 1) * Real.sin (H * Real.pi) /
            (4 * (Real.Gamma (H + 1 / 2)) ^ 2 *
              (Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2)))
      = σ ^ 2 * ((8 * Real.pi) / (8 * Real.pi)) *
          ((Real.Gamma (H + 1 / 2)) ^ 2 / (Real.Gamma (H + 1 / 2)) ^ 2) *
          ((Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2 /
            (Real.cos (Real.pi * (H - 1 / 2) / 2)) ^ 2) *
          ((Real.Gamma (2 * H + 1) * Real.sin (H * Real.pi)) /
            (Real.Gamma (2 * H + 1) * Real.sin (H * Real.pi))) := by ring
    _ = σ ^ 2 := by
      rw [div_self (by positivity), div_self (pow_ne_zero 2 hGh),
        div_self (pow_ne_zero 2 hC1), div_self (mul_ne_zero hG1 hS1)]; ring

/-- Real spectral-to-covariance identity `4 b₁((H_j + H_k)/2) Re(c^c_{jk}) = σ_j σ_k ρ^c_{jk}`. -/
theorem four_mul_b1Coeff_mul_cCausal_re {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ ρ : ℝ) (j k : Fin 2) :
    let Hj := if j = 0 then H₁ else H₂
    let Hk := if k = 0 then H₁ else H₂
    let σj := if j = 0 then σ₁ else σ₂
    let σk := if k = 0 then σ₁ else σ₂
    4 * b1Coeff ((Hj + Hk) / 2) * (cCausal H₁ H₂ σ₁ σ₂ ρ j k).re =
      σj * σk * rhoCausalMat H₁ H₂ ρ j k := by
  have hmid : (H₁ + H₂) / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hH₁.1, hH₂.1], by linarith [hH₁.2, hH₂.2]⟩
  have hmid' : (H₂ + H₁) / 2 ∈ Ioo (0 : ℝ) 1 := by rw [add_comm]; exact hmid
  have hpi : 4 * Real.pi / (2 * (2 * Real.pi)) = 1 := by
    rw [show 2 * (2 * Real.pi) = 4 * Real.pi by ring, div_self (by positivity)]
  revert j k
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp only [↓reduceIte, rhoCausalMat_diag, cCausal_diag, Complex.ofReal_re, mul_one]
    simpa [sq] using diag_b1_causal_aux hH₁ σ₁
  · simp only [one_ne_zero, ↓reduceIte, rhoCausalMat_offdiag _ _ _ zero_ne_one, cCausal_zero_one,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, cexp_neg_I_pi_re]
    rw [b1Coeff_eq_pi_div hmid, rho12Causal_def]
    have h2m : 2 * ((H₁ + H₂) / 2) + 1 = H₁ + H₂ + 1 := by ring
    rw [h2m]
    calc
      4 * (Real.pi / (2 * Real.Gamma (H₁ + H₂ + 1) * Real.sin ((H₁ + H₂) / 2 * Real.pi))) *
          (1 / (2 * Real.pi) * ρ * σ₁ * σ₂ * Real.Gamma (H₁ + 1 / 2) *
            Real.Gamma (H₂ + 1 / 2) * causalConst H₁ * causalConst H₂ *
            Real.cos ((H₂ - H₁) * Real.pi / 2))
        = (4 * Real.pi / (2 * (2 * Real.pi))) *
            (σ₁ * σ₂ * (ρ * (Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2) *
              causalConst H₁ * causalConst H₂) /
              (Real.Gamma (H₁ + H₂ + 1) * Real.sin ((H₁ + H₂) / 2 * Real.pi)) *
              Real.cos ((H₂ - H₁) * Real.pi / 2))) := by ring
      _ = _ := by rw [hpi, one_mul, gamma_mul_causalConst_prod hH₁ hH₂]
  · simp only [one_ne_zero, ↓reduceIte, rhoCausalMat_offdiag _ _ _ one_ne_zero,
      cCausal_one_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      cexp_neg_I_pi_re]
    rw [b1Coeff_eq_pi_div hmid', rho12Causal_def]
    have hneg : (H₁ - H₂) * Real.pi / 2 = -((H₂ - H₁) * Real.pi / 2) := by ring
    have h2m : 2 * ((H₂ + H₁) / 2) + 1 = H₁ + H₂ + 1 := by ring
    have hadd : (H₂ + H₁) / 2 * Real.pi = (H₁ + H₂) / 2 * Real.pi := by ring
    have hprod : Real.Gamma (H₂ + 1 / 2) * Real.Gamma (H₁ + 1 / 2) *
        causalConst H₂ * causalConst H₁ =
        Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2) * causalConst H₁ * causalConst H₂ := by
      ring
    rw [hneg, Real.cos_neg, h2m, hadd]
    calc
      4 * (Real.pi / (2 * Real.Gamma (H₁ + H₂ + 1) * Real.sin ((H₁ + H₂) / 2 * Real.pi))) *
          (1 / (2 * Real.pi) * ρ * σ₂ * σ₁ * Real.Gamma (H₂ + 1 / 2) *
            Real.Gamma (H₁ + 1 / 2) * causalConst H₂ * causalConst H₁ *
            Real.cos ((H₂ - H₁) * Real.pi / 2))
        = (4 * Real.pi / (2 * (2 * Real.pi))) *
            (σ₂ * σ₁ * (ρ * (Real.Gamma (H₂ + 1 / 2) * Real.Gamma (H₁ + 1 / 2) *
              causalConst H₂ * causalConst H₁) /
              (Real.Gamma (H₁ + H₂ + 1) * Real.sin ((H₁ + H₂) / 2 * Real.pi)) *
              Real.cos ((H₂ - H₁) * Real.pi / 2))) := by ring
      _ = _ := by rw [hpi, one_mul, hprod, gamma_mul_causalConst_prod hH₁ hH₂]
  · simp only [one_ne_zero, ↓reduceIte, rhoCausalMat_diag, cCausal_diag, Complex.ofReal_re,
      mul_one]
    simpa [sq] using diag_b1_causal_aux hH₂ σ₂

/-- Real spectral-to-covariance identity `4 b₁((H_j + H_k)/2) Re(c^wb_{jk}) = σ_j σ_k ρ^wb_{jk}`. -/
theorem four_mul_b1Coeff_mul_cWB_re {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ ρ : ℝ) (j k : Fin 2) :
    let Hj := if j = 0 then H₁ else H₂
    let Hk := if k = 0 then H₁ else H₂
    let σj := if j = 0 then σ₁ else σ₂
    let σk := if k = 0 then σ₁ else σ₂
    4 * b1Coeff ((Hj + Hk) / 2) * (cWB H₁ H₂ σ₁ σ₂ ρ j k).re =
      σj * σk * rhoWBMat H₁ H₂ ρ j k := by
  have hmid : (H₁ + H₂) / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hH₁.1, hH₂.1], by linarith [hH₁.2, hH₂.2]⟩
  have hmid' : (H₂ + H₁) / 2 ∈ Ioo (0 : ℝ) 1 := by rw [add_comm]; exact hmid
  have hpi : (4 * Real.pi / (2 * Real.pi)) * 2 * (1 / 4) = 1 := by
    rw [show 4 * Real.pi = 2 * (2 * Real.pi) by ring,
      mul_div_cancel_right₀ _ (by positivity)]
    norm_num
  revert j k
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp only [↓reduceIte, rhoWBMat_diag, cWB_diag, Complex.ofReal_re, mul_one]
    simpa [sq] using diag_b1_wb_aux hH₁ σ₁
  · simp only [one_ne_zero, ↓reduceIte, rhoWBMat_offdiag _ _ _ zero_ne_one, cWB_zero_one,
      Complex.ofReal_re]
    rw [b1Coeff_eq_pi_div hmid, rho12WB_def]
    have h2m : 2 * ((H₁ + H₂) / 2) + 1 = H₁ + H₂ + 1 := by ring
    rw [h2m]
    calc
      4 * (Real.pi / (2 * Real.Gamma (H₁ + H₂ + 1) * Real.sin ((H₁ + H₂) / 2 * Real.pi))) *
          (2 / Real.pi * ρ * σ₁ * σ₂ * Real.cos ((H₁ - 1 / 2) * Real.pi / 2) *
            Real.cos ((H₂ - 1 / 2) * Real.pi / 2) * Real.Gamma (H₁ + 1 / 2) *
            Real.Gamma (H₂ + 1 / 2) * wbConst H₁ * wbConst H₂)
        = (4 * Real.pi / (2 * Real.pi)) * 2 *
            (σ₁ * σ₂ * (ρ * (Real.cos ((H₁ - 1 / 2) * Real.pi / 2) *
              Real.cos ((H₂ - 1 / 2) * Real.pi / 2) * Real.Gamma (H₁ + 1 / 2) *
              Real.Gamma (H₂ + 1 / 2) * wbConst H₁ * wbConst H₂) /
              (Real.Gamma (H₁ + H₂ + 1) * Real.sin ((H₁ + H₂) / 2 * Real.pi)))) := by ring
      _ = _ := by
          rw [cos_mul_gamma_mul_wbConst_prod hH₁ hH₂]
          linear_combination
            (σ₁ * σ₂ * (ρ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
              Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi)) /
              (Real.Gamma (H₁ + H₂ + 1) * Real.sin ((H₁ + H₂) / 2 * Real.pi)))) * hpi
  · simp only [one_ne_zero, ↓reduceIte, rhoWBMat_offdiag _ _ _ one_ne_zero,
      cWB_one_zero, Complex.ofReal_re]
    rw [b1Coeff_eq_pi_div hmid', rho12WB_def]
    have h2m : 2 * ((H₂ + H₁) / 2) + 1 = H₁ + H₂ + 1 := by ring
    have hadd : (H₂ + H₁) / 2 * Real.pi = (H₁ + H₂) / 2 * Real.pi := by ring
    have hprod : Real.cos ((H₂ - 1 / 2) * Real.pi / 2) * Real.cos ((H₁ - 1 / 2) * Real.pi / 2) *
        Real.Gamma (H₂ + 1 / 2) * Real.Gamma (H₁ + 1 / 2) * wbConst H₂ * wbConst H₁ =
        Real.cos ((H₁ - 1 / 2) * Real.pi / 2) * Real.cos ((H₂ - 1 / 2) * Real.pi / 2) *
        Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2) * wbConst H₁ * wbConst H₂ := by ring
    rw [h2m, hadd]
    calc
      4 * (Real.pi / (2 * Real.Gamma (H₁ + H₂ + 1) * Real.sin ((H₁ + H₂) / 2 * Real.pi))) *
          (2 / Real.pi * ρ * σ₂ * σ₁ * Real.cos ((H₂ - 1 / 2) * Real.pi / 2) *
            Real.cos ((H₁ - 1 / 2) * Real.pi / 2) * Real.Gamma (H₂ + 1 / 2) *
            Real.Gamma (H₁ + 1 / 2) * wbConst H₂ * wbConst H₁)
        = (4 * Real.pi / (2 * Real.pi)) * 2 *
            (σ₂ * σ₁ * (ρ * (Real.cos ((H₂ - 1 / 2) * Real.pi / 2) *
              Real.cos ((H₁ - 1 / 2) * Real.pi / 2) * Real.Gamma (H₂ + 1 / 2) *
              Real.Gamma (H₁ + 1 / 2) * wbConst H₂ * wbConst H₁) /
              (Real.Gamma (H₁ + H₂ + 1) * Real.sin ((H₁ + H₂) / 2 * Real.pi)))) := by ring
      _ = _ := by
          rw [hprod, cos_mul_gamma_mul_wbConst_prod hH₁ hH₂]
          linear_combination
            (σ₂ * σ₁ * (ρ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
              Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi)) /
              (Real.Gamma (H₁ + H₂ + 1) * Real.sin ((H₁ + H₂) / 2 * Real.pi)))) * hpi
  · simp only [one_ne_zero, ↓reduceIte, rhoWBMat_diag, cWB_diag, Complex.ofReal_re, mul_one]
    simpa [sq] using diag_b1_wb_aux hH₂ σ₂

/-- Imaginary spectral-to-covariance identity with the paper's sign:
`4 b₂((H₁ + H₂)/2) Im(c^c_{12}) = σ₁ σ₂ eta12Paper`. -/
theorem four_mul_b2Coeff_mul_cCausal_im_eq_paper {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (hsum : H₁ + H₂ ≠ 1)
    (σ₁ σ₂ ρ : ℝ) :
    4 * b2Coeff ((H₁ + H₂) / 2) * (cCausal H₁ H₂ σ₁ σ₂ ρ 0 1).im =
      σ₁ * σ₂ * eta12Paper H₁ H₂ ρ := by
  have hmid : (H₁ + H₂) / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hH₁.1, hH₂.1], by linarith [hH₁.2, hH₂.2]⟩
  have hhalf : (H₁ + H₂) / 2 ≠ 1 / 2 := fun h ↦ hsum (by linarith)
  simp only [cCausal_zero_one, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, cexp_neg_I_pi_im]
  rw [b2Coeff_eq_pi_div hmid hhalf, eta12Paper_def]
  have h2m : 2 * ((H₁ + H₂) / 2) + 1 = H₁ + H₂ + 1 := by ring
  have hpi : 4 * Real.pi / (2 * (2 * Real.pi)) = 1 := by
    rw [show 2 * (2 * Real.pi) = 4 * Real.pi by ring, div_self (by positivity)]
  rw [h2m]
  calc
    4 * (Real.pi / (2 * Real.Gamma (H₁ + H₂ + 1) * Real.cos ((H₁ + H₂) / 2 * Real.pi))) *
        (1 / (2 * Real.pi) * ρ * σ₁ * σ₂ * Real.Gamma (H₁ + 1 / 2) *
          Real.Gamma (H₂ + 1 / 2) * causalConst H₁ * causalConst H₂ *
          Real.sin ((H₂ - H₁) * Real.pi / 2))
      = (4 * Real.pi / (2 * (2 * Real.pi))) *
          (σ₁ * σ₂ * (ρ * (Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2) *
            causalConst H₁ * causalConst H₂) /
            (Real.Gamma (H₁ + H₂ + 1) * Real.cos ((H₁ + H₂) / 2 * Real.pi)) *
            Real.sin ((H₂ - H₁) * Real.pi / 2))) := by ring
    _ = _ := by rw [hpi, one_mul, gamma_mul_causalConst_prod hH₁ hH₂]

/-- True imaginary spectral-to-covariance identity:
`-4 b₂((H_j + H_k)/2) Im(c^c_{jk}) = σ_j σ_k η^c_{jk}` whenever `H_j + H_k ≠ 1`. -/
theorem neg_four_mul_b2Coeff_mul_cCausal_im {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ ρ : ℝ) (j k : Fin 2)
    (hsum : (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂) ≠ 1) :
    let Hj := if j = 0 then H₁ else H₂
    let Hk := if k = 0 then H₁ else H₂
    let σj := if j = 0 then σ₁ else σ₂
    let σk := if k = 0 then σ₁ else σ₂
    (-4) * b2Coeff ((Hj + Hk) / 2) * (cCausal H₁ H₂ σ₁ σ₂ ρ j k).im =
      σj * σk * etaCausalMat H₁ H₂ ρ j k := by
  revert hsum
  revert j k
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · intro _
    simp only [↓reduceIte, cCausal_diag, etaCausalMat_diag, Complex.ofReal_im, mul_zero]
  · intro hsum
    simp only [one_ne_zero, ↓reduceIte, etaCausalMat_zero_one] at hsum ⊢
    have hp := four_mul_b2Coeff_mul_cCausal_im_eq_paper hH₁ hH₂ hsum σ₁ σ₂ ρ
    rw [eta12Paper_eq_neg_eta12Causal hsum] at hp
    linarith
  · intro hsum
    simp only [one_ne_zero, ↓reduceIte, etaCausalMat_one_zero] at hsum ⊢
    have hsum' : H₁ + H₂ ≠ 1 := fun h ↦ hsum (by linarith)
    have hp := four_mul_b2Coeff_mul_cCausal_im_eq_paper hH₁ hH₂ hsum' σ₁ σ₂ ρ
    rw [eta12Paper_eq_neg_eta12Causal hsum'] at hp
    have him : (cCausal H₁ H₂ σ₁ σ₂ ρ 1 0).im = -(cCausal H₁ H₂ σ₁ σ₂ ρ 0 1).im := by
      have hh := congr_arg Complex.im (cCausal_hermitian H₁ H₂ σ₁ σ₂ ρ 0 1)
      simpa using hh.symm
    rw [him, add_comm H₂ H₁]
    linarith
  · intro _
    simp only [one_ne_zero, ↓reduceIte, cCausal_diag, etaCausalMat_diag, Complex.ofReal_im,
      mul_zero]

/-- Logarithmic-branch (`H₁ + H₂ = 1`) imaginary spectral-to-covariance identity:
`4 Im(c^c_{jk}) = σ_j σ_k η^c_{jk}`. -/
theorem four_mul_cCausal_im_of_sum_one {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (hsum : H₁ + H₂ = 1)
    (σ₁ σ₂ ρ : ℝ) (j k : Fin 2) :
    let σj := if j = 0 then σ₁ else σ₂
    let σk := if k = 0 then σ₁ else σ₂
    4 * (cCausal H₁ H₂ σ₁ σ₂ ρ j k).im = σj * σk * etaCausalMat H₁ H₂ ρ j k := by
  have h01 : 4 * (cCausal H₁ H₂ σ₁ σ₂ ρ 0 1).im = σ₁ * σ₂ * eta12Causal H₁ H₂ ρ := by
    simp only [cCausal_zero_one, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, cexp_neg_I_pi_im]
    rw [eta12Causal_def, ite_eq_right_iff.mpr fun h ↦ absurd hsum h]
    have hG2 : Real.Gamma (H₁ + H₂ + 1) = 1 := by
      rw [hsum]; norm_num
    rw [hG2, one_mul]
    calc
      4 * (1 / (2 * Real.pi) * ρ * σ₁ * σ₂ * Real.Gamma (H₁ + 1 / 2) *
          Real.Gamma (H₂ + 1 / 2) * causalConst H₁ * causalConst H₂ *
          Real.sin ((H₂ - H₁) * Real.pi / 2))
        = σ₁ * σ₂ * (ρ * (Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2) *
            causalConst H₁ * causalConst H₂) / (Real.pi / 2) *
            Real.sin ((H₂ - H₁) * Real.pi / 2)) := by ring
      _ = _ := by rw [gamma_mul_causalConst_prod hH₁ hH₂]
  revert j k
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · simp only [↓reduceIte, cCausal_diag, etaCausalMat_diag, Complex.ofReal_im, mul_zero]
  · simpa using h01
  · simp only [one_ne_zero, ↓reduceIte, etaCausalMat_one_zero]
    have him : (cCausal H₁ H₂ σ₁ σ₂ ρ 1 0).im = -(cCausal H₁ H₂ σ₁ σ₂ ρ 0 1).im := by
      have hh := congr_arg Complex.im (cCausal_hermitian H₁ H₂ σ₁ σ₂ ρ 0 1)
      simpa using hh.symm
    rw [him]
    linarith
  · simp only [one_ne_zero, ↓reduceIte, cCausal_diag, etaCausalMat_diag, Complex.ofReal_im,
      mul_zero]

/-- Relation `η_{12} = -ρ_{12} tan(π(H₂ - H₁)/2) tan(π(H₁ + H₂)/2)` for causal 2D fBm away from
`H₁ + H₂ = 1`. -/
theorem eta12Causal_eq_neg_rho12Causal_mul_tan {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (hsum : H₁ + H₂ ≠ 1) (ρ : ℝ) :
    eta12Causal H₁ H₂ ρ =
      -rho12Causal H₁ H₂ ρ * Real.tan (Real.pi * (H₂ - H₁) / 2) *
        Real.tan (Real.pi * (H₁ + H₂) / 2) := by
  rw [eta12Causal_def, ite_eq_left_iff.mpr fun h ↦ absurd hsum h, rho12Causal_def,
    Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  have hcos_diff : Real.cos ((H₂ - H₁) * Real.pi / 2) ≠ 0 := by
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' <;>
      nlinarith [Real.pi_pos, hH₁.1, hH₁.2, hH₂.1, hH₂.2]
  have hsin_sum : Real.sin ((H₁ + H₂) / 2 * Real.pi) ≠ 0 := by
    have hmid : (H₁ + H₂) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hH₁.1, hH₂.1],
      by linarith [hH₁.2, hH₂.2]⟩
    rw [mul_comm]
    exact (sin_pi_hurst_pos hmid).ne'
  have h1 : Real.pi * (H₂ - H₁) / 2 = (H₂ - H₁) * Real.pi / 2 := by ring
  have h2 : Real.pi * (H₁ + H₂) / 2 = (H₁ + H₂) / 2 * Real.pi := by ring
  have h3 : (H₁ - H₂) * Real.pi / 2 = -((H₂ - H₁) * Real.pi / 2) := by ring
  rw [h1, h2, h3, Real.sin_neg]
  calc
    ρ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
          Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi)) /
        (Real.Gamma (H₁ + H₂ + 1) * Real.cos ((H₁ + H₂) / 2 * Real.pi)) *
        -Real.sin ((H₂ - H₁) * Real.pi / 2)
      = (ρ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
            Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi)) /
          (Real.Gamma (H₁ + H₂ + 1) * Real.cos ((H₁ + H₂) / 2 * Real.pi)) *
          -Real.sin ((H₂ - H₁) * Real.pi / 2)) *
          (Real.cos ((H₂ - H₁) * Real.pi / 2) / Real.cos ((H₂ - H₁) * Real.pi / 2)) *
          (Real.sin ((H₁ + H₂) / 2 * Real.pi) / Real.sin ((H₁ + H₂) / 2 * Real.pi)) := by
        rw [div_self hcos_diff, div_self hsin_sum, mul_one, mul_one]
    _ = -(ρ * Real.sqrt (Real.Gamma (2 * H₁ + 1) * Real.Gamma (2 * H₂ + 1) *
            Real.sin (H₁ * Real.pi) * Real.sin (H₂ * Real.pi)) /
          (Real.Gamma (H₁ + H₂ + 1) * Real.sin ((H₁ + H₂) / 2 * Real.pi)) *
          Real.cos ((H₂ - H₁) * Real.pi / 2)) *
          (Real.sin ((H₂ - H₁) * Real.pi / 2) / Real.cos ((H₂ - H₁) * Real.pi / 2)) *
          (Real.sin ((H₁ + H₂) / 2 * Real.pi) / Real.cos ((H₁ + H₂) / 2 * Real.pi)) := by ring

end Papers.arxiv_2509_07537
