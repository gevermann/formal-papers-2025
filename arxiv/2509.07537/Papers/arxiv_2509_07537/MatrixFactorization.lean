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

public import Papers.arxiv_2509_07537.TimeDomainIntegrals

import Papers.arxiv_2509_07537.SpectralParams

/-!
# Well-Balanced 1D Normalization and Spectral-Amplitude Matrix Factorizations

Formalizes Appendix B (1D well-balanced fBm variance normalization `thm:well-balanced-constant`
and unit-time guard `Var[X*(t)] ≠ 1` for `|t| ≠ 1`) and Appendices A & C (`aMatrixCausal`,
`aMatrixWB`, and Hermitian factorizations `A A* = C_c` and `A A* = C_wb`) under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2509_07537

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

private lemma fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

private lemma covariance_eq_inner_of_integral_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Lp ℝ 2 P}
    (hU : ∫ ω, U ω ∂P = 0) (hV : ∫ ω, V ω ∂P = 0) : cov[U, V; P] = ⟪U, V⟫_ℝ := by
  rw [covariance_eq_sub (Lp.memLp U) (Lp.memLp V), hU, hV, mul_zero, sub_zero, L2.inner_def]
  exact integral_congr_ae (.of_forall fun ω ↦ by simp [RCLike.inner_apply, mul_comm])

/-! ### 1. Appendix B: Well-Balanced 1D fBm and Normalization Constant -/

section WellBalanced1D

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {B₁ : ℝ → Ω → ℝ} (hB : IsTwoSidedFBM (1 / 2) B₁ P) {H : ℝ} (hH : H ∈ Ioo (0 : ℝ) 1)

/-- Each `wb1DFbmL2` coordinate has expectation zero under `P`. -/
theorem integral_wb1DFbmL2_eq_zero (t : ℝ) : ∫ ω, wb1DFbmL2 hB hH t ω ∂P = 0 := by
  have := hB.isProbabilityMeasure
  rw [wb1DFbmL2_def]
  let U := hB.twoSidedWienerL2 (wbDiffKernelLp (H - 1 / 2) (abs_sub_half_lt_half hH) t)
  rw [integral_congr_ae (Lp.coeFn_smul (wbConst H) U)]
  change ∫ ω, (wbConst H • U ω) ∂P = 0
  simp only [smul_eq_mul]
  rw [integral_const_mul, hB.integral_twoSidedWienerL2_eq_zero, mul_zero]

/-- **Appendix B (`thm:well-balanced-constant`)**: exact covariance of `wb1DFbmL2`. -/
theorem covariance_wb1DFbmL2 (t s : ℝ) :
    cov[wb1DFbmL2 hB hH t, wb1DFbmL2 hB hH s; P] = twoSidedFbmCov H t s := by
  have := hB.isProbabilityMeasure
  rw [covariance_eq_inner_of_integral_eq_zero (integral_wb1DFbmL2_eq_zero hB hH t)
    (integral_wb1DFbmL2_eq_zero hB hH s), wb1DFbmL2_def, wb1DFbmL2_def, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, hB.inner_twoSidedWienerL2,
    inner_wbDiffKernelLp_eq_twoSidedFbmCov hH t s, norm_wbDiffKernelLp_one_sq hH]
  have hsq : wbConst H * wbConst H = wbConstSq H := by rw [← sq, wbConst_sq hH]
  have hne : wbConstSq H ≠ 0 := (wbConstSq_pos hH).ne'
  calc
    wbConst H * (wbConst H * ((wbConstSq H)⁻¹ * twoSidedFbmCov H t s))
        = (wbConst H * wbConst H) * (wbConstSq H)⁻¹ * twoSidedFbmCov H t s := by ring
    _ = wbConstSq H * (wbConstSq H)⁻¹ * twoSidedFbmCov H t s := by rw [hsq]
    _ = twoSidedFbmCov H t s := by rw [mul_inv_cancel₀ hne, one_mul]

/-- Exact variance `Var[X*(t)] = |t| ^ (2 * H)` of well-balanced 1D fBm. -/
theorem variance_wb1DFbmL2 (t : ℝ) : Var[wb1DFbmL2 hB hH t; P] = |t| ^ (2 * H) := by
  have := hB.isProbabilityMeasure
  rw [← covariance_self (Lp.memLp _).aemeasurable, covariance_wb1DFbmL2,
    twoSidedFbmCov_self hH.1.ne']

/-- Normalization at unit time: `Var[X*(1)] = 1`. -/
theorem variance_wb1DFbmL2_one : Var[wb1DFbmL2 hB hH 1; P] = 1 := by
  rw [variance_wb1DFbmL2, abs_one, Real.one_rpow]

/-- Counterexample guard for `main.tex:950`: `Var[X*(t)] ≠ 1` whenever `|t| ≠ 1`. -/
theorem variance_wb1DFbmL2_ne_one_of_ne {t : ℝ} (ht : |t| ≠ 1) :
    Var[wb1DFbmL2 hB hH t; P] ≠ 1 := by
  rw [variance_wb1DFbmL2]
  intro heq
  rcases eq_or_ne |t| 0 with h0 | hpos
  · rw [h0, Real.zero_rpow (by linarith [hH.1])] at heq; norm_num at heq
  · have hpos' : 0 < |t| := lt_of_le_of_ne (abs_nonneg t) hpos.symm
    have hlog : Real.log (|t| ^ (2 * H)) = Real.log 1 := congrArg Real.log heq
    rw [Real.log_rpow hpos', Real.log_one, mul_eq_zero] at hlog
    rcases hlog with h2H | hlog1
    · linarith [hH.1]
    · rcases Real.log_eq_zero.mp hlog1 with h0' | h1 | hn1
      · exact absurd h0' hpos
      · exact ht h1
      · linarith [abs_nonneg t]

end WellBalanced1D

/-! ### 2. Appendices A & C: Operator Factor Matrices `A` and `A A* = C` -/

section OperatorMatrices

/-- Complex amplitude matrix `A` (Eq. `eq:Amatrix` in Appendix A, with `1 / √(2π)` factor). -/
noncomputable def aMatrixCausal (H₁ H₂ σ₁ σ₂ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c₀ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.Gamma (H₁ + 1 / 2) * causalConst H₁
  let c₁ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.Gamma (H₂ + 1 / 2) * causalConst H₂
  let e₀ := Complex.exp (Complex.I * ((Real.pi / 2 * (3 / 2 - H₁) : ℝ) : ℂ))
  let e₁ := Complex.exp (Complex.I * ((Real.pi / 2 * (3 / 2 - H₂) : ℝ) : ℂ))
  Matrix.of ![![((σ₁ * c₀ : ℝ) : ℂ) * e₀, 0],
    ![((ρ * σ₂ * c₁ : ℝ) : ℂ) * e₁, ((Real.sqrt (1 - ρ ^ 2) * σ₂ * c₁ : ℝ) : ℂ) * e₁]]

/-- Complex amplitude matrix `A` for well-balanced 2D fBm (Eq. `eq:Amatrix_wb` in Appendix C,
with `√(2/π)` factor). -/
noncomputable def aMatrixWB (H₁ H₂ σ₁ σ₂ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c₀ := Real.sqrt (2 / Real.pi) * Real.cos ((H₁ - 1 / 2) * Real.pi / 2) *
    Real.Gamma (H₁ + 1 / 2) * wbConst H₁
  let c₁ := Real.sqrt (2 / Real.pi) * Real.cos ((H₂ - 1 / 2) * Real.pi / 2) *
    Real.Gamma (H₂ + 1 / 2) * wbConst H₂
  Matrix.of ![![Complex.I * ((σ₁ * c₀ : ℝ) : ℂ), 0],
    ![Complex.I * ((ρ * σ₂ * c₁ : ℝ) : ℂ),
      Complex.I * ((Real.sqrt (1 - ρ ^ 2) * σ₂ * c₁ : ℝ) : ℂ)]]

theorem aMatrixCausal_def (H₁ H₂ σ₁ σ₂ ρ : ℝ) :
    aMatrixCausal H₁ H₂ σ₁ σ₂ ρ =
      let c₀ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.Gamma (H₁ + 1 / 2) * causalConst H₁
      let c₁ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.Gamma (H₂ + 1 / 2) * causalConst H₂
      let e₀ := Complex.exp (Complex.I * ((Real.pi / 2 * (3 / 2 - H₁) : ℝ) : ℂ))
      let e₁ := Complex.exp (Complex.I * ((Real.pi / 2 * (3 / 2 - H₂) : ℝ) : ℂ))
      Matrix.of ![![((σ₁ * c₀ : ℝ) : ℂ) * e₀, 0],
        ![((ρ * σ₂ * c₁ : ℝ) : ℂ) * e₁, ((Real.sqrt (1 - ρ ^ 2) * σ₂ * c₁ : ℝ) : ℂ) * e₁]] := by
  rfl

theorem aMatrixWB_def (H₁ H₂ σ₁ σ₂ ρ : ℝ) :
    aMatrixWB H₁ H₂ σ₁ σ₂ ρ =
      let c₀ := Real.sqrt (2 / Real.pi) * Real.cos ((H₁ - 1 / 2) * Real.pi / 2) *
        Real.Gamma (H₁ + 1 / 2) * wbConst H₁
      let c₁ := Real.sqrt (2 / Real.pi) * Real.cos ((H₂ - 1 / 2) * Real.pi / 2) *
        Real.Gamma (H₂ + 1 / 2) * wbConst H₂
      Matrix.of ![![Complex.I * ((σ₁ * c₀ : ℝ) : ℂ), 0],
        ![Complex.I * ((ρ * σ₂ * c₁ : ℝ) : ℂ),
          Complex.I * ((Real.sqrt (1 - ρ ^ 2) * σ₂ * c₁ : ℝ) : ℂ)]] := by
  rfl

private lemma sqrt_two_pi_inv_sq : ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) ^ 2 = 1 / (2 * Real.pi) := by
  rw [inv_pow, Real.sq_sqrt (by positivity), one_div]

private lemma sqrt_two_div_pi_sq : (Real.sqrt (2 / Real.pi)) ^ 2 = 2 / Real.pi :=
  Real.sq_sqrt (by positivity)

private lemma mul_cexp_mul_star_mul_cexp (r₁ r₂ θ₁ θ₂ : ℝ) :
    ((r₁ : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ))) *
        star ((r₂ : ℂ) * Complex.exp (Complex.I * (θ₂ : ℂ))) =
      ((r₁ * r₂ : ℝ) : ℂ) * Complex.exp (-Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ)) := by
  rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal]
  have hexp : Complex.exp (Complex.I * (θ₁ : ℂ)) * Complex.exp (-Complex.I * (θ₂ : ℂ)) =
      Complex.exp (-Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc ((r₁ : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ))) *
          ((r₂ : ℂ) * Complex.exp (-Complex.I * (θ₂ : ℂ)))
      = ((r₁ * r₂ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (θ₁ : ℂ)) * Complex.exp (-Complex.I * (θ₂ : ℂ))) := by
        push_cast; ring
    _ = _ := by rw [hexp]

private lemma I_mul_mul_star_I_mul (r₁ r₂ : ℝ) :
    (Complex.I * (r₁ : ℂ)) * star (Complex.I * (r₂ : ℂ)) = ((r₁ * r₂ : ℝ) : ℂ) := by
  rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
  calc (Complex.I * (r₁ : ℂ)) * (-Complex.I * (r₂ : ℂ))
      = (-Complex.I ^ 2) * ((r₁ * r₂ : ℝ) : ℂ) := by push_cast; ring
    _ = ((r₁ * r₂ : ℝ) : ℂ) := by rw [Complex.I_sq]; ring

/-- **Appendix A (`A A* = C_c`)**: Hermitian factorization of `cCausal` via `aMatrixCausal`. -/
theorem aMatrixCausal_mul_conjTranspose {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (σ₁ σ₂ : ℝ)
    {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    aMatrixCausal H₁ H₂ σ₁ σ₂ ρ * (aMatrixCausal H₁ H₂ σ₁ σ₂ ρ).conjTranspose =
      Matrix.of (cCausal H₁ H₂ σ₁ σ₂ ρ) := by
  have h1ρ : ρ ^ 2 + (Real.sqrt (1 - ρ ^ 2)) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])]; ring
  ext j k
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply]
  rcases fin_two_cases j with rfl | rfl <;> rcases fin_two_cases k with rfl | rfl
  · simp only [aMatrixCausal, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_zero, mul_zero, add_zero, cCausal_diag, ↓reduceIte]
    rw [mul_cexp_mul_star_mul_cexp, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one]
    congr 1
    calc (σ₁ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.Gamma (H₁ + 1 / 2) * causalConst H₁)) *
          (σ₁ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.Gamma (H₁ + 1 / 2) * causalConst H₁))
        = σ₁ ^ 2 * ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 * (Real.Gamma (H₁ + 1 / 2)) ^ 2 *
            (causalConst H₁) ^ 2 := by ring
      _ = _ := by rw [sqrt_two_pi_inv_sq, causalConst_sq hH₁]; ring
  · simp only [aMatrixCausal, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, add_zero, cCausal_zero_one]
    rw [mul_cexp_mul_star_mul_cexp,
      show Real.pi / 2 * (3 / 2 - H₂) - Real.pi / 2 * (3 / 2 - H₁) =
        Real.pi / 2 * (H₁ - H₂) by ring]
    congr 2
    calc (σ₁ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.Gamma (H₁ + 1 / 2) * causalConst H₁)) *
          (ρ * σ₂ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.Gamma (H₂ + 1 / 2) * causalConst H₂))
        = ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 * ρ * σ₁ * σ₂ *
            Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2) *
            causalConst H₁ * causalConst H₂ := by ring
      _ = _ := by rw [sqrt_two_pi_inv_sq]
  · simp only [aMatrixCausal, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_zero, mul_zero, add_zero, cCausal_one_zero]
    rw [mul_cexp_mul_star_mul_cexp,
      show Real.pi / 2 * (3 / 2 - H₁) - Real.pi / 2 * (3 / 2 - H₂) =
        Real.pi / 2 * (H₂ - H₁) by ring]
    congr 2
    calc (ρ * σ₂ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.Gamma (H₂ + 1 / 2) * causalConst H₂)) *
          (σ₁ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.Gamma (H₁ + 1 / 2) * causalConst H₁))
        = ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 * ρ * σ₂ * σ₁ *
            Real.Gamma (H₂ + 1 / 2) * Real.Gamma (H₁ + 1 / 2) *
            causalConst H₂ * causalConst H₁ := by ring
      _ = _ := by rw [sqrt_two_pi_inv_sq]
  · simp only [aMatrixCausal, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      cCausal_diag, one_ne_zero, ↓reduceIte]
    rw [mul_cexp_mul_star_mul_cexp, mul_cexp_mul_star_mul_cexp, sub_self, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one, mul_one, ← Complex.ofReal_add]
    congr 1
    set c₁ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.Gamma (H₂ + 1 / 2) * causalConst H₂
    have hc₁ : c₁ * c₁ = 1 / (2 * Real.pi) * (Real.Gamma (H₂ + 1 / 2)) ^ 2 * causalConstSq H₂ := by
      calc c₁ * c₁ = ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 * (Real.Gamma (H₂ + 1 / 2)) ^ 2 *
            (causalConst H₂) ^ 2 := by dsimp only [c₁]; ring
        _ = _ := by rw [sqrt_two_pi_inv_sq, causalConst_sq hH₂]
    calc (ρ * σ₂ * c₁) * (ρ * σ₂ * c₁) +
          (Real.sqrt (1 - ρ ^ 2) * σ₂ * c₁) * (Real.sqrt (1 - ρ ^ 2) * σ₂ * c₁)
        = (ρ ^ 2 + (Real.sqrt (1 - ρ ^ 2)) ^ 2) * (σ₂ ^ 2 * (c₁ * c₁)) := by ring
      _ = 1 * (σ₂ ^ 2 * (1 / (2 * Real.pi) *
            (Real.Gamma (H₂ + 1 / 2)) ^ 2 * causalConstSq H₂)) := by
          rw [h1ρ, hc₁]
      _ = _ := by ring

/-- **Appendix C (`A A* = C_wb`)**: Hermitian factorization of `cWB` via `aMatrixWB`. -/
theorem aMatrixWB_mul_conjTranspose {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (σ₁ σ₂ : ℝ)
    {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    aMatrixWB H₁ H₂ σ₁ σ₂ ρ * (aMatrixWB H₁ H₂ σ₁ σ₂ ρ).conjTranspose =
      Matrix.of (cWB H₁ H₂ σ₁ σ₂ ρ) := by
  have h1ρ : ρ ^ 2 + (Real.sqrt (1 - ρ ^ 2)) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])]; ring
  ext j k
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply]
  rcases fin_two_cases j with rfl | rfl <;> rcases fin_two_cases k with rfl | rfl
  · simp only [aMatrixWB, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_zero,
      mul_zero, add_zero, cWB_diag, ↓reduceIte]
    rw [I_mul_mul_star_I_mul]
    congr 1
    set c₀ := Real.sqrt (2 / Real.pi) * Real.cos ((H₁ - 1 / 2) * Real.pi / 2) *
      Real.Gamma (H₁ + 1 / 2) * wbConst H₁
    calc (σ₁ * c₀) * (σ₁ * c₀)
        = (Real.sqrt (2 / Real.pi)) ^ 2 * σ₁ ^ 2 * (Real.cos ((H₁ - 1 / 2) * Real.pi / 2)) ^ 2 *
            (Real.Gamma (H₁ + 1 / 2)) ^ 2 * (wbConst H₁) ^ 2 := by dsimp only [c₀]; ring
      _ = _ := by rw [sqrt_two_div_pi_sq, wbConst_sq hH₁]
  · simp only [aMatrixWB, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
      add_zero, cWB_zero_one]
    rw [I_mul_mul_star_I_mul]
    congr 1
    calc (σ₁ * (Real.sqrt (2 / Real.pi) * Real.cos ((H₁ - 1 / 2) * Real.pi / 2) *
            Real.Gamma (H₁ + 1 / 2) * wbConst H₁)) *
          (ρ * σ₂ * (Real.sqrt (2 / Real.pi) * Real.cos ((H₂ - 1 / 2) * Real.pi / 2) *
            Real.Gamma (H₂ + 1 / 2) * wbConst H₂))
        = (Real.sqrt (2 / Real.pi)) ^ 2 * ρ * σ₁ * σ₂ *
            Real.cos ((H₁ - 1 / 2) * Real.pi / 2) * Real.cos ((H₂ - 1 / 2) * Real.pi / 2) *
            Real.Gamma (H₁ + 1 / 2) * Real.Gamma (H₂ + 1 / 2) * wbConst H₁ * wbConst H₂ := by ring
      _ = _ := by rw [sqrt_two_div_pi_sq]
  · simp only [aMatrixWB, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_zero,
      mul_zero, add_zero, cWB_one_zero]
    rw [I_mul_mul_star_I_mul]
    congr 1
    calc (ρ * σ₂ * (Real.sqrt (2 / Real.pi) * Real.cos ((H₂ - 1 / 2) * Real.pi / 2) *
            Real.Gamma (H₂ + 1 / 2) * wbConst H₂)) *
          (σ₁ * (Real.sqrt (2 / Real.pi) * Real.cos ((H₁ - 1 / 2) * Real.pi / 2) *
            Real.Gamma (H₁ + 1 / 2) * wbConst H₁))
        = (Real.sqrt (2 / Real.pi)) ^ 2 * ρ * σ₂ * σ₁ *
            Real.cos ((H₂ - 1 / 2) * Real.pi / 2) * Real.cos ((H₁ - 1 / 2) * Real.pi / 2) *
            Real.Gamma (H₂ + 1 / 2) * Real.Gamma (H₁ + 1 / 2) * wbConst H₂ * wbConst H₁ := by ring
      _ = _ := by rw [sqrt_two_div_pi_sq]
  · simp only [aMatrixWB, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, cWB_diag,
      one_ne_zero, ↓reduceIte]
    rw [I_mul_mul_star_I_mul, I_mul_mul_star_I_mul, ← Complex.ofReal_add]
    congr 1
    set c₁ := Real.sqrt (2 / Real.pi) * Real.cos ((H₂ - 1 / 2) * Real.pi / 2) *
      Real.Gamma (H₂ + 1 / 2) * wbConst H₂
    have hc₁ : c₁ * c₁ = 2 / Real.pi * (Real.cos ((H₂ - 1 / 2) * Real.pi / 2)) ^ 2 *
        (Real.Gamma (H₂ + 1 / 2)) ^ 2 * wbConstSq H₂ := by
      calc c₁ * c₁ = (Real.sqrt (2 / Real.pi)) ^ 2 *
            (Real.cos ((H₂ - 1 / 2) * Real.pi / 2)) ^ 2 *
            (Real.Gamma (H₂ + 1 / 2)) ^ 2 * (wbConst H₂) ^ 2 := by dsimp only [c₁]; ring
        _ = _ := by rw [sqrt_two_div_pi_sq, wbConst_sq hH₂]
    calc (ρ * σ₂ * c₁) * (ρ * σ₂ * c₁) +
          (Real.sqrt (1 - ρ ^ 2) * σ₂ * c₁) * (Real.sqrt (1 - ρ ^ 2) * σ₂ * c₁)
        = (ρ ^ 2 + (Real.sqrt (1 - ρ ^ 2)) ^ 2) * (σ₂ ^ 2 * (c₁ * c₁)) := by ring
      _ = 1 * (σ₂ ^ 2 * (2 / Real.pi * (Real.cos ((H₂ - 1 / 2) * Real.pi / 2)) ^ 2 *
            (Real.Gamma (H₂ + 1 / 2)) ^ 2 * wbConstSq H₂)) := by rw [h1ρ, hc₁]
      _ = _ := by ring

end OperatorMatrices

end Papers.arxiv_2509_07537
