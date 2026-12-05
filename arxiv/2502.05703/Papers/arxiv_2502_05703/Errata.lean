module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Subspace Splitting Fast Sampling from Gaussian Posterior Distributions of Linear Inverse
   Problems", arXiv:2502.05703, https://arxiv.org/abs/2502.05703. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05703.ComputedExamples

/-!
# Compiled-Source Discrepancy Counterexamples (`arXiv:2502.05703v1`)

This module provides compiling Lean 4 counterexamples on genuine positive-definite and Euclidean
carriers satisfying every standing assumption of Calvetti and Somersalo, *Subspace Splitting Fast
Sampling from Gaussian Posterior Distributions of Linear Inverse Problems* (`arXiv:2502.05703v1`,
2025), accompanying `README.md#formalization-notes`:

1. `erratum_bayes_display_counterexample`: line 176 writes `(b - A x)ᵀ Σ⁻¹ (x - A x)` instead
   of `(b - A x)ᵀ Σ⁻¹ (b - A x)`.
2. `erratum_cholesky_cov_counterexample`: line 196 writes `x = R⁻ᵀ w + μ` for `C = Rᵀ R`
   (yielding covariance `C⁻¹` instead of `C`).
3. `erratum_precision_factor_counterexample`: line 209 writes `x = G w + μ` for `P = C⁻¹ = Gᵀ G`
   (yielding covariance `G Gᵀ` instead of `C`).
4. `erratum_woodbury_mean_counterexample`: line 219 (`\label{post_cov2}`) writes
   `μ = x₀ + Γ Aᵀ (A Γ Aᵀ + Σ)⁻¹ b`, omitting `- A x₀`.
5. `erratum_rto_centered_error_counterexample`: line 270 (`\label{post uncertainty}`) writes
   `C Aᵀ Σ⁻¹ (η + Γ⁻¹ ν)` instead of `C (Aᵀ Σ⁻¹ η + Γ⁻¹ ν)`.
6. `erratum_eit_posterior_sign_counterexample`: line 863 writes `-(1/2) ‖A γ - r‖² + ‖L γ‖²`
   instead of `-(1/2) ‖A γ - r‖² - (1/2) ‖L γ‖²`.
7. `erratum_meg_invgamma_order_counterexample`: line 989 writes
   `InverseGamma(ϑ_ℓ + ‖x^ℓ‖²/2, β + n_ℓ/2)`, reversing the `(shape, scale)` parameter order
   defined on line 938 (`InverseGamma(β, ϑ_ℓ)`).

## Main declarations

* `Papers.«arxiv-2502.05703».{erratum_bayes_display_counterexample,
  erratum_cholesky_cov_counterexample, erratum_precision_factor_counterexample,
  erratum_woodbury_mean_counterexample, erratum_rto_centered_error_counterexample,
  erratum_eit_posterior_sign_counterexample, erratum_meg_invgamma_order_counterexample}`

## Source correspondence

Each theorem disproves the literal formula printed at the cited line of
`FastGaussianSampler.tex` (`arXiv:2502.05703v1`) on a concrete
intended-domain instance.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped RealInnerProductSpace Real

namespace Papers.arxiv_2502_05703

/-- **Erratum 1 (`FastGaussianSampler.tex`, line 176)**: for `m = n = 1`, `A = 1`, `Σ = 1`, `b = 2`,
`x = 1`, `(b - A x)ᵀ Σ⁻¹ (x - A x) = 0 ≠ 1 = (b - A x)ᵀ Σ⁻¹ (b - A x)`. -/
theorem erratum_bayes_display_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Sₘ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    Sₘ.PosDef ∧
      ⟪b - A.toEuclideanLin x, Sₘ⁻¹.toEuclideanLin (x - A.toEuclideanLin x)⟫ ≠
        mahalanobisSq Sₘ (b - A.toEuclideanLin x) := by
  intro A Sₘ b x
  refine ⟨Matrix.PosDef.one, ?_⟩
  rw [mahalanobisSq_def]
  simp [A, Sₘ, b, x, EuclideanSpace.norm_sq_eq]
  norm_num

/-- **Erratum 2 (`FastGaussianSampler.tex`, line 196)**: for `C = [[4]] = Rᵀ R` with `R = [[2]]`,
the covariance `R⁻¹ᵀ * R⁻¹ = [[1/4]]` of `R⁻ᵀ w + μ` disagrees with `C = [[4]]`. -/
theorem erratum_cholesky_cov_counterexample :
    let C : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    C.PosDef ∧ C = Rᵀ * R ∧ (R⁻¹)ᵀ * R⁻¹ ≠ C := by
  intro C R
  have hC : C.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 4)
  have hCR : C = Rᵀ * R := by
    ext i j; fin_cases i; fin_cases j; simp [C, R]; norm_num
  have hRinv : R⁻¹ = ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [R]
  refine ⟨hC, hCR, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  simp [hRinv, C] at h00
  norm_num at h00

/-- **Erratum 3 (`FastGaussianSampler.tex`, line 209)**: for `P = C⁻¹ = [[4]] = Gᵀ G` with
`G = [[2]]`, `C = [[1/4]]`, the covariance `G * Gᵀ = [[4]]` of `G w + μ` disagrees with `C`. -/
theorem erratum_precision_factor_counterexample :
    let P : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • 1
    let G : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := P⁻¹
    C.PosDef ∧ P = Gᵀ * G ∧ G * Gᵀ ≠ C := by
  intro P G C
  have hP : P.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 4)
  have hC : C.PosDef := hP.inv
  have hPG : P = Gᵀ * G := by
    ext i j; fin_cases i; fin_cases j; simp [P, G]; norm_num
  have hCval : C = (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [P]
  refine ⟨hC, hPG, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  simp [G, hCval] at h00
  norm_num at h00

/-- **Erratum 4 (`FastGaussianSampler.tex`, line 219, `\label{post_cov2}`)**: for `m = n = 1`,
`A = 1`, `Γ = 1`, `Σ = 1`, `x₀ = 1`, `b = 1`, `x₀ + Γ Aᵀ (A Γ Aᵀ + Σ)⁻¹ b = 3/2 ≠ 1 =
posteriorMean A Γ Σ x₀ b`. -/
theorem erratum_woodbury_mean_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Sₘ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    Γ.PosDef ∧ Sₘ.PosDef ∧
      x₀ + (Γ * Aᵀ * (A * Γ * Aᵀ + Sₘ)⁻¹).toEuclideanLin b ≠ posteriorMean A Γ Sₘ x₀ b := by
  intro A Γ Sₘ x₀ b
  have hMinv : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, fun h ↦ ?_⟩
  have h0 : (x₀ + (Γ * Aᵀ * (A * Γ * Aᵀ + Sₘ)⁻¹).toEuclideanLin b) 0 =
      (posteriorMean A Γ Sₘ x₀ b) 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h11 : (1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 = (2 : ℝ) • 1 := by
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  simp only [posteriorMean_def, posteriorCov_def, posteriorPrecision_def, A, Γ, Sₘ, x₀, b,
    Matrix.transpose_one, inv_one, Matrix.one_mul, Matrix.mul_one, h11, hMinv,
    PiLp.add_apply, Matrix.toLpLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
  norm_num at h0

/-- **Erratum 5 (`FastGaussianSampler.tex`, line 270, `\label{post uncertainty}`)**:
for `m = n = 1`, `A = 2`, `Σ = 1`, `Γ = 1`, `η = 0`, `ν = 1`,
`C Aᵀ Σ⁻¹ (η + Γ⁻¹ ν) = 2/5 ≠ 1/5 = C (Aᵀ Σ⁻¹ η + Γ⁻¹ ν)`. -/
theorem erratum_rto_centered_error_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Sₘ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := posteriorCov A Γ Sₘ
    let η : EuclideanSpace ℝ (Fin 1) := 0
    let ν : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    Γ.PosDef ∧ Sₘ.PosDef ∧
      (C * Aᵀ * Sₘ⁻¹).toEuclideanLin (η + Γ⁻¹.toEuclideanLin ν) ≠
        C.toEuclideanLin ((Aᵀ * Sₘ⁻¹).toEuclideanLin η + Γ⁻¹.toEuclideanLin ν) := by
  intro A Γ Sₘ C η ν
  have hP : posteriorPrecision A Γ Sₘ = (5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [posteriorPrecision_def, A, Γ, Sₘ]; norm_num
  have hC : C = (1 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp [C]; rw [posteriorCov_def, hP]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, fun h ↦ ?_⟩
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  simp [hC, A, Γ, Sₘ, η, ν] at h0

/-- **Erratum 6 (`FastGaussianSampler.tex`, line 863)**: for `A = 0`, `L = 1`, `r = 0`, `γ = 1`,
`-(1/2) ‖A γ - r‖² + ‖L γ‖² = 1 ≠ -1/2 = -(1/2) ‖A γ - r‖² - (1/2) ‖L γ‖²`. -/
theorem erratum_eit_posterior_sign_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let L : Matrix (Fin 1) (Fin 1) ℝ := 1
    let r : EuclideanSpace ℝ (Fin 1) := 0
    let γ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1];
    -(1 / 2 : ℝ) * ‖A.toEuclideanLin γ - r‖ ^ 2 + ‖L.toEuclideanLin γ‖ ^ 2 ≠
      -(1 / 2 : ℝ) * ‖A.toEuclideanLin γ - r‖ ^ 2 -
        (1 / 2 : ℝ) * ‖L.toEuclideanLin γ‖ ^ 2 := by
  intro A L r γ
  simp [A, L, r, γ, EuclideanSpace.norm_sq_eq]
  norm_num

/-- **Erratum 7 (`FastGaussianSampler.tex`, line 989 vs line 938)**: for `β = 1`, `n_ℓ = 2`,
`ϑ_ℓ = 4`, `‖x^ℓ‖² = 2` (shape `a = β + n_ℓ/2 = 2` and scale `r = ϑ_ℓ + ‖x^ℓ‖²/2 = 5`),
evaluating `inverseGammaPDFReal` at `θ = 1` gives `25 * e⁻⁵ ≠ (4/3) * e⁻²`, proving the
`(shape, scale)` swap is non-equivalent. -/
theorem erratum_meg_invgamma_order_counterexample :
    let β : ℝ := 1
    let n_l : ℕ := 2
    let ϑ : ℝ := 4
    let normXSq : ℝ := 2
    let a : ℝ := β + (n_l : ℝ) / 2
    let r : ℝ := ϑ + normXSq / 2
    0 < a ∧ 0 < r ∧ a ≠ r ∧
      TauCeti.Probability.inverseGammaPDFReal a r 1 ≠
        TauCeti.Probability.inverseGammaPDFReal r a 1 := by
  intro β n_l ϑ normXSq a r
  have ha : a = 2 := by dsimp [a, β, n_l]; norm_num
  have hr : r = 5 := by dsimp [r, ϑ, normXSq]; norm_num
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rw [ha, hr,
    TauCeti.Probability.inverseGammaPDFReal_of_pos (by norm_num) (by norm_num) (by norm_num),
    TauCeti.Probability.inverseGammaPDFReal_of_pos (by norm_num) (by norm_num) (by norm_num)]
  have hG2 : Real.Gamma 2 = 1 := by simp
  have hG5 : Real.Gamma 5 = 24 := by
    rw [show (5 : ℝ) = (4 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hG2, hG5]
  intro heq
  have hexp3 : (19 : ℝ) ≤ Real.exp 3 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 7
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have hmul := congrArg (fun t : ℝ ↦ t * (3 * Real.exp 5)) heq
  have h1 : (5 ^ (2 : ℝ) / 1 * 1 ^ (-(2 : ℝ) - 1) * Real.exp (-5 / 1)) * (3 * Real.exp 5) = 75 := by
    have hpow : (5 : ℝ) ^ (2 : ℝ) = 25 := by norm_num
    rw [hpow, Real.one_rpow, show (-5 : ℝ) / 1 = -5 by norm_num]
    calc
      25 / 1 * 1 * Real.exp (-5) * (3 * Real.exp 5) =
          75 * (Real.exp (-5) * Real.exp 5) := by ring
      _ = 75 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h2 : (2 ^ (5 : ℝ) / 24 * 1 ^ (-(5 : ℝ) - 1) * Real.exp (-2 / 1)) * (3 * Real.exp 5) =
      4 * Real.exp 3 := by
    have hpow : (2 : ℝ) ^ (5 : ℝ) = 32 := by norm_num
    rw [hpow, Real.one_rpow, show (-2 : ℝ) / 1 = -2 by norm_num]
    calc
      32 / 24 * 1 * Real.exp (-2) * (3 * Real.exp 5) =
          4 * (Real.exp (-2) * Real.exp 5) := by ring
      _ = 4 * Real.exp 3 := by rw [← Real.exp_add]; norm_num
  rw [h1, h2] at hmul
  linarith

end Papers.arxiv_2502_05703

end
