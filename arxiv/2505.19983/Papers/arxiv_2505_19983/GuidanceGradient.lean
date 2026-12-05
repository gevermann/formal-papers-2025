module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Dazhi He, Feng Yang,
   Meixia Tao, Xiaodong Xu, Wenjun Zhang, Ping Zhang, "ICDM: Interference Cancellation Diffusion
   Models for Wireless Semantic Communications", arXiv:2505.19983 (v1),
   https://arxiv.org/abs/2505.19983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19983.MAPErrorBound
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Diffusion Score Identity and Bayesian Guidance Gradient Estimation

This module formalizes the forward diffusion perturbation, Tweedie's score identity, Bayesian
Gaussian marginalization for the channel transition likelihood, and the surrogate guidance
gradients from Sections III.A–B of Tong Wu et al., *ICDM: Interference Cancellation Diffusion
Models for Wireless Semantic Communications* (`arXiv:2505.19983v1`).

## Main declarations

- `Papers.arxiv_2505_19983.forwardDiffused`: the forward diffusion perturbation
  `x_t = √α_t x_T + √(1 - α_t) ε` (Eq. (15)).
- `Papers.arxiv_2505_19983.isotropicLogPDF`,
  `Papers.arxiv_2505_19983.log_multivariateGaussianPDFReal_isotropic`: exact identification of
  `Real.log (TauCeti.Probability.multivariateGaussianPDFReal m (v • 1) x)`.
- `Papers.arxiv_2505_19983.gradient_forward_diffusion_logPDF`,
  `Papers.arxiv_2505_19983.tweedie_denoising_identity`: the conditional log-density gradient
  `∇_{x_t} log q(x_t | x_T) = -(1 / √(1 - α_t)) ε` (Eq. (19)) and Tweedie's identity (Eq. (18)).
- `Papers.arxiv_2505_19983.guidanceZeta`, `Papers.arxiv_2505_19983.guidancePostVar`,
  `Papers.arxiv_2505_19983.jointGuidanceCov`, `Papers.arxiv_2505_19983.marginalGuidanceCov`,
  `Papers.arxiv_2505_19983.posDef_marginalGuidanceCov`: Bayesian Gaussian joint and marginal
  covariances `Θ̄_t` and `Θ_t` (Eqs. (20)–(22)) and positive definiteness of `Θ_t`.
- `Papers.arxiv_2505_19983.hasGradientAt_logMarginalGuidanceLikelihood`: exact gradient
  `∇_{v_t} log p(y | v_t, h_x) = ζ_t^2 Wᵀ Θ_t^{-1} (y / ζ_t - W v_t)` (Eq. (23)).
- `Papers.arxiv_2505_19983.surrogateGradX`, `Papers.arxiv_2505_19983.surrogateGradZ`,
  `Papers.arxiv_2505_19983.concatVec_surrogateGrad_eq_rescaled_marginalGrad`: closed-form
  surrogate guidance gradients `r̄_x, r̄_z` (Eqs. (24)–(26)) and their exact relation to Eq. (23).

## Source correspondence

- `ICDM-v1.tex` (`arXiv:2505.19983v1`):
  - Eqs. (15)–(19) (`ICDM-v1.tex:342-393`): `forwardDiffused`,
    `gradient_forward_diffusion_logPDF`, `tweedie_denoising_identity`.
  - Eqs. (20)–(23) (`ICDM-v1.tex:414-441`): `guidanceZeta`, `guidancePostVar`,
    `jointGuidanceCov`, `marginalGuidanceCov`, `posDef_marginalGuidanceCov`,
    `hasGradientAt_logMarginalGuidanceLikelihood`.
  - Eqs. (24)–(26) (`ICDM-v1.tex:446-472`): `surrogateZeta`, `surrogateGradX`,
    `surrogateGradZ`, `concatVec_surrogateGrad_eq_rescaled_marginalGrad`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix InnerProductSpace Real TauCeti.Probability
open scoped RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2505_19983

section ForwardDiffusion

variable {ι : Type*} [Fintype ι]

/-- Forward diffusion perturbation `x_t = √α_t x_T + √(1 - α_t) ε` (Eq. (15),
`ICDM-v1.tex:342`). -/
noncomputable def forwardDiffused (α_t : ℝ)
    (x_T ε : EuclideanSpace ℝ (ι ⊕ ι)) : EuclideanSpace ℝ (ι ⊕ ι) :=
  Real.sqrt α_t • x_T + Real.sqrt (1 - α_t) • ε

omit [Fintype ι] in
/-- Definitional unfolding of `forwardDiffused`. -/
theorem forwardDiffused_def (α_t : ℝ) (x_T ε : EuclideanSpace ℝ (ι ⊕ ι)) :
    forwardDiffused α_t x_T ε = Real.sqrt α_t • x_T + Real.sqrt (1 - α_t) • ε := rfl

/-- Closed-form log-density of an isotropic multivariate Gaussian `N(m, v I_{2k})` on
`EuclideanSpace ℝ (ι ⊕ ι)`. -/
noncomputable def isotropicLogPDF (m : EuclideanSpace ℝ (ι ⊕ ι)) (v : ℝ)
    (x : EuclideanSpace ℝ (ι ⊕ ι)) : ℝ :=
  -((Fintype.card (ι ⊕ ι) : ℝ) / 2) * Real.log (2 * Real.pi * v) -
    (1 / (2 * v)) * ‖x - m‖ ^ 2

/-- For `0 < v`, `Real.log (multivariateGaussianPDFReal m (v • 1) x)` coincides with
`isotropicLogPDF m v x`. -/
theorem log_multivariateGaussianPDFReal_isotropic [DecidableEq ι]
    (m : EuclideanSpace ℝ (ι ⊕ ι))
    {v : ℝ} (hv : 0 < v) (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal m
      (v • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) x) =
      isotropicLogPDF m v x := by
  let : Invertible v := invertibleOfNonzero hv.ne'
  have hdet : (v • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)).det = v ^ Fintype.card (ι ⊕ ι) := by
    simp
  have hinv : (v • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))⁻¹ =
      v⁻¹ • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
    rw [Matrix.inv_smul (k := v) (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (by simp), inv_one, invOf_eq_inv]
  have hquad : ⟪x - m, ((v • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))⁻¹).toEuclideanLin (x - m)⟫ =
      v⁻¹ * ‖x - m‖ ^ 2 := by
    have hvec : ((v • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))⁻¹).toEuclideanLin (x - m) =
        v⁻¹ • (x - m) := by
      ext j
      simp [hinv]
    rw [hvec, inner_smul_right, real_inner_self_eq_norm_sq]
  have hpdf : TauCeti.Probability.multivariateGaussianPDFReal m
      (v • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) x =
      Real.exp (isotropicLogPDF m v x) := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    rw [hdet, hquad, isotropicLogPDF, Real.exp_sub,
      mul_comm (-((Fintype.card (ι ⊕ ι) : ℝ) / 2)) (Real.log (2 * Real.pi * v)),
      Real.exp_mul, Real.exp_log (by positivity),
      ← Real.rpow_natCast v (Fintype.card (ι ⊕ ι)), ← Real.rpow_mul hv.le,
      Real.mul_rpow (by positivity) hv.le]
    congr 1
    · congr 1
      · congr 1
        ring
      · congr 1
        ring
    · rw [← Real.exp_neg]
      congr 1
      ring
  rw [hpdf, Real.log_exp]

/-- Exact gradient of `isotropicLogPDF m v` at `x`:
`∇_x log N(x; m, v I) = -(1 / v) • (x - m)`. -/
theorem hasGradientAt_isotropicLogPDF (m : EuclideanSpace ℝ (ι ⊕ ι)) (v : ℝ)
    (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    HasGradientAt (isotropicLogPDF m v) (-(1 / v) • (x - m)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hshift : HasFDerivAt (fun z : EuclideanSpace ℝ (ι ⊕ ι) ↦ z - m)
      (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).sub_const m
  have hnorm : HasFDerivAt (fun w : EuclideanSpace ℝ (ι ⊕ ι) ↦ ‖w - m‖ ^ 2)
      (fderivInnerCLM ℝ (x - m, x - m) ∘L
        (ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _)) x := by
    simpa only [real_inner_self_eq_norm_sq] using hshift.inner ℝ hshift
  have hsub := (hasFDerivAt_const
    (-((Fintype.card (ι ⊕ ι) : ℝ) / 2) * Real.log (2 * Real.pi * v)) x).sub
    (hnorm.const_mul (1 / (2 * v)))
  exact hsub.congr_fderiv (by
    ext δ
    simp [inner_sub_left, inner_sub_right, real_inner_comm]
    ring)

/-- **Conditional diffusion score identity** (Eq. (19), `ICDM-v1.tex:391`):
For `α_t < 1` and `x_t = forwardDiffused α_t x_T ε`,
`∇_{x_t} log q(x_t | x_T) = -(1 / √(1 - α_t)) • ε`. -/
theorem gradient_forward_diffusion_logPDF {α_t : ℝ} (hα : α_t < 1)
    (x_T ε : EuclideanSpace ℝ (ι ⊕ ι)) :
    gradient (isotropicLogPDF (Real.sqrt α_t • x_T) (1 - α_t))
      (forwardDiffused α_t x_T ε) =
      -(1 / Real.sqrt (1 - α_t)) • ε := by
  have h1 : 0 < 1 - α_t := sub_pos.mpr hα
  rw [(hasGradientAt_isotropicLogPDF (Real.sqrt α_t • x_T) (1 - α_t)
    (forwardDiffused α_t x_T ε)).gradient]
  have hdiff : forwardDiffused α_t x_T ε - Real.sqrt α_t • x_T = Real.sqrt (1 - α_t) • ε := by
    simp [forwardDiffused]
  rw [hdiff, smul_smul]
  congr 1
  have hsq : Real.sqrt (1 - α_t) ^ 2 = 1 - α_t := Real.sq_sqrt h1.le
  have hne : Real.sqrt (1 - α_t) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  calc
    -(1 / (1 - α_t)) * Real.sqrt (1 - α_t)
      = -(1 / Real.sqrt (1 - α_t) ^ 2) * Real.sqrt (1 - α_t) := by rw [hsq]
    _ = -(1 / Real.sqrt (1 - α_t)) := by field_simp [hne]

/-- **Tweedie denoising identity** (Eq. (18), `ICDM-v1.tex:386`):
`x_t + (1 - α_t) • ∇_{x_t} log q(x_t | x_T) = √α_t x_T` for `α_t ≠ 1`. -/
theorem tweedie_denoising_identity {α_t : ℝ} (hα : α_t ≠ 1)
    (x_T x_t : EuclideanSpace ℝ (ι ⊕ ι)) :
    x_t + (1 - α_t) •
      gradient (isotropicLogPDF (Real.sqrt α_t • x_T) (1 - α_t)) x_t =
      Real.sqrt α_t • x_T := by
  have hne : 1 - α_t ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  rw [(hasGradientAt_isotropicLogPDF (Real.sqrt α_t • x_T) (1 - α_t) x_t).gradient,
    smul_smul, one_div, mul_neg, mul_inv_cancel₀ hne, neg_one_smul]
  abel

end ForwardDiffusion

section GuidanceMarginalization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Bayesian posterior contraction factor `ζ_t = σ̂^2 / ((1 - α_t) + σ̂^2)` (Eq. (21),
`ICDM-v1.tex:421`). -/
noncomputable def guidanceZeta (σ_hat_sq α_t : ℝ) : ℝ :=
  σ_hat_sq / ((1 - α_t) + σ_hat_sq)

/-- Bayesian posterior variance `((1 - α_t) σ̂^2) / ((1 - α_t) + σ̂^2)` (Eq. (20),
`ICDM-v1.tex:414`). -/
noncomputable def guidancePostVar (σ_hat_sq α_t : ℝ) : ℝ :=
  (1 - α_t) * σ_hat_sq / ((1 - α_t) + σ_hat_sq)

/-- Joint Gaussian covariance `Θ̄_t` of `(v_T, y) | (v_t, h_x)` in Eq. (21)
(`ICDM-v1.tex:425-429`). -/
noncomputable def jointGuidanceCov
    (W : Matrix (ι ⊕ ι) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℝ)
    (W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (σ σ_hat_sq α_t : ℝ) :
    Matrix (((ι ⊕ ι) ⊕ (ι ⊕ ι)) ⊕ (ι ⊕ ι))
      (((ι ⊕ ι) ⊕ (ι ⊕ ι)) ⊕ (ι ⊕ ι)) ℝ :=
  let c := guidancePostVar σ_hat_sq α_t
  Matrix.fromBlocks
    (c • (1 : Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℝ))
    (c • Wᵀ)
    (c • W)
    ((σ ^ 2 / 2) • W_n ^ 2 + c • (W * Wᵀ))

/-- Marginal Gaussian covariance
`Θ_t = (σ^2 / 2) W_n^2 + ((1 - α_t) σ̂^2 / ((1 - α_t) + σ̂^2)) W Wᵀ`
of `y | (v_t, h_x)` in Eq. (22) (`ICDM-v1.tex:434`). -/
noncomputable def marginalGuidanceCov
    (W : Matrix (ι ⊕ ι) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℝ)
    (W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (σ σ_hat_sq α_t : ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  (σ ^ 2 / 2) • W_n ^ 2 + guidancePostVar σ_hat_sq α_t • (W * Wᵀ)

/-- The bottom-right marginal block of `jointGuidanceCov` equals `marginalGuidanceCov`
(`ICDM-v1.tex:431-435`). -/
theorem jointGuidanceCov_submatrix_inr
    (W : Matrix (ι ⊕ ι) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℝ)
    (W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (σ σ_hat_sq α_t : ℝ) :
    (jointGuidanceCov W W_n σ σ_hat_sq α_t).submatrix Sum.inr Sum.inr =
      marginalGuidanceCov W W_n σ σ_hat_sq α_t := by
  ext a b
  simp [jointGuidanceCov, marginalGuidanceCov]

/-- `marginalGuidanceCov` is Hermitian (symmetric). -/
theorem isHermitian_marginalGuidanceCov
    (W : Matrix (ι ⊕ ι) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℝ)
    {W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hSymm : W_n.IsHermitian)
    (σ σ_hat_sq α_t : ℝ) :
    (marginalGuidanceCov W W_n σ σ_hat_sq α_t).IsHermitian := by
  have hWnT : W_nᵀ = W_n := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hSymm
  have h1 : ((σ ^ 2 / 2) • W_n ^ 2).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_pow, hWnT]
  have h2 : (guidancePostVar σ_hat_sq α_t • (W * Wᵀ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  exact h1.add h2

/-- `marginalGuidanceCov` is positive definite whenever `σ ≠ 0`, `W_n` is symmetric and
invertible, `α_t ≤ 1`, and `0 ≤ σ_hat_sq`. -/
theorem posDef_marginalGuidanceCov
    (W : Matrix (ι ⊕ ι) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℝ)
    {W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hSymm : W_n.IsHermitian) (hWn : IsUnit W_n)
    {σ σ_hat_sq α_t : ℝ} (hσ : σ ≠ 0) (hα : α_t ≤ 1) (hσ_hat : 0 ≤ σ_hat_sq) :
    (marginalGuidanceCov W W_n σ σ_hat_sq α_t).PosDef := by
  have hWnT : W_nᵀ = W_n := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hSymm
  have hsq_symm : (W_n ^ 2).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_pow, hWnT]
  have hsq_pd : (W_n ^ 2).PosDef := by
    refine ⟨hsq_symm, fun x hx ↦ ?_⟩
    have hWx_ne : W_n *ᵥ x ≠ 0 := by
      intro hzero
      apply hx
      have hmul := congr_arg (W_n⁻¹ *ᵥ ·) hzero
      simpa [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hWn)] using hmul
    have hdot : star ⇑x ⬝ᵥ ((W_n ^ 2) *ᵥ ⇑x) = ∑ i, (W_n *ᵥ ⇑x) i ^ 2 := by
      simp only [sq, star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
      have hswap : (∑ a, ∑ b, ∑ m, x a * (W_n a m * (W_n m b * x b))) =
          ∑ m, ∑ a, ∑ b, x a * (W_n a m * (W_n m b * x b)) := by
        calc
          ∑ a, ∑ b, ∑ m, x a * (W_n a m * (W_n m b * x b))
            = ∑ a, ∑ m, ∑ b, x a * (W_n a m * (W_n m b * x b)) := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
          _ = ∑ m, ∑ a, ∑ b, x a * (W_n a m * (W_n m b * x b)) := Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun k _ ↦ ?_
      have hij : W_n i j = W_n j i := congr_fun (congr_fun hWnT j) i
      rw [hij]
      ring
    have hfin : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (W_n ^ 2) i j * xj) =
        star ⇑x ⬝ᵥ ((W_n ^ 2) *ᵥ ⇑x) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [hfin, hdot]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hWx_ne
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hterm1 : ((σ ^ 2 / 2) • W_n ^ 2).PosDef := hsq_pd.smul (by positivity)
  have hWWt_psd : (W * Wᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Matrix.posSemidef_conjTranspose_mul_self Wᵀ
  have hc_nonneg : 0 ≤ guidancePostVar σ_hat_sq α_t := by
    unfold guidancePostVar
    have h1 : 0 ≤ 1 - α_t := sub_nonneg.mpr hα
    positivity
  exact hterm1.add_posSemidef (hWWt_psd.smul hc_nonneg)

/-- Marginal Gaussian log-likelihood `-(1 / 2) ⟪y - ζ_t W v_t, Θ_t^{-1} (y - ζ_t W v_t)⟫`
up to additive constants (Eq. (22), `ICDM-v1.tex:433`). -/
noncomputable def logMarginalGuidanceLikelihood
    (W : Matrix (ι ⊕ ι) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℝ)
    (Θ_t : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (ζ_t : ℝ)
    (y : EuclideanSpace ℝ (ι ⊕ ι))
    (v_t : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) : ℝ :=
  -(1 / 2 : ℝ) *
    ⟪y - ζ_t • W.toEuclideanLin v_t, Θ_t⁻¹.toEuclideanLin (y - ζ_t • W.toEuclideanLin v_t)⟫

/-- **Exact guidance log-likelihood gradient** (Eq. (23), `ICDM-v1.tex:440`):
For symmetric `Θ_t` and `ζ_t ≠ 0`,
`∇_{v_t} log p(y | v_t, h_x) = ζ_t^2 Wᵀ Θ_t^{-1} (y / ζ_t - W v_t)`. -/
theorem hasGradientAt_logMarginalGuidanceLikelihood
    (W : Matrix (ι ⊕ ι) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℝ)
    {Θ_t : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hΘ : Θ_t.IsHermitian)
    {ζ_t : ℝ} (hζ : ζ_t ≠ 0)
    (y : EuclideanSpace ℝ (ι ⊕ ι))
    (v_t : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι))) :
    HasGradientAt (logMarginalGuidanceLikelihood W Θ_t ζ_t y)
      ((ζ_t ^ 2) • (Wᵀ * Θ_t⁻¹).toEuclideanLin ((1 / ζ_t) • y - W.toEuclideanLin v_t)) v_t := by
  have hΘinv_T : (Θ_t⁻¹)ᵀ = Θ_t⁻¹ := by
    have hΘT : Θ_tᵀ = Θ_t := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hΘ
    rw [Matrix.transpose_nonsing_inv, hΘT]
  let L : EuclideanSpace ℝ ((ι ⊕ ι) ⊕ (ι ⊕ ι)) →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
    ζ_t • W.toEuclideanLin.toContinuousLinearMap
  let M : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
    Θ_t⁻¹.toEuclideanLin.toContinuousLinearMap
  have hquad : ∀ u : EuclideanSpace ℝ (ι ⊕ ι),
      HasFDerivAt (fun z ↦ ⟪z, M z⟫) _ u := fun u ↦
    (hasFDerivAt_id u).inner ℝ M.hasFDerivAt
  have hres : HasFDerivAt (fun w ↦ y - L w) (0 - L) v_t :=
    (hasFDerivAt_const y v_t).sub L.hasFDerivAt
  have hcomp := ((hquad (y - L v_t)).comp v_t hres).const_mul (-(1 / 2 : ℝ))
  have hadj1 : ∀ δ, ⟪(Wᵀ * Θ_t⁻¹).toEuclideanLin (y - ζ_t • W.toEuclideanLin v_t), δ⟫ =
      ⟪Θ_t⁻¹.toEuclideanLin (y - ζ_t • W.toEuclideanLin v_t), W.toEuclideanLin δ⟫ := by
    intro δ
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toLpLin_apply, ← Matrix.mulVec_mulVec, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.transpose_apply]
    ring
  have hadj2 : ∀ δ, ⟪y - ζ_t • W.toEuclideanLin v_t, Θ_t⁻¹.toEuclideanLin (W.toEuclideanLin δ)⟫ =
      ⟪Θ_t⁻¹.toEuclideanLin (y - ζ_t • W.toEuclideanLin v_t), W.toEuclideanLin δ⟫ := by
    intro δ
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toLpLin_apply, Matrix.dotProduct_mulVec]
    rw [← Matrix.vecMul_transpose, hΘinv_T]
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hcomp.congr_fderiv (by
    ext δ
    have hvec : (ζ_t ^ 2) • (Wᵀ * Θ_t⁻¹).toEuclideanLin ((1 / ζ_t) • y - W.toEuclideanLin v_t) =
        ζ_t • (Wᵀ * Θ_t⁻¹).toEuclideanLin (y - ζ_t • W.toEuclideanLin v_t) := by
      rw [map_sub, map_smul, smul_sub]
      rw [map_sub, map_smul, smul_sub, smul_smul, smul_smul]
      congr 1
      · congr 1
        field_simp [hζ]
      · congr 1
        ring
    rw [hvec]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      zero_sub, smul_eq_mul, id_eq, L, M]
    change -(1 / 2 : ℝ) *
        (⟪y - ζ_t • W.toEuclideanLin v_t, Θ_t⁻¹.toEuclideanLin (-(ζ_t • W.toEuclideanLin δ))⟫ +
         ⟪-(ζ_t • W.toEuclideanLin δ), Θ_t⁻¹.toEuclideanLin (y - ζ_t • W.toEuclideanLin v_t)⟫) =
      ⟪ζ_t • (Wᵀ * Θ_t⁻¹).toEuclideanLin (y - ζ_t • W.toEuclideanLin v_t), δ⟫
    rw [map_neg, map_smul, inner_neg_right, inner_smul_right, inner_neg_left, inner_smul_left,
      conj_trivial, inner_smul_left, conj_trivial, real_inner_comm _ (W.toEuclideanLin δ),
      hadj1, hadj2]
    ring)

end GuidanceMarginalization

section SurrogateGradients

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Surrogate contraction factor `ζ_t = 1 / (2 - α_t)` corresponding to unit prior variance
`σ̂^2 = 1` (Eq. (25), `ICDM-v1.tex:452`). -/
noncomputable def surrogateZeta (α_t : ℝ) : ℝ :=
  1 / (2 - α_t)

/-- `guidanceZeta 1 α_t` reduces algebraically to `surrogateZeta α_t = 1 / (2 - α_t)`. -/
theorem guidanceZeta_one (α_t : ℝ) :
    guidanceZeta 1 α_t = surrogateZeta α_t := by
  simp only [guidanceZeta, surrogateZeta]
  ring_nf

/-- Closed-form guidance gradient estimate `r̄_x(x_t, z_t, y, h_x)` for the desired signal
(Eq. (26), `ICDM-v1.tex:469`). -/
noncomputable def surrogateGradX (P_x P_z : ℝ)
    (W_x W_z W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (α_t : ℝ) (x_t z_t y : EuclideanSpace ℝ (ι ⊕ ι)) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  let ζ_t := surrogateZeta α_t
  (Real.sqrt P_x * ζ_t ^ 2) •
    (W_xᵀ * (W_n ^ 2)⁻¹).toEuclideanLin
      ((1 / ζ_t) • y - Real.sqrt P_x • W_x.toEuclideanLin x_t -
        Real.sqrt P_z • W_z.toEuclideanLin z_t)

/-- Closed-form guidance gradient estimate `r̄_z(x_t, z_t, y, h_x)` for the interference
(Eq. (26), `ICDM-v1.tex:471`). -/
noncomputable def surrogateGradZ (P_x P_z : ℝ)
    (W_x W_z W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (α_t : ℝ) (x_t z_t y : EuclideanSpace ℝ (ι ⊕ ι)) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  let ζ_t := surrogateZeta α_t
  (Real.sqrt P_z * ζ_t ^ 2) •
    (W_zᵀ * (W_n ^ 2)⁻¹).toEuclideanLin
      ((1 / ζ_t) • y - Real.sqrt P_x • W_x.toEuclideanLin x_t -
        Real.sqrt P_z • W_z.toEuclideanLin z_t)

/-- **Surrogate-to-marginalized gradient identity** (Eqs. (23)–(26)):
Concatenating `(surrogateGradX, surrogateGradZ)` recovers `(σ^2 / 2) •` the exact guidance
gradient of Eq. (23) when `Θ_t = (σ^2 / 2) W_n^2` and `ζ_t = 1 / (2 - α_t)`. -/
theorem concatVec_surrogateGrad_eq_rescaled_marginalGrad
    {P_x P_z σ : ℝ} (hσ : σ ≠ 0)
    (W_x W_z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    {W_n : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hWn : IsUnit W_n)
    (α_t : ℝ) (x_t z_t y : EuclideanSpace ℝ (ι ⊕ ι)) :
    concatVec (surrogateGradX P_x P_z W_x W_z W_n α_t x_t z_t y)
        (surrogateGradZ P_x P_z W_x W_z W_n α_t x_t z_t y) =
      (σ ^ 2 / 2) •
        ((surrogateZeta α_t ^ 2) •
          ((jointChannelMatrix P_x P_z W_x W_z)ᵀ *
            ((σ ^ 2 / 2) • W_n ^ 2)⁻¹).toEuclideanLin
              ((1 / surrogateZeta α_t) • y -
                (jointChannelMatrix P_x P_z W_x W_z).toEuclideanLin (concatVec x_t z_t))) := by
  have hσ2 : σ ^ 2 / 2 ≠ 0 := by positivity
  let : Invertible (σ ^ 2 / 2) := invertibleOfNonzero hσ2
  have hinv : ((σ ^ 2 / 2) • W_n ^ 2)⁻¹ = (2 / σ ^ 2) • (W_n ^ 2)⁻¹ := by
    rw [Matrix.inv_smul (k := σ ^ 2 / 2) (W_n ^ 2)
      ((Matrix.isUnit_iff_isUnit_det _).mp (hWn.pow 2)), invOf_eq_inv]
    congr 1
    field_simp [hσ]
  rw [hinv, jointChannelMatrix_mulVec_concatVec]
  ext a
  rcases a with a | a
  · change (surrogateGradX P_x P_z W_x W_z W_n α_t x_t z_t y).ofLp a =
      (σ ^ 2 / 2) * (((surrogateZeta α_t ^ 2) •
        ((jointChannelMatrix P_x P_z W_x W_z)ᵀ * ((2 / σ ^ 2) • (W_n ^ 2)⁻¹)).toEuclideanLin
          ((1 / surrogateZeta α_t) • y -
            (Real.sqrt P_x • W_x.toEuclideanLin x_t +
              Real.sqrt P_z • W_z.toEuclideanLin z_t))).ofLp (Sum.inl a))
    simp only [surrogateGradX, jointChannelMatrix_apply, PiLp.smul_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply, Matrix.smul_apply,
      Sum.elim_inl, smul_eq_mul, sub_sub, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    set r := ((1 / surrogateZeta α_t) • y -
      (Real.sqrt P_x • W_x.toEuclideanLin x_t +
        Real.sqrt P_z • W_z.toEuclideanLin z_t)).ofLp j
    have h1 : σ ^ 2 / 2 * (2 / σ ^ 2) = 1 := by field_simp [hσ]
    calc
      Real.sqrt P_x * surrogateZeta α_t ^ 2 * (W_x k a * (W_n ^ 2)⁻¹ k j * r)
        = (σ ^ 2 / 2 * (2 / σ ^ 2)) *
            (Real.sqrt P_x * surrogateZeta α_t ^ 2 * (W_x k a * (W_n ^ 2)⁻¹ k j * r)) := by
          rw [h1, one_mul]
      _ = σ ^ 2 / 2 * (surrogateZeta α_t ^ 2 *
            (Real.sqrt P_x * W_x k a * (2 / σ ^ 2 * (W_n ^ 2)⁻¹ k j) * r)) := by ring
  · change (surrogateGradZ P_x P_z W_x W_z W_n α_t x_t z_t y).ofLp a =
      (σ ^ 2 / 2) * (((surrogateZeta α_t ^ 2) •
        ((jointChannelMatrix P_x P_z W_x W_z)ᵀ * ((2 / σ ^ 2) • (W_n ^ 2)⁻¹)).toEuclideanLin
          ((1 / surrogateZeta α_t) • y -
            (Real.sqrt P_x • W_x.toEuclideanLin x_t +
              Real.sqrt P_z • W_z.toEuclideanLin z_t))).ofLp (Sum.inr a))
    simp only [surrogateGradZ, jointChannelMatrix_apply, PiLp.smul_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply, Matrix.smul_apply,
      Sum.elim_inr, smul_eq_mul, sub_sub, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    set r := ((1 / surrogateZeta α_t) • y -
      (Real.sqrt P_x • W_x.toEuclideanLin x_t +
        Real.sqrt P_z • W_z.toEuclideanLin z_t)).ofLp j
    have h1 : σ ^ 2 / 2 * (2 / σ ^ 2) = 1 := by field_simp [hσ]
    calc
      Real.sqrt P_z * surrogateZeta α_t ^ 2 * (W_z k a * (W_n ^ 2)⁻¹ k j * r)
        = (σ ^ 2 / 2 * (2 / σ ^ 2)) *
            (Real.sqrt P_z * surrogateZeta α_t ^ 2 * (W_z k a * (W_n ^ 2)⁻¹ k j * r)) := by
          rw [h1, one_mul]
      _ = σ ^ 2 / 2 * (surrogateZeta α_t ^ 2 *
            (Real.sqrt P_z * W_z k a * (2 / σ ^ 2 * (W_n ^ 2)⁻¹ k j) * r)) := by ring

end SurrogateGradients

end Papers.arxiv_2505_19983
