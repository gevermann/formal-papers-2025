module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, "Mutual Information Estimation
via Score-to-Fisher Bridge for Nonlinear Gaussian Noise Channels", arXiv:2510.05496 (v3),
https://arxiv.org/abs/2510.05496. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_05496.ChannelScore
public import TauCeti.Probability.Moments.Covariance

/-!
# AWGN Minimum Mean-Square Error, Vincent's DSM Equivalence, and Brown's Identity

Formalization of the minimum mean-square error (MMSE), denoising score matching (DSM), Brown's
MMSE–Fisher relation, and the `O(1 / t²)` Fisher integrand decay sandwich on
`EuclideanSpace ℝ (Fin n)`:

1. **Pointwise & global MMSE and Vincent's DSM equivalence**: `awgnPointwiseMMSE`, `awgnMMSE`,
   `dsmPointwiseLoss`, `awgnFisherDivergence`, `dsmLoss`; conditional-expectation orthogonality,
   pointwise Pythagorean decomposition, pointwise Brown identity, Vincent's pointwise and
   integrated DSM identities, global optimality of `awgnScoreVec`, and the noise-perturbation
   change-of-variables equivalence.
2. **Global Brown's identity and `O(1 / t²)` Fisher integrand sandwich**: unconditional Lebesgue
   integrability of `awgnPointwiseMMSE` and `p_{Y_t} ‖s_{Y_t}‖²`; Brown's identity
   `mmse(t) + t² J(Y_t) = n t`; unconditional Vincent DSM decomposition; and the sandwich
   `0 ≤ n / t - J(Y_t) = mmse(t) / t² ≤ tr(Cov(X)) / t²`.

## Main declarations

- `Papers.«arxiv-2510.05496».awgnPointwiseMMSE`, `Papers.«arxiv-2510.05496».awgnMMSE`,
  `Papers.«arxiv-2510.05496».dsmPointwiseLoss`, `Papers.«arxiv-2510.05496».awgnFisherDivergence`,
  `Papers.«arxiv-2510.05496».dsmLoss`,
  `Papers.«arxiv-2510.05496».integral_inner_sub_awgnPosteriorMean_mul_isotropicGaussianPDF`,
  `Papers.«arxiv-2510.05496».integral_norm_sub_sq_mul_isotropicGaussianPDF_eq`,
  `Papers.«arxiv-2510.05496».awgnPointwiseMMSE_add_sq_mul_norm_awgnScoreVec_sq`,
  `Papers.«arxiv-2510.05496».dsmPointwiseLoss_eq`,
  `Papers.«arxiv-2510.05496».dsmLoss_eq_awgnFisherDivergence_add`,
  `Papers.«arxiv-2510.05496».dsmNoiseIntegral_eq_dsmDiffIntegral`.
- `Papers.«arxiv-2510.05496».integrable_awgnPointwiseMMSE`,
  `Papers.«arxiv-2510.05496».integrable_awgnMarginalPDF_mul_norm_awgnScoreVec_sq`,
  `Papers.«arxiv-2510.05496».awgnMMSE_add_sq_mul_awgnFisherInfo`,
  `Papers.«arxiv-2510.05496».awgnMMSE_eq_sub_sq_mul_awgnFisherInfo`,
  `Papers.«arxiv-2510.05496».dsmLoss_eq_awgnFisherDivergence_add_unconditional`,
  `Papers.«arxiv-2510.05496».dsmLoss_eq_awgnFisherDivergence_add_sub_awgnFisherInfo`,
  `Papers.«arxiv-2510.05496».awgnFisherIntegrand`,
  `Papers.«arxiv-2510.05496».awgnFisherIntegrand_eq_awgnMMSE_div_sq`,
  `Papers.«arxiv-2510.05496».awgnFisherIntegrand_nonneg`,
  `Papers.«arxiv-2510.05496».awgnFisherInfo_le_dim_div`,
  `Papers.«arxiv-2510.05496».integral_norm_sub_mean_sq_eq_trace_covMatrix`,
  `Papers.«arxiv-2510.05496».awgnMMSE_le_trace_covMatrix`,
  `Papers.«arxiv-2510.05496».awgnFisherIntegrand_sandwich`.

## Source correspondence

- Section II-C, Equations (8)–(9), Section II-F, Equations (15)–(18), and Section III-C
  (Vincent's DSM equivalence):
  `awgnPointwiseMMSE`, `awgnMMSE`, `dsmPointwiseLoss`, `awgnFisherDivergence`, `dsmLoss`,
  `dsmPointwiseLoss_eq`, `dsmLoss_eq_awgnFisherDivergence_add`,
  `dsmNoiseIntegral_eq_dsmDiffIntegral`.
- Section III-A, Equation (23) (`\label{eq:mmse-fisher-relation}`):
  `awgnMMSE_add_sq_mul_awgnFisherInfo`, `awgnMMSE_eq_sub_sq_mul_awgnFisherInfo`,
  `dsmLoss_eq_awgnFisherDivergence_add_sub_awgnFisherInfo`.
- Section III-B, Equation (25):
  `awgnFisherIntegrand`, `awgnFisherIntegrand_eq_awgnMMSE_div_sq`,
  `awgnFisherIntegrand_nonneg`, `awgnFisherInfo_le_dim_div`,
  `awgnMMSE_le_trace_covMatrix`, `awgnFisherIntegrand_sandwich`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_05496

open Filter InformationTheory InnerProductSpace MeasureTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Pointwise & Global MMSE and Vincent's DSM Equivalence -/

section MMSEAndDSM

/-- Pointwise (unnormalized) conditional mean-square error contribution at output `y`:
`∫ x, ‖x - E[X | Y_t = y]‖² M_t(y - x) ∂μ_X`. -/
def awgnPointwiseMMSE {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x, ‖x - awgnPosteriorMean μX t y‖ ^ 2 * isotropicGaussianPDF t (y - x) ∂μX

theorem awgnPointwiseMMSE_def {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    awgnPointwiseMMSE μX t = fun y ↦
      ∫ x, ‖x - awgnPosteriorMean μX t y‖ ^ 2 * isotropicGaussianPDF t (y - x) ∂μX := by rfl

@[simp, grind =]
theorem awgnPointwiseMMSE_apply {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    awgnPointwiseMMSE μX t y =
      ∫ x, ‖x - awgnPosteriorMean μX t y‖ ^ 2 * isotropicGaussianPDF t (y - x) ∂μX := by rfl

theorem awgnPointwiseMMSE_nonneg {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ awgnPointwiseMMSE μX t y :=
  integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (isotropicGaussianPDF_nonneg t (y - x))

/-- Minimum mean-square error `mmse(t) = E[‖X - E[X | Y_t]‖²] = ∫ y, awgnPointwiseMMSE μX t y`
of the AWGN channel at noise variance `t`. -/
def awgnMMSE {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) : ℝ :=
  ∫ y, awgnPointwiseMMSE μX t y

theorem awgnMMSE_def {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    awgnMMSE μX t = ∫ y, awgnPointwiseMMSE μX t y := by rfl

@[simp, grind =]
theorem awgnMMSE_apply {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    awgnMMSE μX t = ∫ y, awgnPointwiseMMSE μX t y := by rfl

theorem awgnMMSE_nonneg {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    0 ≤ awgnMMSE μX t :=
  integral_nonneg fun y ↦ awgnPointwiseMMSE_nonneg μX t y

/-- For any finite Borel measure `μ_X`, `x ↦ ⟪x - c, v⟫ * M_t(y - x)` is integrable. -/
theorem integrable_inner_sub_mul_isotropicGaussianPDF {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μX] (t : ℝ)
    (y c v : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ ⟪x - c, v⟫ * isotropicGaussianPDF t (y - x)) μX := by
  have hrew : (fun x ↦ ⟪x - c, v⟫ * isotropicGaussianPDF t (y - x)) =
      fun x ↦ ⟪isotropicGaussianPDF t (y - x) • (x - c), v⟫ :=
    funext fun x ↦ by rw [inner_smul_left, conj_trivial, mul_comm]
  rw [hrew]
  exact (integrable_isotropicGaussianPDF_smul_sub μX t y c).inner_const v

/-- For any finite Borel measure `μ_X`, `x ↦ ‖x - c‖² * M_t(y - x)` is integrable (with no moment
assumptions on `μ_X`). -/
theorem integrable_norm_sub_sq_mul_isotropicGaussianPDF {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μX] (t : ℝ)
    (y c : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ ‖x - c‖ ^ 2 * isotropicGaussianPDF t (y - x)) μX := by
  by_cases ht : 0 < t
  · have hquad : Integrable (fun x ↦ ‖x - y‖ ^ 2 * isotropicGaussianPDF t (y - x)) μX := by
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖x - y‖ ^ 2 * isotropicGaussianPDF t (y - x)) :=
        ((continuous_id.sub continuous_const).norm.pow 2).mul
          ((contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.comp
            (continuous_const.sub continuous_id))
      refine Integrable.of_bound hcont.aestronglyMeasurable
        ((2 * π * t) ^ (-(n : ℝ) / 2) * (2 * t)) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (isotropicGaussianPDF_nonneg t (y - x))),
        norm_sub_rev x y]
      exact norm_sq_mul_isotropicGaussianPDF_le ht (y - x)
    have hcross := (integrable_inner_sub_mul_isotropicGaussianPDF μX t y y (y - c)).const_mul 2
    have hconst := (integrable_isotropicGaussianPDF_sub μX t y).const_mul (‖y - c‖ ^ 2)
    have hsplit : (fun x ↦ ‖x - c‖ ^ 2 * isotropicGaussianPDF t (y - x)) =
        fun x ↦ (‖x - y‖ ^ 2 * isotropicGaussianPDF t (y - x) +
          2 * (⟪x - y, y - c⟫ * isotropicGaussianPDF t (y - x))) +
          ‖y - c‖ ^ 2 * isotropicGaussianPDF t (y - x) :=
      funext fun x ↦ by
        have hx : x - c = (x - y) + (y - c) := by abel
        rw [hx, norm_add_sq_real]; ring
    rw [hsplit]
    exact (hquad.add hcross).add hconst
  · have h0 : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - c‖ ^ 2 * isotropicGaussianPDF t (y - x)) =
        fun _ ↦ 0 :=
      funext fun x ↦ by rw [isotropicGaussianPDF_of_nonpos (le_of_not_gt ht), mul_zero]
    rw [h0]
    exact integrable_zero _ _ _

/-- **Pointwise conditional-expectation orthogonality**: for every Borel probability measure
`μ_X`, `t > 0`, and `y, v ∈ ℝ^n`,
`∫ x, ⟪x - E[X | Y_t = y], v⟫ * M_t(y - x) ∂μ_X = 0`. -/
theorem integral_inner_sub_awgnPosteriorMean_mul_isotropicGaussianPDF {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    {t : ℝ} (ht : 0 < t) (y v : EuclideanSpace ℝ (Fin n)) :
    ∫ x, ⟪x - awgnPosteriorMean μX t y, v⟫ * isotropicGaussianPDF t (y - x) ∂μX = 0 := by
  set m := awgnPosteriorMean μX t y
  have hpos : awgnMarginalPDF μX t y ≠ 0 := (awgnMarginalPDF_pos μX ht y).ne'
  have hrew : (fun x ↦ ⟪x - m, v⟫ * isotropicGaussianPDF t (y - x)) =
      fun x ↦ ⟪v, isotropicGaussianPDF t (y - x) • x⟫ -
        ⟪m, v⟫ * isotropicGaussianPDF t (y - x) :=
    funext fun x ↦ by
      rw [inner_sub_left, sub_mul, inner_smul_right, real_inner_comm x v, mul_comm]
  have hint1 : Integrable (fun x ↦ ⟪v, isotropicGaussianPDF t (y - x) • x⟫) μX :=
    (integrable_isotropicGaussianPDF_smul_id μX t y).const_inner v
  have hint2 : Integrable (fun x ↦ ⟪m, v⟫ * isotropicGaussianPDF t (y - x)) μX :=
    (integrable_isotropicGaussianPDF_sub μX t y).const_mul ⟪m, v⟫
  have hm_int : ∫ x, isotropicGaussianPDF t (y - x) • x ∂μX = awgnMarginalPDF μX t y • m := by
    dsimp only [m]
    rw [awgnPosteriorMean_apply, smul_inv_smul₀ hpos]
  rw [hrew, integral_sub hint1 hint2,
    integral_inner (integrable_isotropicGaussianPDF_smul_id μX t y) v,
    hm_int, inner_smul_right, real_inner_comm v m, integral_const_mul, ← awgnMarginalPDF_apply]
  ring

/-- **Pointwise Pythagorean decomposition** for the AWGN posterior mean: for any center `c ∈ ℝ^n`,
`∫ x, ‖x - c‖² M_t(y - x) ∂μ_X = awgnPointwiseMMSE μX t y + ‖E[X | Y_t = y] - c‖² p_{Y_t}(y)`. -/
theorem integral_norm_sub_sq_mul_isotropicGaussianPDF_eq {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    {t : ℝ} (ht : 0 < t) (y c : EuclideanSpace ℝ (Fin n)) :
    ∫ x, ‖x - c‖ ^ 2 * isotropicGaussianPDF t (y - x) ∂μX =
      awgnPointwiseMMSE μX t y + ‖awgnPosteriorMean μX t y - c‖ ^ 2 * awgnMarginalPDF μX t y := by
  set m := awgnPosteriorMean μX t y
  have h1 : Integrable (fun x ↦ ‖x - m‖ ^ 2 * isotropicGaussianPDF t (y - x)) μX :=
    integrable_norm_sub_sq_mul_isotropicGaussianPDF μX t y m
  have h2 : Integrable (fun x ↦ 2 * (⟪x - m, m - c⟫ * isotropicGaussianPDF t (y - x))) μX :=
    (integrable_inner_sub_mul_isotropicGaussianPDF μX t y m (m - c)).const_mul 2
  have h12 : Integrable (fun x ↦ ‖x - m‖ ^ 2 * isotropicGaussianPDF t (y - x) +
      2 * (⟪x - m, m - c⟫ * isotropicGaussianPDF t (y - x))) μX := h1.add h2
  have h3 : Integrable (fun x ↦ ‖m - c‖ ^ 2 * isotropicGaussianPDF t (y - x)) μX :=
    (integrable_isotropicGaussianPDF_sub μX t y).const_mul (‖m - c‖ ^ 2)
  have hsplit : (fun x ↦ ‖x - c‖ ^ 2 * isotropicGaussianPDF t (y - x)) =
      fun x ↦ (‖x - m‖ ^ 2 * isotropicGaussianPDF t (y - x) +
        2 * (⟪x - m, m - c⟫ * isotropicGaussianPDF t (y - x))) +
        ‖m - c‖ ^ 2 * isotropicGaussianPDF t (y - x) :=
    funext fun x ↦ by
      have hx : x - c = (x - m) + (m - c) := by abel
      rw [hx, norm_add_sq_real]; ring
  rw [hsplit, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
    integral_inner_sub_awgnPosteriorMean_mul_isotropicGaussianPDF μX ht y (m - c),
    mul_zero, add_zero, integral_const_mul, ← awgnPointwiseMMSE_apply, ← awgnMarginalPDF_apply]

/-- **Pointwise Brown / MMSE–Fisher identity** at every `y ∈ ℝ^n` (`t > 0`):
`awgnPointwiseMMSE μX t y + t² * (p_{Y_t}(y) * ‖s_{Y_t}(y)‖²) = ∫ x, ‖x - y‖² M_t(y - x) ∂μ_X`. -/
theorem awgnPointwiseMMSE_add_sq_mul_norm_awgnScoreVec_sq {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    awgnPointwiseMMSE μX t y + t ^ 2 * (awgnMarginalPDF μX t y * ‖awgnScoreVec μX t y‖ ^ 2) =
      ∫ x, ‖x - y‖ ^ 2 * isotropicGaussianPDF t (y - x) ∂μX := by
  rw [integral_norm_sub_sq_mul_isotropicGaussianPDF_eq μX ht y y]
  have htweedie : awgnPosteriorMean μX t y - y = t • awgnScoreVec μX t y := by
    rw [awgnPosteriorMean_eq_add_smul_awgnScoreVec μX ht y, add_sub_cancel_left]
  rw [htweedie, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
  ring

/-- Pointwise denoising score matching (DSM) loss contribution at channel output `y` for a
candidate score vector field `s_θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`:
`∫ x, ‖s_θ(y) + t⁻¹ • (y - x)‖² M_t(y - x) ∂μ_X`. -/
def dsmPointwiseLoss {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x, ‖sθ y + t⁻¹ • (y - x)‖ ^ 2 * isotropicGaussianPDF t (y - x) ∂μX

theorem dsmPointwiseLoss_def {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    dsmPointwiseLoss μX t sθ = fun y ↦
      ∫ x, ‖sθ y + t⁻¹ • (y - x)‖ ^ 2 * isotropicGaussianPDF t (y - x) ∂μX := by rfl

@[simp, grind =]
theorem dsmPointwiseLoss_apply {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    dsmPointwiseLoss μX t sθ y =
      ∫ x, ‖sθ y + t⁻¹ • (y - x)‖ ^ 2 * isotropicGaussianPDF t (y - x) ∂μX := by rfl

theorem dsmPointwiseLoss_nonneg {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ dsmPointwiseLoss μX t sθ y :=
  integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (isotropicGaussianPDF_nonneg t (y - x))

/-- **Vincent's pointwise denoising score matching (DSM) identity**: for every Borel probability
measure `μ_X`, `t > 0`, score model `s_θ : ℝ^n → ℝ^n`, and `y ∈ ℝ^n`,
`dsmPointwiseLoss μX t sθ y = ‖sθ y - s_{Y_t}(y)‖² * p_{Y_t}(y) + (t⁻¹)² * awgnPointwiseMMSE μX t y`
where the second term is independent of `s_θ`. -/
theorem dsmPointwiseLoss_eq {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t)
    (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    dsmPointwiseLoss μX t sθ y =
      ‖sθ y - awgnScoreVec μX t y‖ ^ 2 * awgnMarginalPDF μX t y +
        t⁻¹ ^ 2 * awgnPointwiseMMSE μX t y := by
  have hpt (x : EuclideanSpace ℝ (Fin n)) :
      ‖sθ y + t⁻¹ • (y - x)‖ ^ 2 * isotropicGaussianPDF t (y - x) =
        t⁻¹ ^ 2 * (‖x - (y + t • sθ y)‖ ^ 2 * isotropicGaussianPDF t (y - x)) := by
    have hvec : sθ y + t⁻¹ • (y - x) = -(t⁻¹ • (x - (y + t • sθ y))) := by
      rw [← smul_neg, neg_sub, sub_eq_add_neg (y + t • sθ y) x, add_comm y (t • sθ y),
        add_assoc, smul_add, inv_smul_smul₀ ht.ne', ← sub_eq_add_neg]
    rw [hvec, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), mul_pow, mul_assoc]
  have hdiff : awgnPosteriorMean μX t y - (y + t • sθ y) =
      -(t • (sθ y - awgnScoreVec μX t y)) := by
    rw [awgnPosteriorMean_eq_add_smul_awgnScoreVec μX ht y, smul_sub]
    abel
  rw [dsmPointwiseLoss_apply]
  simp_rw [hpt]
  rw [integral_const_mul, integral_norm_sub_sq_mul_isotropicGaussianPDF_eq μX ht y (y + t • sθ y),
    hdiff, norm_neg, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
  field_simp [ht.ne']
  ring

/-- At the true score `s_θ = awgnScoreVec μX t`, the pointwise DSM loss equals
`t⁻¹ ^ 2 * awgnPointwiseMMSE μX t y`. -/
theorem dsmPointwiseLoss_awgnScoreVec {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    dsmPointwiseLoss μX t (awgnScoreVec μX t) y = t⁻¹ ^ 2 * awgnPointwiseMMSE μX t y := by
  rw [dsmPointwiseLoss_eq μX ht (awgnScoreVec μX t) y, sub_self, norm_zero, sq, zero_mul,
    zero_mul, zero_add]

/-- Pointwise optimality of the true score `awgnScoreVec μX t` for `dsmPointwiseLoss`. -/
theorem dsmPointwiseLoss_awgnScoreVec_le {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t)
    (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    dsmPointwiseLoss μX t (awgnScoreVec μX t) y ≤ dsmPointwiseLoss μX t sθ y := by
  rw [dsmPointwiseLoss_awgnScoreVec μX ht y, dsmPointwiseLoss_eq μX ht sθ y]
  exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (awgnMarginalPDF_nonneg μX t y))

/-- Fisher divergence `E_{y ∼ p_{Y_t}}[‖s_θ(y) - s_{Y_t}(y)‖²]` between a score model `s_θ` and
the true AWGN output score `awgnScoreVec μX t`. -/
def awgnFisherDivergence {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, ‖sθ y - awgnScoreVec μX t y‖ ^ 2 * awgnMarginalPDF μX t y

theorem awgnFisherDivergence_def {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    awgnFisherDivergence μX t sθ =
      ∫ y, ‖sθ y - awgnScoreVec μX t y‖ ^ 2 * awgnMarginalPDF μX t y := by rfl

@[simp, grind =]
theorem awgnFisherDivergence_apply {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    awgnFisherDivergence μX t sθ =
      ∫ y, ‖sθ y - awgnScoreVec μX t y‖ ^ 2 * awgnMarginalPDF μX t y := by rfl

theorem awgnFisherDivergence_nonneg {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    0 ≤ awgnFisherDivergence μX t sθ :=
  integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (awgnMarginalPDF_nonneg μX t y)

theorem awgnFisherDivergence_self {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    awgnFisherDivergence μX t (awgnScoreVec μX t) = 0 := by
  simp

/-- Integrated denoising score matching (DSM) objective
`L_t(θ) = ∫ y, dsmPointwiseLoss μX t sθ y`. -/
def dsmLoss {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, dsmPointwiseLoss μX t sθ y

theorem dsmLoss_def {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    dsmLoss μX t sθ = ∫ y, dsmPointwiseLoss μX t sθ y := by rfl

@[simp, grind =]
theorem dsmLoss_apply {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    dsmLoss μX t sθ = ∫ y, dsmPointwiseLoss μX t sθ y := by rfl

theorem dsmLoss_nonneg {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    0 ≤ dsmLoss μX t sθ :=
  integral_nonneg fun y ↦ dsmPointwiseLoss_nonneg μX t sθ y

/-- **Vincent's integrated denoising score matching (DSM) equivalence**:
`dsmLoss μX t sθ = awgnFisherDivergence μX t sθ + (t⁻¹)² * awgnMMSE μX t`, decomposing the DSM
loss into the Fisher divergence to the true score plus an `s_θ`-independent MMSE constant. -/
theorem dsmLoss_eq_awgnFisherDivergence_add {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    {t : ℝ} (ht : 0 < t) (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hF : Integrable (fun y ↦ ‖sθ y - awgnScoreVec μX t y‖ ^ 2 * awgnMarginalPDF μX t y) volume)
    (hM : Integrable (awgnPointwiseMMSE μX t) volume) :
    dsmLoss μX t sθ = awgnFisherDivergence μX t sθ + t⁻¹ ^ 2 * awgnMMSE μX t := by
  rw [dsmLoss_def]
  simp_rw [dsmPointwiseLoss_eq μX ht sθ]
  rw [integral_add hF (hM.const_mul (t⁻¹ ^ 2)), integral_const_mul, ← awgnFisherDivergence_def,
    ← awgnMMSE_def]

/-- Minimum value of the integrated DSM loss attained by the true score `awgnScoreVec μX t`. -/
theorem dsmLoss_awgnScoreVec {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) :
    dsmLoss μX t (awgnScoreVec μX t) = t⁻¹ ^ 2 * awgnMMSE μX t := by
  rw [dsmLoss_def]
  simp_rw [dsmPointwiseLoss_awgnScoreVec μX ht]
  rw [integral_const_mul, ← awgnMMSE_def]

/-- Global optimality of the true score `awgnScoreVec μX t` for the integrated DSM loss
`dsmLoss μX t`. -/
theorem dsmLoss_awgnScoreVec_le {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t)
    (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hF : Integrable (fun y ↦ ‖sθ y - awgnScoreVec μX t y‖ ^ 2 * awgnMarginalPDF μX t y) volume)
    (hM : Integrable (awgnPointwiseMMSE μX t) volume) :
    dsmLoss μX t (awgnScoreVec μX t) ≤ dsmLoss μX t sθ := by
  rw [dsmLoss_awgnScoreVec μX ht, dsmLoss_eq_awgnFisherDivergence_add μX ht sθ hF hM]
  exact le_add_of_nonneg_left (awgnFisherDivergence_nonneg μX t sθ)

private lemma isotropicGaussianPDF_one_eq_pow_mul_sq {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (ε : EuclideanSpace ℝ (Fin n)) :
    isotropicGaussianPDF 1 ε = σ ^ n * isotropicGaussianPDF (σ ^ 2) (σ • ε) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  rw [isotropicGaussianPDF_apply one_pos, isotropicGaussianPDF_apply hσ2,
    finrank_euclideanSpace_fin, norm_smul, Real.norm_of_nonneg hσ.le, mul_pow,
    show -(σ ^ 2 * ‖ε‖ ^ 2) / (2 * σ ^ 2) = -‖ε‖ ^ 2 / (2 * 1) by field_simp [hσ.ne'],
    mul_one, ← mul_assoc]
  congr 1
  rw [Real.mul_rpow (x := 2 * π) (y := σ ^ 2) (by positivity) (by positivity),
    ← Real.rpow_natCast σ n, ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le,
    show ((2 : ℕ) : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by push_cast; ring,
    ← mul_assoc, mul_comm (σ ^ (n : ℝ)) ((2 * π) ^ (-(n : ℝ) / 2)),
    mul_assoc, ← Real.rpow_add hσ, add_neg_cancel, Real.rpow_zero, mul_one]

/-- Equivalence between the standard-normal noise form `E_ε[‖s_θ(w + σ ε) + ε / σ‖²]` and the
shifted-sample difference form `∫ v, ‖s_θ(v) + (v - w) / σ²‖² M_{σ²}(v - w)` of the DSM loss
for `σ > 0` and any input sample `w ∈ ℝ^n`. -/
theorem dsmNoiseIntegral_eq_dsmDiffIntegral {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (w : EuclideanSpace ℝ (Fin n))
    (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ∫ ε, ‖sθ (w + σ • ε) + σ⁻¹ • ε‖ ^ 2 * isotropicGaussianPDF 1 ε =
      ∫ v, ‖sθ v + (σ ^ 2)⁻¹ • (v - w)‖ ^ 2 * isotropicGaussianPDF (σ ^ 2) (v - w) := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ ‖sθ (w + z) + (σ ^ 2)⁻¹ • z‖ ^ 2 * isotropicGaussianPDF (σ ^ 2) z
  have hrhs : ∫ v, ‖sθ v + (σ ^ 2)⁻¹ • (v - w)‖ ^ 2 * isotropicGaussianPDF (σ ^ 2) (v - w) =
      ∫ z, g z := by
    have hrew : (fun v ↦ ‖sθ v + (σ ^ 2)⁻¹ • (v - w)‖ ^ 2 *
        isotropicGaussianPDF (σ ^ 2) (v - w)) = fun v ↦ g (v - w) :=
      funext fun v ↦ by dsimp only [g]; rw [add_sub_cancel]
    rw [hrew, integral_sub_right_eq_self g w]
  have hlhs : (fun ε ↦ ‖sθ (w + σ • ε) + σ⁻¹ • ε‖ ^ 2 * isotropicGaussianPDF 1 ε) =
      fun ε ↦ σ ^ n * g (σ • ε) :=
    funext fun ε ↦ by
      dsimp only [g]
      have hsmul : (σ ^ 2)⁻¹ • (σ • ε) = σ⁻¹ • ε := by
        rw [smul_smul, sq, mul_inv, mul_assoc, inv_mul_cancel₀ hσ.ne', mul_one]
      rw [hsmul, isotropicGaussianPDF_one_eq_pow_mul_sq hσ ε]
      ring
  rw [hrhs, hlhs, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume g σ (hR := hσ.le),
    finrank_euclideanSpace_fin, smul_eq_mul,
    mul_inv_cancel_left₀ (pow_ne_zero n hσ.ne')]

end MMSEAndDSM

/-! ### 2. Global Brown's Identity and `O(1 / t²)` Fisher Integrand Sandwich -/

section BrownMMSEFisher

/-- For every `x ∈ ℝ^n` and `t > 0`, integrating `‖x - y‖² M_t(y - x)` with respect to `y` over
`EuclideanSpace ℝ (Fin n)` yields `n * t`. -/
theorem integral_norm_sub_sq_mul_isotropicGaussianPDF_volume {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y : EuclideanSpace ℝ (Fin n), ‖x - y‖ ^ 2 * isotropicGaussianPDF t (y - x) =
      (n : ℝ) * t := by
  have hshift :
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ 2 * isotropicGaussianPDF t (y - x)) =
        fun y ↦ (fun z ↦ ‖z‖ ^ 2 * isotropicGaussianPDF t z) (y - x) :=
    funext fun y ↦ by rw [norm_sub_rev x y]
  rw [hshift, integral_sub_right_eq_self (fun z ↦ ‖z‖ ^ 2 * isotropicGaussianPDF t z) x]
  simpa [densitySecondMoment_def, awgnNoisePDF_apply] using
    densitySecondMoment_awgnNoisePDF (n := n) ht

private lemma integrable_prod_norm_sub_sq_mul_isotropicGaussianPDF {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.2 - p.1‖ ^ 2 * isotropicGaussianPDF t (p.1 - p.2)) (volume.prod μX) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.2 - p.1‖ ^ 2 * isotropicGaussianPDF t (p.1 - p.2)) :=
    ((continuous_snd.sub continuous_fst).norm.pow 2).mul
      ((contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.comp
        (continuous_fst.sub continuous_snd))
  refine (integrable_prod_iff' hcont.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
  · have hshift :
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ 2 * isotropicGaussianPDF t (y - x)) =
          fun y ↦ (fun z ↦ ‖z‖ ^ 2 * isotropicGaussianPDF t z) (y - x) :=
      funext fun y ↦ by rw [norm_sub_rev x y]
    rw [hshift]
    simpa [awgnNoisePDF_apply] using
      ((hasFiniteSecondMoment_awgnNoisePDF (n := n) ht).2).comp_sub_right x
  · have hnorm : (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∫ y : EuclideanSpace ℝ (Fin n), ‖‖x - y‖ ^ 2 * isotropicGaussianPDF t (y - x)‖) =
        fun _ ↦ (n : ℝ) * t := by
      funext x
      have hpt : (fun y : EuclideanSpace ℝ (Fin n) ↦
          ‖‖x - y‖ ^ 2 * isotropicGaussianPDF t (y - x)‖) =
          fun y ↦ ‖x - y‖ ^ 2 * isotropicGaussianPDF t (y - x) :=
        funext fun y ↦
          Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (isotropicGaussianPDF_nonneg t (y - x)))
      rw [hpt, integral_norm_sub_sq_mul_isotropicGaussianPDF_volume ht x]
    rw [hnorm]
    exact integrable_const ((n : ℝ) * t)

/-- For every Borel probability measure `μ_X` and `t > 0`, the marginal quadratic-noise integral
`y ↦ ∫ x, ‖x - y‖² M_t(y - x) ∂μ_X` is Lebesgue-integrable on `EuclideanSpace ℝ (Fin n)`. -/
theorem integrable_integral_norm_sub_sq_mul_isotropicGaussianPDF {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) :
    Integrable (fun y ↦ ∫ x, ‖x - y‖ ^ 2 * isotropicGaussianPDF t (y - x) ∂μX) volume :=
  (integrable_prod_norm_sub_sq_mul_isotropicGaussianPDF μX ht).integral_prod_left

/-- For every Borel probability measure `μ_X` and `t > 0`, the double integral
`∫ y, (∫ x, ‖x - y‖² M_t(y - x) ∂μ_X)` equals `n * t`. -/
theorem integral_integral_norm_sub_sq_mul_isotropicGaussianPDF {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) :
    ∫ y, (∫ x, ‖x - y‖ ^ 2 * isotropicGaussianPDF t (y - x) ∂μX) = (n : ℝ) * t := by
  have hprod := integrable_prod_norm_sub_sq_mul_isotropicGaussianPDF μX ht
  rw [integral_integral_swap hprod]
  simp_rw [integral_norm_sub_sq_mul_isotropicGaussianPDF_volume ht,
    integral_const, probReal_univ, one_smul]

private lemma stronglyMeasurable_awgnPointwiseMMSE {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) :
    StronglyMeasurable (awgnPointwiseMMSE μX t) := by
  have hm : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.2 - awgnPosteriorMean μX t p.1‖ ^ 2 * isotropicGaussianPDF t (p.1 - p.2)) :=
    (((continuous_snd.sub ((continuous_awgnPosteriorMean μX ht).comp continuous_fst)).norm.pow
      2).mul ((contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.comp
        (continuous_fst.sub continuous_snd))).stronglyMeasurable
  rw [awgnPointwiseMMSE_def]
  exact hm.integral_prod_right'

/-- For every Borel probability measure `μ_X` on `EuclideanSpace ℝ (Fin n)` (with no moment
assumptions), `awgnPointwiseMMSE μX t` is Lebesgue-integrable. -/
theorem integrable_awgnPointwiseMMSE {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] (t : ℝ) :
    Integrable (awgnPointwiseMMSE μX t) volume := by
  by_cases ht : 0 < t
  · refine (integrable_integral_norm_sub_sq_mul_isotropicGaussianPDF μX ht).mono'
      (stronglyMeasurable_awgnPointwiseMMSE μX ht).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (awgnPointwiseMMSE_nonneg μX t y),
      ← awgnPointwiseMMSE_add_sq_mul_norm_awgnScoreVec_sq μX ht y]
    exact le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg t) (mul_nonneg (awgnMarginalPDF_nonneg μX t y) (sq_nonneg _)))
  · have h0 : awgnPointwiseMMSE μX t = fun _ ↦ 0 :=
      funext fun y ↦ by simp [isotropicGaussianPDF_of_nonpos (le_of_not_gt ht)]
    rw [h0]
    exact integrable_zero _ _ _

/-- For every Borel probability measure `μ_X` on `EuclideanSpace ℝ (Fin n)` and `t > 0` (with no
moment assumptions), `y ↦ awgnMarginalPDF μX t y * ‖awgnScoreVec μX t y‖²` is
Lebesgue-integrable. -/
theorem integrable_awgnMarginalPDF_mul_norm_awgnScoreVec_sq {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) :
    Integrable (fun y ↦ awgnMarginalPDF μX t y * ‖awgnScoreVec μX t y‖ ^ 2) volume := by
  have hscaled : Integrable
      (fun y ↦ t ^ 2 * (awgnMarginalPDF μX t y * ‖awgnScoreVec μX t y‖ ^ 2)) volume := by
    have hcont : Continuous
        (fun y ↦ t ^ 2 * (awgnMarginalPDF μX t y * ‖awgnScoreVec μX t y‖ ^ 2)) :=
      continuous_const.mul ((continuous_awgnMarginalPDF μX t).mul
        ((continuous_awgnScoreVec μX ht).norm.pow 2))
    refine (integrable_integral_norm_sub_sq_mul_isotropicGaussianPDF μX ht).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg
      (mul_nonneg (sq_nonneg t) (mul_nonneg (awgnMarginalPDF_nonneg μX t y) (sq_nonneg _))),
      ← awgnPointwiseMMSE_add_sq_mul_norm_awgnScoreVec_sq μX ht y]
    exact le_add_of_nonneg_left (awgnPointwiseMMSE_nonneg μX t y)
  have hrew : (fun y ↦ awgnMarginalPDF μX t y * ‖awgnScoreVec μX t y‖ ^ 2) =
      fun y ↦ (t ^ 2)⁻¹ * (t ^ 2 * (awgnMarginalPDF μX t y * ‖awgnScoreVec μX t y‖ ^ 2)) :=
    funext fun y ↦ by rw [inv_mul_cancel_left₀ (pow_ne_zero 2 ht.ne')]
  rw [hrew]
  exact hscaled.const_mul (t ^ 2)⁻¹

/-- **Brown's MMSE–Fisher sum identity** on `EuclideanSpace ℝ (Fin n)`:
for every Borel probability measure `μ_X` and `t > 0`,
`mmse(t) + t² * J(Y_t) = n * t`. -/
theorem awgnMMSE_add_sq_mul_awgnFisherInfo {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) :
    awgnMMSE μX t + t ^ 2 * awgnFisherInfo μX t = (n : ℝ) * t := by
  have h1 := integrable_awgnPointwiseMMSE μX t
  have h2 := (integrable_awgnMarginalPDF_mul_norm_awgnScoreVec_sq μX ht).const_mul (t ^ 2)
  rw [awgnMMSE_def, ← awgnFisherInfo_eq_integral_norm_awgnScoreVec_sq, ← integral_const_mul,
    ← integral_add h1 h2]
  simp_rw [awgnPointwiseMMSE_add_sq_mul_norm_awgnScoreVec_sq μX ht]
  exact integral_integral_norm_sub_sq_mul_isotropicGaussianPDF μX ht

/-- **Brown's MMSE–Fisher relation** on `EuclideanSpace ℝ (Fin n)`:
for every Borel probability measure `μ_X` and `t > 0`,
`mmse(t) = n * t - t² * J(Y_t)`. -/
theorem awgnMMSE_eq_sub_sq_mul_awgnFisherInfo {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) :
    awgnMMSE μX t = (n : ℝ) * t - t ^ 2 * awgnFisherInfo μX t :=
  eq_sub_of_add_eq (awgnMMSE_add_sq_mul_awgnFisherInfo μX ht)

/-- Unconditional form of Vincent's integrated DSM decomposition (requiring no separate MMSE
integrability hypothesis): `dsmLoss μX t sθ = awgnFisherDivergence μX t sθ + t⁻¹² * awgnMMSE μX t`.
-/
theorem dsmLoss_eq_awgnFisherDivergence_add_unconditional {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t)
    (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hF : Integrable (fun y ↦ ‖sθ y - awgnScoreVec μX t y‖ ^ 2 * awgnMarginalPDF μX t y) volume) :
    dsmLoss μX t sθ = awgnFisherDivergence μX t sθ + t⁻¹ ^ 2 * awgnMMSE μX t :=
  dsmLoss_eq_awgnFisherDivergence_add μX ht sθ hF (integrable_awgnPointwiseMMSE μX t)

/-- Vincent's DSM objective expressed directly in terms of the Fisher divergence and output Fisher
information `J(Y_t)` via Brown's identity (`t > 0`):
`dsmLoss μX t sθ = awgnFisherDivergence μX t sθ + ((n : ℝ) / t - awgnFisherInfo μX t)`. -/
theorem dsmLoss_eq_awgnFisherDivergence_add_sub_awgnFisherInfo {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t)
    (sθ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hF : Integrable (fun y ↦ ‖sθ y - awgnScoreVec μX t y‖ ^ 2 * awgnMarginalPDF μX t y) volume) :
    dsmLoss μX t sθ =
      awgnFisherDivergence μX t sθ + ((n : ℝ) / t - awgnFisherInfo μX t) := by
  rw [dsmLoss_eq_awgnFisherDivergence_add_unconditional μX ht sθ hF,
    awgnMMSE_eq_sub_sq_mul_awgnFisherInfo μX ht]
  congr 1
  field_simp [ht.ne']

/-- The Score-to-Fisher bridge integrand `n / t - J(Y_t)` for an input probability measure `μ_X` on
`EuclideanSpace ℝ (Fin n)` at noise variance `t`. -/
def awgnFisherIntegrand {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) : ℝ :=
  (n : ℝ) / t - awgnFisherInfo μX t

theorem awgnFisherIntegrand_def {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    awgnFisherIntegrand μX t = (n : ℝ) / t - awgnFisherInfo μX t := by rfl

@[simp, grind =]
theorem awgnFisherIntegrand_apply {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    awgnFisherIntegrand μX t = (n : ℝ) / t - awgnFisherInfo μX t := by rfl

/-- Exact MMSE representation of the Fisher integrand for `t > 0`:
`n / t - J(Y_t) = mmse(t) / t²`. -/
theorem awgnFisherIntegrand_eq_awgnMMSE_div_sq {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) :
    (n : ℝ) / t - awgnFisherInfo μX t = awgnMMSE μX t / t ^ 2 := by
  rw [awgnMMSE_eq_sub_sq_mul_awgnFisherInfo μX ht]
  field_simp [ht.ne']

/-- Nonnegativity of the Fisher bridge integrand `0 ≤ n / t - J(Y_t)` for every Borel probability
measure `μ_X` and `t > 0`. -/
theorem awgnFisherIntegrand_nonneg {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) :
    0 ≤ (n : ℝ) / t - awgnFisherInfo μX t := by
  rw [awgnFisherIntegrand_eq_awgnMMSE_div_sq μX ht]
  exact div_nonneg (awgnMMSE_nonneg μX t) (sq_nonneg t)

/-- Universal Gaussian noise upper bound on the AWGN output Fisher information (`t > 0`):
`J(Y_t) ≤ n / t`. -/
theorem awgnFisherInfo_le_dim_div {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) :
    awgnFisherInfo μX t ≤ (n : ℝ) / t :=
  sub_nonneg.mp (awgnFisherIntegrand_nonneg μX ht)

/-- For any square-integrable probability measure `μ_X` on `EuclideanSpace ℝ (Fin n)`, the centered
second moment `∫ x, ‖x - E[X]‖² ∂μ_X` equals the trace `(TauCeti.covMatrix μX).trace` of the
covariance matrix. -/
theorem integral_norm_sub_mean_sq_eq_trace_covMatrix {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    (hX : MemLp id 2 μX) :
    ∫ x, ‖x - ∫ z, z ∂μX‖ ^ 2 ∂μX = (TauCeti.covMatrix μX).trace := by
  simpa [real_inner_self_eq_norm_sq] using
    TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix μX hX 1

private lemma integrable_prod_norm_sub_const_sq_mul_isotropicGaussianPDF {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    (hX : MemLp id 2 μX) {t : ℝ} (ht : 0 < t) (c : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.2 - c‖ ^ 2 * isotropicGaussianPDF t (p.1 - p.2)) (volume.prod μX) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.2 - c‖ ^ 2 * isotropicGaussianPDF t (p.1 - p.2)) :=
    ((continuous_snd.sub continuous_const).norm.pow 2).mul
      ((contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.comp
        (continuous_fst.sub continuous_snd))
  refine (integrable_prod_iff' hcont.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
  · exact ((integrable_isotropicGaussianPDF t).comp_sub_right x).const_mul (‖x - c‖ ^ 2)
  · have hnorm : (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∫ y : EuclideanSpace ℝ (Fin n), ‖‖x - c‖ ^ 2 * isotropicGaussianPDF t (y - x)‖) =
        fun x ↦ ‖x - c‖ ^ 2 := by
      funext x
      have hpt : (fun y : EuclideanSpace ℝ (Fin n) ↦
          ‖‖x - c‖ ^ 2 * isotropicGaussianPDF t (y - x)‖) =
          fun y ↦ ‖x - c‖ ^ 2 * isotropicGaussianPDF t (y - x) :=
        funext fun y ↦
          Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (isotropicGaussianPDF_nonneg t (y - x)))
      rw [hpt, integral_const_mul, integral_sub_right_eq_self (isotropicGaussianPDF t) x,
        integral_isotropicGaussianPDF ht, mul_one]
    rw [hnorm]
    exact (memLp_two_iff_integrable_sq_norm
      (aestronglyMeasurable_id.sub aestronglyMeasurable_const)).mp (hX.sub (memLp_const c))

/-- Under finite second moment (`MemLp id 2 μ_X`) and `t > 0`, the AWGN minimum mean-square error is
bounded above by the prior covariance trace: `mmse(t) ≤ tr(Cov(X))`. -/
theorem awgnMMSE_le_trace_covMatrix {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    (hX : MemLp id 2 μX) {t : ℝ} (ht : 0 < t) :
    awgnMMSE μX t ≤ (TauCeti.covMatrix μX).trace := by
  set m := ∫ z, z ∂μX
  have hprod := integrable_prod_norm_sub_const_sq_mul_isotropicGaussianPDF μX hX ht m
  have hmono : awgnMMSE μX t ≤
      ∫ y, (∫ x, ‖x - m‖ ^ 2 * isotropicGaussianPDF t (y - x) ∂μX) := by
    rw [awgnMMSE_def]
    refine integral_mono (integrable_awgnPointwiseMMSE μX t) hprod.integral_prod_left fun y ↦ ?_
    rw [integral_norm_sub_sq_mul_isotropicGaussianPDF_eq μX ht y m]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (awgnMarginalPDF_nonneg μX t y))
  refine hmono.trans_eq ?_
  rw [integral_integral_swap hprod]
  have hslice (x : EuclideanSpace ℝ (Fin n)) :
      ∫ y : EuclideanSpace ℝ (Fin n), ‖x - m‖ ^ 2 * isotropicGaussianPDF t (y - x) =
        ‖x - m‖ ^ 2 := by
    rw [integral_const_mul, integral_sub_right_eq_self (isotropicGaussianPDF t) x,
      integral_isotropicGaussianPDF ht, mul_one]
  simp_rw [hslice]
  exact integral_norm_sub_mean_sq_eq_trace_covMatrix μX hX

/-- Under finite second moment (`MemLp id 2 μ_X`) and `t > 0`,
`mmse(t) / t² ≤ tr(Cov(X)) / t²`. -/
theorem awgnMMSE_div_sq_le_trace_covMatrix_div_sq {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    (hX : MemLp id 2 μX) {t : ℝ} (ht : 0 < t) :
    awgnMMSE μX t / t ^ 2 ≤ (TauCeti.covMatrix μX).trace / t ^ 2 :=
  div_le_div_of_nonneg_right (awgnMMSE_le_trace_covMatrix μX hX ht) (sq_nonneg t)

/-- **Complete `O(1 / t²)` decay sandwich for the Fisher bridge integrand**:
for every square-integrable probability measure `μ_X` on `EuclideanSpace ℝ (Fin n)` and `t > 0`,
`0 ≤ n / t - J(Y_t) = mmse(t) / t² ≤ tr(Cov(X)) / t²`. -/
theorem awgnFisherIntegrand_sandwich {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    (hX : MemLp id 2 μX) {t : ℝ} (ht : 0 < t) :
    0 ≤ (n : ℝ) / t - awgnFisherInfo μX t ∧
      (n : ℝ) / t - awgnFisherInfo μX t = awgnMMSE μX t / t ^ 2 ∧
      awgnMMSE μX t / t ^ 2 ≤ (TauCeti.covMatrix μX).trace / t ^ 2 :=
  ⟨awgnFisherIntegrand_nonneg μX ht,
    awgnFisherIntegrand_eq_awgnMMSE_div_sq μX ht,
    awgnMMSE_div_sq_le_trace_covMatrix_div_sq μX hX ht⟩

end BrownMMSEFisher

end Papers.arxiv_2510_05496
end
