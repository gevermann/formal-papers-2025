module

public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Papers.arxiv_2506_10354.MinimaxRateLower
import PaperLib.Probability.Distributions.RectifiedGaussian.Univariate
import PaperLib.Probability.GaussianTail.MillsRatio
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Minimax Upper Bounds via Soft-Thresholding and Full Theorem `thm:known-result-GSM`

Establishes the nonasymptotic minimax upper bound for Gaussian sequence estimation over
$\ell_p$ balls $\mathsf{B}_p^d$ (`arXiv:2506.10354`, Theorem `thm:known-result-GSM`) for all
$d \ge 1$, $p \in (0, \infty]$, and $\sigma > 0$, with universal constant $c_u = 6$, directly
without axiomatizing external literature:
- For $p \ge 2$, combining `minimaxMSE_le_noise_dim` and `minimaxMSE_le_setRad_sq` yields
  $\mathcal{M}(\mathsf{B}_p^d, \sigma) \le \mathfrak{m}_{d,p}(\sigma)$.
- For $p \in (0, 2)$, analyzing coordinatewise soft-thresholding
  `y ↦ σ • EuclideanSpace.softThreshold t (σ⁻¹ • y)` at threshold
  $t = \sqrt{2 \log(e d \sigma^p)}$ gives the intermediate-noise upper bound
  $\le 4 \, \mathfrak{m}_{d,p}(\sigma) \le 6 \, \mathfrak{m}_{d,p}(\sigma)$, while zero and
  identity estimators cover high and low noise.
- Combining with `minimaxMSE_unitLpBall_lower` from `MinimaxRateLower` yields the full
  two-sided `thm_known_result_GSM` and unit-ball minimax rate equivalence `eqn:minimax-risk-p`.

## Main declarations

- `Papers.«arxiv-2506.10354».integral_sq_softThreshold_gaussianReal_le`,
  `Papers.«arxiv-2506.10354».integral_sq_softThreshold_shift_le`
- `Papers.«arxiv-2506.10354».estimatorRisk_softThreshold_le`,
  `Papers.«arxiv-2506.10354».supRisk_softThreshold_le`
- `Papers.«arxiv-2506.10354».minimaxMSE_unitLpBall_upper_two_le`,
  `Papers.«arxiv-2506.10354».minimaxMSE_unitLpBall_upper_lt_two`,
  `Papers.«arxiv-2506.10354».minimaxMSE_unitLpBall_upper`
- `Papers.«arxiv-2506.10354».thm_known_result_GSM`,
  `Papers.«arxiv-2506.10354».eqn_minimax_risk_p_two_le`,
  `Papers.«arxiv-2506.10354».eqn_minimax_risk_p_lt_two`,
  `Papers.«arxiv-2506.10354».eqn_minimax_risk_p_lt_two_high`,
  `Papers.«arxiv-2506.10354».eqn_minimax_risk_p_lt_two_mid`,
  `Papers.«arxiv-2506.10354».eqn_minimax_risk_p_lt_two_low`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.10354`):
- Section 2.1 (`eqn:minimax-risk-p`(i)–(ii)),
- Appendix B.1 (`thm:known-result-GSM` upper bound and full two-sided statement).
-/

open scoped ENNReal NNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2506_10354

open Convex (lpNorm_nonneg lpNorm_ofReal_rpow_eq_sum)

public section

/-! ### Soft-Thresholding Estimator and Pointwise Risk Inequalities -/

private lemma softThreshold_sub_sq_le_add_of_nonneg_sum {t : ℝ} (ht : 0 ≤ t) {θ z : ℝ}
    (hsum : 0 ≤ θ + z) :
    (Real.softThreshold t (θ + z) - θ) ^ 2 ≤ (Real.softThreshold t z) ^ 2 + θ ^ 2 := by
  by_cases h1 : |θ + z| ≤ t
  · rw [Real.softThreshold_of_abs_le h1, zero_sub, neg_sq]
    linarith [sq_nonneg (Real.softThreshold t z)]
  · have hgt : t < θ + z := by rwa [abs_of_nonneg hsum, not_le] at h1
    rw [Real.softThreshold_of_ge ht hgt.le, show θ + z - t - θ = z - t by ring]
    by_cases hz : |z| ≤ t
    · have hzt : z ≤ t := (le_abs_self z).trans hz
      have hsq : (z - t) ^ 2 ≤ θ ^ 2 := by
        rw [show (z - t) ^ 2 = (t - z) ^ 2 by ring]
        exact pow_le_pow_left₀ (sub_nonneg.mpr hzt) (by linarith) 2
      linarith [sq_nonneg (Real.softThreshold t z)]
    · rcases le_or_gt 0 z with hz0 | hz0
      · have hgtz : t < z := by rwa [abs_of_nonneg hz0, not_le] at hz
        rw [Real.softThreshold_of_ge ht hgtz.le]
        linarith [sq_nonneg θ]
      · have hltz : z < -t := by rw [abs_of_neg hz0, not_le] at hz; linarith
        have hsq : (z - t) ^ 2 ≤ θ ^ 2 := by
          rw [show (z - t) ^ 2 = (t - z) ^ 2 by ring]
          exact pow_le_pow_left₀ (by linarith) (by linarith) 2
        linarith [sq_nonneg (Real.softThreshold t z)]

lemma softThreshold_sub_sq_le_add {t : ℝ} (ht : 0 ≤ t) (θ z : ℝ) :
    (Real.softThreshold t (θ + z) - θ) ^ 2 ≤ (Real.softThreshold t z) ^ 2 + θ ^ 2 := by
  rcases le_total 0 (θ + z) with hsum | hsum
  · exact softThreshold_sub_sq_le_add_of_nonneg_sum ht hsum
  · have h := softThreshold_sub_sq_le_add_of_nonneg_sum ht (θ := -θ) (z := -z) (by linarith)
    rw [← neg_add, Real.softThreshold_neg, Real.softThreshold_neg] at h
    have heq1 :
        (-Real.softThreshold t (θ + z) - -θ) ^ 2 = (Real.softThreshold t (θ + z) - θ) ^ 2 := by
      ring
    have heq2 : (-Real.softThreshold t z) ^ 2 + (-θ) ^ 2 = (Real.softThreshold t z) ^ 2 + θ ^ 2 :=
      by ring
    rwa [heq1, heq2] at h

lemma softThreshold_sub_sq_le_sq_sub_of_nonneg {t : ℝ} (ht : 0 ≤ t) {θ : ℝ} (hθ : 0 ≤ θ)
    (z : ℝ) :
    (Real.softThreshold t (θ + z) - θ) ^ 2 ≤ (z - t) ^ 2 := by
  by_cases h1 : |θ + z| ≤ t
  · rw [Real.softThreshold_of_abs_le h1, zero_sub, neg_sq]
    have hle : θ ≤ t - z := by linarith [(abs_le.mp h1).2]
    rw [show (z - t) ^ 2 = (t - z) ^ 2 by ring]
    exact pow_le_pow_left₀ hθ hle 2
  · rcases le_or_gt 0 (θ + z) with hsum | hsum
    · have hgt : t < θ + z := by rwa [abs_of_nonneg hsum, not_le] at h1
      rw [Real.softThreshold_of_ge ht hgt.le, show θ + z - t - θ = z - t by ring]
    · have hlt : θ + z < -t := by rw [abs_of_neg hsum, not_le] at h1; linarith
      rw [Real.softThreshold_of_le_neg ht hlt.le, show θ + z + t - θ = z + t by ring]
      have hle : -(z + t) ≤ -(z - t) := by linarith
      rw [show (z + t) ^ 2 = (-(z + t)) ^ 2 by ring,
        show (z - t) ^ 2 = (-(z - t)) ^ 2 by ring]
      exact pow_le_pow_left₀ (by linarith) hle 2

lemma softThreshold_sub_sq_le_sq_add_of_nonpos {t : ℝ} (ht : 0 ≤ t) {θ : ℝ} (hθ : θ ≤ 0)
    (z : ℝ) :
    (Real.softThreshold t (θ + z) - θ) ^ 2 ≤ (z + t) ^ 2 := by
  have h := softThreshold_sub_sq_le_sq_sub_of_nonneg ht (neg_nonneg.mpr hθ) (-z)
  rw [← neg_add, Real.softThreshold_neg] at h
  have heq1 :
      (-Real.softThreshold t (θ + z) - -θ) ^ 2 = (Real.softThreshold t (θ + z) - θ) ^ 2 := by
    ring
  have heq2 : (-z - t) ^ 2 = (z + t) ^ 2 := by ring
  rwa [heq1, heq2] at h

/-! ### Univariate Gaussian MSE of Soft-Thresholding -/

private lemma softThreshold_sq_eq_max_add {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    (Real.softThreshold t z) ^ 2 = (max (z - t) 0) ^ 2 + (max (-z - t) 0) ^ 2 := by
  by_cases hz : |z| ≤ t
  · rw [Real.softThreshold_of_abs_le hz]
    have h1 : z - t ≤ 0 := by linarith [(abs_le.mp hz).2]
    have h2 : -z - t ≤ 0 := by linarith [(abs_le.mp hz).1]
    simp [max_eq_right h1, max_eq_right h2]
  · rcases le_or_gt 0 z with hz0 | hz0
    · have hgt : t < z := by rwa [abs_of_nonneg hz0, not_le] at hz
      rw [Real.softThreshold_of_ge ht hgt.le, max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · have hlt : z < -t := by rw [abs_of_neg hz0, not_le] at hz; linarith
      rw [Real.softThreshold_of_le_neg ht hlt.le, max_eq_right (by linarith),
        max_eq_left (by linarith)]
      ring

private lemma gaussianReal_map_sub_zero_one (t : ℝ) :
    (gaussianReal 0 1).map (fun z : ℝ ↦ z - t) = gaussianReal (-t) 1 := by
  simpa using gaussianReal_map_sub_const (μ := 0) (v := 1) t

private lemma gaussianReal_map_neg_sub_zero_one (t : ℝ) :
    (gaussianReal 0 1).map (fun z : ℝ ↦ -z - t) = gaussianReal (-t) 1 := by
  have hcomp : (fun z : ℝ ↦ -z - t) = (fun y : ℝ ↦ y - t) ∘ (fun z : ℝ ↦ -z) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_neg (μ := 0) (v := 1), neg_zero, gaussianReal_map_sub_zero_one]

private lemma integrable_sq_softThreshold_gaussianReal {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun z : ℝ ↦ (Real.softThreshold t z) ^ 2) (gaussianReal 0 1) := by
  simp_rw [softThreshold_sq_eq_max_add ht]
  have hbase : Integrable (fun x : ℝ ↦ (max x 0) ^ 2) (gaussianReal (-t) 1) :=
    integrable_sq_max_zero_gaussianReal (-t) 1
  have h1 : Integrable (fun z : ℝ ↦ (max (z - t) 0) ^ 2) (gaussianReal 0 1) := by
    rw [← gaussianReal_map_sub_zero_one t] at hbase
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp hbase
  have h2 : Integrable (fun z : ℝ ↦ (max (-z - t) 0) ^ 2) (gaussianReal 0 1) := by
    rw [← gaussianReal_map_neg_sub_zero_one t] at hbase
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp hbase
  exact h1.add h2

private lemma integrable_sq_sub_const_gaussianReal (c : ℝ) :
    Integrable (fun z : ℝ ↦ (z - c) ^ 2) (gaussianReal 0 1) := by
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal (-c) 1) := by
    have hmem := memLp_id_gaussianReal' (μ := -c) (v := 1) 2 ENNReal.ofNat_ne_top
    simpa using hmem.integrable_sq
  rw [← gaussianReal_map_sub_zero_one c] at h2
  exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp h2

private lemma integral_sq_sub_const_gaussianReal (c : ℝ) :
    ∫ z : ℝ, (z - c) ^ 2 ∂(gaussianReal 0 1) = 1 + c ^ 2 := by
  have hmap := integral_map (μ := gaussianReal 0 1) (φ := fun z : ℝ ↦ z - c)
    (f := fun x : ℝ ↦ x ^ 2) (by fun_prop) (by fun_prop)
  rw [gaussianReal_map_sub_zero_one] at hmap
  rw [← hmap, TauCeti.Probability.integral_sq_gaussianReal (-c) 1]
  simp

private lemma integrable_sq_softThreshold_shift_gaussianReal {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    Integrable (fun z : ℝ ↦ (Real.softThreshold t (θ + z) - θ) ^ 2) (gaussianReal 0 1) := by
  have hm : AEStronglyMeasurable (fun z : ℝ ↦ (Real.softThreshold t (θ + z) - θ) ^ 2)
      (gaussianReal 0 1) :=
    ((((Real.continuous_softThreshold t).measurable.comp (measurable_const.add measurable_id)).sub
      measurable_const).pow_const 2).aestronglyMeasurable
  rcases le_total 0 θ with hθ | hθ
  · refine (integrable_sq_sub_const_gaussianReal t).mono' hm (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact softThreshold_sub_sq_le_sq_sub_of_nonneg ht hθ z
  · refine (integrable_sq_sub_const_gaussianReal (-t)).mono' hm (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sub_neg_eq_add]
    exact softThreshold_sub_sq_le_sq_add_of_nonpos ht hθ z

/-- Univariate Gaussian second moment of soft-thresholding:
$\mathbb{E}_{z \sim \mathsf{N}(0, 1)}[\eta_t(z)^2] \le e^{-t^2/2}$ for $t \ge 0$. -/
theorem integral_sq_softThreshold_gaussianReal_le {t : ℝ} (ht : 0 ≤ t) :
    ∫ z, (Real.softThreshold t z) ^ 2 ∂(gaussianReal 0 1) ≤ Real.exp (-t ^ 2 / 2) := by
  have hbase : Integrable (fun x : ℝ ↦ (max x 0) ^ 2) (gaussianReal (-t) 1) :=
    integrable_sq_max_zero_gaussianReal (-t) 1
  have h1 : Integrable (fun z : ℝ ↦ (max (z - t) 0) ^ 2) (gaussianReal 0 1) := by
    rw [← gaussianReal_map_sub_zero_one t] at hbase
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp hbase
  have h2 : Integrable (fun z : ℝ ↦ (max (-z - t) 0) ^ 2) (gaussianReal 0 1) := by
    rw [← gaussianReal_map_neg_sub_zero_one t] at hbase
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp hbase
  have hint1 : ∫ z, (max (z - t) 0) ^ 2 ∂(gaussianReal 0 1) =
      ∫ x, (max x 0) ^ 2 ∂(gaussianReal (-t) 1) := by
    rw [← gaussianReal_map_sub_zero_one t, integral_map (by fun_prop) (by fun_prop)]
  have hint2 : ∫ z, (max (-z - t) 0) ^ 2 ∂(gaussianReal 0 1) =
      ∫ x, (max x 0) ^ 2 ∂(gaussianReal (-t) 1) := by
    rw [← gaussianReal_map_neg_sub_zero_one t, integral_map (by fun_prop) (by fun_prop)]
  have hrect : ∫ x, (max x 0) ^ 2 ∂(gaussianReal (-t) 1) =
      (-t) * gaussianPDFReal 0 1 (-t) + (t ^ 2 + 1) * cdf (gaussianReal 0 1) (-t) := by
    have h := ProbabilityTheory.integral_sq_max_zero_gaussianReal (-t) one_pos
    simp only [div_one, one_pow, neg_sq, mul_one] at h
    exact h
  have hpdf : gaussianPDFReal 0 1 (-t) = gaussianPDFReal 0 1 t := by
    simp [gaussianPDFReal_def]
  have hq : cdf (gaussianReal 0 1) (-t) = gaussianQ t := (gaussianQ_eq_cdf_neg t).symm
  have hrect_le : ∫ x, (max x 0) ^ 2 ∂(gaussianReal (-t) 1) ≤ gaussianQ t := by
    rw [hrect, hpdf, hq]
    have hmul : t * gaussianQ t ≤ gaussianPDFReal 0 1 t := (mul_gaussianQ_lt_gaussianPDFReal t).le
    have hdiff : t * (t * gaussianQ t - gaussianPDFReal 0 1 t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hmul)
    linarith
  have htail := gaussianQ_le_half_mul_exp_neg_sq_div_two ht
  calc ∫ z, (Real.softThreshold t z) ^ 2 ∂(gaussianReal 0 1)
      = ∫ z, ((max (z - t) 0) ^ 2 + (max (-z - t) 0) ^ 2) ∂(gaussianReal 0 1) := by
        simp_rw [softThreshold_sq_eq_max_add ht]
    _ = ∫ z, (max (z - t) 0) ^ 2 ∂(gaussianReal 0 1) +
          ∫ z, (max (-z - t) 0) ^ 2 ∂(gaussianReal 0 1) := integral_add h1 h2
    _ = 2 * ∫ x, (max x 0) ^ 2 ∂(gaussianReal (-t) 1) := by rw [hint1, hint2]; ring
    _ ≤ 2 * gaussianQ t := by linarith
    _ ≤ 2 * ((1 / 2 : ℝ) * Real.exp (-t ^ 2 / 2)) := by linarith
    _ = Real.exp (-t ^ 2 / 2) := by ring

/-- Pointwise shifted Gaussian MSE bound for scalar soft-thresholding:
$\mathbb{E}_{z \sim \mathsf{N}(0, 1)}[(\eta_t(\theta + z) - \theta)^2] \le
\min(\theta^2 + e^{-t^2/2}, 1 + t^2)$ for all $t \ge 0$ and $\theta \in \mathbb{R}$. -/
theorem integral_sq_softThreshold_shift_le {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    ∫ z, (Real.softThreshold t (θ + z) - θ) ^ 2 ∂(gaussianReal 0 1) ≤
      min (θ ^ 2 + Real.exp (-t ^ 2 / 2)) (1 + t ^ 2) := by
  have hint := integrable_sq_softThreshold_shift_gaussianReal ht θ
  refine le_min ?_ ?_
  · calc ∫ z, (Real.softThreshold t (θ + z) - θ) ^ 2 ∂(gaussianReal 0 1)
        ≤ ∫ z, ((Real.softThreshold t z) ^ 2 + θ ^ 2) ∂(gaussianReal 0 1) :=
          integral_mono hint
            ((integrable_sq_softThreshold_gaussianReal ht).add (integrable_const _))
            (softThreshold_sub_sq_le_add ht θ)
      _ = ∫ z, (Real.softThreshold t z) ^ 2 ∂(gaussianReal 0 1) + θ ^ 2 := by
          rw [integral_add (integrable_sq_softThreshold_gaussianReal ht) (integrable_const _)]
          simp
      _ ≤ θ ^ 2 + Real.exp (-t ^ 2 / 2) := by
          linarith [integral_sq_softThreshold_gaussianReal_le ht]
  · rcases le_total 0 θ with hθ | hθ
    · calc ∫ z, (Real.softThreshold t (θ + z) - θ) ^ 2 ∂(gaussianReal 0 1)
          ≤ ∫ z, (z - t) ^ 2 ∂(gaussianReal 0 1) :=
            integral_mono hint (integrable_sq_sub_const_gaussianReal t)
              (softThreshold_sub_sq_le_sq_sub_of_nonneg ht hθ)
        _ = 1 + t ^ 2 := integral_sq_sub_const_gaussianReal t
    · calc ∫ z, (Real.softThreshold t (θ + z) - θ) ^ 2 ∂(gaussianReal 0 1)
          ≤ ∫ z, (z + t) ^ 2 ∂(gaussianReal 0 1) :=
            integral_mono hint (by simpa [sub_neg_eq_add] using
              integrable_sq_sub_const_gaussianReal (-t))
              (softThreshold_sub_sq_le_sq_add_of_nonpos ht hθ)
        _ = 1 + t ^ 2 := by
            simpa [sub_neg_eq_add, neg_sq] using integral_sq_sub_const_gaussianReal (-t)

/-! ### Vector Soft-Thresholding Risk and Intermediate-Noise Bound -/

private lemma min_add_le_min_add {a b c : ℝ} (hb : 0 ≤ b) :
    min (a + b) c ≤ min a c + b :=
  le_trans (min_le_min le_rfl (le_add_of_nonneg_right hb))
    (by simp [min_add_add_right])

/-- Coordinatewise risk bound for
$y \mapsto \sigma \, \mathrm{EuclideanSpace.softThreshold}_t(\sigma^{-1} y)$ for all $t \ge 0$
and $\sigma > 0$. -/
theorem estimatorRisk_softThreshold_le (d : ℕ) {t σ : ℝ} (ht : 0 ≤ t) (hσ : 0 < σ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    estimatorRisk (fun y ↦ σ • EuclideanSpace.softThreshold t (σ⁻¹ • y)) θ σ ≤
      ENNReal.ofReal
        ((∑ i : Fin d, min (θ i ^ 2) (σ ^ 2 * (1 + t ^ 2))) +
          (d : ℝ) * σ ^ 2 * Real.exp (-t ^ 2 / 2)) := by
  let θhat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ σ • EuclideanSpace.softThreshold t (σ⁻¹ • y)
  have hmeas : Measurable θhat :=
    (measurable_const_smul σ).comp
      ((EuclideanSpace.continuous_softThreshold t).measurable.comp (measurable_const_smul σ⁻¹))
  rw [estimatorRisk_eq_lintegral_stdGaussian hmeas θ σ]
  let g : Fin d → ℝ → ℝ :=
    fun i z ↦ σ ^ 2 * (Real.softThreshold t (θ i / σ + z) - θ i / σ) ^ 2
  have hnorm : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖θhat (θ + σ • ξ) - θ‖ ^ 2) =
        ∑ i : Fin d, ENNReal.ofReal (g i (ξ i)) := fun ξ ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (sq_nonneg σ) (sq_nonneg _))]
    congr 1
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (σ * Real.softThreshold t (σ⁻¹ * (θ i + σ * ξ i)) - θ i) ^ 2 = g i (ξ i)
    have harg : σ⁻¹ * (θ i + σ * ξ i) = θ i / σ + ξ i := by field_simp [hσ.ne']
    have hsub : σ * Real.softThreshold t (θ i / σ + ξ i) - θ i =
        σ * (Real.softThreshold t (θ i / σ + ξ i) - θ i / σ) := by field_simp [hσ.ne']
    rw [harg, hsub, mul_pow]
  have hgm : ∀ i : Fin d, Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (g i (ξ i))) := fun i ↦ by
    have hcoord : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ i) :=
      (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
    exact (measurable_const.mul
      ((((Real.continuous_softThreshold t).measurable.comp (measurable_const.add hcoord)).sub
        measurable_const).pow_const 2)).ennreal_ofReal
  have hcoord_int : ∀ i : Fin d,
      ∫⁻ ξ, ENNReal.ofReal (g i (ξ i)) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
        ENNReal.ofReal (σ ^ 2 * ∫ z, (Real.softThreshold t (θ i / σ + z) - θ i / σ) ^ 2
          ∂(gaussianReal 0 1)) := fun i ↦ by
    have hm1 : Measurable (fun z : ℝ ↦ ENNReal.ofReal (g i z)) :=
      (measurable_const.mul ((((Real.continuous_softThreshold t).measurable.comp
        (measurable_const.add measurable_id)).sub measurable_const).pow_const 2)).ennreal_ofReal
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i
    have hint_g : Integrable (g i) (gaussianReal 0 1) :=
      (integrable_sq_softThreshold_shift_gaussianReal ht (θ i / σ)).const_mul (σ ^ 2)
    calc ∫⁻ ξ, ENNReal.ofReal (g i (ξ i)) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
        = ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (g i (x i))
            ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
          rw [← ProbabilityTheory.map_pi_eq_stdGaussian,
            lintegral_map (hgm i) (WithLp.measurable_toLp 2 _)]
      _ = ∫⁻ z, ENNReal.ofReal (g i z) ∂(gaussianReal 0 1) := by
          conv_rhs => rw [← hmp.map_eq]
          rw [lintegral_map hm1 (measurable_pi_apply i)]
      _ = ENNReal.ofReal (∫ z, g i z ∂(gaussianReal 0 1)) :=
          (ofReal_integral_eq_lintegral_ofReal hint_g
            (.of_forall fun z ↦ mul_nonneg (sq_nonneg σ) (sq_nonneg _))).symm
      _ = ENNReal.ofReal (σ ^ 2 * ∫ z, (Real.softThreshold t (θ i / σ + z) - θ i / σ) ^ 2
            ∂(gaussianReal 0 1)) := by
          rw [integral_const_mul]
  have hterm_le : ∀ i : Fin d,
      σ ^ 2 * ∫ z, (Real.softThreshold t (θ i / σ + z) - θ i / σ) ^ 2 ∂(gaussianReal 0 1) ≤
        min (θ i ^ 2) (σ ^ 2 * (1 + t ^ 2)) + σ ^ 2 * Real.exp (-t ^ 2 / 2) := fun i ↦ by
    have h1 := mul_le_mul_of_nonneg_left (integral_sq_softThreshold_shift_le ht (θ i / σ))
      (sq_nonneg σ)
    have h2 := mul_le_mul_of_nonneg_left (min_add_le_min_add (Real.exp_pos (-t ^ 2 / 2)).le :
      min ((θ i / σ) ^ 2 + Real.exp (-t ^ 2 / 2)) (1 + t ^ 2) ≤
        min ((θ i / σ) ^ 2) (1 + t ^ 2) + Real.exp (-t ^ 2 / 2)) (sq_nonneg σ)
    have h3 : σ ^ 2 * min ((θ i / σ) ^ 2) (1 + t ^ 2) = min (θ i ^ 2) (σ ^ 2 * (1 + t ^ 2)) := by
      rw [mul_min_of_nonneg _ _ (sq_nonneg σ)]
      congr 1
      field_simp [hσ.ne']
    nlinarith [h1, h2, h3]
  calc ∫⁻ ξ, ENNReal.ofReal (‖θhat (θ + σ • ξ) - θ‖ ^ 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
      = ∫⁻ ξ, ∑ i : Fin d, ENNReal.ofReal (g i (ξ i))
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by simp_rw [hnorm]
    _ = ∑ i : Fin d, ∫⁻ ξ, ENNReal.ofReal (g i (ξ i))
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
        lintegral_finsetSum _ fun i _ ↦ hgm i
    _ = ∑ i : Fin d, ENNReal.ofReal (σ ^ 2 * ∫ z,
          (Real.softThreshold t (θ i / σ + z) - θ i / σ) ^ 2 ∂(gaussianReal 0 1)) :=
        Finset.sum_congr rfl fun i _ ↦ hcoord_int i
    _ ≤ ∑ i : Fin d, ENNReal.ofReal (min (θ i ^ 2) (σ ^ 2 * (1 + t ^ 2)) +
          σ ^ 2 * Real.exp (-t ^ 2 / 2)) :=
        Finset.sum_le_sum fun i _ ↦ ENNReal.ofReal_le_ofReal (hterm_le i)
    _ = ENNReal.ofReal (∑ i : Fin d, (min (θ i ^ 2) (σ ^ 2 * (1 + t ^ 2)) +
          σ ^ 2 * Real.exp (-t ^ 2 / 2))) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ add_nonneg
          (le_min (sq_nonneg _) (mul_nonneg (sq_nonneg σ) (by positivity)))
          (mul_nonneg (sq_nonneg σ) (Real.exp_pos _).le)).symm
    _ = ENNReal.ofReal ((∑ i : Fin d, min (θ i ^ 2) (σ ^ 2 * (1 + t ^ 2))) +
          (d : ℝ) * σ ^ 2 * Real.exp (-t ^ 2 / 2)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]

private lemma min_sq_le_abs_rpow_mul_rpow {a u p : ℝ} (hu : 0 < u) (hp0 : 0 < p) (hp2 : p < 2) :
    min (a ^ 2) u ≤ |a| ^ p * u ^ (1 - p / 2) := by
  by_cases ha : a = 0
  · subst ha
    simpa [min_eq_left hu.le] using mul_nonneg (Real.rpow_nonneg (abs_nonneg 0) p)
      (Real.rpow_nonneg hu.le _)
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    have h1p : 0 ≤ 1 - p / 2 := by linarith
    rcases le_total (|a| ^ 2) u with h | h
    · rw [← sq_abs a, min_eq_left h]
      have hsplit : |a| ^ 2 = |a| ^ p * |a| ^ (2 - p) := by
        rw [← Real.rpow_natCast |a| 2, ← Real.rpow_add ha_pos, Nat.cast_ofNat,
          add_sub_cancel]
      have hpow : |a| ^ (2 - p) ≤ u ^ (1 - p / 2) := by
        have h2 : |a| ^ (2 - p) = (|a| ^ 2) ^ (1 - p / 2) := by
          rw [← Real.rpow_natCast |a| 2, ← Real.rpow_mul ha_pos.le, Nat.cast_ofNat]
          congr 1; ring
        rw [h2]
        exact Real.rpow_le_rpow (sq_nonneg _) h h1p
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg ha_pos.le _)
    · rw [← sq_abs a, min_eq_right h]
      have hsplit : u = u ^ (p / 2) * u ^ (1 - p / 2) := by
        rw [← Real.rpow_add hu, add_sub_cancel, Real.rpow_one]
      have hpow : u ^ (p / 2) ≤ |a| ^ p := by
        have h2 : (|a| ^ 2) ^ (p / 2) = |a| ^ p := by
          rw [← Real.rpow_natCast |a| 2, ← Real.rpow_mul ha_pos.le, Nat.cast_ofNat]
          congr 1; ring
        rw [← h2]
        exact Real.rpow_le_rpow hu.le h (by positivity)
      conv_lhs => rw [hsplit]
      exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hu.le _)

/-- Worst-case risk bound for scaled soft-thresholding over `unitLpBall d (ENNReal.ofReal p)`
for $p \in (0, 2)$ in the regime $\sigma^2 \ge d^{-2/p}$. -/
theorem supRisk_softThreshold_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    {σ : ℝ} (hσ : 0 < σ) (hlo : (d : ℝ) ^ (-(2 / p)) ≤ σ ^ 2) :
    supRisk
        (fun y ↦ σ • EuclideanSpace.softThreshold
          (Real.sqrt (2 * Real.log (Real.exp 1 * d * σ ^ p))) (σ⁻¹ • y))
        (unitLpBall d (ENNReal.ofReal p)) σ ≤
      ENNReal.ofReal
        (4 * (σ ^ 2 * Real.log (Real.exp 1 * (d : ℝ) * σ ^ p)) ^ (1 - p / 2)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdp_ge1 : 1 ≤ (d : ℝ) * σ ^ p := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hd_pos.le _) hlo (by positivity : 0 ≤ p / 2)
    rw [← Real.rpow_mul hd_pos.le, show -(2 / p) * (p / 2) = -1 by field_simp [hp0.ne'],
      Real.rpow_neg_one, ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le, Nat.cast_ofNat,
      show (2 : ℝ) * (p / 2) = p by ring] at h1
    exact (mul_inv_cancel₀ hd_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left h1 hd_pos.le)
  let L : ℝ := Real.log (Real.exp 1 * (d : ℝ) * σ ^ p)
  have hL_ge1 : 1 ≤ L := by
    dsimp [L]
    rw [mul_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    linarith [Real.log_nonneg hdp_ge1]
  let t : ℝ := Real.sqrt (2 * L)
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 2 * L := Real.sq_sqrt (by linarith)
  have h1p_nn : 0 ≤ 1 - p / 2 := by linarith
  rw [supRisk_def]
  refine iSup₂_le fun θ hθ ↦ ?_
  refine (estimatorRisk_softThreshold_le d ht_nn hσ θ).trans (ENNReal.ofReal_le_ofReal ?_)
  let u : ℝ := σ ^ 2 * (1 + t ^ 2)
  have hu_pos : 0 < u := by positivity
  have hsum_p : ∑ i : Fin d, |θ i| ^ p ≤ 1 := by
    rw [← lpNorm_ofReal_rpow_eq_sum hp0 θ]
    rw [mem_unitLpBall_iff] at hθ
    exact (Real.rpow_le_rpow (lpNorm_nonneg _ _) hθ hp0.le).trans_eq (Real.one_rpow p)
  have hterm1 : ∑ i : Fin d, min (θ i ^ 2) u ≤ 3 * (σ ^ 2 * L) ^ (1 - p / 2) := by
    have hsum1 : ∑ i : Fin d, min (θ i ^ 2) u ≤ u ^ (1 - p / 2) := by
      calc ∑ i : Fin d, min (θ i ^ 2) u
          ≤ ∑ i : Fin d, |θ i| ^ p * u ^ (1 - p / 2) :=
            Finset.sum_le_sum fun i _ ↦ min_sq_le_abs_rpow_mul_rpow hu_pos hp0 hp2
        _ = (∑ i : Fin d, |θ i| ^ p) * u ^ (1 - p / 2) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * u ^ (1 - p / 2) :=
            mul_le_mul_of_nonneg_right hsum_p (Real.rpow_nonneg hu_pos.le _)
        _ = u ^ (1 - p / 2) := one_mul _
    have hu_le : u ≤ 3 * (σ ^ 2 * L) := by
      dsimp [u]
      rw [ht2]
      nlinarith [sq_nonneg σ]
    have h3 : (3 : ℝ) ^ (1 - p / 2) ≤ 3 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (by linarith : 1 - p / 2 ≤ 1)
    calc ∑ i : Fin d, min (θ i ^ 2) u
        ≤ u ^ (1 - p / 2) := hsum1
      _ ≤ (3 * (σ ^ 2 * L)) ^ (1 - p / 2) := Real.rpow_le_rpow hu_pos.le hu_le h1p_nn
      _ = (3 : ℝ) ^ (1 - p / 2) * (σ ^ 2 * L) ^ (1 - p / 2) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 3 * (σ ^ 2 * L) ^ (1 - p / 2) :=
          mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (by positivity) _)
  have hterm2 : (d : ℝ) * σ ^ 2 * Real.exp (-t ^ 2 / 2) ≤ (σ ^ 2 * L) ^ (1 - p / 2) := by
    have hexp : Real.exp (-t ^ 2 / 2) = (Real.exp 1 * (d : ℝ) * σ ^ p)⁻¹ := by
      rw [ht2, show -(2 * L) / 2 = -L by ring, Real.exp_neg,
        Real.exp_log (by positivity : 0 < Real.exp 1 * (d : ℝ) * σ ^ p)]
    have hpow_σ : σ ^ 2 * (σ ^ p)⁻¹ = (σ ^ 2) ^ (1 - p / 2) := by
      rw [← Real.rpow_natCast σ 2, ← Real.rpow_neg hσ.le, ← Real.rpow_add hσ,
        ← Real.rpow_mul hσ.le, Nat.cast_ofNat]
      congr 1; ring
    have hσ_le : (σ ^ 2) ^ (1 - p / 2) ≤ (σ ^ 2 * L) ^ (1 - p / 2) :=
      Real.rpow_le_rpow (sq_nonneg σ) (le_mul_of_one_le_right (sq_nonneg σ) hL_ge1) h1p_nn
    have heinv : (Real.exp 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one)
    calc (d : ℝ) * σ ^ 2 * Real.exp (-t ^ 2 / 2)
        = (Real.exp 1)⁻¹ * (σ ^ 2 * (σ ^ p)⁻¹) := by
          rw [hexp]; field_simp [hd_pos.ne', (Real.exp_pos 1).ne']
      _ = (Real.exp 1)⁻¹ * (σ ^ 2) ^ (1 - p / 2) := by rw [hpow_σ]
      _ ≤ 1 * (σ ^ 2 * L) ^ (1 - p / 2) :=
          mul_le_mul heinv hσ_le (Real.rpow_nonneg (sq_nonneg σ) _) zero_le_one
      _ = (σ ^ 2 * L) ^ (1 - p / 2) := one_mul _
  linarith

/-! ### Full Upper Bounds, Theorem `thm:known-result-GSM`, and `eqn:minimax-risk-p` -/

/-- Sharp minimax upper bound for `unitLpBall d p` when $2 \le p$:
$\mathcal{M}(\mathsf{B}_p^d, \sigma) \le \mathfrak{m}_{d, p}(\sigma)$. -/
theorem minimaxMSE_unitLpBall_upper_two_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp2 : 2 ≤ p)
    (σ : ℝ) :
    minimaxMSE (unitLpBall d p) σ ≤ ENNReal.ofReal (controlFn d p σ) := by
  have h1 : minimaxMSE (unitLpBall d p) σ ≤ ENNReal.ofReal (σ ^ 2 * (d : ℝ)) :=
    minimaxMSE_le_noise_dim _ σ
  have h2 : minimaxMSE (unitLpBall d p) σ ≤
      ENNReal.ofReal (if p = ∞ then (d : ℝ) else (d : ℝ) ^ (1 - 2 / p.toReal)) := by
    refine (minimaxMSE_le_setRad_sq (unitLpBall d p) σ).trans_eq ?_
    by_cases hptop : p = ∞
    · subst hptop
      rw [setRad_unitLpBall_top, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
      simp
    · rw [setRad_unitLpBall_of_two_le hd hp2 hptop,
        ← ENNReal.ofReal_pow (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_ofNat]
      simp [hptop]
      congr 2; ring
  rw [controlFn_of_two_le hp2 σ, ENNReal.ofReal_min]
  exact le_min h1 h2

/-- Minimax upper bound for `unitLpBall d p` when $p \in (0, 2)$, with explicit constant
$c_u = 6$. -/
theorem minimaxMSE_unitLpBall_upper_lt_two {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp2 : p < 2) {σ : ℝ} (hσ : 0 < σ) :
    minimaxMSE (unitLpBall d p) σ ≤ ENNReal.ofReal (6 * controlFn d p σ) := by
  have hptop : p ≠ ∞ := (lt_of_lt_of_le hp2 (by simp)).ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hp_lt2 : p.toReal < 2 := by simpa using ENNReal.toReal_strict_mono (by norm_num) hp2
  by_cases hhi : (1 + Real.log (d : ℝ))⁻¹ ≤ σ ^ 2
  · rw [controlFn_high_noise hp2 hhi, mul_one]
    calc minimaxMSE (unitLpBall d p) σ
        ≤ setRad (unitLpBall d p) ^ 2 := minimaxMSE_le_setRad_sq _ σ
      _ = 1 := by rw [setRad_unitLpBall_of_le_two hd hp0 hp2.le, one_pow]
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal 6 := ENNReal.ofReal_le_ofReal (by norm_num)
  · push Not at hhi
    by_cases hlo : σ ^ 2 < (d : ℝ) ^ (-(2 / p.toReal))
    · rw [controlFn_low_noise hp2 hhi hlo]
      refine (minimaxMSE_le_noise_dim _ σ).trans (ENNReal.ofReal_le_ofReal ?_)
      nlinarith [mul_nonneg (sq_nonneg σ) (Nat.cast_nonneg d)]
    · push Not at hlo
      have hctrl_nn : 0 ≤ controlFn d p σ := (controlFn_pos hd hp0 hσ).le
      rw [controlFn_mid_noise hp2 hlo hhi] at hctrl_nn ⊢
      let t : ℝ := Real.sqrt (2 * Real.log (Real.exp 1 * (d : ℝ) * σ ^ p.toReal))
      let θhat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
        fun y ↦ σ • EuclideanSpace.softThreshold t (σ⁻¹ • y)
      have hmeas : Measurable θhat :=
        (measurable_const_smul σ).comp
          ((EuclideanSpace.continuous_softThreshold t).measurable.comp (measurable_const_smul σ⁻¹))
      have hsup := supRisk_softThreshold_le hd hp_pos hp_lt2 hσ hlo
      rw [ENNReal.ofReal_toReal hptop] at hsup
      refine (minimaxMSE_le_supRisk hmeas (unitLpBall d p) σ).trans
        (hsup.trans (ENNReal.ofReal_le_ofReal ?_))
      linarith

/-- Complete minimax upper bound for `unitLpBall d p` for ALL $d \ge 1$, $p \in (0, \infty]$,
and $\sigma > 0$, with explicit universal constant $c_u = 6$. -/
theorem minimaxMSE_unitLpBall_upper {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    {σ : ℝ} (hσ : 0 < σ) :
    minimaxMSE (unitLpBall d p) σ ≤ ENNReal.ofReal (6 * controlFn d p σ) := by
  rcases le_or_gt 2 p with hp2 | hp2
  · refine (minimaxMSE_unitLpBall_upper_two_le hd hp2 σ).trans (ENNReal.ofReal_le_ofReal ?_)
    linarith [(controlFn_pos hd hp0 hσ).le]
  · exact minimaxMSE_unitLpBall_upper_lt_two hd hp0 hp2 hσ

/-- **Theorem `thm:known-result-GSM`** (two-sided minimax rate of estimation for $\ell_p$ balls):
for all $d \ge 1$, $p \in (0, \infty]$, and $\sigma > 0$,
$\frac{1}{868} \, \mathfrak{m}_{d, p}(\sigma) \le \mathcal{M}(\mathsf{B}_p^d, \sigma) \le
6 \, \mathfrak{m}_{d, p}(\sigma)$. -/
theorem thm_known_result_GSM {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    {σ : ℝ} (hσ : 0 < σ) :
    ENNReal.ofReal ((1 / 868 : ℝ) * controlFn d p σ) ≤ minimaxMSE (unitLpBall d p) σ ∧
    minimaxMSE (unitLpBall d p) σ ≤ ENNReal.ofReal (6 * controlFn d p σ) :=
  ⟨minimaxMSE_unitLpBall_lower hd hp0 hσ, minimaxMSE_unitLpBall_upper hd hp0 hσ⟩

/-- **Display `eqn:minimax-risk-p`(i)**: nonasymptotic minimax rate equivalence for
$p \in [2, \infty]$:
$\frac{1}{16} \min(\sigma^2 d, d^{1 - 2/p}) \le \mathcal{M}(\mathsf{B}_p^d, \sigma) \le
\min(\sigma^2 d, d^{1 - 2/p})$. -/
theorem eqn_minimax_risk_p_two_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp2 : 2 ≤ p)
    {σ : ℝ} (hσ : 0 < σ) :
    ENNReal.ofReal ((1 / 16 : ℝ) *
        min (σ ^ 2 * (d : ℝ)) (if p = ∞ then (d : ℝ) else (d : ℝ) ^ (1 - 2 / p.toReal))) ≤
      minimaxMSE (unitLpBall d p) σ ∧
    minimaxMSE (unitLpBall d p) σ ≤
      ENNReal.ofReal
        (min (σ ^ 2 * (d : ℝ)) (if p = ∞ then (d : ℝ) else (d : ℝ) ^ (1 - 2 / p.toReal))) := by
  rw [← controlFn_of_two_le hp2 σ]
  exact ⟨minimaxMSE_unitLpBall_lower_two_le hd hp2 hσ,
    minimaxMSE_unitLpBall_upper_two_le hd hp2 σ⟩

/-- **Display `eqn:minimax-risk-p`(ii)**: nonasymptotic minimax rate equivalence for
$p \in (0, 2)$ across all three noise regimes. -/
theorem eqn_minimax_risk_p_lt_two {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp2 : p < 2) {σ : ℝ} (hσ : 0 < σ) :
    ENNReal.ofReal ((1 / 868 : ℝ) *
        (if (1 + Real.log (d : ℝ))⁻¹ ≤ σ ^ 2 then 1
         else if (d : ℝ) ^ (-(2 / p.toReal)) ≤ σ ^ 2 then
           (σ ^ 2 * Real.log (Real.exp 1 * (d : ℝ) * σ ^ p.toReal)) ^ (1 - p.toReal / 2)
         else σ ^ 2 * (d : ℝ))) ≤
      minimaxMSE (unitLpBall d p) σ ∧
    minimaxMSE (unitLpBall d p) σ ≤
      ENNReal.ofReal (6 *
        (if (1 + Real.log (d : ℝ))⁻¹ ≤ σ ^ 2 then 1
         else if (d : ℝ) ^ (-(2 / p.toReal)) ≤ σ ^ 2 then
           (σ ^ 2 * Real.log (Real.exp 1 * (d : ℝ) * σ ^ p.toReal)) ^ (1 - p.toReal / 2)
         else σ ^ 2 * (d : ℝ))) := by
  have hgsm := thm_known_result_GSM hd hp0 hσ
  rwa [controlFn_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hp2))] at hgsm

/-- High-noise regime of display `eqn:minimax-risk-p`(ii): for $p \in (0, 2)$ and
$\sigma^2 \ge (1 + \log d)^{-1}$, $\frac{1}{868} \le \mathcal{M}(\mathsf{B}_p^d, \sigma) \le 1$. -/
theorem eqn_minimax_risk_p_lt_two_high {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp2 : p < 2) {σ : ℝ} (hσ : 0 < σ) (hhi : (1 + Real.log (d : ℝ))⁻¹ ≤ σ ^ 2) :
    ENNReal.ofReal (1 / 868 : ℝ) ≤ minimaxMSE (unitLpBall d p) σ ∧
    minimaxMSE (unitLpBall d p) σ ≤ 1 := by
  refine ⟨?_, ?_⟩
  · have h := minimaxMSE_unitLpBall_lower_lt_two hd hp0 hp2 hσ
    rwa [controlFn_high_noise hp2 hhi, mul_one] at h
  · calc minimaxMSE (unitLpBall d p) σ
        ≤ setRad (unitLpBall d p) ^ 2 := minimaxMSE_le_setRad_sq _ σ
      _ = 1 := by rw [setRad_unitLpBall_of_le_two hd hp0 hp2.le, one_pow]

/-- Intermediate-noise regime of display `eqn:minimax-risk-p`(ii): for $p \in (0, 2)$ and
$\sigma^2 \in [d^{-2/p}, (1 + \log d)^{-1}]$,
$\frac{1}{868} (\sigma^2 \log(e d \sigma^p))^{1 - p/2} \le \mathcal{M}(\mathsf{B}_p^d, \sigma)
\le 6 (\sigma^2 \log(e d \sigma^p))^{1 - p/2}$. -/
theorem eqn_minimax_risk_p_lt_two_mid {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp2 : p < 2) {σ : ℝ} (hσ : 0 < σ)
    (hlo : (d : ℝ) ^ (-(2 / p.toReal)) ≤ σ ^ 2)
    (hhi : σ ^ 2 ≤ (1 + Real.log (d : ℝ))⁻¹) :
    ENNReal.ofReal ((1 / 868 : ℝ) *
        (σ ^ 2 * Real.log (Real.exp 1 * (d : ℝ) * σ ^ p.toReal)) ^ (1 - p.toReal / 2)) ≤
      minimaxMSE (unitLpBall d p) σ ∧
    minimaxMSE (unitLpBall d p) σ ≤
      ENNReal.ofReal (6 *
        (σ ^ 2 * Real.log (Real.exp 1 * (d : ℝ) * σ ^ p.toReal)) ^ (1 - p.toReal / 2)) := by
  rcases lt_or_eq_of_le hhi with hlt | heq
  · have hgsm := thm_known_result_GSM hd hp0 hσ
    rwa [controlFn_mid_noise hp2 hlo hlt] at hgsm
  · have hptop : p ≠ ∞ := (lt_of_lt_of_le hp2 (by simp)).ne
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    have hp_lt2 : p.toReal < 2 := by simpa using ENNReal.toReal_strict_mono (by norm_num) hp2
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    let x : ℝ := 1 + Real.log (d : ℝ)
    have hx_ge1 : 1 ≤ x := by
      dsimp [x]; linarith [Real.log_nonneg (by exact_mod_cast hd : (1 : ℝ) ≤ d)]
    have hσ2_eq : σ ^ 2 = x⁻¹ := heq
    let L : ℝ := Real.log (Real.exp 1 * (d : ℝ) * σ ^ p.toReal)
    have hL_eq : L = x - (p.toReal / 2) * Real.log x := by
      have hlogσ2 : Real.log (σ ^ 2) = -Real.log x := by rw [hσ2_eq, Real.log_inv]
      have hlogp : Real.log (σ ^ p.toReal) = -(p.toReal / 2) * Real.log x := by
        calc Real.log (σ ^ p.toReal)
            = p.toReal * Real.log σ := Real.log_rpow hσ _
          _ = (p.toReal / 2) * (2 * Real.log σ) := by ring
          _ = (p.toReal / 2) * Real.log (σ ^ 2) := by
              rw [Real.log_pow]; simp
          _ = -(p.toReal / 2) * Real.log x := by rw [hlogσ2]; ring
      calc L = Real.log (Real.exp 1) + Real.log (d : ℝ) + Real.log (σ ^ p.toReal) := by
            dsimp [L]
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (Real.exp_pos 1).ne' hd_pos.ne']
        _ = x - (p.toReal / 2) * Real.log x := by rw [Real.log_exp, hlogp]; dsimp [x]; ring
    have hlogx_le : Real.log x ≤ x / 2 := by
      have h1 : Real.log (x / Real.exp 1) ≤ x / Real.exp 1 - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by linarith) (Real.exp_pos 1))
      rw [Real.log_div (by linarith) (Real.exp_pos 1).ne', Real.log_exp] at h1
      have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have hdiv : x / Real.exp 1 ≤ x / 2 :=
        div_le_div_of_nonneg_left (by linarith) zero_lt_two he2
      linarith
    have hL_ge : x / 2 ≤ L := by
      have hmul : (p.toReal / 2) * Real.log x ≤ 1 * (x / 2) :=
        mul_le_mul (by linarith) hlogx_le (Real.log_nonneg hx_ge1) zero_le_one
      linarith [hL_eq]
    have hL_le : L ≤ x := by
      have hnn : 0 ≤ (p.toReal / 2) * Real.log x :=
        mul_nonneg (by positivity) (Real.log_nonneg hx_ge1)
      linarith [hL_eq]
    have hprod_lo : (1 / 2 : ℝ) ≤ σ ^ 2 * L := by
      rw [hσ2_eq]
      calc (1 / 2 : ℝ) = x⁻¹ * (x / 2) := by field_simp [(by linarith : x ≠ 0)]
        _ ≤ x⁻¹ * L := mul_le_mul_of_nonneg_left hL_ge (inv_nonneg.mpr (by linarith))
    have hprod_hi : σ ^ 2 * L ≤ 1 := by
      rw [hσ2_eq]
      exact (mul_le_mul_of_nonneg_left hL_le (inv_nonneg.mpr (by linarith))).trans_eq
        (inv_mul_cancel₀ (by linarith))
    have hexp_lo : (1 / 2 : ℝ) ≤ (σ ^ 2 * L) ^ (1 - p.toReal / 2) := by
      have h1 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 - p.toReal / 2) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (by linarith : 1 - p.toReal / 2 ≤ 1)
      exact h1.trans (Real.rpow_le_rpow (by norm_num) hprod_lo (by linarith))
    have hexp_hi : (σ ^ 2 * L) ^ (1 - p.toReal / 2) ≤ 1 :=
      (Real.rpow_le_rpow (by linarith) hprod_hi (by linarith)).trans_eq (Real.one_rpow _)
    have hhigh := eqn_minimax_risk_p_lt_two_high hd hp0 hp2 hσ heq.ge
    refine ⟨?_, ?_⟩
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) hhigh.1
      nlinarith
    · refine hhigh.2.trans ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Low-noise regime of display `eqn:minimax-risk-p`(ii): for $p \in (0, 2)$ and
$\sigma^2 \le d^{-2/p}$,
$\frac{1}{16} (\sigma^2 d) \le \mathcal{M}(\mathsf{B}_p^d, \sigma) \le \sigma^2 d$. -/
theorem eqn_minimax_risk_p_lt_two_low {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp2 : p < 2) {σ : ℝ} (hσ : 0 < σ) (hlo : σ ^ 2 ≤ (d : ℝ) ^ (-(2 / p.toReal))) :
    ENNReal.ofReal ((1 / 16 : ℝ) * (σ ^ 2 * (d : ℝ))) ≤ minimaxMSE (unitLpBall d p) σ ∧
    minimaxMSE (unitLpBall d p) σ ≤ ENNReal.ofReal (σ ^ 2 * (d : ℝ)) := by
  have hptop : p ≠ ∞ := (lt_of_lt_of_le hp2 (by simp)).ne
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, minimaxMSE_le_noise_dim _ σ⟩
  have hhyp := minimaxMSE_unitLpBall_lower_hypercube hd hp0 hσ
  have hmin : σ ^ 2 * (d : ℝ) ≤ (d : ℝ) ^ (1 - 2 / p.toReal) := by
    have h1 := mul_le_mul_of_nonneg_right hlo hd_pos.le
    rwa [show (d : ℝ) ^ (-(2 / p.toReal)) * (d : ℝ) = (d : ℝ) ^ (1 - 2 / p.toReal) by
      rw [← Real.rpow_add_one hd_pos.ne']; congr 1; ring] at h1
  simpa [hptop, min_eq_left hmin] using hhyp

end

end Papers.arxiv_2506_10354
