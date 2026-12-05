module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Ketz, Adam McCloskey, Jan Scherer,
   "Numerical Analysis of Test Optimality", arXiv:2512.19843 (v1),
   https://arxiv.org/abs/2512.19843v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2512_19843.Algorithms
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Application 2: Test Implied by the IICI in the Boundary Problem (`arXiv:2512.19843v1`)

This module formalizes Section 6.2 of Ketz, McCloskey, and Scherer (2025), *"Numerical Analysis of
Test Optimality"*: Cox's (2024) inequality-imposed confidence interval (IICI) for a scalar
parameter $\beta$ in a bivariate Gaussian experiment
$Y = (Y_1, Y_2)' \sim \mathcal{N}\bigl((\beta, \delta)', \begin{pmatrix} 1 & \rho \\ \rho & 1
\end{pmatrix}\bigr)$ with $\delta \ge 0$ and known correlation $|\rho| < 1$. The joint bivariate
normal density is built directly on `TauCeti.Probability.multivariateGaussianPDFReal` and bridged
to `ProbabilityTheory.multivariateGaussian`, the $(1-\alpha)$-nominal critical value
$z_{1-\alpha/2}$ is bound to `ProbabilityTheory.stdNormalUpperQuantile (α / 2)`, the standard
two-sided $t$-test is proved to have exact size $\alpha$ on the bivariate null $\beta = \beta_0,
\delta \ge 0$, and both `iiciTest` and the Section 6.2 switching test ($\delta_{\mathrm{SP}} = 6$)
are wired to `testSet` and `rejectionProb`.

## Main declarations

- `Papers.arxiv_2512_19843.bivariateStdCov`, `Papers.arxiv_2512_19843.bivariateStdCov_posDef`,
  `Papers.arxiv_2512_19843.bivariateGaussianDensity`,
  `Papers.arxiv_2512_19843.bivariateGaussianDensity_eq`,
  `Papers.arxiv_2512_19843.integral_bivariateGaussianDensity`: bivariate normal experiment model.
- `Papers.arxiv_2512_19843.iiciCritVal`, `Papers.arxiv_2512_19843.iiciThreshold`,
  `Papers.arxiv_2512_19843.stdCILower`, `Papers.arxiv_2512_19843.stdCIUpper`,
  `Papers.arxiv_2512_19843.zeroImposedCILower`,
  `Papers.arxiv_2512_19843.zeroImposedCIUpper`.
- `Papers.arxiv_2512_19843.iiciLower`, `Papers.arxiv_2512_19843.iiciUpper`,
  `Papers.arxiv_2512_19843.iiciSet`, `Papers.arxiv_2512_19843.iiciTest`,
  `Papers.arxiv_2512_19843.iiciTest_mem_testSet`.
- `Papers.arxiv_2512_19843.rejectionProb_bivariate_eq_integral_multivariateGaussian`,
  `Papers.arxiv_2512_19843.rejectionProb_bivariate_stdTest_null`,
  `Papers.arxiv_2512_19843.stdTest_bivariate_mem_levelTestSet`,
  `Papers.arxiv_2512_19843.bivariateSwitchingTest_mem_testSet`.
- `Papers.arxiv_2512_19843.iiciSet_of_gt_threshold`,
  `Papers.arxiv_2512_19843.iiciSet_of_le_neg_threshold`,
  `Papers.arxiv_2512_19843.iiciSet_of_mem_Ioc_threshold`: three-regime characterization.
- `Papers.arxiv_2512_19843.two_mul_sqrt_mul_le_iiciLength`,
  `Papers.arxiv_2512_19843.iiciSet_nonempty`,
  `Papers.arxiv_2512_19843.iiciLength_le_stdCILength`,
  `Papers.arxiv_2512_19843.iiciLength_lt_two_mul_of_lt_threshold`.

## Source correspondence

- Section 6.2 (`\label{sec:Cox:app}`, `\eqref{eq:H0:bdy}`, lines 878–940): `bivariateStdCov`,
  `bivariateStdCov_posDef`, `bivariateGaussianDensity`, `bivariateGaussianDensity_eq`,
  `bivariateGaussianDensity_pos`, `measurable_bivariateGaussianDensity`,
  `integrable_bivariateGaussianDensity`, `integral_bivariateGaussianDensity`, `iiciCritVal`,
  `iiciThreshold`, `mul_iiciThreshold`, `iiciThreshold_pos`, `stdCILower`, `stdCIUpper`,
  `zeroImposedCILower`, `zeroImposedCIUpper`, `iiciLower`, `iiciUpper`, `iiciSet`, `iiciTest`,
  `iiciTest_mem_testSet`, `stdTest_iff_not_mem_stdCI`,
  `rejectionProb_bivariate_eq_integral_multivariateGaussian`,
  `rejectionProb_bivariate_iiciTest_mem_Icc`, `rejectionProb_bivariate_stdTest_null`,
  `stdTest_bivariate_mem_levelTestSet`, `bivariateSwitchingTest_mem_testSet`,
  `zeroImposedCILower_at_threshold`, `zeroImposedCIUpper_at_neg_threshold`, `iiciLower_eq_max`,
  `iiciUpper_eq_max`, `iiciSet_of_gt_threshold`, `iiciSet_of_le_neg_threshold`,
  `iiciSet_of_mem_Ioc_threshold`, `two_mul_sqrt_mul_le_iiciLength`, `iiciLower_le_iiciUpper`,
  `iiciSet_nonempty`, `iiciLength_le_stdCILength`, `iiciLength_lt_two_mul_of_lt_threshold`.

## Formalization Notes

None.
-/

public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_19843

/-! ### Bivariate Gaussian Boundary Experiment -/

/-- Covariance matrix $\Sigma(\rho) = \begin{pmatrix} 1 & \rho \\ \rho & 1 \end{pmatrix}$ of the
bivariate Gaussian experiment in Section 6.2. -/
def bivariateStdCov (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, ρ], ![ρ, 1]]

theorem bivariateStdCov_def (ρ : ℝ) :
    bivariateStdCov ρ = Matrix.of ![![1, ρ], ![ρ, 1]] := by rfl

/-- Determinant $\det \Sigma(\rho) = 1 - \rho^2$. -/
theorem bivariateStdCov_det (ρ : ℝ) : (bivariateStdCov ρ).det = 1 - ρ ^ 2 := by
  rw [bivariateStdCov_def, Matrix.det_fin_two]
  simp [sq]

/-- When $|\rho| < 1$, the covariance matrix $\Sigma(\rho)$ is strictly positive definite. -/
theorem bivariateStdCov_posDef {ρ : ℝ} (hρ : |ρ| < 1) : (bivariateStdCov ρ).PosDef := by
  have hsymm : (bivariateStdCov ρ).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x hx ↦ ?_⟩
  have h1m : 0 < 1 - ρ ^ 2 := by
    have : ρ ^ 2 < 1 := by nlinarith [abs_lt.mp hρ]
    linarith
  have hquad : star x ⬝ᵥ (bivariateStdCov ρ).mulVec x =
      (x 0 + ρ * x 1) ^ 2 + (1 - ρ ^ 2) * (x 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, bivariateStdCov_def, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hquad]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i
      · exact h0
      · exact hx1
    rw [hx1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    exact sq_pos_iff.mpr hx0
  · have hpos2 : 0 < (1 - ρ ^ 2) * (x 1) ^ 2 := mul_pos h1m (sq_pos_iff.mpr hx1)
    linarith [sq_nonneg (x 0 + ρ * x 1)]

private lemma bivariateStdCov_inv_eq {ρ : ℝ} (hρ : |ρ| < 1) :
    (bivariateStdCov ρ)⁻¹ = (1 - ρ ^ 2)⁻¹ • Matrix.of ![![1, -ρ], ![-ρ, 1]] := by
  have h1m : 1 - ρ ^ 2 ≠ 0 := by nlinarith [abs_lt.mp hρ]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bivariateStdCov_def] <;>
    field_simp [h1m] <;> ring

/-- Joint bivariate normal probability density function $f(y_1, y_2; \beta, \delta, \rho)$ of
$\mathcal{N}\bigl((\beta, \delta)', \Sigma(\rho)\bigr)$ relative to Lebesgue measure on
$\mathbb{R}^2$, defined directly via `TauCeti.Probability.multivariateGaussianPDFReal`. -/
def bivariateGaussianDensity (ρ β δ : ℝ) (y : ℝ × ℝ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal
    (WithLp.toLp 2 ![β, δ]) (bivariateStdCov ρ) (WithLp.toLp 2 ![y.1, y.2])

theorem bivariateGaussianDensity_def (ρ β δ : ℝ) (y : ℝ × ℝ) :
    bivariateGaussianDensity ρ β δ y =
      TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 ![β, δ]) (bivariateStdCov ρ) (WithLp.toLp 2 ![y.1, y.2]) := by rfl

/-- Explicit bivariate normal density formula for $|\rho| < 1$. -/
theorem bivariateGaussianDensity_eq {ρ : ℝ} (hρ : |ρ| < 1) (β δ : ℝ) (y : ℝ × ℝ) :
    bivariateGaussianDensity ρ β δ y =
      (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ *
        Real.exp (-((y.1 - β) ^ 2 - 2 * ρ * (y.1 - β) * (y.2 - δ) + (y.2 - δ) ^ 2) /
          (2 * (1 - ρ ^ 2))) := by
  have h1m : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  rw [bivariateGaussianDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have hcard : (-(Fintype.card (Fin 2) : ℝ) / 2) = (-1 : ℝ) := by norm_num
  have hpi : (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
    rw [hcard, Real.rpow_neg_one]
  have hdet : (bivariateStdCov ρ).det ^ (-(1 : ℝ) / 2) = (Real.sqrt (1 - ρ ^ 2))⁻¹ := by
    rw [bivariateStdCov_det, show -(1 : ℝ) / 2 = -(1 / 2) by ring,
      Real.rpow_neg h1m.le, ← Real.sqrt_eq_rpow]
  have hquad : ⟪WithLp.toLp 2 ![y.1, y.2] - WithLp.toLp 2 ![β, δ],
      (bivariateStdCov ρ)⁻¹.toEuclideanLin
        (WithLp.toLp 2 ![y.1, y.2] - WithLp.toLp 2 ![β, δ])⟫ =
      ((y.1 - β) ^ 2 - 2 * ρ * (y.1 - β) * (y.2 - δ) + (y.2 - δ) ^ 2) / (1 - ρ ^ 2) := by
    rw [bivariateStdCov_inv_eq hρ, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
    have hlin : ∀ z : EuclideanSpace ℝ (Fin 2),
        (((1 - ρ ^ 2)⁻¹ • Matrix.of ![![1, -ρ], ![-ρ, 1]]).toEuclideanLin z).ofLp =
          ((1 - ρ ^ 2)⁻¹ • Matrix.of ![![1, -ρ], ![-ρ, 1]]).mulVec z.ofLp :=
      fun z ↦ by simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) _ z
    rw [hlin]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.mulVec, Matrix.smul_apply, Matrix.of_apply,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    field_simp [h1m.ne']
    ring
  rw [hpi, hdet, hquad, ← mul_inv]
  congr 2
  field_simp [h1m.ne']

/-- When $|\rho| < 1$, the bivariate normal density $f(\cdot; \beta, \delta, \rho)$ is strictly
positive everywhere on $\mathbb{R}^2$. -/
theorem bivariateGaussianDensity_pos {ρ : ℝ} (hρ : |ρ| < 1) (β δ : ℝ) (y : ℝ × ℝ) :
    0 < bivariateGaussianDensity ρ β δ y :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos
    (bivariateStdCov_posDef hρ).det_pos _ _

/-- The bivariate normal density is always nonnegative on $\mathbb{R}^2$. -/
theorem bivariateGaussianDensity_nonneg (ρ β δ : ℝ) (y : ℝ × ℝ) :
    0 ≤ bivariateGaussianDensity ρ β δ y :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _

/-- Borel measurability of `bivariateGaussianDensity ρ β δ` on `ℝ × ℝ`. -/
theorem measurable_bivariateGaussianDensity (ρ β δ : ℝ) :
    Measurable (bivariateGaussianDensity ρ β δ) := by
  have hm : Measurable (fun y : ℝ × ℝ ↦ WithLp.toLp 2 ![y.1, y.2]) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> simp [measurable_fst, measurable_snd])
  exact (TauCeti.Probability.measurable_multivariateGaussianPDFReal
    (WithLp.toLp 2 ![β, δ]) (bivariateStdCov ρ)).comp hm

private def finTwoProdToEuclid : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma finTwoProdToEuclid_apply (y : ℝ × ℝ) :
    finTwoProdToEuclid y = WithLp.toLp 2 ![y.1, y.2] := by
  ext i
  fin_cases i <;> rfl

private lemma volume_preserving_finTwoProdToEuclid :
    MeasurePreserving finTwoProdToEuclid (volume : Measure (ℝ × ℝ))
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm

/-- Bridge between the bivariate normal measure on `EuclideanSpace ℝ (Fin 2)` and Lebesgue measure
weighted by `bivariateGaussianDensity`. -/
theorem multivariateGaussian_bivariateStdCov_eq_withDensity {ρ : ℝ} (hρ : |ρ| < 1) (β δ : ℝ) :
    ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 ![β, δ]) (bivariateStdCov ρ) =
      volume.withDensity (TauCeti.Probability.multivariateGaussianPDF
        (WithLp.toLp 2 ![β, δ]) (bivariateStdCov ρ)) :=
  TauCeti.Probability.multivariateGaussian_eq_withDensity (bivariateStdCov_posDef hρ) _

/-- Lebesgue integrability of `bivariateGaussianDensity ρ β δ` when $|\rho| < 1$. -/
theorem integrable_bivariateGaussianDensity {ρ : ℝ} (hρ : |ρ| < 1) (β δ : ℝ) :
    Integrable (bivariateGaussianDensity ρ β δ) volume := by
  have hm : AEStronglyMeasurable (bivariateGaussianDensity ρ β δ) volume :=
    (measurable_bivariateGaussianDensity ρ β δ).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  have hmp := volume_preserving_finTwoProdToEuclid
  have hlin : (∫⁻ y : ℝ × ℝ, ‖bivariateGaussianDensity ρ β δ y‖ₑ ∂volume) =
      ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        TauCeti.Probability.multivariateGaussianPDF
          (WithLp.toLp 2 ![β, δ]) (bivariateStdCov ρ) x ∂volume := by
    have heq : (fun y : ℝ × ℝ ↦ ‖bivariateGaussianDensity ρ β δ y‖ₑ) =
        fun y ↦ TauCeti.Probability.multivariateGaussianPDF
          (WithLp.toLp 2 ![β, δ]) (bivariateStdCov ρ) (finTwoProdToEuclid y) := by
      ext y
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (bivariateGaussianDensity_nonneg ρ β δ y),
        bivariateGaussianDensity_def, TauCeti.Probability.multivariateGaussianPDF_def,
        finTwoProdToEuclid_apply]
    rw [heq, ← hmp.map_eq,
      lintegral_map (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)
        finTwoProdToEuclid.measurable]
  have hprob : (ProbabilityTheory.multivariateGaussian
      (WithLp.toLp 2 ![β, δ]) (bivariateStdCov ρ)) Set.univ = 1 := measure_univ
  rw [multivariateGaussian_bivariateStdCov_eq_withDensity hρ β δ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hprob
  change _ < ⊤
  rw [hlin, hprob]
  exact ENNReal.one_lt_top

/-- Normalization $\int_{\mathbb{R}^2} f(y_1, y_2; \beta, \delta, \rho)\, dy = 1$ for
$|\rho| < 1$. -/
theorem integral_bivariateGaussianDensity {ρ : ℝ} (hρ : |ρ| < 1) (β δ : ℝ) :
    ∫ y : ℝ × ℝ, bivariateGaussianDensity ρ β δ y ∂volume = 1 := by
  have hmp := volume_preserving_finTwoProdToEuclid
  have heq : (fun y : ℝ × ℝ ↦ bivariateGaussianDensity ρ β δ y) =
      fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 ![β, δ]) (bivariateStdCov ρ) (finTwoProdToEuclid y) := by
    ext y; rw [bivariateGaussianDensity_def, finTwoProdToEuclid_apply]
  have him : ∫ x : EuclideanSpace ℝ (Fin 2),
      TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 ![β, δ]) (bivariateStdCov ρ) x ∂volume =
      ∫ y : ℝ × ℝ, bivariateGaussianDensity ρ β δ y ∂volume := by
    rw [heq, ← hmp.map_eq,
      integral_map finTwoProdToEuclid.measurable.aemeasurable
        (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _).aestronglyMeasurable]
  rw [← him]
  have hpos := fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg
    (WithLp.toLp 2 ![β, δ]) (bivariateStdCov ρ) x
  have hprob : (ProbabilityTheory.multivariateGaussian
      (WithLp.toLp 2 ![β, δ]) (bivariateStdCov ρ)) Set.univ = 1 := measure_univ
  rw [multivariateGaussian_bivariateStdCov_eq_withDensity hρ β δ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hprob
  have hint := integral_eq_lintegral_of_nonneg_ae
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (.of_forall hpos)
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _).aestronglyMeasurable
  rw [hint]
  simp only [TauCeti.Probability.multivariateGaussianPDF_def] at hprob
  rw [hprob, ENNReal.toReal_one]

/-! ### Critical Value, IICI Switching Threshold, and Bounds -/

/-- Canonical two-sided standard normal $(1 - \alpha/2)$ quantile $z_{1 - \alpha/2}$ used in Cox's
(2024) $(1-\alpha)$-nominal IICI (Section 6.2, line 917). -/
def iiciCritVal (α : ℝ) : ℝ :=
  ProbabilityTheory.stdNormalUpperQuantile (α / 2)

theorem iiciCritVal_def (α : ℝ) :
    iiciCritVal α = ProbabilityTheory.stdNormalUpperQuantile (α / 2) := by rfl

/-- For $\alpha \in (0, 1)$, the two-sided normal quantile $z_{1 - \alpha/2}$ is strictly
positive. -/
theorem iiciCritVal_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < iiciCritVal α :=
  stdNormalUpperQuantile_half_pos hα0 hα1

/-- Switching threshold $c = \frac{1 - \sqrt{1 - \rho^2}}{\rho} z_{1-\alpha/2}$ for the
inequality-imposed confidence interval (IICI) of Cox (2024). -/
def iiciThreshold (ρ α : ℝ) : ℝ :=
  ((1 - Real.sqrt (1 - ρ ^ 2)) / ρ) * iiciCritVal α

theorem iiciThreshold_def (ρ α : ℝ) :
    iiciThreshold ρ α = ((1 - Real.sqrt (1 - ρ ^ 2)) / ρ) * iiciCritVal α := by rfl

/-- For $\rho \ne 0$, $\rho \cdot c = (1 - \sqrt{1 - \rho^2}) z_{1-\alpha/2}$. -/
theorem mul_iiciThreshold {ρ : ℝ} (hρ : ρ ≠ 0) (α : ℝ) :
    ρ * iiciThreshold ρ α = (1 - Real.sqrt (1 - ρ ^ 2)) * iiciCritVal α := by
  rw [iiciThreshold_def, ← mul_assoc, mul_div_cancel₀ _ hρ]

private lemma sqrt_one_sub_sq_lt_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    Real.sqrt (1 - ρ ^ 2) < 1 := by
  have hsub_nonneg : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have hsub_lt : 1 - ρ ^ 2 < 1 := by nlinarith
  simpa using Real.sqrt_lt_sqrt hsub_nonneg hsub_lt

/-- For $0 < \rho \le 1$ and $\alpha \in (0, 1)$, the IICI switching threshold $c$ is strictly
positive. -/
theorem iiciThreshold_pos {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) :
    0 < iiciThreshold ρ α := by
  rw [iiciThreshold_def]
  have hlt : Real.sqrt (1 - ρ ^ 2) < 1 := sqrt_one_sub_sq_lt_one hρ0 hρ1
  exact mul_pos (div_pos (by linarith) hρ0) (iiciCritVal_pos hα0 hα1)

/-- Lower bound $Y_1 - z_{1-\alpha/2}$ of the standard two-sided confidence interval that ignores
$Y_2$. -/
def stdCILower (α y₁ : ℝ) : ℝ :=
  y₁ - iiciCritVal α

theorem stdCILower_def (α y₁ : ℝ) : stdCILower α y₁ = y₁ - iiciCritVal α := by rfl

/-- Upper bound $Y_1 + z_{1-\alpha/2}$ of the standard two-sided confidence interval that ignores
$Y_2$. -/
def stdCIUpper (α y₁ : ℝ) : ℝ :=
  y₁ + iiciCritVal α

theorem stdCIUpper_def (α y₁ : ℝ) : stdCIUpper α y₁ = y₁ + iiciCritVal α := by rfl

/-- Link between the standard CI and Section 2's two-sided Gaussian $t$-test: $\beta_0$ lies
outside $[Y_1 - z_{1-\alpha/2}, Y_1 + z_{1-\alpha/2}]$ if and only if
`twoSidedGaussianTest (iiciCritVal α) (y₁ - β₀) = 1`. -/
theorem stdTest_iff_not_mem_stdCI (α y₁ β₀ : ℝ) :
    twoSidedGaussianTest (iiciCritVal α) (y₁ - β₀) = 1 ↔
      β₀ ∉ Set.Icc (stdCILower α y₁) (stdCIUpper α y₁) := by
  rw [twoSidedGaussianTest_apply]
  split_ifs with h
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rw [stdCILower_def, stdCIUpper_def, Set.mem_Icc, not_and_or, not_le, not_le]
    rcases lt_abs.mp h with h1 | h1
    · left; linarith
    · right; linarith
  · refine ⟨fun h01 ↦ by norm_num at h01, fun hor ↦ False.elim (h ?_)⟩
    rw [stdCILower_def, stdCIUpper_def, Set.mem_Icc, not_and_or, not_le, not_le] at hor
    rw [lt_abs]
    rcases hor with hlt | hlt
    · left; linarith
    · right; linarith

/-- Lower bound $Y_1 - \rho Y_2 - \sqrt{1 - \rho^2}\, z_{1-\alpha/2}$ of the two-sided confidence
interval that imposes $\delta = 0$. -/
def zeroImposedCILower (ρ α y₁ y₂ : ℝ) : ℝ :=
  y₁ - ρ * y₂ - Real.sqrt (1 - ρ ^ 2) * iiciCritVal α

theorem zeroImposedCILower_def (ρ α y₁ y₂ : ℝ) :
    zeroImposedCILower ρ α y₁ y₂ =
      y₁ - ρ * y₂ - Real.sqrt (1 - ρ ^ 2) * iiciCritVal α := by rfl

/-- Upper bound $Y_1 - \rho Y_2 + \sqrt{1 - \rho^2}\, z_{1-\alpha/2}$ of the two-sided confidence
interval that imposes $\delta = 0$. -/
def zeroImposedCIUpper (ρ α y₁ y₂ : ℝ) : ℝ :=
  y₁ - ρ * y₂ + Real.sqrt (1 - ρ ^ 2) * iiciCritVal α

theorem zeroImposedCIUpper_def (ρ α y₁ y₂ : ℝ) :
    zeroImposedCIUpper ρ α y₁ y₂ =
      y₁ - ρ * y₂ + Real.sqrt (1 - ρ ^ 2) * iiciCritVal α := by rfl

/-- Lower bound of the $(1-\alpha)$-nominal inequality-imposed confidence interval (IICI) of
Cox (2024): $Y_1 - z_{1-\alpha/2}$ if $Y_2 > c$, and
$Y_1 - \rho Y_2 - \sqrt{1 - \rho^2}\, z_{1-\alpha/2}$ otherwise. -/
def iiciLower (ρ α y₁ y₂ : ℝ) : ℝ :=
  if iiciThreshold ρ α < y₂ then y₁ - iiciCritVal α
  else y₁ - ρ * y₂ - Real.sqrt (1 - ρ ^ 2) * iiciCritVal α

theorem iiciLower_def (ρ α y₁ y₂ : ℝ) :
    iiciLower ρ α y₁ y₂ =
      if iiciThreshold ρ α < y₂ then y₁ - iiciCritVal α
      else y₁ - ρ * y₂ - Real.sqrt (1 - ρ ^ 2) * iiciCritVal α := by rfl

@[simp, grind =]
theorem iiciLower_of_gt {ρ α y₁ y₂ : ℝ} (h : iiciThreshold ρ α < y₂) :
    iiciLower ρ α y₁ y₂ = y₁ - iiciCritVal α := by
  simp [iiciLower_def, h]

@[simp, grind =]
theorem iiciLower_of_le {ρ α y₁ y₂ : ℝ} (h : y₂ ≤ iiciThreshold ρ α) :
    iiciLower ρ α y₁ y₂ = y₁ - ρ * y₂ - Real.sqrt (1 - ρ ^ 2) * iiciCritVal α := by
  simp [iiciLower_def, not_lt.mpr h]

/-- Upper bound of the $(1-\alpha)$-nominal inequality-imposed confidence interval (IICI) of
Cox (2024): $Y_1 + z_{1-\alpha/2}$ if $Y_2 > -c$, and
$Y_1 - \rho Y_2 + \sqrt{1 - \rho^2}\, z_{1-\alpha/2}$ otherwise. -/
def iiciUpper (ρ α y₁ y₂ : ℝ) : ℝ :=
  if -iiciThreshold ρ α < y₂ then y₁ + iiciCritVal α
  else y₁ - ρ * y₂ + Real.sqrt (1 - ρ ^ 2) * iiciCritVal α

theorem iiciUpper_def (ρ α y₁ y₂ : ℝ) :
    iiciUpper ρ α y₁ y₂ =
      if -iiciThreshold ρ α < y₂ then y₁ + iiciCritVal α
      else y₁ - ρ * y₂ + Real.sqrt (1 - ρ ^ 2) * iiciCritVal α := by rfl

@[simp, grind =]
theorem iiciUpper_of_gt {ρ α y₁ y₂ : ℝ} (h : -iiciThreshold ρ α < y₂) :
    iiciUpper ρ α y₁ y₂ = y₁ + iiciCritVal α := by
  simp [iiciUpper_def, h]

@[simp, grind =]
theorem iiciUpper_of_le {ρ α y₁ y₂ : ℝ} (h : y₂ ≤ -iiciThreshold ρ α) :
    iiciUpper ρ α y₁ y₂ = y₁ - ρ * y₂ + Real.sqrt (1 - ρ ^ 2) * iiciCritVal α := by
  simp [iiciUpper_def, not_lt.mpr h]

/-- The inequality-imposed confidence interval
$\mathrm{IICI}(Y_1, Y_2) = [L(Y_1, Y_2), U(Y_1, Y_2)]$ of Cox (2024). -/
def iiciSet (ρ α y₁ y₂ : ℝ) : Set ℝ :=
  Set.Icc (iiciLower ρ α y₁ y₂) (iiciUpper ρ α y₁ y₂)

theorem iiciSet_def (ρ α y₁ y₂ : ℝ) :
    iiciSet ρ α y₁ y₂ = Set.Icc (iiciLower ρ α y₁ y₂) (iiciUpper ρ α y₁ y₂) := by rfl

@[simp, grind =]
theorem mem_iiciSet_iff {ρ α y₁ y₂ β₀ : ℝ} :
    β₀ ∈ iiciSet ρ α y₁ y₂ ↔ iiciLower ρ α y₁ y₂ ≤ β₀ ∧ β₀ ≤ iiciUpper ρ α y₁ y₂ := by rfl

/-- Hypothesis test implied by the IICI for testing $H_0 : \beta = \beta_0, \delta \ge 0$ against
$H_1 : \beta \ne \beta_0, \delta \ge 0$, rejecting $H_0$ when $\beta_0 \notin \mathrm{IICI}$. -/
def iiciTest (ρ α β₀ : ℝ) (y : ℝ × ℝ) : ℝ :=
  by classical exact if β₀ ∈ iiciSet ρ α y.1 y.2 then 0 else 1

theorem iiciTest_def (ρ α β₀ : ℝ) (y : ℝ × ℝ) :
    iiciTest ρ α β₀ y = by classical exact if β₀ ∈ iiciSet ρ α y.1 y.2 then 0 else 1 := by rfl

@[simp, grind =]
theorem iiciTest_of_mem {ρ α β₀ : ℝ} {y : ℝ × ℝ} (h : β₀ ∈ iiciSet ρ α y.1 y.2) :
    iiciTest ρ α β₀ y = 0 := by
  classical
  simp [iiciTest_def, h]

@[simp, grind =]
theorem iiciTest_of_not_mem {ρ α β₀ : ℝ} {y : ℝ × ℝ} (h : β₀ ∉ iiciSet ρ α y.1 y.2) :
    iiciTest ρ α β₀ y = 1 := by
  classical
  simp [iiciTest_def, h]

/-- The IICI-implied rejection test `iiciTest ρ α β₀` is measurable and `[0, 1]`-valued, hence
belongs to `testSet (ℝ × ℝ)`. -/
theorem iiciTest_mem_testSet (ρ α β₀ : ℝ) :
    iiciTest ρ α β₀ ∈ testSet (ℝ × ℝ) := by
  classical
  rw [mem_testSet_iff]
  have hlow : Measurable (fun y : ℝ × ℝ ↦ iiciLower ρ α y.1 y.2) := by
    have hfun : (fun y : ℝ × ℝ ↦ iiciLower ρ α y.1 y.2) =
        fun y ↦ if iiciThreshold ρ α < y.2 then y.1 - iiciCritVal α
          else y.1 - ρ * y.2 - Real.sqrt (1 - ρ ^ 2) * iiciCritVal α := by
      ext y; rfl
    rw [hfun]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (measurable_fst.sub measurable_const)
      (((measurable_fst.sub (measurable_snd.const_mul ρ)).sub measurable_const))
  have hupp : Measurable (fun y : ℝ × ℝ ↦ iiciUpper ρ α y.1 y.2) := by
    have hfun : (fun y : ℝ × ℝ ↦ iiciUpper ρ α y.1 y.2) =
        fun y ↦ if -iiciThreshold ρ α < y.2 then y.1 + iiciCritVal α
          else y.1 - ρ * y.2 + Real.sqrt (1 - ρ ^ 2) * iiciCritVal α := by
      ext y; rfl
    rw [hfun]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (measurable_fst.add measurable_const)
      (((measurable_fst.sub (measurable_snd.const_mul ρ)).add measurable_const))
  have hset : MeasurableSet {y : ℝ × ℝ | β₀ ∈ iiciSet ρ α y.1 y.2} := by
    have heq : {y : ℝ × ℝ | β₀ ∈ iiciSet ρ α y.1 y.2} =
        {y : ℝ × ℝ | iiciLower ρ α y.1 y.2 ≤ β₀} ∩
          {y : ℝ × ℝ | β₀ ≤ iiciUpper ρ α y.1 y.2} := by
      ext y; simp [mem_iiciSet_iff]
    rw [heq]
    exact (measurableSet_le hlow measurable_const).inter (measurableSet_le measurable_const hupp)
  refine ⟨?_, fun y ↦ ?_⟩
  · have hfun : iiciTest ρ α β₀ = fun y ↦ if β₀ ∈ iiciSet ρ α y.1 y.2 then 0 else 1 := by
      ext y; rfl
    rw [hfun]
    exact Measurable.ite hset measurable_const measurable_const
  · rw [iiciTest_def]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩

/-! ### Continuity, Regime Decomposition, Non-emptiness, and Length Bounds -/

/-- Continuity of the IICI lower bound at the switching threshold $Y_2 = c$: the
$\delta = 0$-imposed lower bound coincides with the standard lower bound $Y_1 - z_{1-\alpha/2}$
at $Y_2 = c$. -/
theorem zeroImposedCILower_at_threshold {ρ : ℝ} (hρ : ρ ≠ 0) (α y₁ : ℝ) :
    zeroImposedCILower ρ α y₁ (iiciThreshold ρ α) = stdCILower α y₁ := by
  rw [zeroImposedCILower_def, stdCILower_def, mul_iiciThreshold hρ]
  ring

/-- Continuity of the IICI upper bound at the switching threshold $Y_2 = -c$: the
$\delta = 0$-imposed upper bound coincides with the standard upper bound $Y_1 + z_{1-\alpha/2}$
at $Y_2 = -c$. -/
theorem zeroImposedCIUpper_at_neg_threshold {ρ : ℝ} (hρ : ρ ≠ 0) (α y₁ : ℝ) :
    zeroImposedCIUpper ρ α y₁ (-iiciThreshold ρ α) = stdCIUpper α y₁ := by
  rw [zeroImposedCIUpper_def, stdCIUpper_def, mul_neg, mul_iiciThreshold hρ]
  ring

private lemma zeroImposedCILower_sub_stdCILower {ρ : ℝ} (hρ : ρ ≠ 0) (α y₁ y₂ : ℝ) :
    zeroImposedCILower ρ α y₁ y₂ - stdCILower α y₁ = ρ * (iiciThreshold ρ α - y₂) := by
  have hmul := mul_iiciThreshold hρ α
  rw [zeroImposedCILower_def, stdCILower_def]
  linarith

private lemma stdCIUpper_sub_zeroImposedCIUpper {ρ : ℝ} (hρ : ρ ≠ 0) (α y₁ y₂ : ℝ) :
    stdCIUpper α y₁ - zeroImposedCIUpper ρ α y₁ y₂ = ρ * (y₂ + iiciThreshold ρ α) := by
  have hmul := mul_iiciThreshold hρ α
  rw [zeroImposedCIUpper_def, stdCIUpper_def]
  linarith

/-- For $\rho > 0$, the IICI lower bound equals the pointwise maximum of the standard lower bound
$Y_1 - z_{1-\alpha/2}$ and the $\delta = 0$-imposed lower bound. -/
theorem iiciLower_eq_max {ρ : ℝ} (hρ : 0 < ρ) (α y₁ y₂ : ℝ) :
    iiciLower ρ α y₁ y₂ = max (stdCILower α y₁) (zeroImposedCILower ρ α y₁ y₂) := by
  have hdiff := zeroImposedCILower_sub_stdCILower (ne_of_gt hρ) α y₁ y₂
  rw [stdCILower_def] at hdiff ⊢
  by_cases h : iiciThreshold ρ α < y₂
  · rw [iiciLower_of_gt h]
    symm
    apply max_eq_left
    have hneg : ρ * (iiciThreshold ρ α - y₂) < 0 := mul_neg_of_pos_of_neg hρ (by linarith)
    linarith
  · have hle : y₂ ≤ iiciThreshold ρ α := not_lt.mp h
    rw [iiciLower_of_le hle, ← zeroImposedCILower_def]
    symm
    apply max_eq_right
    have hpos : 0 ≤ ρ * (iiciThreshold ρ α - y₂) := mul_nonneg (le_of_lt hρ) (by linarith)
    linarith

/-- For $\rho > 0$, the IICI upper bound equals the pointwise maximum of the standard upper bound
$Y_1 + z_{1-\alpha/2}$ and the $\delta = 0$-imposed upper bound. -/
theorem iiciUpper_eq_max {ρ : ℝ} (hρ : 0 < ρ) (α y₁ y₂ : ℝ) :
    iiciUpper ρ α y₁ y₂ = max (stdCIUpper α y₁) (zeroImposedCIUpper ρ α y₁ y₂) := by
  have hdiff := stdCIUpper_sub_zeroImposedCIUpper (ne_of_gt hρ) α y₁ y₂
  rw [stdCIUpper_def] at hdiff ⊢
  by_cases h : -iiciThreshold ρ α < y₂
  · rw [iiciUpper_of_gt h]
    symm
    apply max_eq_left
    have hpos : 0 < ρ * (y₂ + iiciThreshold ρ α) := mul_pos hρ (by linarith)
    linarith
  · have hle : y₂ ≤ -iiciThreshold ρ α := not_lt.mp h
    rw [iiciUpper_of_le hle, ← zeroImposedCIUpper_def]
    symm
    apply max_eq_right
    have hneg : ρ * (y₂ + iiciThreshold ρ α) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hρ) (by linarith)
    linarith

/-- For $\rho > 0$, the standard lower bound never exceeds the IICI lower bound. -/
theorem stdCILower_le_iiciLower {ρ : ℝ} (hρ : 0 < ρ) (α y₁ y₂ : ℝ) :
    stdCILower α y₁ ≤ iiciLower ρ α y₁ y₂ := by
  rw [iiciLower_eq_max hρ]
  exact le_max_left _ _

/-- First regime ($Y_2 > c$): when $0 < \rho \le 1$, $\alpha \in (0, 1)$, and $Y_2 > c$, the IICI
coincides with the standard two-sided confidence interval
$[Y_1 - z_{1-\alpha/2}, Y_1 + z_{1-\alpha/2}]$. -/
theorem iiciSet_of_gt_threshold {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hα0 : 0 < α)
    (hα1 : α < 1) {y₁ y₂ : ℝ} (hy₂ : iiciThreshold ρ α < y₂) :
    iiciSet ρ α y₁ y₂ = Set.Icc (stdCILower α y₁) (stdCIUpper α y₁) := by
  have hc : 0 < iiciThreshold ρ α := iiciThreshold_pos hρ0 hρ1 hα0 hα1
  have hneg : -iiciThreshold ρ α < y₂ := by linarith
  rw [iiciSet_def, iiciLower_of_gt hy₂, iiciUpper_of_gt hneg, stdCILower_def, stdCIUpper_def]

/-- Second regime ($Y_2 \le -c$): when $0 < \rho \le 1$, $\alpha \in (0, 1)$, and $Y_2 \le -c$,
the IICI coincides with the $\delta = 0$-imposed two-sided confidence interval. -/
theorem iiciSet_of_le_neg_threshold {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hα0 : 0 < α)
    (hα1 : α < 1) {y₁ y₂ : ℝ} (hy₂ : y₂ ≤ -iiciThreshold ρ α) :
    iiciSet ρ α y₁ y₂ = Set.Icc (zeroImposedCILower ρ α y₁ y₂) (zeroImposedCIUpper ρ α y₁ y₂) := by
  have hc : 0 < iiciThreshold ρ α := iiciThreshold_pos hρ0 hρ1 hα0 hα1
  have hpos : y₂ ≤ iiciThreshold ρ α := by linarith
  rw [iiciSet_def, iiciLower_of_le hpos, iiciUpper_of_le hy₂, zeroImposedCILower_def,
    zeroImposedCIUpper_def]

/-- Third regime ($-c < Y_2 \le c$): when $\rho > 0$ and $-c < Y_2 \le c$, the IICI is
$[Y_1 - \rho Y_2 - \sqrt{1 - \rho^2}\, z_{1-\alpha/2}, Y_1 + z_{1-\alpha/2}]$, matching the
intersection of the standard two-sided CI with the $\delta = 0$-imposed lower half-line. -/
theorem iiciSet_of_mem_Ioc_threshold {ρ α : ℝ} (hρ : 0 < ρ) {y₁ y₂ : ℝ}
    (hy₂ : y₂ ∈ Set.Ioc (-iiciThreshold ρ α) (iiciThreshold ρ α)) :
    iiciSet ρ α y₁ y₂ = Set.Icc (zeroImposedCILower ρ α y₁ y₂) (stdCIUpper α y₁) ∧
      iiciSet ρ α y₁ y₂ =
        Set.Icc (stdCILower α y₁) (stdCIUpper α y₁) ∩
          Set.Ici (zeroImposedCILower ρ α y₁ y₂) := by
  have heq : iiciSet ρ α y₁ y₂ = Set.Icc (zeroImposedCILower ρ α y₁ y₂) (stdCIUpper α y₁) := by
    rw [iiciSet_def, iiciLower_of_le hy₂.2, iiciUpper_of_gt hy₂.1, zeroImposedCILower_def,
      stdCIUpper_def]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hlow_diff := zeroImposedCILower_sub_stdCILower (ne_of_gt hρ) α y₁ y₂
  have hlow_le : stdCILower α y₁ ≤ zeroImposedCILower ρ α y₁ y₂ := by
    have h1 : 0 ≤ ρ * (iiciThreshold ρ α - y₂) :=
      mul_nonneg (le_of_lt hρ) (sub_nonneg.mpr hy₂.2)
    linarith
  ext x
  simp only [Set.mem_Icc, Set.mem_inter_iff, Set.mem_Ici]
  exact ⟨fun hx ↦ ⟨⟨le_trans hlow_le hx.1, hx.2⟩, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1.2⟩⟩

/-- Lower bound on the length of the IICI: for $|\rho| < 1$ and $\alpha \in (0, 1)$, the length of
the IICI is at least $2\sqrt{1 - \rho^2}\, z_{1-\alpha/2}$. -/
theorem two_mul_sqrt_mul_le_iiciLength {ρ α : ℝ} (hρ : |ρ| < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (y₁ y₂ : ℝ) :
    2 * Real.sqrt (1 - ρ ^ 2) * iiciCritVal α ≤ iiciUpper ρ α y₁ y₂ - iiciLower ρ α y₁ y₂ := by
  have h1m : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hsq : Real.sqrt (1 - ρ ^ 2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg ρ] : 1 - ρ ^ 2 ≤ 1)
  have hz : 0 < iiciCritVal α := iiciCritVal_pos hα0 hα1
  rcases lt_trichotomy ρ 0 with hρneg | rfl | hρpos
  · have hρ0 : ρ ≠ 0 := ne_of_lt hρneg
    by_cases h1 : iiciThreshold ρ α < y₂
    · rw [iiciLower_of_gt h1]
      by_cases h2 : -iiciThreshold ρ α < y₂
      · rw [iiciUpper_of_gt h2]
        nlinarith
      · have h2' : y₂ ≤ -iiciThreshold ρ α := not_lt.mp h2
        rw [iiciUpper_of_le h2']
        have hdiff := zeroImposedCILower_sub_stdCILower hρ0 α y₁ y₂
        have hnonneg : 0 ≤ ρ * (iiciThreshold ρ α - y₂) :=
          mul_nonneg_of_nonpos_of_nonpos hρneg.le (by linarith)
        rw [zeroImposedCILower_def, stdCILower_def] at hdiff
        linarith
    · have h1' : y₂ ≤ iiciThreshold ρ α := not_lt.mp h1
      rw [iiciLower_of_le h1']
      by_cases h2 : -iiciThreshold ρ α < y₂
      · rw [iiciUpper_of_gt h2]
        have hc : iiciThreshold ρ α < 0 := by
          have hlt : Real.sqrt (1 - ρ ^ 2) < 1 := by
            simpa using Real.sqrt_lt_sqrt h1m (by nlinarith [sq_pos_iff.mpr hρ0] : 1 - ρ ^ 2 < 1)
          rw [iiciThreshold_def]
          exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (by linarith) hρneg) hz
        linarith
      · have h2' : y₂ ≤ -iiciThreshold ρ α := not_lt.mp h2
        rw [iiciUpper_of_le h2']
        linarith
  · rw [iiciLower_def, iiciUpper_def, iiciThreshold_def]
    simp only [zero_mul, sub_zero, zero_pow two_ne_zero, Real.sqrt_one, one_mul]
    split_ifs <;> linarith
  · have hρ1 : ρ ≤ 1 := (abs_lt.mp hρ).2.le
    have hlt : Real.sqrt (1 - ρ ^ 2) < 1 := sqrt_one_sub_sq_lt_one hρpos hρ1
    by_cases h1 : iiciThreshold ρ α < y₂
    · have hc : 0 < iiciThreshold ρ α := iiciThreshold_pos hρpos hρ1 hα0 hα1
      have h2 : -iiciThreshold ρ α < y₂ := by linarith
      rw [iiciLower_of_gt h1, iiciUpper_of_gt h2]
      nlinarith
    · have h1' : y₂ ≤ iiciThreshold ρ α := not_lt.mp h1
      rw [iiciLower_of_le h1']
      by_cases h2 : -iiciThreshold ρ α < y₂
      · rw [iiciUpper_of_gt h2]
        have hdiff := stdCIUpper_sub_zeroImposedCIUpper (ne_of_gt hρpos) α y₁ y₂
        have hpos : 0 < ρ * (y₂ + iiciThreshold ρ α) := mul_pos hρpos (by linarith)
        rw [stdCIUpper_def, zeroImposedCIUpper_def] at hdiff
        linarith
      · have h2' : y₂ ≤ -iiciThreshold ρ α := not_lt.mp h2
        rw [iiciUpper_of_le h2']
        linarith

/-- For $|\rho| < 1$ and $\alpha \in (0, 1)$, the IICI lower bound never exceeds the IICI
upper bound. -/
theorem iiciLower_le_iiciUpper {ρ α : ℝ} (hρ : |ρ| < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (y₁ y₂ : ℝ) :
    iiciLower ρ α y₁ y₂ ≤ iiciUpper ρ α y₁ y₂ := by
  have hlen := two_mul_sqrt_mul_le_iiciLength hρ hα0 hα1 y₁ y₂
  have hz : 0 ≤ iiciCritVal α := (iiciCritVal_pos hα0 hα1).le
  have hnonneg : 0 ≤ 2 * Real.sqrt (1 - ρ ^ 2) * iiciCritVal α := by positivity
  linarith

/-- For $|\rho| < 1$ and $\alpha \in (0, 1)$, the inequality-imposed confidence interval
$\mathrm{IICI}(Y_1, Y_2)$ is non-empty for all $(Y_1, Y_2) \in \mathbb{R}^2$. -/
theorem iiciSet_nonempty {ρ α : ℝ} (hρ : |ρ| < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (y₁ y₂ : ℝ) :
    (iiciSet ρ α y₁ y₂).Nonempty :=
  Set.nonempty_Icc.mpr (iiciLower_le_iiciUpper hρ hα0 hα1 y₁ y₂)

/-- Property (iv) of the IICI (Section 6.2): for $|\rho| < 1$ and $\alpha \in (0, 1)$, the
IICI has weakly shorter length than the standard two-sided confidence interval
$[Y_1 - z_{1-\alpha/2}, Y_1 + z_{1-\alpha/2}]$. -/
theorem iiciLength_le_stdCILength {ρ α : ℝ} (hρ : |ρ| < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (y₁ y₂ : ℝ) :
    iiciUpper ρ α y₁ y₂ - iiciLower ρ α y₁ y₂ ≤ stdCIUpper α y₁ - stdCILower α y₁ := by
  rw [stdCIUpper_def, stdCILower_def]
  have h1m : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hsq : Real.sqrt (1 - ρ ^ 2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg ρ] : 1 - ρ ^ 2 ≤ 1)
  have hz : 0 < iiciCritVal α := iiciCritVal_pos hα0 hα1
  rcases lt_trichotomy ρ 0 with hρneg | rfl | hρpos
  · have hρ0 : ρ ≠ 0 := ne_of_lt hρneg
    by_cases h1 : iiciThreshold ρ α < y₂
    · rw [iiciLower_of_gt h1]
      by_cases h2 : -iiciThreshold ρ α < y₂
      · rw [iiciUpper_of_gt h2]
      · have h2' : y₂ ≤ -iiciThreshold ρ α := not_lt.mp h2
        rw [iiciUpper_of_le h2']
        have hdiff := stdCIUpper_sub_zeroImposedCIUpper hρ0 α y₁ y₂
        have hnonneg : 0 ≤ ρ * (y₂ + iiciThreshold ρ α) :=
          mul_nonneg_of_nonpos_of_nonpos hρneg.le (by linarith)
        rw [stdCIUpper_def, zeroImposedCIUpper_def] at hdiff
        linarith
    · have h1' : y₂ ≤ iiciThreshold ρ α := not_lt.mp h1
      rw [iiciLower_of_le h1']
      by_cases h2 : -iiciThreshold ρ α < y₂
      · rw [iiciUpper_of_gt h2]
        have hc : iiciThreshold ρ α < 0 := by
          have hlt : Real.sqrt (1 - ρ ^ 2) < 1 := by
            simpa using Real.sqrt_lt_sqrt h1m (by nlinarith [sq_pos_iff.mpr hρ0] : 1 - ρ ^ 2 < 1)
          rw [iiciThreshold_def]
          exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (by linarith) hρneg) hz
        linarith
      · have h2' : y₂ ≤ -iiciThreshold ρ α := not_lt.mp h2
        rw [iiciUpper_of_le h2']
        nlinarith
  · rw [iiciLower_def, iiciUpper_def, iiciThreshold_def]
    simp only [zero_mul, sub_zero, zero_pow two_ne_zero, Real.sqrt_one, one_mul]
    split_ifs <;> linarith
  · have hρ1 : ρ ≤ 1 := (abs_lt.mp hρ).2.le
    have hlt : Real.sqrt (1 - ρ ^ 2) < 1 := sqrt_one_sub_sq_lt_one hρpos hρ1
    by_cases h1 : iiciThreshold ρ α < y₂
    · have hc : 0 < iiciThreshold ρ α := iiciThreshold_pos hρpos hρ1 hα0 hα1
      have h2 : -iiciThreshold ρ α < y₂ := by linarith
      rw [iiciLower_of_gt h1, iiciUpper_of_gt h2]
    · have h1' : y₂ ≤ iiciThreshold ρ α := not_lt.mp h1
      rw [iiciLower_of_le h1']
      by_cases h2 : -iiciThreshold ρ α < y₂
      · rw [iiciUpper_of_gt h2]
        have hdiff := zeroImposedCILower_sub_stdCILower (ne_of_gt hρpos) α y₁ y₂
        have hpos : 0 ≤ ρ * (iiciThreshold ρ α - y₂) :=
          mul_nonneg (le_of_lt hρpos) (by linarith)
        rw [zeroImposedCILower_def, stdCILower_def] at hdiff
        linarith
      · have h2' : y₂ ≤ -iiciThreshold ρ α := not_lt.mp h2
        rw [iiciUpper_of_le h2']
        nlinarith

/-- For $0 < \rho \le 1$, $\alpha \in (0, 1)$, and $Y_2 < c$, the IICI is strictly shorter than
the standard two-sided confidence interval of length $2 z_{1-\alpha/2}$. -/
theorem iiciLength_lt_two_mul_of_lt_threshold {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) {y₁ y₂ : ℝ} (hy₂ : y₂ < iiciThreshold ρ α) :
    iiciUpper ρ α y₁ y₂ - iiciLower ρ α y₁ y₂ < 2 * iiciCritVal α := by
  have hlt : Real.sqrt (1 - ρ ^ 2) < 1 := sqrt_one_sub_sq_lt_one hρ0 hρ1
  have hz : 0 < iiciCritVal α := iiciCritVal_pos hα0 hα1
  rw [iiciLower_of_le (le_of_lt hy₂)]
  by_cases h2 : -iiciThreshold ρ α < y₂
  · rw [iiciUpper_of_gt h2]
    have hdiff := zeroImposedCILower_sub_stdCILower (ne_of_gt hρ0) α y₁ y₂
    have hpos : 0 < ρ * (iiciThreshold ρ α - y₂) := mul_pos hρ0 (by linarith)
    rw [zeroImposedCILower_def, stdCILower_def] at hdiff
    linarith
  · have h2' : y₂ ≤ -iiciThreshold ρ α := not_lt.mp h2
    rw [iiciUpper_of_le h2']
    nlinarith

/-! ### Rejection Probabilities, Standard $t$-Test Size $\alpha$, and Switching Test -/

/-- Under the bivariate Gaussian model $|\rho| < 1$, `rejectionProb` against
`bivariateGaussianDensity` coincides with the expectation under `multivariateGaussian`. -/
theorem rejectionProb_bivariate_eq_integral_multivariateGaussian {ρ : ℝ} (hρ : |ρ| < 1)
    {φ : ℝ × ℝ → ℝ} (hφ : φ ∈ testSet (ℝ × ℝ)) (β δ : ℝ) :
    rejectionProb volume (fun θ : ℝ × ℝ ↦ bivariateGaussianDensity ρ θ.1 θ.2) φ (β, δ) =
      ∫ x : EuclideanSpace ℝ (Fin 2), φ (x 0, x 1)
        ∂ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 ![β, δ]) (bivariateStdCov ρ) := by
  have hmp := volume_preserving_finTwoProdToEuclid
  have hmeas_φ : Measurable φ := measurable_of_mem_testSet hφ
  have hmeas_comp : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ φ (x 0, x 1)) :=
    hmeas_φ.comp (Measurable.prodMk (PiLp.continuous_apply 2 _ 0).measurable
      (PiLp.continuous_apply 2 _ 1).measurable)
  have hwith := multivariateGaussian_bivariateStdCov_eq_withDensity hρ β δ
  rw [rejectionProb_def]
  have heq : (fun y : ℝ × ℝ ↦ φ y * bivariateGaussianDensity ρ β δ y) =
      fun y ↦ (fun x : EuclideanSpace ℝ (Fin 2) ↦ φ (x 0, x 1) *
        TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 ![β, δ]) (bivariateStdCov ρ) x) (finTwoProdToEuclid y) := by
    ext y
    simp only [bivariateGaussianDensity_def, finTwoProdToEuclid_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have hint_map : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ φ (x 0, x 1) *
        TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 ![β, δ]) (bivariateStdCov ρ) x)
      (Measure.map finTwoProdToEuclid volume) :=
    (hmeas_comp.mul
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _)).aestronglyMeasurable
  have him : ∫ x : EuclideanSpace ℝ (Fin 2),
      φ (x 0, x 1) * TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 ![β, δ]) (bivariateStdCov ρ) x ∂volume =
      ∫ y : ℝ × ℝ, φ y * bivariateGaussianDensity ρ β δ y ∂volume := by
    rw [heq, ← hmp.map_eq, integral_map finTwoProdToEuclid.measurable.aemeasurable hint_map]
  rw [← him, hwith]
  symm
  rw [integral_withDensity_eq_integral_toReal_smul
    (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)
    (Filter.Eventually.of_forall fun _ ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ _)
    (fun x ↦ φ (x 0, x 1))]
  congr 1
  ext x
  rw [smul_eq_mul, mul_comm, TauCeti.Probability.toReal_multivariateGaussianPDF]

/-- The rejection probability of Cox's (2024) IICI-implied test lies in `[0, 1]` at every
$(\beta, \delta) \in \mathbb{R}^2$. -/
theorem rejectionProb_bivariate_iiciTest_mem_Icc {ρ : ℝ} (hρ : |ρ| < 1) (α β₀ β δ : ℝ) :
    rejectionProb volume (fun θ : ℝ × ℝ ↦ bivariateGaussianDensity ρ θ.1 θ.2)
      (iiciTest ρ α β₀) (β, δ) ∈ Set.Icc (0 : ℝ) 1 :=
  rejectionProb_mem_Icc (iiciTest_mem_testSet ρ α β₀)
    (Filter.Eventually.of_forall fun y ↦ bivariateGaussianDensity_nonneg ρ β δ y)
    (integrable_bivariateGaussianDensity hρ β δ) (integral_bivariateGaussianDensity hρ β δ)

/-- The standard two-sided $t$-test lifted to $\mathbb{R}^2$ lies in `testSet (ℝ × ℝ)`. -/
theorem stdTest_bivariate_mem_testSet (α β₀ : ℝ) :
    (fun y : ℝ × ℝ ↦ twoSidedGaussianTest (iiciCritVal α) (y.1 - β₀)) ∈ testSet (ℝ × ℝ) := by
  have ht : twoSidedGaussianTest (iiciCritVal α) ∈ testSet ℝ := by
    rw [testSet_def]
    exact isRandomizedTest_twoSidedGaussianTest (iiciCritVal α)
  rw [mem_testSet_iff]
  refine ⟨?_, fun y ↦ mem_Icc_of_mem_testSet ht (y.1 - β₀)⟩
  exact (measurable_of_mem_testSet ht).comp (measurable_fst.sub measurable_const)

/-- Marginalization of the bivariate standard two-sided $t$-test onto the first coordinate
$Y_1 \sim \mathcal{N}(\beta, 1)$. -/
theorem rejectionProb_bivariate_stdTest_eq {ρ : ℝ} (hρ : |ρ| < 1) (α β₀ β δ : ℝ) :
    rejectionProb volume (fun θ : ℝ × ℝ ↦ bivariateGaussianDensity ρ θ.1 θ.2)
      (fun y : ℝ × ℝ ↦ twoSidedGaussianTest (iiciCritVal α) (y.1 - β₀)) (β, δ) =
      ∫ y₁ : ℝ, twoSidedGaussianTest (iiciCritVal α) (y₁ - β₀)
        ∂ProbabilityTheory.gaussianReal β 1 := by
  rw [rejectionProb_bivariate_eq_integral_multivariateGaussian hρ
    (stdTest_bivariate_mem_testSet α β₀)]
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
      (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 ![β, δ]) (bivariateStdCov ρ))
      (ProbabilityTheory.gaussianReal β 1) := by
    have hev := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
      (μ := WithLp.toLp 2 ![β, δ]) (bivariateStdCov_posDef hρ).posSemidef (i := (0 : Fin 2))
    simpa [bivariateStdCov_def] using hev
  have hm1 : Measurable (fun y₁ : ℝ ↦ twoSidedGaussianTest (iiciCritVal α) (y₁ - β₀)) :=
    (isRandomizedTest_twoSidedGaussianTest (iiciCritVal α)).measurable.comp
      (measurable_id.sub measurable_const)
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm1.aestronglyMeasurable]

/-- Exact level-$\alpha$ null rejection probability of the standard two-sided $t$-test at any
$(\beta_0, \delta)$ in the bivariate Gaussian model (`|\rho| < 1`, `\alpha \in (0, 1)`). -/
theorem rejectionProb_bivariate_stdTest_null {ρ α : ℝ} (hρ : |ρ| < 1)
    (hα0 : 0 < α) (hα1 : α < 1) (β₀ δ : ℝ) :
    rejectionProb volume (fun θ : ℝ × ℝ ↦ bivariateGaussianDensity ρ θ.1 θ.2)
      (fun y : ℝ × ℝ ↦ twoSidedGaussianTest (iiciCritVal α) (y.1 - β₀)) (β₀, δ) = α := by
  rw [rejectionProb_bivariate_stdTest_eq hρ α β₀ β₀ δ]
  set z := iiciCritVal α
  have hz : 0 < z := iiciCritVal_pos hα0 hα1
  set S : Set ℝ := {y₁ : ℝ | z < |y₁ - β₀|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    ((continuous_abs.comp (continuous_id.sub continuous_const)).measurable)
  have hind : (fun y₁ : ℝ ↦ twoSidedGaussianTest z (y₁ - β₀)) = S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext y₁
    simp [twoSidedGaussianTest_apply, Set.indicator_apply, S]
  rw [hind, MeasureTheory.integral_indicator hS, MeasureTheory.setIntegral_const,
    smul_eq_mul, mul_one]
  have hcompl : Sᶜ = Set.Icc (β₀ - z) (β₀ + z) := by
    ext y₁
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Set.mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  have hprob : (ProbabilityTheory.gaussianReal β₀ 1).real S +
      (ProbabilityTheory.gaussianReal β₀ 1).real (Set.Icc (β₀ - z) (β₀ + z)) = 1 := by
    rw [← hcompl, measureReal_add_measureReal_compl hS, Measure.real_def, measure_univ,
      ENNReal.toReal_one]
  have hc : (ProbabilityTheory.gaussianReal β₀ 1).real (Set.Icc (β₀ - z) (β₀ + z)) =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z -
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-z) := by
    have hmeq := TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one β₀ (v := 1)
      one_ne_zero (l := β₀ - z) (r := β₀ + z) (s := Set.Icc (β₀ - z) (β₀ + z)) (by linarith)
      Set.Ioo_subset_Icc_self Subset.rfl
    have h1 : (β₀ + z - β₀) / Real.sqrt ((1 : NNReal) : ℝ) = z := by
      simp
    have h2 : (β₀ - z - β₀) / Real.sqrt ((1 : NNReal) : ℝ) = -z := by
      simp
    simpa only [h1, h2] using hmeq
  have hcdf_z : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z = 1 - α / 2 :=
    ProbabilityTheory.cdf_gaussianReal_stdNormalUpperQuantile (half_pos hα0) (by linarith)
  have hcdf_neg : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-z) =
      1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z :=
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg z
  linarith

/-- The standard two-sided $t$-test lies in `levelTestSet` for the bivariate null
$H_0 : \beta = \beta_0, \delta \ge 0$ (`TestOpt.tex:886`). -/
theorem stdTest_bivariate_mem_levelTestSet {ρ α : ℝ} (hρ : |ρ| < 1)
    (hα0 : 0 < α) (hα1 : α < 1) (β₀ : ℝ) :
    (fun y : ℝ × ℝ ↦ twoSidedGaussianTest (iiciCritVal α) (y.1 - β₀)) ∈
      levelTestSet volume (fun θ : ℝ × ℝ ↦ bivariateGaussianDensity ρ θ.1 θ.2)
        {p : ℝ × ℝ | p.1 = β₀ ∧ 0 ≤ p.2} α := by
  rw [mem_levelTestSet_iff]
  refine ⟨stdTest_bivariate_mem_testSet α β₀, fun p hp ↦ ?_⟩
  rcases p with ⟨β, δ⟩
  rcases hp with ⟨rfl, _⟩
  exact (rejectionProb_bivariate_stdTest_null hρ hα0 hα1 β δ).le

/-- Measurability of the Section 6.2 switching test with $\delta_{\mathrm{SP}} = 6$,
switching statistic $D(Y_1, Y_2) = Y_2$, and standard test given by the two-sided $t$-test
(`TestOpt.tex:935`). -/
theorem bivariateSwitchingTest_mem_testSet {M₀ : ℕ} (ρ α β₀ β δ : ℝ)
    (θ₀ : Fin M₀ → ℝ × ℝ) (lam : Fin M₀ → ℝ) :
    switchingTest (fun y : ℝ × ℝ ↦ y.2) 6
      (fun y : ℝ × ℝ ↦ twoSidedGaussianTest (iiciCritVal α) (y.1 - β₀))
      (fun θ : ℝ × ℝ ↦ bivariateGaussianDensity ρ θ.1 θ.2) θ₀
      (bivariateGaussianDensity ρ β δ) lam ∈ testSet (ℝ × ℝ) :=
  switchingTest_mem_testSet 6 lam measurable_snd (stdTest_bivariate_mem_testSet α β₀)
    (measurable_bivariateGaussianDensity ρ β δ)
    (fun i ↦ measurable_bivariateGaussianDensity ρ (θ₀ i).1 (θ₀ i).2)

end Papers.arxiv_2512_19843

