module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Majka, El-Mahdi El-Mhamdi, "The
   Strong, Weak and Benign Goodhart's law. An independence-free and paradigm-agnostic
   formalisation", arXiv:2505.23445 (v2), https://arxiv.org/abs/2505.23445v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2505_23445.Definitions
public import Papers.arxiv_2505_23445.GaussianTailAsymptotics

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Bivariate Gaussian Carrier and Exact Truncated Conditional Moments

Canonical bivariate Gaussian carrier `(G, ξ) ~ N(0, Σ)` and orthogonal decomposition
`G = ((a + c)/v) M + W` (`M = G + ξ`, `v = a + b + 2c`), deriving exact conditional moments,
variances, covariances, and correlation on `{M > m}` (`arXiv:2505.23445v2`).

## Source correspondence

* `results.tex:129-139`, `appendix.tex:151-368`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Asymptotics TauCeti.Probability
open scoped Topology ProbabilityTheory NNReal

namespace Papers.arxiv_2505_23445

section Carrier

/-- The $2 \times 2$ covariance matrix $\Sigma = \begin{pmatrix} a & c \\ c & b \end{pmatrix}$
(`results.tex:136-139`). -/
@[expose] def covMatrix2 (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, c], ![c, b]]

/-- Unfolding formula for `covMatrix2`. -/
theorem covMatrix2_def (a b c : ℝ) : covMatrix2 a b c = Matrix.of ![![a, c], ![c, b]] := by rfl

/-- Canonical bivariate Gaussian probability measure $\mathcal{N}(0, \Sigma)$ on $\mathbb{R}^2$
(`results.tex:130-135`). -/
@[expose] def bivariateGaussianMeasure (a b c : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian 0 (covMatrix2 a b c)

/-- Unfolding formula for `bivariateGaussianMeasure`. -/
theorem bivariateGaussianMeasure_def (a b c : ℝ) :
    bivariateGaussianMeasure a b c = multivariateGaussian 0 (covMatrix2 a b c) := by rfl

/-- True goal random variable $G(\omega) = \omega_0$ on $\mathbb{R}^2$. -/
@[expose] def gaussGoal (ω : EuclideanSpace ℝ (Fin 2)) : ℝ := ω 0

/-- Unfolding formula for `gaussGoal`. -/
theorem gaussGoal_def (ω : EuclideanSpace ℝ (Fin 2)) : gaussGoal ω = ω 0 := by rfl

/-- Discrepancy random variable $\xi(\omega) = \omega_1$ on $\mathbb{R}^2$. -/
@[expose] def gaussNoise (ω : EuclideanSpace ℝ (Fin 2)) : ℝ := ω 1

/-- Unfolding formula for `gaussNoise`. -/
theorem gaussNoise_def (ω : EuclideanSpace ℝ (Fin 2)) : gaussNoise ω = ω 1 := by rfl

/-- Proxy metric random variable $M(\omega) = G(\omega) + \xi(\omega)$ on $\mathbb{R}^2$. -/
@[expose] def gaussProxy (ω : EuclideanSpace ℝ (Fin 2)) : ℝ := ω 0 + ω 1

/-- Unfolding formula for `gaussProxy`. -/
theorem gaussProxy_def (ω : EuclideanSpace ℝ (Fin 2)) : gaussProxy ω = ω 0 + ω 1 := by rfl

@[simp]
theorem gaussProxy_eq_add (ω : EuclideanSpace ℝ (Fin 2)) :
    gaussProxy ω = gaussGoal ω + gaussNoise ω := by rfl

private lemma measurable_gaussGoal : Measurable gaussGoal := by
  change Measurable fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 0; fun_prop

private lemma measurable_gaussProxy : Measurable gaussProxy := by
  change Measurable fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 0 + ω 1; fun_prop

private lemma quadForm_covMatrix2 (a b c : ℝ) (x : Fin 2 → ℝ) :
    star x ⬝ᵥ ((covMatrix2 a b c).mulVec x) =
      a * (x 0) ^ 2 + 2 * c * (x 0) * (x 1) + b * (x 1) ^ 2 := by
  simp [covMatrix2_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring

private lemma isHermitian_covMatrix2 (a b c : ℝ) : (covMatrix2 a b c).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [covMatrix2_def]

/-- Positive semidefiniteness of `covMatrix2 a b c` under $0 \le a$, $0 \le b$, $c^2 \le ab$. -/
theorem posSemidef_covMatrix2 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ^ 2 ≤ a * b) :
    (covMatrix2 a b c).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_covMatrix2 a b c, fun x ↦ ?_⟩
  rw [quadForm_covMatrix2]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hc0 : c = 0 := by nlinarith [sq_nonneg c]
    subst hc0; nlinarith [sq_nonneg (x 1)]
  · have hpos : 0 ≤ (a * x 0 + c * x 1) ^ 2 + (a * b - c ^ 2) * (x 1) ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right (by linear_combination hpos) ha_pos

/-- Positive definiteness of `covMatrix2 a b c` under $a > 0$, $b > 0$, $|c| < \sqrt{ab}$. -/
theorem posDef_covMatrix2 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : |c| < Real.sqrt (a * b)) :
    (covMatrix2 a b c).PosDef := by
  have hsq : c ^ 2 < a * b := by
    have h1 := sq_lt_sq.mpr (hc.trans_eq (abs_of_nonneg (Real.sqrt_nonneg _)).symm)
    rwa [Real.sq_sqrt (mul_nonneg ha.le hb.le)] at h1
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_covMatrix2 a b c, fun x hx ↦ ?_⟩
  rw [quadForm_covMatrix2]
  have hpos : 0 < (a * x 0 + c * x 1) ^ 2 + (a * b - c ^ 2) * (x 1) ^ 2 := by
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, hx1])
      simpa [hx1] using sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx0)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (sub_pos.mpr hsq) (sq_pos_of_ne_zero hx1))
  exact pos_of_mul_pos_right (by linear_combination hpos) ha.le

private lemma isProbabilityMeasure_bivariate (a b c : ℝ) :
    IsProbabilityMeasure (bivariateGaussianMeasure a b c) := by
  rw [bivariateGaussianMeasure_def]; infer_instance

private lemma hasGaussianLaw_id_bivariate (a b c : ℝ) :
    HasGaussianLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (bivariateGaussianMeasure a b c) := by
  rw [bivariateGaussianMeasure_def]; exact IsGaussian.hasGaussianLaw_id

private lemma memLp_gaussGoal (a b c : ℝ) :
    MemLp gaussGoal 2 (bivariateGaussianMeasure a b c) :=
  ((hasGaussianLaw_id_bivariate a b c).map_fun (EuclideanSpace.proj (𝕜 := ℝ) 0)).memLp_two

private lemma memLp_gaussNoise (a b c : ℝ) :
    MemLp gaussNoise 2 (bivariateGaussianMeasure a b c) :=
  ((hasGaussianLaw_id_bivariate a b c).map_fun (EuclideanSpace.proj (𝕜 := ℝ) 1)).memLp_two

private lemma hasGaussianLaw_gaussProxy (a b c : ℝ) :
    HasGaussianLaw gaussProxy (bivariateGaussianMeasure a b c) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) 0 + EuclideanSpace.proj (𝕜 := ℝ) 1
  change HasGaussianLaw (fun ω : EuclideanSpace ℝ (Fin 2) ↦ L ω) (bivariateGaussianMeasure a b c)
  exact (hasGaussianLaw_id_bivariate a b c).map_fun L

private lemma memLp_gaussProxy (a b c : ℝ) :
    MemLp gaussProxy 2 (bivariateGaussianMeasure a b c) :=
  (hasGaussianLaw_gaussProxy a b c).memLp_two

private lemma integral_gaussGoal (a b c : ℝ) :
    ∫ ω, gaussGoal ω ∂bivariateGaussianMeasure a b c = 0 := by
  change ∫ ω : EuclideanSpace ℝ (Fin 2), ω 0 ∂multivariateGaussian 0 (covMatrix2 a b c) = 0
  rw [integral_eval_multivariateGaussian]; simp

private lemma integral_gaussProxy (a b c : ℝ) :
    ∫ ω, gaussProxy ω ∂bivariateGaussianMeasure a b c = 0 := by
  have _ := isProbabilityMeasure_bivariate a b c
  have h1 : ∫ ω, gaussNoise ω ∂bivariateGaussianMeasure a b c = 0 := by
    change ∫ ω : EuclideanSpace ℝ (Fin 2), ω 1 ∂multivariateGaussian 0 (covMatrix2 a b c) = 0
    rw [integral_eval_multivariateGaussian]; simp
  rw [show gaussProxy = fun ω ↦ gaussGoal ω + gaussNoise ω from rfl,
    integral_add ((memLp_gaussGoal a b c).integrable one_le_two)
      ((memLp_gaussNoise a b c).integrable one_le_two), integral_gaussGoal, h1, add_zero]

/-- Variance $\mathrm{Var}(G) = a$ when `covMatrix2 a b c` is positive semidefinite. -/
theorem variance_gaussGoal {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ^ 2 ≤ a * b) :
    Var[gaussGoal; bivariateGaussianMeasure a b c] = a := by
  change Var[fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 0;
    multivariateGaussian 0 (covMatrix2 a b c)] = a
  rw [variance_eval_multivariateGaussian (posSemidef_covMatrix2 ha hb hc) 0]; simp [covMatrix2_def]

/-- Variance $\mathrm{Var}(\xi) = b$ when `covMatrix2 a b c` is positive semidefinite. -/
theorem variance_gaussNoise {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ^ 2 ≤ a * b) :
    Var[gaussNoise; bivariateGaussianMeasure a b c] = b := by
  change Var[fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 1;
    multivariateGaussian 0 (covMatrix2 a b c)] = b
  rw [variance_eval_multivariateGaussian (posSemidef_covMatrix2 ha hb hc) 1]; simp [covMatrix2_def]

/-- Covariance $\mathrm{Cov}(G, \xi) = c$ when `covMatrix2 a b c` is positive semidefinite. -/
theorem covariance_gaussGoal_gaussNoise {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ^ 2 ≤ a * b) :
    cov[gaussGoal, gaussNoise; bivariateGaussianMeasure a b c] = c := by
  change cov[fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 0,
    fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 1; multivariateGaussian 0 (covMatrix2 a b c)] = c
  rw [covariance_eval_multivariateGaussian (posSemidef_covMatrix2 ha hb hc) 0 1]
  simp [covMatrix2_def]

/-- Marginal law of $G$ under `bivariateGaussianMeasure a b c`: $\mathcal{N}(0, a)$. -/
theorem map_gaussGoal {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ^ 2 ≤ a * b) :
    (bivariateGaussianMeasure a b c).map gaussGoal = gaussianReal 0 a.toNNReal := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
    (posSemidef_covMatrix2 ha hb hc) (i := (0 : Fin 2))
  change (multivariateGaussian 0 (covMatrix2 a b c)).map
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) = _
  simpa [covMatrix2_def] using hmp.map_eq

/-- Marginal law of $\xi$ under `bivariateGaussianMeasure a b c`: $\mathcal{N}(0, b)$. -/
theorem map_gaussNoise {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ^ 2 ≤ a * b) :
    (bivariateGaussianMeasure a b c).map gaussNoise = gaussianReal 0 b.toNNReal := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
    (posSemidef_covMatrix2 ha hb hc) (i := (1 : Fin 2))
  change (multivariateGaussian 0 (covMatrix2 a b c)).map
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) = _
  simpa [covMatrix2_def] using hmp.map_eq

private lemma variance_gaussProxy {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ^ 2 ≤ a * b) :
    Var[gaussProxy; bivariateGaussianMeasure a b c] = a + b + 2 * c := by
  have _ := isProbabilityMeasure_bivariate a b c
  rw [show gaussProxy = gaussGoal + gaussNoise from rfl,
    variance_add (memLp_gaussGoal a b c) (memLp_gaussNoise a b c), variance_gaussGoal ha hb hc,
    variance_gaussNoise ha hb hc, covariance_gaussGoal_gaussNoise ha hb hc]; ring

/-- Marginal law of $M = G + \xi$: $\mathcal{N}(0, a + b + 2c)$. -/
theorem map_gaussProxy {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ^ 2 ≤ a * b) :
    (bivariateGaussianMeasure a b c).map gaussProxy =
      gaussianReal 0 (a + b + 2 * c).toNNReal := by
  have _ := isProbabilityMeasure_bivariate a b c
  rw [(hasGaussianLaw_gaussProxy a b c).map_eq_gaussianReal, integral_gaussProxy a b c,
    variance_gaussProxy ha hb hc]

/-- Upper support endpoint $\overline{\mathfrak{S}}_G = \top$ for $a > 0$. -/
theorem rightEndpoint_map_gaussGoal {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : c ^ 2 ≤ a * b) :
    rightEndpoint ((bivariateGaussianMeasure a b c).map gaussGoal) = ⊤ := by
  rw [map_gaussGoal ha.le hb hc]
  exact rightEndpoint_gaussianReal_of_ne_zero 0 (Real.toNNReal_pos.mpr ha).ne'

/-- Lower support endpoint $\underline{\mathfrak{S}}_G = \bot$ for $a > 0$. -/
theorem leftEndpoint_map_gaussGoal {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : c ^ 2 ≤ a * b) :
    leftEndpoint ((bivariateGaussianMeasure a b c).map gaussGoal) = ⊥ := by
  rw [map_gaussGoal ha.le hb hc]
  exact leftEndpoint_gaussianReal_of_ne_zero 0 (Real.toNNReal_pos.mpr ha).ne'

/-- Upper support endpoint $\overline{\mathfrak{S}}_M = \top$ when $a + b + 2c > 0$. -/
theorem rightEndpoint_map_gaussProxy {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) :
    rightEndpoint ((bivariateGaussianMeasure a b c).map gaussProxy) = ⊤ := by
  rw [map_gaussProxy ha hb hc]
  exact rightEndpoint_gaussianReal_of_ne_zero 0 (Real.toNNReal_pos.mpr hv).ne'

end Carrier

section ExactTruncatedMoments

private lemma tendsto_rpow_mul_exp_neg_half_sq (k : ℝ) :
    Tendsto (fun t : ℝ ↦ t ^ k * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t)) atTop (𝓝 0) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) tendsto_id)).congr
      fun t ↦ by dsimp only [Function.comp_def, id]; ring_nf
  exact (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (by norm_num) k).trans_tendsto hexp

private lemma hasDerivAt_neg_half_sq (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -(1 / 2 : ℝ) * u ^ 2) (-t) t := by
  simpa using ((hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)

private lemma setIntegral_gaussianReal_Ioi_eq (f : ℝ → ℝ) (z : ℝ) :
    ∫ x in Set.Ioi z, f x ∂(gaussianReal 0 1) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ x in Set.Ioi z, f x * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, setIntegral_withDensity_eq_setIntegral_toReal_smul
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top) _ measurableSet_Ioi]
  have hcongr : (fun x : ℝ ↦ (gaussianPDF 0 1 x).toReal • f x) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (f x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    ext x; simp only [toReal_gaussianPDF, smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one]
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ congrFun hcongr x), integral_const_mul]

private lemma setIntegral_id_gaussianReal_Ioi (z : ℝ) :
    ∫ x in Set.Ioi z, x ∂(gaussianReal 0 1) = gaussianPDFReal 0 1 z := by
  rw [setIntegral_gaussianReal_Ioi_eq (fun x ↦ x) z]
  have hderiv : ∀ t ∈ Set.Ici z, HasDerivAt (fun u : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * u ^ 2))
      (t * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) t := fun t _ ↦
    ((hasDerivAt_neg_half_sq t).exp.neg).congr_deriv (by simp; ring_nf)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
      (by simpa using (tendsto_rpow_mul_exp_neg_half_sq 0).neg),
    TauCeti.Probability.gaussianPDFReal_zero_one]; ring_nf

private lemma setIntegral_sq_gaussianReal_Ioi (z : ℝ) :
    ∫ x in Set.Ioi z, x ^ 2 ∂(gaussianReal 0 1) = gaussianQ z + z * gaussianPDFReal 0 1 z := by
  rw [setIntegral_gaussianReal_Ioi_eq (fun x ↦ x ^ 2) z]
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  let F : ℝ → ℝ := fun t ↦ -t * Real.exp (-(1 / 2 : ℝ) * t ^ 2)
  have hderiv : ∀ t ∈ Set.Ici z, HasDerivAt F
      (t ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) - Real.exp (-(1 / 2 : ℝ) * t ^ 2)) t :=
    fun t _ ↦ ((hasDerivAt_id t).neg.fun_mul (hasDerivAt_neg_half_sq t).exp).congr_deriv
      (by simp only [Pi.neg_apply, id_eq]; ring)
  have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) (Set.Ioi z) := by
    simpa only [Real.rpow_ofNat] using
      (integrable_rpow_mul_exp_neg_mul_sq hb (s := (2 : ℝ)) (by norm_num)).integrableOn
  have hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)) (Set.Ioi z) :=
    (integrable_exp_neg_mul_sq hb).integrableOn
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub hint2)
    (by simpa only [F, Real.rpow_one, neg_mul, neg_zero] using
      (tendsto_rpow_mul_exp_neg_half_sq 1).neg)
  rw [integral_sub hint1 hint2] at hibp
  have hq_int : (Real.sqrt (2 * Real.pi))⁻¹ *
      ∫ t in Set.Ioi z, Real.exp (-(1 / 2 : ℝ) * t ^ 2) = gaussianQ z := by
    rw [gaussianQ_def]; congr 2; ext t; ring_nf
  have hsq_eq : ∫ t in Set.Ioi z, t ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) =
      z * Real.exp (-(1 / 2 : ℝ) * z ^ 2) +
        ∫ t in Set.Ioi z, Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    dsimp only [F] at hibp; linarith
  rw [hsq_eq, mul_add, hq_int, TauCeti.Probability.gaussianPDFReal_zero_one]; ring_nf

private lemma stdGaussian_Ioi_moments (z : ℝ) :
    ∫ x, x ∂(ProbabilityTheory.cond (gaussianReal 0 1) (Set.Ioi z)) = (millsRatio z)⁻¹ ∧
      ∫ x, x ^ 2 ∂(ProbabilityTheory.cond (gaussianReal 0 1) (Set.Ioi z)) =
        1 + z * (millsRatio z)⁻¹ := by
  have hint1 := measureReal_mul_condExpAbove (P := gaussianReal 0 1) id id z
  have hint2 := measureReal_mul_condExpAbove (P := gaussianReal 0 1) (fun x : ℝ ↦ x ^ 2) id z
  simp only [condExpAbove_def, id_eq] at hint1 hint2
  change (gaussianReal 0 1).real (Set.Ioi z) *
      ∫ ω, ω ∂ProbabilityTheory.cond (gaussianReal 0 1) (Set.Ioi z) =
    ∫ ω in Set.Ioi z, ω ∂gaussianReal 0 1 at hint1
  change (gaussianReal 0 1).real (Set.Ioi z) *
      ∫ x, x ^ 2 ∂ProbabilityTheory.cond (gaussianReal 0 1) (Set.Ioi z) =
    ∫ x in Set.Ioi z, x ^ 2 ∂gaussianReal 0 1 at hint2
  rw [← gaussianQ_eq_measureReal_Ioi, gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
    setIntegral_id_gaussianReal_Ioi] at hint1
  rw [← gaussianQ_eq_measureReal_Ioi, gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
    setIntegral_sq_gaussianReal_Ioi, gaussianQ_eq_millsRatio_mul_gaussianPDFReal] at hint2
  have hmr : millsRatio z ≠ 0 := millsRatio_ne_zero z
  have hφ : gaussianPDFReal 0 1 z ≠ 0 := (gaussianPDFReal_pos 0 1 z one_ne_zero).ne'
  refine ⟨eq_inv_of_mul_eq_one_right (mul_right_cancel₀ hφ (by linear_combination hint1)), ?_⟩
  have hmul : millsRatio z * ∫ x, x ^ 2 ∂ProbabilityTheory.cond (gaussianReal 0 1) (Set.Ioi z) =
      millsRatio z + z := mul_right_cancel₀ hφ (by linear_combination hint2)
  have hdiv : ∫ x, x ^ 2 ∂ProbabilityTheory.cond (gaussianReal 0 1) (Set.Ioi z) =
      (millsRatio z + z) / millsRatio z := eq_div_of_mul_eq hmr (by rw [mul_comm]; exact hmul)
  rw [hdiv, add_div, div_self hmr, div_eq_mul_inv, mul_comm z]

private lemma gaussianReal_eq_map_mul_sqrt {v : ℝ} (hv : 0 < v) :
    gaussianReal 0 v.toNNReal = (gaussianReal 0 1).map (fun z ↦ Real.sqrt v * z) := by
  rw [gaussianReal_map_const_mul]; congr 1; · simp
  · ext; simp [Real.sq_sqrt hv.le, max_eq_left hv.le]

/-- Exact tail probability $\mathbb{P}(M > m) = Q(m / \sqrt{a + b + 2c})$. -/
theorem probReal_gaussProxy_gt {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ) :
    (bivariateGaussianMeasure a b c).real {ω | m < gaussProxy ω} =
      gaussianQ (m / Real.sqrt (a + b + 2 * c)) := by
  change (bivariateGaussianMeasure a b c).real (gaussProxy ⁻¹' Set.Ioi m) = _
  rw [← map_measureReal_apply measurable_gaussProxy measurableSet_Ioi,
    map_gaussProxy ha hb hc, gaussianReal_eq_map_mul_sqrt hv,
    map_measureReal_apply (by fun_prop) measurableSet_Ioi,
    show (fun z : ℝ ↦ Real.sqrt (a + b + 2 * c) * z) ⁻¹' Set.Ioi m =
        Set.Ioi (m / Real.sqrt (a + b + 2 * c)) by
      ext z; simp [Set.mem_preimage, Set.mem_Ioi, div_lt_iff₀' (Real.sqrt_pos.mpr hv)],
    gaussianQ_eq_measureReal_Ioi]

private lemma prob_gaussProxy_gt_ne_zero {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ) :
    bivariateGaussianMeasure a b c {ω | m < gaussProxy ω} ≠ 0 := by
  have _ := isProbabilityMeasure_bivariate a b c; intro h0
  have hr : (bivariateGaussianMeasure a b c).real {ω | m < gaussProxy ω} = 0 := by
    rw [Measure.real_def, h0, ENNReal.toReal_zero]
  rw [probReal_gaussProxy_gt ha hb hc hv m] at hr; exact (gaussianQ_pos _).ne' hr

private lemma isProbabilityMeasure_cond_gaussProxy {a b c : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ) :
    IsProbabilityMeasure (condMeasureAbove (bivariateGaussianMeasure a b c) gaussProxy m) :=
  have _ := isProbabilityMeasure_bivariate a b c
  isProbabilityMeasure_condMeasureAbove (prob_gaussProxy_gt_ne_zero ha hb hc hv m)

private lemma memLp_cond {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ)
    {X : EuclideanSpace ℝ (Fin 2) → ℝ} (hX : MemLp X 2 (bivariateGaussianMeasure a b c)) :
    MemLp X 2 (condMeasureAbove (bivariateGaussianMeasure a b c) gaussProxy m) := by
  have _ := isProbabilityMeasure_bivariate a b c
  rw [condMeasureAbove_def, ProbabilityTheory.cond]
  exact (hX.restrict _).smul_measure
    (ENNReal.inv_ne_top.mpr (prob_gaussProxy_gt_ne_zero ha hb hc hv m))

private lemma integral_comp_gaussProxy_cond {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ ω, f (gaussProxy ω) ∂condMeasureAbove (bivariateGaussianMeasure a b c) gaussProxy m =
      ∫ z, f (Real.sqrt (a + b + 2 * c) * z)
        ∂ProbabilityTheory.cond (gaussianReal 0 1) (Set.Ioi (m / Real.sqrt (a + b + 2 * c))) := by
  have h1 : (condMeasureAbove (bivariateGaussianMeasure a b c) gaussProxy m).map gaussProxy =
      ProbabilityTheory.cond (gaussianReal 0 (a + b + 2 * c).toNNReal) (Set.Ioi m) := by
    rw [condMeasureAbove_def]
    exact map_cond_preimage measurable_gaussProxy one_ne_zero ENNReal.one_ne_top
      (fun A hA ↦ by
        rw [one_mul, ← map_gaussProxy ha hb hc, Measure.map_apply measurable_gaussProxy hA])
      measurableSet_Ioi
  have hpre : (fun z : ℝ ↦ Real.sqrt (a + b + 2 * c) * z) ⁻¹' Set.Ioi m =
      Set.Ioi (m / Real.sqrt (a + b + 2 * c)) := by
    ext z; simp [Set.mem_preimage, Set.mem_Ioi, div_lt_iff₀' (Real.sqrt_pos.mpr hv)]
  have h2 : ProbabilityTheory.cond (gaussianReal 0 (a + b + 2 * c).toNNReal) (Set.Ioi m) =
      (ProbabilityTheory.cond (gaussianReal 0 1) (Set.Ioi (m / Real.sqrt (a + b + 2 * c)))).map
        (fun z ↦ Real.sqrt (a + b + 2 * c) * z) := by
    rw [gaussianReal_eq_map_mul_sqrt hv, ← hpre]
    exact (map_cond_preimage (by fun_prop) one_ne_zero ENNReal.one_ne_top
      (fun A hA ↦ by rw [one_mul, Measure.map_apply (by fun_prop) hA]) measurableSet_Ioi).symm
  rw [← integral_map measurable_gaussProxy.aemeasurable hf.aestronglyMeasurable, h1, h2,
    integral_map (by fun_prop) hf.aestronglyMeasurable]

/-- Exact conditional expectation $\mathbb{E}[M \mid M > m] = \sqrt{v} / R(m/\sqrt{v})$,
where $v = a + b + 2c > 0$. -/
theorem condExpAbove_gaussProxy {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ) :
    condExpAbove (bivariateGaussianMeasure a b c) gaussProxy gaussProxy m =
      Real.sqrt (a + b + 2 * c) * (millsRatio (m / Real.sqrt (a + b + 2 * c)))⁻¹ := by
  have h0 := integral_comp_gaussProxy_cond ha hb hc hv m id continuous_id
  change ∫ ω, gaussProxy ω ∂condMeasureAbove (bivariateGaussianMeasure a b c) gaussProxy m =
      ∫ z, Real.sqrt (a + b + 2 * c) * z
        ∂ProbabilityTheory.cond (gaussianReal 0 1) (Set.Ioi (m / Real.sqrt (a + b + 2 * c))) at h0
  rw [condExpAbove_eq_integral, h0, integral_const_mul, (stdGaussian_Ioi_moments _).1]

/-- Exact conditional second moment
$\mathbb{E}[M^2 \mid M > m] = v\,(1 + (m/\sqrt{v}) R(m/\sqrt{v})^{-1})$. -/
theorem condExpAbove_sq_gaussProxy {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ) :
    condExpAbove (bivariateGaussianMeasure a b c) (fun ω ↦ gaussProxy ω ^ 2) gaussProxy m =
      (a + b + 2 * c) * (1 + (m / Real.sqrt (a + b + 2 * c)) *
        (millsRatio (m / Real.sqrt (a + b + 2 * c)))⁻¹) := by
  rw [condExpAbove_eq_integral,
    integral_comp_gaussProxy_cond ha hb hc hv m (fun x ↦ x ^ 2) (by fun_prop),
    show (fun z : ℝ ↦ (Real.sqrt (a + b + 2 * c) * z) ^ 2) =
      fun z ↦ (a + b + 2 * c) * z ^ 2 from funext fun z ↦ by rw [mul_pow, Real.sq_sqrt hv.le],
    integral_const_mul, (stdGaussian_Ioi_moments _).2]

/-- Exact conditional variance
$\mathrm{Var}(M \mid M > m) = v\,(1 + (m/\sqrt{v}) R(m/\sqrt{v})^{-1} - R(m/\sqrt{v})^{-2})$. -/
theorem condVarAbove_gaussProxy {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ) :
    condVarAbove (bivariateGaussianMeasure a b c) gaussProxy gaussProxy m =
      (a + b + 2 * c) * (1 + (m / Real.sqrt (a + b + 2 * c)) *
        (millsRatio (m / Real.sqrt (a + b + 2 * c)))⁻¹ -
        (millsRatio (m / Real.sqrt (a + b + 2 * c)))⁻¹ ^ 2) := by
  have _ := isProbabilityMeasure_cond_gaussProxy ha hb hc hv m
  rw [condVarAbove_def, ← condMeasureAbove_def,
    variance_eq_sub (memLp_cond ha hb hc hv m (memLp_gaussProxy a b c))]
  simp only [Pi.pow_apply, ← condExpAbove_eq_integral]
  rw [condExpAbove_sq_gaussProxy ha hb hc hv m, condExpAbove_gaussProxy ha hb hc hv m,
    mul_pow, Real.sq_sqrt hv.le]; ring

/-- Positivity of $1 + z R(z)^{-1} - R(z)^{-2} > 0$ for every $z \in \mathbb{R}$. -/
theorem one_add_mul_inv_millsRatio_sub_sq_pos (z : ℝ) :
    0 < 1 + z * (millsRatio z)⁻¹ - (millsRatio z)⁻¹ ^ 2 := by
  have hq : gaussianQ z ≠ 0 := gaussianQ_ne_zero z
  have hφ : gaussianPDFReal 0 1 z ≠ 0 := (gaussianPDFReal_pos 0 1 z one_ne_zero).ne'
  rw [show 1 + z * (millsRatio z)⁻¹ - (millsRatio z)⁻¹ ^ 2 =
      (gaussianQ z ^ 2 + gaussianQ z * gaussianPDFReal 0 1 z * z -
        gaussianPDFReal 0 1 z ^ 2) / gaussianQ z ^ 2 by
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]; field_simp [hq, hφ, (millsRatio_pos z).ne']]
  exact div_pos (sampford_strict_inequality z) (sq_pos_of_ne_zero hq)

/-- Strict positivity of $\mathrm{Var}(M \mid M > m)$ for any threshold $m \in \mathbb{R}$. -/
theorem condVarAbove_gaussProxy_pos {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ) :
    0 < condVarAbove (bivariateGaussianMeasure a b c) gaussProxy gaussProxy m := by
  rw [condVarAbove_gaussProxy ha hb hc hv m]
  exact mul_pos hv (one_add_mul_inv_millsRatio_sub_sq_pos _)

private def orthoResidGoal (a b c : ℝ) (ω : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  gaussGoal ω - (a + c) / (a + b + 2 * c) * gaussProxy ω

private lemma measurable_orthoResidGoal (a b c : ℝ) : Measurable (orthoResidGoal a b c) :=
  measurable_gaussGoal.sub (measurable_gaussProxy.const_mul _)

private lemma memLp_orthoResidGoal (a b c : ℝ) :
    MemLp (orthoResidGoal a b c) 2 (bivariateGaussianMeasure a b c) :=
  (memLp_gaussGoal a b c).sub ((memLp_gaussProxy a b c).const_mul _)

private lemma covariance_gaussGoal_gaussProxy {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) :
    cov[gaussGoal, gaussProxy; bivariateGaussianMeasure a b c] = a + c := by
  have _ := isProbabilityMeasure_bivariate a b c
  rw [show gaussProxy = gaussGoal + gaussNoise from rfl,
    covariance_add_right (memLp_gaussGoal a b c) (memLp_gaussGoal a b c) (memLp_gaussNoise a b c),
    covariance_self measurable_gaussGoal.aemeasurable, variance_gaussGoal ha hb hc,
    covariance_gaussGoal_gaussNoise ha hb hc]

private lemma indepFun_orthoResidGoal_gaussProxy {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) :
    orthoResidGoal a b c ⟂ᵢ[bivariateGaussianMeasure a b c] gaussProxy := by
  have _ := isProbabilityMeasure_bivariate a b c
  let p : ℝ := (a + c) / (a + b + 2 * c)
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (1 - p) • EuclideanSpace.proj (𝕜 := ℝ) 0 - p • EuclideanSpace.proj (𝕜 := ℝ) 1
  let L₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) 0 + EuclideanSpace.proj (𝕜 := ℝ) 1
  have hpair : HasGaussianLaw (fun ω ↦ (orthoResidGoal a b c ω, gaussProxy ω))
      (bivariateGaussianMeasure a b c) := by
    rw [show (fun ω : EuclideanSpace ℝ (Fin 2) ↦ (orthoResidGoal a b c ω, gaussProxy ω)) =
        fun ω ↦ (L₁.prod L₂) ω by
      ext ω <;> simp [L₁, L₂, p, orthoResidGoal, gaussGoal, gaussProxy]; ring]
    exact (hasGaussianLaw_id_bivariate a b c).map_fun (L₁.prod L₂)
  refine hpair.indepFun_of_covariance_eq_zero ?_
  rw [show orthoResidGoal a b c = gaussGoal - p • gaussProxy from rfl,
    covariance_sub_left (memLp_gaussGoal a b c) ((memLp_gaussProxy a b c).const_smul p)
      (memLp_gaussProxy a b c),
    covariance_smul_left, covariance_self measurable_gaussProxy.aemeasurable,
    covariance_gaussGoal_gaussProxy ha hb hc, variance_gaussProxy ha hb hc]
  dsimp only [p]; rw [div_mul_cancel₀ _ hv.ne', sub_self]

private lemma indepFun_cond_orthoResidGoal_gaussProxy {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ) :
    orthoResidGoal a b c ⟂ᵢ[condMeasureAbove (bivariateGaussianMeasure a b c) gaussProxy m]
      gaussProxy := by
  have _ := isProbabilityMeasure_bivariate a b c
  have _ := isProbabilityMeasure_cond_gaussProxy ha hb hc hv m
  have hind := (IndepFun_iff _ _ _).mp (indepFun_orthoResidGoal_gaussProxy ha hb hc hv)
  rw [IndepFun_iff]; rintro s _ hs ⟨B, hB, rfl⟩
  have hm_ne := prob_gaussProxy_gt_ne_zero ha hb hc hv m
  have hm_top : bivariateGaussianMeasure a b c {ω | m < gaussProxy ω} ≠ ⊤ := measure_ne_top _ _
  have hs_m : MeasurableSet s := (measurable_orthoResidGoal a b c).comap_le _ hs
  rw [condMeasureAbove_def, cond_apply' (hs_m.inter (measurable_gaussProxy hB)),
    cond_apply' hs_m, cond_apply' (measurable_gaussProxy hB),
    show {ω | m < gaussProxy ω} ∩ (s ∩ gaussProxy ⁻¹' B) =
      s ∩ gaussProxy ⁻¹' (B ∩ Set.Ioi m) by ext ω; simp [Set.mem_inter_iff]; tauto,
    show {ω | m < gaussProxy ω} ∩ s = s ∩ gaussProxy ⁻¹' Set.Ioi m by
      rw [show {ω | m < gaussProxy ω} = gaussProxy ⁻¹' Set.Ioi m from rfl, Set.inter_comm],
    show {ω | m < gaussProxy ω} ∩ gaussProxy ⁻¹' B = gaussProxy ⁻¹' (B ∩ Set.Ioi m) by
      ext ω; simp [Set.mem_inter_iff]; tauto,
    hind s _ hs ⟨B ∩ Set.Ioi m, hB.inter measurableSet_Ioi, rfl⟩,
    hind s _ hs ⟨Set.Ioi m, measurableSet_Ioi, rfl⟩]
  set P := bivariateGaussianMeasure a b c
  have hS : (P {ω | m < gaussProxy ω})⁻¹ * P {ω | m < gaussProxy ω} = 1 :=
    ENNReal.inv_mul_cancel hm_ne hm_top
  change (P {ω | m < gaussProxy ω})⁻¹ * (P s * P (gaussProxy ⁻¹' (B ∩ Set.Ioi m))) =
    ((P {ω | m < gaussProxy ω})⁻¹ * (P s * P {ω | m < gaussProxy ω})) *
      ((P {ω | m < gaussProxy ω})⁻¹ * P (gaussProxy ⁻¹' (B ∩ Set.Ioi m)))
  rw [show (P {ω | m < gaussProxy ω})⁻¹ * (P s * P {ω | m < gaussProxy ω}) = P s from by
    rw [mul_comm (P s), ← mul_assoc, hS, one_mul]]; ring

private lemma map_orthoResidGoal_cond {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ) :
    (condMeasureAbove (bivariateGaussianMeasure a b c) gaussProxy m).map (orthoResidGoal a b c) =
      (bivariateGaussianMeasure a b c).map (orthoResidGoal a b c) := by
  have _ := isProbabilityMeasure_bivariate a b c
  have hind := (IndepFun_iff _ _ _).mp (indepFun_orthoResidGoal_gaussProxy ha hb hc hv)
  ext A hA
  rw [Measure.map_apply (measurable_orthoResidGoal a b c) hA,
    Measure.map_apply (measurable_orthoResidGoal a b c) hA, condMeasureAbove_def,
    cond_apply' (measurable_orthoResidGoal a b c hA),
    show {ω | m < gaussProxy ω} ∩ orthoResidGoal a b c ⁻¹' A =
      orthoResidGoal a b c ⁻¹' A ∩ gaussProxy ⁻¹' Set.Ioi m by rw [Set.inter_comm]; rfl,
    hind _ _ ⟨A, hA, rfl⟩ ⟨Set.Ioi m, measurableSet_Ioi, rfl⟩]
  set P := bivariateGaussianMeasure a b c
  change (P {ω | m < gaussProxy ω})⁻¹ * (P (orthoResidGoal a b c ⁻¹' A) *
    P {ω | m < gaussProxy ω}) = _
  rw [mul_comm (P _), ← mul_assoc,
    ENNReal.inv_mul_cancel (prob_gaussProxy_gt_ne_zero ha hb hc hv m) (measure_ne_top _ _), one_mul]

private lemma integral_orthoResidGoal_cond {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ) :
    ∫ ω, orthoResidGoal a b c ω
        ∂condMeasureAbove (bivariateGaussianMeasure a b c) gaussProxy m = 0 := by
  have _ := isProbabilityMeasure_bivariate a b c
  have h1 := (integral_map (measurable_orthoResidGoal a b c).aemeasurable
    (f := fun x : ℝ ↦ x) aestronglyMeasurable_id (μ := condMeasureAbove
      (bivariateGaussianMeasure a b c) gaussProxy m)).symm
  have h2 := integral_map (measurable_orthoResidGoal a b c).aemeasurable
    (f := fun x : ℝ ↦ x) aestronglyMeasurable_id (μ := bivariateGaussianMeasure a b c)
  change ∫ ω, orthoResidGoal a b c ω
      ∂condMeasureAbove (bivariateGaussianMeasure a b c) gaussProxy m = _ at h1
  change _ = ∫ ω, orthoResidGoal a b c ω ∂bivariateGaussianMeasure a b c at h2
  rw [h1, map_orthoResidGoal_cond ha hb hc hv m, h2,
    show orthoResidGoal a b c = fun ω ↦ gaussGoal ω - (a + c) / (a + b + 2 * c) * gaussProxy ω
      from rfl,
    integral_sub ((memLp_gaussGoal a b c).integrable one_le_two)
      (((memLp_gaussProxy a b c).const_mul _).integrable one_le_two),
    integral_const_mul, integral_gaussGoal, integral_gaussProxy]; ring

private lemma variance_orthoResidGoal_cond {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ) :
    Var[orthoResidGoal a b c; condMeasureAbove (bivariateGaussianMeasure a b c) gaussProxy m] =
      (a * b - c ^ 2) / (a + b + 2 * c) := by
  have _ := isProbabilityMeasure_bivariate a b c
  have h1 : Var[orthoResidGoal a b c;
      condMeasureAbove (bivariateGaussianMeasure a b c) gaussProxy m] =
      Var[id; (condMeasureAbove (bivariateGaussianMeasure a b c) gaussProxy m).map
        (orthoResidGoal a b c)] :=
    (variance_map aemeasurable_id (measurable_orthoResidGoal a b c).aemeasurable).symm
  have h2 : Var[id; (bivariateGaussianMeasure a b c).map (orthoResidGoal a b c)] =
      Var[orthoResidGoal a b c; bivariateGaussianMeasure a b c] :=
    variance_map aemeasurable_id (measurable_orthoResidGoal a b c).aemeasurable
  rw [h1, map_orthoResidGoal_cond ha hb hc hv m, h2,
    show orthoResidGoal a b c = gaussGoal - ((a + c) / (a + b + 2 * c)) • gaussProxy from rfl,
    variance_sub (memLp_gaussGoal a b c) ((memLp_gaussProxy a b c).const_smul _), variance_smul,
    covariance_smul_right, variance_gaussGoal ha hb hc, variance_gaussProxy ha hb hc,
    covariance_gaussGoal_gaussProxy ha hb hc]
  field_simp [hv.ne']; ring

private lemma gaussGoal_eq_lin (a b c : ℝ) :
    gaussGoal = (((a + c) / (a + b + 2 * c)) • gaussProxy) + (1 : ℝ) • orthoResidGoal a b c := by
  ext ω; simp only [orthoResidGoal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]; ring

private lemma gaussNoise_eq_lin {a b c : ℝ} (hv : a + b + 2 * c ≠ 0) :
    gaussNoise = (((b + c) / (a + b + 2 * c)) • gaussProxy) + (-1 : ℝ) • orthoResidGoal a b c := by
  ext ω; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, orthoResidGoal,
    gaussProxy_eq_add, gaussGoal_def, gaussNoise_def]
  calc ω 1 = ((b + c) + (a + c)) / (a + b + 2 * c) * (ω 0 + ω 1) - ω 0 := by
        rw [show (b + c + (a + c)) / (a + b + 2 * c) = 1 by rw [div_eq_one_iff_eq hv]; ring]; ring
    _ = (b + c) / (a + b + 2 * c) * (ω 0 + ω 1) +
        (-1 : ℝ) * (ω 0 - (a + c) / (a + b + 2 * c) * (ω 0 + ω 1)) := by ring

private lemma condExpAbove_lin {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ^ 2 ≤ a * b)
    (hv : 0 < a + b + 2 * c) (m k s : ℝ) :
    condExpAbove (bivariateGaussianMeasure a b c) (k • gaussProxy + s • orthoResidGoal a b c)
        gaussProxy m =
      k * condExpAbove (bivariateGaussianMeasure a b c) gaussProxy gaussProxy m := by
  have _ := isProbabilityMeasure_cond_gaussProxy ha hb hc hv m
  have hm := ((memLp_cond ha hb hc hv m (memLp_gaussProxy a b c)).const_mul k).integrable
    one_le_two
  have hw := ((memLp_cond ha hb hc hv m (memLp_orthoResidGoal a b c)).const_mul s).integrable
    one_le_two
  rw [condExpAbove_eq_integral,
    show (k • gaussProxy + s • orthoResidGoal a b c : EuclideanSpace ℝ (Fin 2) → ℝ) =
      fun ω ↦ k * gaussProxy ω + s * orthoResidGoal a b c ω from rfl,
    integral_add hm hw, integral_const_mul, integral_const_mul,
    integral_orthoResidGoal_cond ha hb hc hv m, mul_zero, add_zero, ← condExpAbove_eq_integral]

private lemma condVarAbove_lin {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ^ 2 ≤ a * b)
    (hv : 0 < a + b + 2 * c) (m k s : ℝ) :
    condVarAbove (bivariateGaussianMeasure a b c) (k • gaussProxy + s • orthoResidGoal a b c)
        gaussProxy m =
      s ^ 2 * ((a * b - c ^ 2) / (a + b + 2 * c)) +
        k ^ 2 * condVarAbove (bivariateGaussianMeasure a b c) gaussProxy gaussProxy m := by
  have _ := isProbabilityMeasure_cond_gaussProxy ha hb hc hv m
  have hind := (indepFun_cond_orthoResidGoal_gaussProxy ha hb hc hv m).symm.comp
    (measurable_const_mul k) (measurable_const_mul s)
  have hm := (memLp_cond ha hb hc hv m (memLp_gaussProxy a b c)).const_smul k
  have hw := (memLp_cond ha hb hc hv m (memLp_orthoResidGoal a b c)).const_smul s
  rw [condVarAbove_def, ← condMeasureAbove_def, hind.variance_add hm hw, variance_smul,
    variance_smul, variance_orthoResidGoal_cond ha hb hc hv m, condVarAbove_def,
    ← condMeasureAbove_def]; ring

/-- Conditional expectation $\mathbb{E}[G \mid M > m] = \frac{a+c}{v}\mathbb{E}[M \mid M > m]$. -/
theorem condExpAbove_gaussGoal {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ) :
    condExpAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy m =
      (a + c) / (a + b + 2 * c) *
        Real.sqrt (a + b + 2 * c) * (millsRatio (m / Real.sqrt (a + b + 2 * c)))⁻¹ := by
  rw [gaussGoal_eq_lin a b c, condExpAbove_lin ha hb hc hv m,
    condExpAbove_gaussProxy ha hb hc hv m, mul_assoc]

/-- Conditional expectation
$\mathbb{E}[\xi \mid M > m] = \frac{b+c}{v}\mathbb{E}[M \mid M > m]$. -/
theorem condExpAbove_gaussNoise {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ) :
    condExpAbove (bivariateGaussianMeasure a b c) gaussNoise gaussProxy m =
      (b + c) / (a + b + 2 * c) *
        Real.sqrt (a + b + 2 * c) * (millsRatio (m / Real.sqrt (a + b + 2 * c)))⁻¹ := by
  rw [gaussNoise_eq_lin hv.ne', condExpAbove_lin ha hb hc hv m,
    condExpAbove_gaussProxy ha hb hc hv m, mul_assoc]

/-- Conditional variance
$\mathrm{Var}(G \mid M > m) = \frac{ab-c^2}{v} + (\frac{a+c}{v})^2\mathrm{Var}(M \mid M > m)$. -/
theorem condVarAbove_gaussGoal {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ) :
    condVarAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy m =
      (a * b - c ^ 2) / (a + b + 2 * c) + ((a + c) / (a + b + 2 * c)) ^ 2 *
        condVarAbove (bivariateGaussianMeasure a b c) gaussProxy gaussProxy m := by
  rw [gaussGoal_eq_lin a b c, condVarAbove_lin ha hb hc hv m, one_pow, one_mul]

/-- Conditional variance
$\mathrm{Var}(\xi \mid M > m) = \frac{ab-c^2}{v} + (\frac{b+c}{v})^2\mathrm{Var}(M \mid M > m)$. -/
theorem condVarAbove_gaussNoise {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ) :
    condVarAbove (bivariateGaussianMeasure a b c) gaussNoise gaussProxy m =
      (a * b - c ^ 2) / (a + b + 2 * c) + ((b + c) / (a + b + 2 * c)) ^ 2 *
        condVarAbove (bivariateGaussianMeasure a b c) gaussProxy gaussProxy m := by
  rw [gaussNoise_eq_lin hv.ne', condVarAbove_lin ha hb hc hv m, neg_one_sq, one_mul]

/-- Conditional covariance
$\mathrm{Cov}(G, M \mid M > m) = \frac{a+c}{v}\mathrm{Var}(M \mid M > m)$. -/
theorem condCovAbove_gaussGoal_gaussProxy {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ) :
    condCovAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy gaussProxy m =
      (a + c) / (a + b + 2 * c) *
        condVarAbove (bivariateGaussianMeasure a b c) gaussProxy gaussProxy m := by
  have _ := isProbabilityMeasure_cond_gaussProxy ha hb hc hv m
  have hm := memLp_cond ha hb hc hv m (memLp_gaussProxy a b c)
  have hw := memLp_cond ha hb hc hv m (memLp_orthoResidGoal a b c)
  have hcov0 := (indepFun_cond_orthoResidGoal_gaussProxy ha hb hc hv m).covariance_eq_zero hw hm
  rw [condCovAbove_def, ← condMeasureAbove_def, gaussGoal_eq_lin a b c, one_smul,
    covariance_add_left (hm.const_smul _) hw hm, covariance_smul_left, hcov0, add_zero,
    covariance_self measurable_gaussProxy.aemeasurable, condVarAbove_def, ← condMeasureAbove_def]

/-- Conditional covariance $\mathrm{Cov}(G, \xi \mid M > m)$ expressed via
$\mathrm{Var}(M \mid M > m)$. -/
theorem condCovAbove_gaussGoal_gaussNoise {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ) :
    condCovAbove (bivariateGaussianMeasure a b c) gaussGoal gaussNoise gaussProxy m =
      (c ^ 2 - a * b) / (a + b + 2 * c) + (a + c) * (b + c) / (a + b + 2 * c) ^ 2 *
        condVarAbove (bivariateGaussianMeasure a b c) gaussProxy gaussProxy m := by
  have _ := isProbabilityMeasure_cond_gaussProxy ha hb hc hv m
  have hg := memLp_cond ha hb hc hv m (memLp_gaussGoal a b c)
  have hm := memLp_cond ha hb hc hv m (memLp_gaussProxy a b c)
  have hcovGM := condCovAbove_gaussGoal_gaussProxy ha hb hc hv m
  have hvarG := condVarAbove_gaussGoal ha hb hc hv m
  rw [condCovAbove_def, ← condMeasureAbove_def] at hcovGM
  rw [condVarAbove_def, ← condMeasureAbove_def] at hvarG
  rw [condCovAbove_def, ← condMeasureAbove_def,
    show gaussNoise = gaussProxy - gaussGoal from by ext ω; simp [Pi.sub_apply],
    covariance_sub_right hg hm hg, covariance_self measurable_gaussGoal.aemeasurable, hcovGM, hvarG]
  field_simp [hv.ne']; ring

/-- Exact conditional second cross-moment $\mathbb{E}[G \xi \mid M > m]$ expressed via
$\mathbb{E}[M^2 \mid M > m]$. -/
theorem condExpAbove_mul_gaussGoal_gaussNoise {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ) :
    condExpAbove (bivariateGaussianMeasure a b c)
        (fun ω ↦ gaussGoal ω * gaussNoise ω) gaussProxy m =
      (c ^ 2 - a * b) / (a + b + 2 * c) + (a + c) * (b + c) / (a + b + 2 * c) ^ 2 *
        condExpAbove (bivariateGaussianMeasure a b c) (fun ω ↦ gaussProxy ω ^ 2) gaussProxy m := by
  have _ := isProbabilityMeasure_cond_gaussProxy ha hb hc hv m
  have hcov := covariance_eq_sub (memLp_cond ha hb hc hv m (memLp_gaussGoal a b c))
    (memLp_cond ha hb hc hv m (memLp_gaussNoise a b c))
  have hvarM := variance_eq_sub (memLp_cond ha hb hc hv m (memLp_gaussProxy a b c))
  simp only [Pi.pow_apply, Pi.mul_apply, ← condExpAbove_eq_integral] at hcov hvarM
  rw [show condExpAbove (bivariateGaussianMeasure a b c)
        (fun ω ↦ gaussGoal ω * gaussNoise ω) gaussProxy m =
      condCovAbove (bivariateGaussianMeasure a b c) gaussGoal gaussNoise gaussProxy m +
        condExpAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy m *
          condExpAbove (bivariateGaussianMeasure a b c) gaussNoise gaussProxy m from by
    rw [condCovAbove_def, ← condMeasureAbove_def, hcov]; ring,
    condCovAbove_gaussGoal_gaussNoise ha hb hc hv m, condVarAbove_def, ← condMeasureAbove_def,
    hvarM, gaussGoal_eq_lin a b c, gaussNoise_eq_lin hv.ne',
    condExpAbove_lin ha hb hc hv m, condExpAbove_lin ha hb hc hv m]
  field_simp [hv.ne']; ring

/-- Exact conditional second moment $\mathbb{E}[G^2 \mid M > m]$ expressed via
$\mathbb{E}[M^2 \mid M > m]$. -/
theorem condExpAbove_sq_gaussGoal {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ) :
    condExpAbove (bivariateGaussianMeasure a b c) (fun ω ↦ gaussGoal ω ^ 2) gaussProxy m =
      (a * b - c ^ 2) / (a + b + 2 * c) + ((a + c) / (a + b + 2 * c)) ^ 2 *
        condExpAbove (bivariateGaussianMeasure a b c) (fun ω ↦ gaussProxy ω ^ 2) gaussProxy m := by
  have _ := isProbabilityMeasure_cond_gaussProxy ha hb hc hv m
  have hvarG := variance_eq_sub (memLp_cond ha hb hc hv m (memLp_gaussGoal a b c))
  have hvarM := variance_eq_sub (memLp_cond ha hb hc hv m (memLp_gaussProxy a b c))
  simp only [Pi.pow_apply, ← condExpAbove_eq_integral] at hvarG hvarM
  rw [show condExpAbove (bivariateGaussianMeasure a b c) (fun ω ↦ gaussGoal ω ^ 2) gaussProxy m =
      condVarAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy m +
        condExpAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy m ^ 2 from by
    rw [condVarAbove_def, ← condMeasureAbove_def, hvarG]; ring,
    condVarAbove_gaussGoal ha hb hc hv m, condVarAbove_def, ← condMeasureAbove_def, hvarM,
    gaussGoal_eq_lin a b c, condExpAbove_lin ha hb hc hv m]
  ring

/-- Exact conditional correlation $\mathrm{Corr}(G, M \mid M > m)$ for any $m \in \mathbb{R}$. -/
theorem condCorrAbove_gaussGoal_gaussProxy {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a * b) (hv : 0 < a + b + 2 * c) (m : ℝ) :
    condCorrAbove (bivariateGaussianMeasure a b c) gaussGoal gaussProxy gaussProxy m =
      ((a + c) / (a + b + 2 * c) *
          Real.sqrt (condVarAbove (bivariateGaussianMeasure a b c) gaussProxy gaussProxy m)) /
        Real.sqrt ((a * b - c ^ 2) / (a + b + 2 * c) + ((a + c) / (a + b + 2 * c)) ^ 2 *
          condVarAbove (bivariateGaussianMeasure a b c) gaussProxy gaussProxy m) := by
  have hvp := condVarAbove_gaussProxy_pos ha hb hc hv m
  rw [condCorrAbove_eq_div, condCovAbove_gaussGoal_gaussProxy ha hb hc hv m,
    condVarAbove_gaussGoal ha hb hc hv m]
  have heq : (a + c) / (a + b + 2 * c) *
      condVarAbove (bivariateGaussianMeasure a b c) gaussProxy gaussProxy m =
      ((a + c) / (a + b + 2 * c) *
        Real.sqrt (condVarAbove (bivariateGaussianMeasure a b c) gaussProxy gaussProxy m)) *
        Real.sqrt (condVarAbove (bivariateGaussianMeasure a b c) gaussProxy gaussProxy m) := by
    rw [mul_assoc, Real.mul_self_sqrt hvp.le]
  rw [heq, mul_div_mul_right _ _ (Real.sqrt_pos.mpr hvp).ne']

end ExactTruncatedMoments

end Papers.arxiv_2505_23445

end
