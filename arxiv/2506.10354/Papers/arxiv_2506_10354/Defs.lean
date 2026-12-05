module

public import PaperLib.Analysis.Convex.LpStrongConvex
public import PaperLib.Probability.Concentration.PLogSobolev.Kernel
public import PaperLib.Probability.RandomMatrix.GaussianNormMoments
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2506_10354.MeasurableProj
import Mathlib.Analysis.Normed.Group.Pointwise
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for Mean Estimation over $\ell_p$ Balls

This file defines the mathematical objects for the Gaussian sequence model over $\ell_p$
(quasi)norm balls in `EuclideanSpace ℝ (Fin d)` for $p \in [0, \infty]$ on top of canonical
`PaperLib` carriers (`Convex.lpNorm` and `ProbabilityTheory.gaussianWidthSet`):
- $\ell_p$ balls `lpBall`, `unitLpBall`, `hardSparseBall`,
- the isotropic Gaussian laws `isoGaussian` and `isoGaussianPi`,
- the single-sample and $n$-sample estimator risks, worst-case MLE risk, minimax MSE, and
  competitive ratio,
- the symmetral, local supremum functional, variational complexity $\varepsilon_\star^2$, minimax
  control function $\mathfrak{m}_{d, p}(\sigma)$, and threshold exponent $\underline{p}(d)$.

## Main declarations

- `Papers.«arxiv-2506.10354».lpNorm_zero_eq_card`, `lpNorm_of_pos_of_ne_top`, `lpNorm_ofReal`,
  `lpNorm_smul_of_ne_zero`
- `Papers.«arxiv-2506.10354».lpBall`, `unitLpBall`, `hardSparseBall`
- `Papers.«arxiv-2506.10354».isoGaussian`, `isoGaussianPi`, `sampleMeanVec`, `nSampleMleProj`
- `Papers.«arxiv-2506.10354».estimatorRisk`, `supRisk`, `mleRisk`, `minimaxMSE`, `mleCompRatio`
- `Papers.«arxiv-2506.10354».nSampleEstimatorRisk`, `nSampleSupRisk`, `nSampleMleRisk`,
  `nSampleMinimaxMSE`, `nSampleMleCompRatio`
- `Papers.«arxiv-2506.10354».symmetral`, `setRad`, `localSupremum`,
  `gaussianWidthSet_eq_integral_localSupremum`, `epsStarSq`, `controlFn`, `lowerP`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.10354`):
- Section 1 (`eqn:lp-model`, `defn:minimax-risk`, `eqn:single-sample-mle`,
  `eqn:worst-case-MLE-risk`, `defn:comp-ratio-MLE`),
- Section 2 (`eqn:lower-limit-on-p`),
- Section 3 (`defn:comp-ratio-scaled-lp`, `eqn:n-observation-model`, `eqn:mle-n-observations`,
  `defn:n-sample-minimax-risk`, `def:comp-ratio-n-samples`),
- Section 4 (`def:sup-risk-mle`, `defn:var-quantity-upper`),
- Appendix B.1 (control function $\mathfrak{m}_{d,p}(\sigma)$).
-/

open scoped ENNReal NNReal RealInnerProductSpace Pointwise
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2506_10354

public section

/-- Hölder conjugate exponent $q = p / (p - 1)$ for $p \in \mathbb{R}$. -/
@[expose] noncomputable def holderConjReal (p : ℝ) : ℝ := p / (p - 1)

lemma holderConjReal_def (p : ℝ) : holderConjReal p = p / (p - 1) := rfl

lemma one_lt_holderConjReal {p : ℝ} (hp : 1 < p) : 1 < holderConjReal p := by
  rw [holderConjReal_def, lt_div_iff₀ (sub_pos.mpr hp)]
  linarith

lemma inv_add_inv_holderConjReal {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    p⁻¹ + (holderConjReal p)⁻¹ = 1 := by
  rw [holderConjReal_def, inv_div]
  have h : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  field_simp [hp0, h]
  ring

/-! ### $\ell_p$ (Quasi)norm Helpers, Balls, and Exponents -/

lemma lpNorm_zero_eq_card {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm 0 x = ((Finset.univ.filter fun i : Fin d ↦ x i ≠ 0).card : ℝ) := by
  rw [Convex.lpNorm_def, PiLp.norm_eq_card]
  congr 2
  ext i
  simp [Real.norm_eq_abs]

lemma lpNorm_of_pos_of_ne_top {d : ℕ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (x : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm p x = (∑ i : Fin d, |x i| ^ p.toReal) ^ (p.toReal)⁻¹ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [Convex.lpNorm_def, PiLp.norm_eq_sum hp_pos, one_div]
  congr 1

lemma lpNorm_ofReal {d : ℕ} {p : ℝ} (hp : 0 < p) (x : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm (ENNReal.ofReal p) x = (∑ i : Fin d, |x i| ^ p) ^ p⁻¹ := by
  simpa [one_div] using Convex.lpNorm_ofReal_eq_sum hp x

lemma lpNorm_smul_of_ne_zero {d : ℕ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm p (c • x) = |c| * Convex.lpNorm p x := by
  by_cases htop : p = ∞
  · subst htop
    exact Convex.lpNorm_smul le_top c x
  · rw [lpNorm_of_pos_of_ne_top hp0 htop, lpNorm_of_pos_of_ne_top hp0 htop]
    have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 htop
    have hsum : ∑ i : Fin d, |(c • x) i| ^ p.toReal =
        |c| ^ p.toReal * ∑ i : Fin d, |x i| ^ p.toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change |c * x i| ^ p.toReal = _
      rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (x i))]
    rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg c), mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- The $\ell_p$ ball of radius $r$ in $\mathbb{R}^d$, `{x | Convex.lpNorm p x ≤ r}`. -/
def lpBall (d : ℕ) (p : ℝ≥0∞) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | Convex.lpNorm p x ≤ r}

lemma lpBall_def (d : ℕ) (p : ℝ≥0∞) (r : ℝ) :
    lpBall d p r = {x | Convex.lpNorm p x ≤ r} := by
  rfl

@[simp]
lemma mem_lpBall_iff {d : ℕ} {p : ℝ≥0∞} {r : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ lpBall d p r ↔ Convex.lpNorm p x ≤ r := by
  rfl

/-- The unit $\ell_p$ ball $\mathsf{B}_p^d = \{x \in \mathbb{R}^d : \|x\|_p \le 1\}$. -/
def unitLpBall (d : ℕ) (p : ℝ≥0∞) : Set (EuclideanSpace ℝ (Fin d)) :=
  lpBall d p 1

lemma unitLpBall_def (d : ℕ) (p : ℝ≥0∞) : unitLpBall d p = lpBall d p 1 := by
  rfl

@[simp]
lemma mem_unitLpBall_iff {d : ℕ} {p : ℝ≥0∞} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitLpBall d p ↔ Convex.lpNorm p x ≤ 1 := by
  rfl

/-- The $s$-sparse set $\mathsf{B}_0^d(s) = \{x \in \mathbb{R}^d : \|x\|_0 \le s\}$. -/
def hardSparseBall (d s : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  lpBall d 0 (s : ℝ)

lemma hardSparseBall_def (d s : ℕ) : hardSparseBall d s = lpBall d 0 (s : ℝ) := by
  rfl

@[simp]
lemma mem_hardSparseBall_iff {d s : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ hardSparseBall d s ↔ (Finset.univ.filter fun i : Fin d ↦ x i ≠ 0).card ≤ s := by
  simp [hardSparseBall_def, lpBall_def, lpNorm_zero_eq_card]

lemma zero_mem_lpBall {d : ℕ} (p : ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ lpBall d p r := by
  simp [hr]

lemma zero_mem_unitLpBall {d : ℕ} (p : ℝ≥0∞) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ unitLpBall d p :=
  zero_mem_lpBall p zero_le_one

lemma zero_mem_hardSparseBall {d s : ℕ} :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ hardSparseBall d s := by
  simp

lemma holderConjReal_pos {p : ℝ} (hp : 1 < p) : 0 < holderConjReal p :=
  zero_lt_one.trans (one_lt_holderConjReal hp)

lemma two_le_holderConjReal {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    2 ≤ holderConjReal p := by
  rw [holderConjReal_def, le_div_iff₀ (by linarith)]
  linarith

lemma two_lt_holderConjReal {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    2 < holderConjReal p := by
  rw [holderConjReal_def, lt_div_iff₀ (by linarith)]
  linarith

/-- The threshold norm index $\underline{p}(d) = 1 + \frac{1}{\log d + 1}$. -/
noncomputable def lowerP (d : ℕ) : ℝ := 1 + 1 / (Real.log d + 1)

lemma lowerP_def (d : ℕ) : lowerP d = 1 + 1 / (Real.log d + 1) := by
  rfl

lemma one_lt_lowerP {d : ℕ} (hd : 1 ≤ d) : 1 < lowerP d := by
  rw [lowerP_def]
  have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  linarith [one_div_pos.mpr (by linarith : (0 : ℝ) < Real.log (d : ℝ) + 1)]

lemma lowerP_le_two {d : ℕ} (hd : 1 ≤ d) : lowerP d ≤ 2 := by
  rw [lowerP_def]
  have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have hle : 1 / (Real.log (d : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  linarith

lemma holderConjReal_le_two_add_log {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : lowerP d ≤ p) :
    holderConjReal p ≤ 2 + Real.log d := by
  have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have hden : 0 < Real.log (d : ℝ) + 1 := by linarith
  have hp1 : 1 < p := lt_of_lt_of_le (one_lt_lowerP hd) hp
  have hsub : 1 / (Real.log (d : ℝ) + 1) ≤ p - 1 := by
    rw [lowerP_def] at hp
    linarith
  rw [holderConjReal_def, div_le_iff₀ (by linarith)]
  have h1 : 1 ≤ (p - 1) * (Real.log (d : ℝ) + 1) := by
    rw [div_le_iff₀ hden] at hsub
    linarith
  nlinarith


/-! ### Isotropic Gaussian Sequence Model -/

/-- The isotropic Gaussian distribution $\mathsf{N}(\theta, \sigma^2 I_d)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def isoGaussian (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.multivariateGaussian θ ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))

lemma isoGaussian_def (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    isoGaussian d θ σ =
      ProbabilityTheory.multivariateGaussian θ ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rfl

/-- `isoGaussian d θ σ` is a probability measure. -/
instance instIsProbabilityMeasureIsoGaussian (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    IsProbabilityMeasure (isoGaussian d θ σ) := by
  rw [isoGaussian_def]
  infer_instance

lemma isoGaussian_zero_one (d : ℕ) :
    isoGaussian d 0 1 = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  simp [isoGaussian_def, ProbabilityTheory.multivariateGaussian_zero_one]

/-- The $n$-sample i.i.d. isotropic Gaussian product measure
$\mathsf{N}(\mu, \tau^2 I_d)^{\otimes n}$. -/
noncomputable def isoGaussianPi (n d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin n ↦ isoGaussian d μ τ

lemma isoGaussianPi_def (n d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    isoGaussianPi n d μ τ = Measure.pi fun _ : Fin n ↦ isoGaussian d μ τ := by
  rfl

/-- `isoGaussianPi n d μ τ` is a probability measure. -/
instance instIsProbabilityMeasureIsoGaussianPi (n d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    IsProbabilityMeasure (isoGaussianPi n d μ τ) := by
  rw [isoGaussianPi_def]
  infer_instance

/-- The sample mean $\overline{Y}_n = \frac{1}{n} \sum_{i=1}^n Y_i$ of $n$ vectors in
$\mathbb{R}^d$. -/
noncomputable def sampleMeanVec (n d : ℕ) (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, Y i

lemma sampleMeanVec_def (n d : ℕ) (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    sampleMeanVec n d Y = ((n : ℝ)⁻¹) • ∑ i : Fin n, Y i := by
  rfl

lemma measurable_sampleMeanVec (n d : ℕ) : Measurable (sampleMeanVec n d) := by
  unfold sampleMeanVec
  fun_prop

/-- The $n$-sample MLE $\hat{\mu}^{\mathsf{MLE}}(Y_1, \dots, Y_n) = \Pi_\Theta(\overline{Y}_n)$,
which minimizes $\sum_{i=1}^n \|Y_i - \mu\|_2^2$ over $\mu \in \Theta$. -/
noncomputable def nSampleMleProj {n d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  mleProj Θ (sampleMeanVec n d Y)

lemma nSampleMleProj_def {n d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    nSampleMleProj Θ Y = mleProj Θ (sampleMeanVec n d Y) := by
  rfl

lemma measurable_nSampleMleProj {n d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    Measurable (nSampleMleProj (n := n) Θ) :=
  (measurable_mleProj Θ).comp (measurable_sampleMeanVec n d)

/-! ### Risks, Minimax MSE, and Competitive Ratios -/

/-- The mean squared error $\mathbb{E}_{Y \sim \mathsf{N}(\theta, \sigma^2 I_d)}
[\|\hat{\theta}(Y) - \theta\|_2^2]$ in `ℝ≥0∞`. -/
noncomputable def estimatorRisk {d : ℕ}
    (θhat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (‖θhat y - θ‖ ^ 2) ∂(isoGaussian d θ σ)

lemma estimatorRisk_def {d : ℕ}
    (θhat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    estimatorRisk θhat θ σ = ∫⁻ y, ENNReal.ofReal (‖θhat y - θ‖ ^ 2) ∂(isoGaussian d θ σ) := by
  rfl

/-- The worst-case MSE of an estimator $\hat{\theta}$ over a parameter set $\Theta$. -/
noncomputable def supRisk {d : ℕ}
    (θhat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ) : ℝ≥0∞ :=
  ⨆ θ ∈ Θ, estimatorRisk θhat θ σ

lemma supRisk_def {d : ℕ}
    (θhat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ) :
    supRisk θhat Θ σ = ⨆ θ ∈ Θ, estimatorRisk θhat θ σ := by
  rfl

/-- The worst-case MSE of the MLE, $\mathcal{R}^{\mathsf{MLE}}(\Theta, \sigma)$. -/
noncomputable def mleRisk {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ) : ℝ≥0∞ :=
  supRisk (mleProj Θ) Θ σ

lemma mleRisk_def {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ) :
    mleRisk Θ σ = supRisk (mleProj Θ) Θ σ := by
  rfl

/-- The minimax MSE $\mathcal{M}(\Theta, \sigma)$ over all Borel-measurable estimators
$\hat{\theta} : \mathbb{R}^d \to \mathbb{R}^d$. -/
noncomputable def minimaxMSE {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ) : ℝ≥0∞ :=
  ⨅ (θhat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (_ : Measurable θhat),
    supRisk θhat Θ σ

lemma minimaxMSE_def {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ) :
    minimaxMSE Θ σ =
      ⨅ (θhat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (_ : Measurable θhat),
        supRisk θhat Θ σ := by
  rfl

/-- The competitive ratio of the MLE,
$\mathfrak{C}^{\mathsf{MLE}}(\Theta, \sigma) = \mathcal{R}^{\mathsf{MLE}} / \mathcal{M}$. -/
noncomputable def mleCompRatio {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ) : ℝ :=
  (mleRisk Θ σ).toReal / (minimaxMSE Θ σ).toReal

lemma mleCompRatio_def {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ) :
    mleCompRatio Θ σ = (mleRisk Θ σ).toReal / (minimaxMSE Θ σ).toReal := by
  rfl

/-- The $n$-sample MSE of an estimator $\hat{\mu} : (\mathbb{R}^d)^n \to \mathbb{R}^d$. -/
noncomputable def nSampleEstimatorRisk {n d : ℕ}
    (μhat : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℝ≥0∞ :=
  ∫⁻ Y, ENNReal.ofReal (‖μhat Y - μ‖ ^ 2) ∂(isoGaussianPi n d μ τ)

lemma nSampleEstimatorRisk_def {n d : ℕ}
    (μhat : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    nSampleEstimatorRisk μhat μ τ =
      ∫⁻ Y, ENNReal.ofReal (‖μhat Y - μ‖ ^ 2) ∂(isoGaussianPi n d μ τ) := by
  rfl

/-- The $n$-sample worst-case MSE of an estimator $\hat{\mu}$ over $\Theta$. -/
noncomputable def nSampleSupRisk {n d : ℕ}
    (μhat : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) : ℝ≥0∞ :=
  ⨆ μ ∈ Θ, nSampleEstimatorRisk μhat μ τ

lemma nSampleSupRisk_def {n d : ℕ}
    (μhat : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    nSampleSupRisk μhat Θ τ = ⨆ μ ∈ Θ, nSampleEstimatorRisk μhat μ τ := by
  rfl

/-- The $n$-sample worst-case MSE of the MLE, $\mathcal{R}_n^{\mathsf{MLE}}(\Theta, \tau)$. -/
noncomputable def nSampleMleRisk (n : ℕ) {d : ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) : ℝ≥0∞ :=
  nSampleSupRisk (nSampleMleProj (n := n) Θ) Θ τ

lemma nSampleMleRisk_def (n : ℕ) {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    nSampleMleRisk n Θ τ = nSampleSupRisk (nSampleMleProj (n := n) Θ) Θ τ := by
  rfl

/-- The $n$-sample minimax MSE $\mathcal{M}_n(\Theta, \tau)$. -/
noncomputable def nSampleMinimaxMSE (n : ℕ) {d : ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) : ℝ≥0∞ :=
  ⨅ (μhat : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (_ : Measurable μhat), nSampleSupRisk μhat Θ τ

lemma nSampleMinimaxMSE_def (n : ℕ) {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    nSampleMinimaxMSE n Θ τ =
      ⨅ (μhat : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
        (_ : Measurable μhat), nSampleSupRisk μhat Θ τ := by
  rfl

/-- The $n$-sample competitive ratio of the MLE,
$\mathfrak{C}_n^{\mathsf{MLE}}(\Theta, \tau) = \mathcal{R}_n^{\mathsf{MLE}} / \mathcal{M}_n$. -/
noncomputable def nSampleMleCompRatio (n : ℕ) {d : ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) : ℝ :=
  (nSampleMleRisk n Θ τ).toReal / (nSampleMinimaxMSE n Θ τ).toReal

lemma nSampleMleCompRatio_def (n : ℕ) {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    nSampleMleCompRatio n Θ τ =
      (nSampleMleRisk n Θ τ).toReal / (nSampleMinimaxMSE n Θ τ).toReal := by
  rfl

/-! ### Symmetral, Gaussian Width, Variational Complexity, and Control Function -/

/-- The symmetral $\overline{\Theta} = \frac{1}{2}(\Theta - \Theta)$. -/
noncomputable def symmetral {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  (2⁻¹ : ℝ) • (Θ - Θ)

lemma symmetral_def {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    symmetral Θ = (2⁻¹ : ℝ) • (Θ - Θ) := by
  rfl

lemma mem_symmetral_iff {d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ symmetral Θ ↔ ∃ u ∈ Θ, ∃ v ∈ Θ, x = (2⁻¹ : ℝ) • (u - v) := by
  rw [symmetral_def, Set.mem_smul_set]
  constructor
  · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨u, hu, v, hv, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨u - v, ⟨u, hu, v, hv, rfl⟩, rfl⟩

/-- The extended Euclidean radius $\mathrm{rad}(T) = \sup_{x \in T} \|x\|_2 \in [0, \infty]$. -/
noncomputable def setRad {d : ℕ} (T : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨆ x ∈ T, ENNReal.ofReal ‖x‖

lemma setRad_def {d : ℕ} (T : Set (EuclideanSpace ℝ (Fin d))) :
    setRad T = ⨆ x ∈ T, ENNReal.ofReal ‖x‖ := by
  rfl

/-- The support functional $\xi \mapsto \sup_{t \in T} \langle t, \xi \rangle$ of a set
$T \subset \mathbb{R}^d$. -/
noncomputable def localSupremum {d : ℕ} (T : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun t ↦ ⟪t, ξ⟫) '' T)

lemma localSupremum_def {d : ℕ} (T : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    localSupremum T ξ = sSup ((fun t ↦ ⟪t, ξ⟫) '' T) := by
  rfl

lemma gaussianWidthSet_eq_integral_localSupremum {d : ℕ} (T : Set (EuclideanSpace ℝ (Fin d))) :
    gaussianWidthSet T =
      ∫ ξ, localSupremum T ξ ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rw [ProbabilityTheory.gaussianWidthSet_def]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  rw [localSupremum_def]
  simp only [real_inner_comm]

/-- The squared variational complexity $[\varepsilon_\star(\Theta, \sigma)]^2 =
\inf_{\varepsilon > 0} \{\varepsilon^2 + (\sigma^2/\varepsilon^2)
w(\varepsilon \mathsf{B}_2^d \cap \overline{\Theta})^2\}$. -/
noncomputable def epsStarSq {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ ε > 0,
    v = ε ^ 2 + (σ ^ 2 / ε ^ 2) *
      gaussianWidthSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε ∩ symmetral Θ) ^ 2}

lemma epsStarSq_def {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ) :
    epsStarSq Θ σ =
      sInf {v : ℝ | ∃ ε > 0,
        v = ε ^ 2 + (σ ^ 2 / ε ^ 2) *
          gaussianWidthSet
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε ∩ symmetral Θ) ^ 2} := by
  rfl

/-- The minimax MSE control function $\mathfrak{m}_{d, p}(\sigma)$ for $\ell_p$ balls ($p > 0$). -/
noncomputable def controlFn (d : ℕ) (p : ℝ≥0∞) (σ : ℝ) : ℝ :=
  if 2 ≤ p then
    min (σ ^ 2 * (d : ℝ)) (if p = ∞ then (d : ℝ) else (d : ℝ) ^ (1 - 2 / p.toReal))
  else if (1 + Real.log (d : ℝ))⁻¹ ≤ σ ^ 2 then
    1
  else if (d : ℝ) ^ (-(2 / p.toReal)) ≤ σ ^ 2 then
    (σ ^ 2 * Real.log (Real.exp 1 * (d : ℝ) * σ ^ p.toReal)) ^ (1 - p.toReal / 2)
  else
    σ ^ 2 * (d : ℝ)

lemma controlFn_def (d : ℕ) (p : ℝ≥0∞) (σ : ℝ) :
    controlFn d p σ =
      if 2 ≤ p then
        min (σ ^ 2 * (d : ℝ)) (if p = ∞ then (d : ℝ) else (d : ℝ) ^ (1 - 2 / p.toReal))
      else if (1 + Real.log (d : ℝ))⁻¹ ≤ σ ^ 2 then
        1
      else if (d : ℝ) ^ (-(2 / p.toReal)) ≤ σ ^ 2 then
        (σ ^ 2 * Real.log (Real.exp 1 * (d : ℝ) * σ ^ p.toReal)) ^ (1 - p.toReal / 2)
      else
        σ ^ 2 * (d : ℝ) := by
  rfl

lemma controlFn_of_two_le {d : ℕ} {p : ℝ≥0∞} (hp : 2 ≤ p) (σ : ℝ) :
    controlFn d p σ =
      min (σ ^ 2 * (d : ℝ)) (if p = ∞ then (d : ℝ) else (d : ℝ) ^ (1 - 2 / p.toReal)) := by
  simp [controlFn_def, hp]

lemma controlFn_top (d : ℕ) (σ : ℝ) :
    controlFn d ∞ σ = min (σ ^ 2 * (d : ℝ)) (d : ℝ) := by
  simp [controlFn_def]

lemma controlFn_high_noise {d : ℕ} {p : ℝ≥0∞} (hp : p < 2) {σ : ℝ}
    (hσ : (1 + Real.log (d : ℝ))⁻¹ ≤ σ ^ 2) :
    controlFn d p σ = 1 := by
  simp [controlFn_def, not_le.mpr hp, hσ]

lemma controlFn_mid_noise {d : ℕ} {p : ℝ≥0∞} (hp : p < 2) {σ : ℝ}
    (hlo : (d : ℝ) ^ (-(2 / p.toReal)) ≤ σ ^ 2)
    (hhi : σ ^ 2 < (1 + Real.log (d : ℝ))⁻¹) :
    controlFn d p σ =
      (σ ^ 2 * Real.log (Real.exp 1 * (d : ℝ) * σ ^ p.toReal)) ^ (1 - p.toReal / 2) := by
  simp [controlFn_def, not_le.mpr hp, not_le.mpr hhi, hlo]

lemma controlFn_low_noise {d : ℕ} {p : ℝ≥0∞} (hp : p < 2) {σ : ℝ}
    (hhi : σ ^ 2 < (1 + Real.log (d : ℝ))⁻¹)
    (hlo : σ ^ 2 < (d : ℝ) ^ (-(2 / p.toReal))) :
    controlFn d p σ = σ ^ 2 * (d : ℝ) := by
  simp [controlFn_def, not_le.mpr hp, not_le.mpr hhi, not_le.mpr hlo]

lemma controlFn_pos {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} (hp0 : p ≠ 0) {σ : ℝ} (hσ : 0 < σ) :
    0 < controlFn d p σ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  rw [controlFn_def]
  split_ifs with h2 htop hhi hlo
  · exact lt_min (by positivity) hd_pos
  · exact lt_min (by positivity) (Real.rpow_pos_of_pos hd_pos _)
  · exact zero_lt_one
  · have hptop : p ≠ ∞ := (lt_of_lt_of_le (not_le.mp h2) (by simp)).ne
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    have hmul : 1 ≤ (d : ℝ) * σ ^ p.toReal := by
      have h1 : ((d : ℝ) ^ (-(2 / p.toReal))) ^ (p.toReal / 2) ≤ (σ ^ 2) ^ (p.toReal / 2) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hd_pos.le _) hlo (by positivity)
      rw [← Real.rpow_mul hd_pos.le,
        show -(2 / p.toReal) * (p.toReal / 2) = -1 by field_simp [hp_pos.ne'],
        Real.rpow_neg_one, ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le,
        Nat.cast_ofNat, show (2 : ℝ) * (p.toReal / 2) = p.toReal by ring] at h1
      calc (1 : ℝ) = (d : ℝ) * (d : ℝ)⁻¹ := (mul_inv_cancel₀ hd_pos.ne').symm
        _ ≤ (d : ℝ) * σ ^ p.toReal := mul_le_mul_of_nonneg_left h1 hd_pos.le
    have hlog_ge : 1 ≤ Real.log (Real.exp 1 * (d : ℝ) * σ ^ p.toReal) := by
      rw [mul_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      linarith [Real.log_nonneg hmul]
    exact Real.rpow_pos_of_pos (mul_pos (sq_pos_of_pos hσ) (by linarith)) _
  · positivity

end

end Papers.arxiv_2506_10354
