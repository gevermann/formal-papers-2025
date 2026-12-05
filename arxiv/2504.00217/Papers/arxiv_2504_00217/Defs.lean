module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators for $L$-mixing Time-series Data
   with Estimated Means", arXiv:2504.00217 (v2), https://arxiv.org/abs/2504.00217. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Definitions for Non-Asymptotic Spectrum Estimation on $L$-Mixing Processes

Defines discrete-time ($\mathbb{N}$-indexed) $L$-mixing stochastic processes on normed spaces,
$M$-boundedness and $\Gamma_{d,q}$ mixing statistics, stationary mean/autocovariance/power
spectral density, Bartlett and Welch window functions, and the batch and online spectrum
estimators from Zheng and Lamperski (`arXiv:2504.00217v2`, Section II).

## Main declarations

- `Papers.arxiv_2504_00217.IsDiscretePastFuturePair`: increasing/decreasing filtration pair
  $(\mathcal{F}_k, \mathcal{G}_k)_{k \ge 0}$ with pairwise independence.
- `Papers.arxiv_2504_00217.momentBound`, `Papers.arxiv_2504_00217.mixingCoeff`,
  `Papers.arxiv_2504_00217.mixingSum`, `Papers.arxiv_2504_00217.IsDiscreteLMixing`:
  $M_q(\mathbf{y})$, $\gamma_q(\tau, \mathbf{y})$, $\Gamma_{d,q}(\mathbf{y})$, and the
  discrete-time $L$-mixing predicate.
- `Papers.arxiv_2504_00217.processMean`, `Papers.arxiv_2504_00217.autocovarianceMat`,
  `Papers.arxiv_2504_00217.powerSpectralDensity`: population mean $\mu$, autocovariance
  matrix $R[k]$, and power spectral density $\Phi(s)$.
- `Papers.arxiv_2504_00217.IsValidWindow`, `Papers.arxiv_2504_00217.bartlettWindow`,
  `Papers.arxiv_2504_00217.welchWindow`: unit-norm window condition and Bartlett/Welch tapers.
- `Papers.arxiv_2504_00217.batchSpectrumEst`, `Papers.arxiv_2504_00217.onlineMeanEst`,
  `Papers.arxiv_2504_00217.onlineSpectrumEst`: batch and online spectrum estimators.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_00217

section DiscreteLMixing

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]

/-- A discrete-time past/future $\sigma$-algebra pair $(\mathcal{F}_k, \mathcal{G}_k)_{k \ge 0}$
with $\mathcal{F}$ monotone increasing, $\mathcal{G}$ antitone decreasing, and
$\mathcal{F}_k \perp\!\!\!\perp \mathcal{G}_k$ under $\mu$ for all $k \ge 0$. -/
def IsDiscretePastFuturePair (μ : Measure Ω) (ℱ 𝒢 : ℕ → MeasurableSpace Ω) : Prop :=
  (∀ k, ℱ k ≤ mΩ) ∧ (∀ k, 𝒢 k ≤ mΩ) ∧ Monotone ℱ ∧ Antitone 𝒢 ∧
    (∀ k, Indep (ℱ k) (𝒢 k) μ)

lemma isDiscretePastFuturePair_def (μ : Measure Ω) (ℱ 𝒢 : ℕ → MeasurableSpace Ω) :
    IsDiscretePastFuturePair μ ℱ 𝒢 ↔
      (∀ k, ℱ k ≤ mΩ) ∧ (∀ k, 𝒢 k ≤ mΩ) ∧ Monotone ℱ ∧ Antitone 𝒢 ∧
        (∀ k, Indep (ℱ k) (𝒢 k) μ) := by rfl

/-- Uniform $L^q(\mu)$ moment bound $M_q(\mathbf{y}) = \sup_{k \ge 0} \|\mathbf{y}_k\|_{L_q}$. -/
noncomputable def momentBound (μ : Measure Ω) (Y : ℕ → Ω → E) (q : ℝ≥0) : ℝ :=
  (⨆ k : ℕ, eLpNorm (Y k) q μ).toReal

lemma momentBound_def (μ : Measure Ω) (Y : ℕ → Ω → E) (q : ℝ≥0) :
    momentBound μ Y q = (⨆ k : ℕ, eLpNorm (Y k) q μ).toReal := by rfl

lemma momentBound_nonneg (μ : Measure Ω) (Y : ℕ → Ω → E) (q : ℝ≥0) :
    0 ≤ momentBound μ Y q := ENNReal.toReal_nonneg

section CondExpStats

variable [NormedSpace ℝ E]

/-- Lag-$\tau$ $L^q$-mixing coefficient
$\gamma_q(\tau, \mathbf{y}) = \sup_{k \ge \tau}
\|\mathbf{y}_k - \mathbb{E}[\mathbf{y}_k \mid \mathcal{G}_{k-\tau}]\|_{L_q}$. -/
noncomputable def mixingCoeff (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → E) (q : ℝ≥0) (τ : ℕ) : ℝ :=
  (⨆ k : ℕ, ⨆ (_ : τ ≤ k), eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - τ)]) ω) q μ).toReal

lemma mixingCoeff_def (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → E) (q : ℝ≥0) (τ : ℕ) :
    mixingCoeff μ 𝒢 Y q τ =
      (⨆ k : ℕ, ⨆ (_ : τ ≤ k),
        eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - τ)]) ω) q μ).toReal := by rfl

lemma mixingCoeff_nonneg (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → E) (q : ℝ≥0) (τ : ℕ) :
    0 ≤ mixingCoeff μ 𝒢 Y q τ := ENNReal.toReal_nonneg

/-- Cumulative $L^q$-mixing sum $\Gamma_{d,q}(\mathbf{y}) = \sum_{\tau=0}^\infty
\gamma_q(\tau, \mathbf{y})$. -/
noncomputable def mixingSum (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → E) (q : ℝ≥0) : ℝ :=
  ∑' τ : ℕ, mixingCoeff μ 𝒢 Y q τ

lemma mixingSum_def (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → E) (q : ℝ≥0) :
    mixingSum μ 𝒢 Y q = ∑' τ : ℕ, mixingCoeff μ 𝒢 Y q τ := by rfl

lemma mixingSum_nonneg (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → E) (q : ℝ≥0) :
    0 ≤ mixingSum μ 𝒢 Y q := tsum_nonneg fun τ ↦ mixingCoeff_nonneg μ 𝒢 Y q τ

/-- Discrete-time ($\mathbb{N}$-indexed) $L$-mixing process with respect to
$(\mathcal{F}, \mathcal{G})$. -/
def IsDiscreteLMixing (μ : Measure Ω) (ℱ 𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → E) : Prop :=
  IsDiscretePastFuturePair μ ℱ 𝒢 ∧
    (∀ k : ℕ, StronglyMeasurable[ℱ k] (Y k)) ∧
    (∀ q : ℝ≥0, 1 ≤ q → ⨆ k : ℕ, eLpNorm (Y k) q μ < ⊤) ∧
    (∀ q : ℝ≥0, 1 ≤ q →
      ∑' τ : ℕ, (⨆ k : ℕ, ⨆ (_ : τ ≤ k),
        eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - τ)]) ω) q μ) < ⊤)

lemma isDiscreteLMixing_def (μ : Measure Ω) (ℱ 𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → E) :
    IsDiscreteLMixing μ ℱ 𝒢 Y ↔
      IsDiscretePastFuturePair μ ℱ 𝒢 ∧
      (∀ k : ℕ, StronglyMeasurable[ℱ k] (Y k)) ∧
      (∀ q : ℝ≥0, 1 ≤ q → ⨆ k : ℕ, eLpNorm (Y k) q μ < ⊤) ∧
      (∀ q : ℝ≥0, 1 ≤ q →
        ∑' τ : ℕ, (⨆ k : ℕ, ⨆ (_ : τ ≤ k),
          eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - τ)]) ω) q μ) < ⊤) := by rfl

end CondExpStats

end DiscreteLMixing

section AlgebraicSetup

variable {Ω : Type*} {n : ℕ}

/-- Real rank-one outer product $u v^\top \in \mathbb{R}^{n \times n}$. -/
def outerReal (u v : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ u i * v j

lemma outerReal_def (u v : EuclideanSpace ℝ (Fin n)) :
    outerReal u v = Matrix.of fun i j ↦ u i * v j := by rfl

@[simp]
lemma outerReal_apply (u v : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    outerReal u v i j = u i * v j := by rfl

/-- Complex rank-one outer product $u v^\star \in \mathbb{C}^{n \times n}$. -/
def outerComplex (u v : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ u i * star (v j)

lemma outerComplex_def (u v : EuclideanSpace ℂ (Fin n)) :
    outerComplex u v = Matrix.of fun i j ↦ u i * star (v j) := by rfl

@[simp]
lemma outerComplex_apply (u v : EuclideanSpace ℂ (Fin n)) (i j : Fin n) :
    outerComplex u v i j = u i * star (v j) := by rfl

/-- Frobenius norm identity $\|u v^\star\|_F = \|u\|_2 \|v\|_2$. -/
lemma norm_outerComplex (u v : EuclideanSpace ℂ (Fin n)) :
    ‖outerComplex u v‖ = ‖u‖ * ‖v‖ := by
  rw [Matrix.frobenius_norm_def, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2,
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_eq_rpow]
  congr 1
  simp only [outerComplex_apply, norm_mul, norm_star, mul_pow, Real.rpow_two, Finset.sum_mul_sum]

/-- Embed a real Euclidean vector into $\mathbb{C}^n$. -/
def toComplexVec (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun j ↦ (u j : ℂ)

lemma toComplexVec_def (u : EuclideanSpace ℝ (Fin n)) :
    toComplexVec u = WithLp.toLp 2 fun j ↦ (u j : ℂ) := by rfl

@[simp]
lemma toComplexVec_apply (u : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    toComplexVec u j = (u j : ℂ) := by rfl

@[simp]
lemma norm_toComplexVec (u : EuclideanSpace ℝ (Fin n)) :
    ‖toComplexVec u‖ = ‖u‖ := by
  simp [PiLp.norm_eq_of_L2, toComplexVec_apply]

lemma toComplexVec_sub (u v : EuclideanSpace ℝ (Fin n)) :
    toComplexVec (u - v) = toComplexVec u - toComplexVec v := by
  ext j; simp

lemma toComplexVec_add (u v : EuclideanSpace ℝ (Fin n)) :
    toComplexVec (u + v) = toComplexVec u + toComplexVec v := by
  ext j; simp

lemma toComplexVec_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    toComplexVec (c • u) = (c : ℂ) • toComplexVec u := by
  ext j; simp

/-- Sample mean $\bar{\mathbf{y}}_i = \frac{1}{M} \sum_{k=0}^{M-1} \mathbf{y}[iK + k]$ of the
$i$-th data segment. -/
noncomputable def segmentMean (M K : ℕ) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (i : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  (M : ℝ)⁻¹ • ∑ k ∈ Finset.range M, Y (i * K + k) ω

lemma segmentMean_def (M K : ℕ) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (i : ℕ) (ω : Ω) :
    segmentMean M K Y i ω =
      (M : ℝ)⁻¹ • ∑ k ∈ Finset.range M, Y (i * K + k) ω := by rfl

/-- Running average $\hat{\boldsymbol{\mu}}_k = \frac{1}{k} \sum_{i=0}^{k-1} \bar{\mathbf{y}}_i$
of the first $k$ segment sample means. -/
noncomputable def runningMean (M K : ℕ) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, segmentMean M K Y i ω

lemma runningMean_def (M K : ℕ) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (k : ℕ) (ω : Ω) :
    runningMean M K Y k ω =
      (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, segmentMean M K Y i ω := by rfl

/-- Segment Fourier transform
$\hat{\mathbf{y}}_i(s) = \sum_{k=0}^{M-1} w_k(s) \mathbf{y}[iK + k]$. -/
noncomputable def segmentFourier (M K : ℕ) (w : ℕ → ℝ → ℂ)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (i : ℕ) (s : ℝ) (ω : Ω) :
    EuclideanSpace ℂ (Fin n) :=
  ∑ k ∈ Finset.range M, w k s • toComplexVec (Y (i * K + k) ω)

lemma segmentFourier_def (M K : ℕ) (w : ℕ → ℝ → ℂ)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (i : ℕ) (s : ℝ) (ω : Ω) :
    segmentFourier M K w Y i s ω =
      ∑ k ∈ Finset.range M, w k s • toComplexVec (Y (i * K + k) ω) := by rfl

/-- Window frequency sum $h(s) = \sum_{k=0}^{M-1} w_k(s)$. -/
noncomputable def windowSum (M : ℕ) (w : ℕ → ℝ → ℂ) (s : ℝ) : ℂ :=
  ∑ k ∈ Finset.range M, w k s

lemma windowSum_def (M : ℕ) (w : ℕ → ℝ → ℂ) (s : ℝ) :
    windowSum M w s = ∑ k ∈ Finset.range M, w k s := by rfl

/-- Valid segment window parameters: $1 \le K \le M$ and Euclidean unit norm
$\sum_{k=0}^{M-1} |w_k(s)|^2 = 1$ for all $s \in \mathbb{R}$. -/
def IsValidWindow (M K : ℕ) (w : ℕ → ℝ → ℂ) : Prop :=
  1 ≤ K ∧ K ≤ M ∧ ∀ s : ℝ, ∑ k ∈ Finset.range M, ‖w k s‖ ^ 2 = 1

lemma isValidWindow_def (M K : ℕ) (w : ℕ → ℝ → ℂ) :
    IsValidWindow M K w ↔
      1 ≤ K ∧ K ≤ M ∧ ∀ s : ℝ, ∑ k ∈ Finset.range M, ‖w k s‖ ^ 2 = 1 := by rfl

/-- Bartlett window weights $w_k(s) = \frac{1}{\sqrt{M}} e^{-j 2\pi k s}$. -/
noncomputable def bartlettWindow (M : ℕ) (k : ℕ) (s : ℝ) : ℂ :=
  ((Real.sqrt M)⁻¹ : ℝ) • Complex.exp (-2 * Real.pi * k * s * Complex.I)

lemma bartlettWindow_def (M : ℕ) (k : ℕ) (s : ℝ) :
    bartlettWindow M k s =
      ((Real.sqrt M)⁻¹ : ℝ) • Complex.exp (-2 * Real.pi * k * s * Complex.I) := by rfl

/-- Welch window weights $w_k(s) = \frac{v_k}{\|v\|_2} e^{-j 2\pi k s}$ for a real taper
$v \in \mathbb{R}^M$. -/
noncomputable def welchWindow (M : ℕ) (v : EuclideanSpace ℝ (Fin M)) (k : ℕ) (s : ℝ) : ℂ :=
  if hk : k < M then
    ((v ⟨k, hk⟩ / ‖v‖ : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * k * s * Complex.I)
  else 0

lemma welchWindow_def (M : ℕ) (v : EuclideanSpace ℝ (Fin M)) (k : ℕ) (s : ℝ) :
    welchWindow M v k s =
      if hk : k < M then
        ((v ⟨k, hk⟩ / ‖v‖ : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * k * s * Complex.I)
      else 0 := by rfl

lemma norm_exp_neg_two_pi_mul_I (k : ℕ) (s : ℝ) :
    ‖Complex.exp (-2 * Real.pi * k * s * Complex.I)‖ = 1 := by
  have h : (-2 * Real.pi * (k : ℂ) * (s : ℂ) * Complex.I) =
      ((-2 * Real.pi * k * s : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma isValidWindow_bartlett {M : ℕ} (hM : 1 ≤ M) :
    IsValidWindow M M (bartlettWindow M) := by
  refine ⟨hM, le_rfl, fun s ↦ ?_⟩
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hterm : ∀ k ∈ Finset.range M, ‖bartlettWindow M k s‖ ^ 2 = (M : ℝ)⁻¹ := fun k _ ↦ by
    rw [bartlettWindow_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      norm_exp_neg_two_pi_mul_I k s, mul_one, inv_pow, Real.sq_sqrt hMp.le]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_inv_cancel₀ hMp.ne']

lemma isValidWindow_welch {M K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M)
    {v : EuclideanSpace ℝ (Fin M)} (hv : v ≠ 0) :
    IsValidWindow M K (welchWindow M v) := by
  refine ⟨hK, hKM, fun s ↦ ?_⟩
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hsum_fin : ∑ k ∈ Finset.range M, ‖welchWindow M v k s‖ ^ 2 =
      ∑ i : Fin M, (v i) ^ 2 / ‖v‖ ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [welchWindow_def, dite_eq_left_of_eq_true (eq_true i.isLt), norm_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_exp_neg_two_pi_mul_I i s, mul_one, sq_abs, div_pow]
  have hnorm_sq : ∑ i : Fin M, (v i) ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hsum_fin, ← Finset.sum_div, hnorm_sq]
  exact div_self (pow_ne_zero 2 hvn)

/-- Batch spectrum estimator (`eq:alg_batch`):
$\hat{\mathbf{\Phi}}_k(s) = \frac{1}{k} \sum_{i=0}^{k-1}
(\hat{\mathbf{y}}_i(s) - h(s)\hat{\boldsymbol{\mu}}_k)
(\hat{\mathbf{y}}_i(s) - h(s)\hat{\boldsymbol{\mu}}_k)^\star$. -/
noncomputable def batchSpectrumEst (M K : ℕ) (w : ℕ → ℝ → ℂ)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (s : ℝ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℂ :=
  (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
    let d := segmentFourier M K w Y i s ω - windowSum M w s • toComplexVec (runningMean M K Y k ω)
    outerComplex d d

lemma batchSpectrumEst_def (M K : ℕ) (w : ℕ → ℝ → ℂ)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (s : ℝ) (ω : Ω) :
    batchSpectrumEst M K w Y k s ω =
      (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
        let d := segmentFourier M K w Y i s ω -
          windowSum M w s • toComplexVec (runningMean M K Y k ω)
        outerComplex d d := by rfl

/-- Online mean estimator (`eq:alg_online`): $\hat{\boldsymbol{\mu}}_0 = 0$ and
$\hat{\boldsymbol{\mu}}_{k+1} = \hat{\boldsymbol{\mu}}_k +
\frac{1}{k+1}(\bar{\mathbf{y}}_k - \hat{\boldsymbol{\mu}}_k)$. -/
noncomputable def onlineMeanEst (M K : ℕ) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin n)
  | 0, _ => 0
  | k + 1, ω =>
      onlineMeanEst M K Y k ω +
        ((k + 1 : ℝ))⁻¹ • (segmentMean M K Y k ω - onlineMeanEst M K Y k ω)

@[simp]
lemma onlineMeanEst_zero (M K : ℕ) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    onlineMeanEst M K Y 0 ω = 0 := by rfl

lemma onlineMeanEst_succ (M K : ℕ) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : Ω) :
    onlineMeanEst M K Y (k + 1) ω =
      onlineMeanEst M K Y k ω +
        ((k + 1 : ℝ))⁻¹ • (segmentMean M K Y k ω - onlineMeanEst M K Y k ω) := by rfl

/-- Online spectrum estimator (`eq:alg_online`): $\hat{\mathbf{\Phi}}_0(s) = 0$ and
$\hat{\mathbf{\Phi}}_{k+1}(s) = \hat{\mathbf{\Phi}}_k(s) + \frac{1}{k+1}
(\Delta \hat{\mathbf{y}}_k(s)\Delta \hat{\mathbf{y}}_k(s)^\star - \hat{\mathbf{\Phi}}_k(s))$
with $\Delta \hat{\mathbf{y}}_k(s) = \hat{\mathbf{y}}_k(s) - h(s)\hat{\boldsymbol{\mu}}_k$. -/
noncomputable def onlineSpectrumEst (M K : ℕ) (w : ℕ → ℝ → ℂ)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) : ℕ → ℝ → Ω → Matrix (Fin n) (Fin n) ℂ
  | 0, _, _ => 0
  | k + 1, s, ω =>
      let d := segmentFourier M K w Y k s ω -
        windowSum M w s • toComplexVec (onlineMeanEst M K Y k ω)
      onlineSpectrumEst M K w Y k s ω +
        ((k + 1 : ℝ))⁻¹ • (outerComplex d d - onlineSpectrumEst M K w Y k s ω)

@[simp]
lemma onlineSpectrumEst_zero (M K : ℕ) (w : ℕ → ℝ → ℂ)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (s : ℝ) (ω : Ω) :
    onlineSpectrumEst M K w Y 0 s ω = 0 := by rfl

lemma onlineSpectrumEst_succ (M K : ℕ) (w : ℕ → ℝ → ℂ)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℕ) (s : ℝ) (ω : Ω) :
    onlineSpectrumEst M K w Y (k + 1) s ω =
      let d := segmentFourier M K w Y k s ω -
        windowSum M w s • toComplexVec (onlineMeanEst M K Y k ω)
      onlineSpectrumEst M K w Y k s ω +
        ((k + 1 : ℝ))⁻¹ • (outerComplex d d - onlineSpectrumEst M K w Y k s ω) := by rfl

/-- Closed-form equivalence $\hat{\boldsymbol{\mu}}_k = \frac{1}{k} \sum_{i=0}^{k-1}
\bar{\mathbf{y}}_i$ for all $k \ge 1$. -/
lemma onlineMeanEst_eq_runningMean (M K : ℕ) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    onlineMeanEst M K Y k ω = runningMean M K Y k ω := by
  induction k, hk using Nat.le_induction with
  | base =>
      simp [onlineMeanEst_succ, runningMean_def]
  | succ m hm ih =>
      rw [onlineMeanEst_succ, ih, runningMean_def, runningMean_def, Finset.sum_range_succ]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc : (1 - ((m + 1 : ℕ) : ℝ)⁻¹) * (m : ℝ)⁻¹ = ((m + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp [hm0]; ring
      calc ((m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, segmentMean M K Y i ω) +
            ((m + 1 : ℝ))⁻¹ •
              (segmentMean M K Y m ω - (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, segmentMean M K Y i ω)
          = ((1 - ((m + 1 : ℕ) : ℝ)⁻¹) * (m : ℝ)⁻¹) •
              (∑ i ∈ Finset.range m, segmentMean M K Y i ω) +
            ((m + 1 : ℕ) : ℝ)⁻¹ • segmentMean M K Y m ω := by
              push_cast; module
        _ = ((m + 1 : ℕ) : ℝ)⁻¹ •
              (∑ i ∈ Finset.range m, segmentMean M K Y i ω + segmentMean M K Y m ω) := by
              rw [hc, smul_add]

/-- Closed-form equivalence $\hat{\mathbf{\Phi}}_k(s) = \frac{1}{k} \sum_{i=0}^{k-1}
\Delta \hat{\mathbf{y}}_i(s) \Delta \hat{\mathbf{y}}_i(s)^\star$ for all $k \ge 1$. -/
lemma onlineSpectrumEst_eq_avg (M K : ℕ) (w : ℕ → ℝ → ℂ)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) (s : ℝ) (ω : Ω) :
    onlineSpectrumEst M K w Y k s ω =
      (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
        let d := segmentFourier M K w Y i s ω -
          windowSum M w s • toComplexVec (onlineMeanEst M K Y i ω)
        outerComplex d d := by
  induction k, hk using Nat.le_induction with
  | base =>
      simp [onlineSpectrumEst_succ]
  | succ m hm ih =>
      rw [onlineSpectrumEst_succ, ih, Finset.sum_range_succ]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc : (1 - ((m + 1 : ℕ) : ℝ)⁻¹) * (m : ℝ)⁻¹ = ((m + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp [hm0]; ring
      set S := ∑ i ∈ Finset.range m,
        let d := segmentFourier M K w Y i s ω -
          windowSum M w s • toComplexVec (onlineMeanEst M K Y i ω)
        outerComplex d d
      set D :=
        let d := segmentFourier M K w Y m s ω -
          windowSum M w s • toComplexVec (onlineMeanEst M K Y m ω)
        outerComplex d d
      calc (m : ℝ)⁻¹ • S + ((m + 1 : ℝ))⁻¹ • (D - (m : ℝ)⁻¹ • S)
          = ((1 - ((m + 1 : ℕ) : ℝ)⁻¹) * (m : ℝ)⁻¹) • S + ((m + 1 : ℕ) : ℝ)⁻¹ • D := by
              push_cast; module
        _ = ((m + 1 : ℕ) : ℝ)⁻¹ • (S + D) := by rw [hc, smul_add]

/-- Cauchy-Schwarz bound $|h(s)| \le \sqrt{M}$ for any unit-norm window. -/
lemma norm_windowSum_le_sqrt {M K : ℕ} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (s : ℝ) :
    ‖windowSum M w s‖ ≤ Real.sqrt M := by
  rw [windowSum_def]
  have h1 : ‖∑ k ∈ Finset.range M, w k s‖ ≤ ∑ k ∈ Finset.range M, 1 * ‖w k s‖ := by
    simpa only [one_mul] using norm_sum_le (Finset.range M) (fun k ↦ w k s)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range M) (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖w k s‖)
  have hunit : ∑ k ∈ Finset.range M, ‖w k s‖ ^ 2 = 1 := hw.2.2 s
  rw [hunit, Real.sqrt_one, mul_one] at hcs
  simpa using h1.trans hcs

end AlgebraicSetup

section StatisticalDefinitions

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- Population mean $\mu = \mathbb{E}[\mathbf{y}[0]] \in \mathbb{R}^n$. -/
noncomputable def processMean (μ : Measure Ω) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ∫ ω, Y 0 ω ∂μ

lemma processMean_def (μ : Measure Ω) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) :
    processMean μ Y = ∫ ω, Y 0 ω ∂μ := by rfl

/-- Second-order stationarity of a discrete-time process $\mathbf{y}[k] \in \mathbb{R}^n$:
constant mean $\mathbb{E}[\mathbf{y}[i]] = \mu$ and shift-invariant lag-$k$ autocovariance
$\mathbb{E}[(\mathbf{y}[i+k]-\mu)(\mathbf{y}[i]-\mu)^\top]$ for all $i, j \ge 0$ and
$k \in \mathbb{Z}$ with $i+k \ge 0, j+k \ge 0$. -/
def IsSecondOrderStationary (μ : Measure Ω) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : ℕ, ∫ ω, Y i ω ∂μ = processMean μ Y) ∧
  (∀ (i j : ℕ) (k : ℤ), 0 ≤ (i : ℤ) + k → 0 ≤ (j : ℤ) + k →
    ∫ ω, outerReal (Y ((i : ℤ) + k).toNat ω - processMean μ Y) (Y i ω - processMean μ Y) ∂μ =
    ∫ ω, outerReal (Y ((j : ℤ) + k).toNat ω - processMean μ Y) (Y j ω - processMean μ Y) ∂μ)

lemma isSecondOrderStationary_def (μ : Measure Ω) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) :
    IsSecondOrderStationary μ Y ↔
      (∀ i : ℕ, ∫ ω, Y i ω ∂μ = processMean μ Y) ∧
      (∀ (i j : ℕ) (k : ℤ), 0 ≤ (i : ℤ) + k → 0 ≤ (j : ℤ) + k →
        ∫ ω, outerReal (Y ((i : ℤ) + k).toNat ω - processMean μ Y) (Y i ω - processMean μ Y) ∂μ =
        ∫ ω, outerReal (Y ((j : ℤ) + k).toNat ω - processMean μ Y) (Y j ω - processMean μ Y) ∂μ) :=
  by rfl

/-- Lag-$k$ autocovariance matrix $R[k] = \mathbb{E}[(\mathbf{y}[i+k]-\mu)(\mathbf{y}[i]-\mu)^\top]$
evaluated at the canonical anchor $i = (-k)_+$. -/
noncomputable def autocovarianceMat (μ : Measure Ω) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (k : ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  let i : ℕ := (-k).toNat
  ∫ ω, outerReal (Y ((i : ℤ) + k).toNat ω - processMean μ Y) (Y i ω - processMean μ Y) ∂μ

lemma autocovarianceMat_def (μ : Measure Ω) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (k : ℤ) :
    autocovarianceMat μ Y k =
      let i : ℕ := (-k).toNat
      ∫ ω, outerReal (Y ((i : ℤ) + k).toNat ω - processMean μ Y) (Y i ω - processMean μ Y) ∂μ :=
  by rfl

/-- Power spectral density $\Phi(s) = \sum_{k=-\infty}^{\infty} e^{-j 2\pi s k} R[k]$. -/
noncomputable def powerSpectralDensity (μ : Measure Ω) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (s : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑' k : ℤ, Complex.exp (-2 * Real.pi * s * k * Complex.I) •
    (autocovarianceMat μ Y k).map Complex.ofReal

lemma powerSpectralDensity_def (μ : Measure Ω) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    powerSpectralDensity μ Y s =
      ∑' k : ℤ, Complex.exp (-2 * Real.pi * s * k * Complex.I) •
        (autocovarianceMat μ Y k).map Complex.ofReal := by rfl

/-- Centered segment Fourier transform
$\tilde{\mathbf{y}}_i(s) = \hat{\mathbf{y}}_i(s) - h(s)\mu$. -/
noncomputable def centeredSegmentFourier (μ : Measure Ω) (M K : ℕ) (w : ℕ → ℝ → ℂ)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (i : ℕ) (s : ℝ) (ω : Ω) :
    EuclideanSpace ℂ (Fin n) :=
  segmentFourier M K w Y i s ω - windowSum M w s • toComplexVec (processMean μ Y)

lemma centeredSegmentFourier_def (μ : Measure Ω) (M K : ℕ) (w : ℕ → ℝ → ℂ)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (i : ℕ) (s : ℝ) (ω : Ω) :
    centeredSegmentFourier μ M K w Y i s ω =
      segmentFourier M K w Y i s ω - windowSum M w s • toComplexVec (processMean μ Y) := by rfl

/-- Expected segment spectrum
$\bar{\Phi}(s) = \mathbb{E}[\tilde{\mathbf{y}}_0(s)\tilde{\mathbf{y}}_0(s)^\star]$. -/
noncomputable def expectedSegmentSpectrum (μ : Measure Ω) (M K : ℕ) (w : ℕ → ℝ → ℂ)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (s : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ∫ ω, outerComplex (centeredSegmentFourier μ M K w Y 0 s ω)
    (centeredSegmentFourier μ M K w Y 0 s ω) ∂μ

lemma expectedSegmentSpectrum_def (μ : Measure Ω) (M K : ℕ) (w : ℕ → ℝ → ℂ)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    expectedSegmentSpectrum μ M K w Y s =
      ∫ ω, outerComplex (centeredSegmentFourier μ M K w Y 0 s ω)
        (centeredSegmentFourier μ M K w Y 0 s ω) ∂μ := by rfl

/-- Error-bound constants from Lemmas 1–2 and Theorems 2–3 (`arXiv:2504.00217v2`). -/
noncomputable def constC1 (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (q : ℝ≥0) : ℝ :=
  4 * Real.sqrt ((2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) * mixingSum μ 𝒢 Y (2 * q))

lemma constC1_def (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (q : ℝ≥0) :
    constC1 μ 𝒢 Y q =
      4 * Real.sqrt ((2 * (q : ℝ) - 1) * momentBound μ Y (2 * q) * mixingSum μ 𝒢 Y (2 * q)) := by
  rfl

/-- $L$-mixing constant $c_{2,q}$ from Lemma 1 (`lem:L-mixing_constant_collection`). -/
noncomputable def constC2 (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (M K : ℕ) (q : ℝ≥0) : ℝ :=
  2 * (((M - 1) / K : ℕ) + 1 : ℝ) * constC1 μ 𝒢 Y q +
    (((M - 1) / K : ℕ) + 1 : ℝ) * mixingSum μ 𝒢 Y (2 * q)

lemma constC2_def (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (M K : ℕ) (q : ℝ≥0) :
    constC2 μ 𝒢 Y M K q =
      2 * (((M - 1) / K : ℕ) + 1 : ℝ) * constC1 μ 𝒢 Y q +
        (((M - 1) / K : ℕ) + 1 : ℝ) * mixingSum μ 𝒢 Y (2 * q) := by rfl

/-- Mean-estimate constant $c_q = c_{1,q} (\lfloor (M - 1) / K \rfloor + 1)$ from Lemma 2. -/
noncomputable def constMeanC (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (M K : ℕ) (q : ℝ≥0) : ℝ :=
  constC1 μ 𝒢 Y q * (((M - 1) / K : ℕ) + 1 : ℝ)

lemma constMeanC_def (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (M K : ℕ) (q : ℝ≥0) :
    constMeanC μ 𝒢 Y M K q = constC1 μ 𝒢 Y q * (((M - 1) / K : ℕ) + 1 : ℝ) := by rfl

/-- Online spectrum error constant $b_q$ from Theorem 3 (`theorem_main_online`). -/
noncomputable def constOnlineB (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (M K : ℕ) (q : ℝ≥0) : ℝ :=
  4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
      (constC1 μ 𝒢 Y (2 * q)) ^ 3 * constC2 μ 𝒢 Y M K (2 * q)) +
    6 * constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) +
    2 * (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2

lemma constOnlineB_def (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (M K : ℕ) (q : ℝ≥0) :
    constOnlineB μ 𝒢 Y M K q =
      4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
          (constC1 μ 𝒢 Y (2 * q)) ^ 3 * constC2 μ 𝒢 Y M K (2 * q)) +
        6 * constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) +
        2 * (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2 := by rfl

end StatisticalDefinitions

end Papers.arxiv_2504_00217
