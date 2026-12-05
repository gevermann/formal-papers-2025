module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Li, Shuangyang Li, Giuseppe Caire,
   "On the Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and
   Feedback", arXiv:2508.20997, https://arxiv.org/abs/2508.20997. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Siyao Li, Shuangyang Li, Giuseppe Caire,
"On the Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and Feedback",
arXiv:2508.20997 (v1), https://arxiv.org/abs/2508.20997. Original paper copyright (c) 2025 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2508_20997/README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Quantile
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments
import TauCeti.Probability.Distributions.NoncentralChiSquared.StochasticOrder
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Gaussian Beam-Pointing Physical Channel (`arXiv:2508.20997`, Section II)

Formalization of the physical AWGN Gaussian beam-pointing channel, its induced `PMF Bool`
feedback kernel (`gbpMatrixFeedbackPMF`), and the complex Gaussian to (noncentral) chi-squared
feedback distributions from Siyao Li,
Shuangyang Li, and Giuseppe Caire, *On the Sensing Capacity of Gaussian "Beam-Pointing" Channels
with Block Memory and Feedback* (`arXiv:2508.20997v1`).

## Main declarations

- **GBP forward model, transmit power & indicators**:
  - `Papers.arxiv_2508_20997.oneHotState`, `Papers.arxiv_2508_20997.gbpChannelOutput`,
    `Papers.arxiv_2508_20997.gbpMatrixPower`,
    `Papers.arxiv_2508_20997.energyThresholdFeedback`,
    `Papers.arxiv_2508_20997.trueAlignmentIndicator`,
    `Papers.arxiv_2508_20997.trueAlignmentSeq`.
- **Complex Gaussian, chi-squared feedback laws & `PMF Bool` channel kernel**:
  - `Papers.arxiv_2508_20997.sum_normSq_eq_norm_sq_complexToRealEuclidean`,
    `Papers.arxiv_2508_20997.properComplexGaussianMeasure_conv`,
    `Papers.arxiv_2508_20997.map_add_properComplexGaussianMeasure`,
    `Papers.arxiv_2508_20997.map_scaled_normSq_properComplexGaussianMeasure`,
    `Papers.arxiv_2508_20997.map_two_mul_normSq_properComplexGaussianMeasure_zero`,
    `Papers.arxiv_2508_20997.map_two_mul_normSq_shift_properComplexGaussianMeasure`,
    `Papers.arxiv_2508_20997.falseAlarmProb_eq_one_sub_cdf`,
    `Papers.arxiv_2508_20997.falseAlarmProb_ne_unscaled_chiSquared_cdf`,
    `Papers.arxiv_2508_20997.missDetectionProb_eq_cdf`,
    `Papers.arxiv_2508_20997.gbpMatrixFeedbackPMF`,
    `Papers.arxiv_2508_20997.map_two_mul_normSq_gaussianInput_eq`,
    `Papers.arxiv_2508_20997.map_two_mul_normSq_gaussianInput_conv_eq`,
    `Papers.arxiv_2508_20997.gaussianInput_chiSquared_variance_ne_noncentral`,
    `Papers.arxiv_2508_20997.gaussianInput_chiSquared_cdf_ne_noncentral_witness`.

## Source correspondence

- Equation (2) (`\label{eq:channel-model}`, lines 209–215) & slot power (`line 262`):
  `oneHotState`, `gbpChannelOutput`, `gbpMatrixPower`.
- Equation (3) (`\label{eq:feedback}`, lines 217–223): `energyThresholdFeedback`,
  `gbpMatrixFeedbackPMF`.
- Equation (7) (`\label{eq:T}`, lines 315–319): `trueAlignmentIndicator`, `trueAlignmentSeq`.
- Definition 3 (`\label{def:FA-MD}`, lines 321–331), Equation (8) (`\label{eq:PFA}`,
  lines 335–338), and Equation (9) (`\label{eq:PMD}`, lines 341–346):
  `falseAlarmProb_eq_one_sub_cdf`, `missDetectionProb_eq_cdf`,
  `gbpMatrixFeedbackPMF_zero_row_toReal_true`, `gbpMatrixFeedbackPMF_toReal_false`.

## Formalization Notes

1. **Chi-squared energy scaling and Gaussian-input MD law (lines 181, 215, 219, 336, 343, 702)**:
   Under unit-variance proper complex AWGN `N ~ CN(0, I_q)`, `2‖Y‖²` (not `‖Y‖²`) follows
   `χ²_{2q}` or `χ²_{2q}(2‖μ‖²)`; zero-mean Gaussian input `CN(0, η I_q)` convolved with
   independent `CN(0, I_q)` noise yields scaled central `(1 + η)χ²_{2q}` rather than noncentral
   `χ²_{2q}(qη)` or `χ²_{2q}(2qη)` (`map_two_mul_normSq_gaussianInput_conv_eq`,
   `gaussianInput_chiSquared_variance_ne_noncentral`,
   `gaussianInput_chiSquared_cdf_ne_noncentral_witness`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal ComplexOrder
open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability

namespace Papers.arxiv_2508_20997

/-! ### 1. GBP Forward Channel & Binary Indicators -/

section ChannelModel

/-- One-hot channel state vector $\underline{1}_m \in \{0, 1\}^M$ with entry $1$ at index $m$ and
$0$ elsewhere (`\label{sec:generalized}`, lines 180 and 193). -/
def oneHotState (M : ℕ) (m : Fin M) : Fin M → ℝ :=
  fun i ↦ if i = m then 1 else 0

/-- Definitional unfolding of `oneHotState`. -/
lemma oneHotState_def (M : ℕ) (m : Fin M) :
    oneHotState M m = fun i ↦ if i = m then 1 else 0 := rfl

/-- Evaluation of `oneHotState M m` at `m` equals `1`. -/
@[simp, grind =]
lemma oneHotState_apply_self (M : ℕ) (m : Fin M) : oneHotState M m m = 1 := by
  simp [oneHotState_def]

/-- Evaluation of `oneHotState M m` at `i ≠ m` equals `0`. -/
@[simp, grind =]
lemma oneHotState_apply_ne (M : ℕ) {m i : Fin M} (h : i ≠ m) : oneHotState M m i = 0 := by
  simp [oneHotState_def, h]

/-- GBP forward received signal $\underline{Y} = \underline{s}^T \underline{X} + \underline{N}$
in $\mathbb{C}^q$ for one-hot state index $s \in \mathrm{Fin}\,M$, space-time matrix
$X \in \mathbb{C}^{M \times q}$, and additive noise $N \in \mathbb{C}^q$
(Equation (2)). -/
def gbpChannelOutput {M q : ℕ} (s : Fin M) (X : Matrix (Fin M) (Fin q) ℂ) (N : Fin q → ℂ) :
    Fin q → ℂ :=
  fun k ↦ (∑ m : Fin M, (oneHotState M s m : ℂ) * X m k) + N k

/-- Definitional unfolding of `gbpChannelOutput`. -/
lemma gbpChannelOutput_def {M q : ℕ} (s : Fin M) (X : Matrix (Fin M) (Fin q) ℂ) (N : Fin q → ℂ) :
    gbpChannelOutput s X N = fun k ↦ (∑ m : Fin M, (oneHotState M s m : ℂ) * X m k) + N k := rfl

/-- Entrywise evaluation of `gbpChannelOutput`: the one-hot state selects the $s$-th row of $X$
plus additive noise $N_k$. -/
@[simp, grind =]
theorem gbpChannelOutput_apply {M q : ℕ} (s : Fin M) (X : Matrix (Fin M) (Fin q) ℂ)
    (N : Fin q → ℂ) (k : Fin q) :
    gbpChannelOutput s X N k = X s k + N k := by
  rw [gbpChannelOutput_def]
  dsimp only
  rw [Finset.sum_eq_single s]
  · simp
  · intro m _ hm
    simp [oneHotState_apply_ne M hm]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- Vector form of `gbpChannelOutput`: $\underline{Y} = X_s + \underline{N}$. -/
theorem gbpChannelOutput_eq_row_add {M q : ℕ} (s : Fin M) (X : Matrix (Fin M) (Fin q) ℂ)
    (N : Fin q → ℂ) :
    gbpChannelOutput s X N = fun k ↦ X s k + N k := by
  funext k; exact gbpChannelOutput_apply s X N k

/-- Per-slot average transmit power $b(\underline{X}) = \frac{1}{q} \sum_{m, k} |X_{m, k}|^2$
of a space-time signal matrix $X \in \mathbb{C}^{M \times q}$ (`\label{def:sensing-rate}`,
line 262). -/
def gbpMatrixPower {M q : ℕ} (X : Matrix (Fin M) (Fin q) ℂ) : ℝ :=
  (q : ℝ)⁻¹ * ∑ m : Fin M, ∑ k : Fin q, Complex.normSq (X m k)

/-- Definitional unfolding of `gbpMatrixPower`. -/
lemma gbpMatrixPower_def {M q : ℕ} (X : Matrix (Fin M) (Fin q) ℂ) :
    gbpMatrixPower X = (q : ℝ)⁻¹ * ∑ m : Fin M, ∑ k : Fin q, Complex.normSq (X m k) := rfl

/-- Zero matrix has zero transmit power `gbpMatrixPower 0 = 0`. -/
@[simp, grind =]
lemma gbpMatrixPower_zero (M q : ℕ) : gbpMatrixPower (0 : Matrix (Fin M) (Fin q) ℂ) = 0 := by
  simp [gbpMatrixPower_def]

/-- `gbpMatrixPower X` is nonnegative for every matrix $X$. -/
theorem gbpMatrixPower_nonneg {M q : ℕ} (X : Matrix (Fin M) (Fin q) ℂ) :
    0 ≤ gbpMatrixPower X :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg q))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)


/-- Binary energy-threshold feedback $Z = \mathbbm{1}\{\|\underline{Y}\|^2 > \nu\}$
(Equation (3), line 219). -/
def energyThresholdFeedback {q : ℕ} (ν : ℝ) (Y : Fin q → ℂ) : Bool :=
  by classical exact decide (ν < ∑ k : Fin q, Complex.normSq (Y k))

/-- Definitional unfolding of `energyThresholdFeedback`. -/
lemma energyThresholdFeedback_def {q : ℕ} (ν : ℝ) (Y : Fin q → ℂ) :
    energyThresholdFeedback ν Y = decide (ν < ∑ k : Fin q, Complex.normSq (Y k)) := rfl

/-- Characterization of `energyThresholdFeedback ν Y = true`. -/
@[simp, grind =]
lemma energyThresholdFeedback_eq_true_iff {q : ℕ} (ν : ℝ) (Y : Fin q → ℂ) :
    energyThresholdFeedback ν Y = true ↔ ν < ∑ k : Fin q, Complex.normSq (Y k) := by
  simp [energyThresholdFeedback_def]

/-- True beam-alignment indicator $T_j = \mathbbm{1}\{\frac{1}{q}\|\underline{s}^T \underline{X}_j\|
> 0\}$ for $q$ channel uses (Equation (7), line 317). -/
def trueAlignmentIndicator {M : ℕ} (q : ℕ) (s : Fin M) (X : Matrix (Fin M) (Fin q) ℂ) : Bool :=
  by classical exact decide (0 < (q : ℝ)⁻¹ * √(∑ k : Fin q, Complex.normSq (X s k)))

/-- Definitional unfolding of `trueAlignmentIndicator`. -/
lemma trueAlignmentIndicator_def {M : ℕ} (q : ℕ) (s : Fin M) (X : Matrix (Fin M) (Fin q) ℂ) :
    trueAlignmentIndicator q s X =
      decide (0 < (q : ℝ)⁻¹ * √(∑ k : Fin q, Complex.normSq (X s k))) := rfl

/-- For $q > 0$, `trueAlignmentIndicator q s X = true` iff row $s$ of $X$ is nonzero. -/
@[simp, grind =]
theorem trueAlignmentIndicator_eq_true_iff_of_pos {M q : ℕ} (hq : 0 < q) (s : Fin M)
    (X : Matrix (Fin M) (Fin q) ℂ) :
    trueAlignmentIndicator q s X = true ↔ X s ≠ 0 := by
  rw [trueAlignmentIndicator_def, decide_eq_true_iff]
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 hq
  constructor
  · intro h h0
    have hs0 : (∑ k : Fin q, Complex.normSq (X s k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [congrFun h0 k]
    rw [hs0, Real.sqrt_zero, mul_zero] at h
    exact lt_irrefl 0 h
  · intro hne
    have hk : ∃ k : Fin q, X s k ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨k₀, hk₀⟩ := hk
    have hk₀_pos : 0 < Complex.normSq (X s k₀) := Complex.normSq_pos.2 hk₀
    have hsum_pos : 0 < ∑ k : Fin q, Complex.normSq (X s k) :=
      lt_of_lt_of_le hk₀_pos
        (Finset.single_le_sum (fun k _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ k₀))
    exact mul_pos (inv_pos.2 hq_pos) (Real.sqrt_pos.2 hsum_pos)

/-- Sequence of true alignment indicators $T^Q = f^{(Q)}(\underline{s}, \underline{X}^Q)$
across $Q$ slots in a block (line 318). -/
def trueAlignmentSeq {M Q : ℕ} (q : ℕ) (s : Fin M) (x : Fin Q → Matrix (Fin M) (Fin q) ℂ) :
    Fin Q → Bool :=
  fun j ↦ trueAlignmentIndicator q s (x j)

/-- Definitional unfolding of `trueAlignmentSeq`. -/
lemma trueAlignmentSeq_def {M Q : ℕ} (q : ℕ) (s : Fin M)
    (x : Fin Q → Matrix (Fin M) (Fin q) ℂ) :
    trueAlignmentSeq q s x = fun j ↦ trueAlignmentIndicator q s (x j) := rfl

/-- Pointwise evaluation of `trueAlignmentSeq`. -/
@[simp, grind =]
lemma trueAlignmentSeq_apply {M Q : ℕ} (q : ℕ) (s : Fin M)
    (x : Fin Q → Matrix (Fin M) (Fin q) ℂ) (j : Fin Q) :
    trueAlignmentSeq q s x j = trueAlignmentIndicator q s (x j) := rfl

end ChannelModel

/-! ### 2. Complex Gaussian & Chi-Squared Feedback Laws -/

section GaussianChiSquared

/-- Squared Euclidean norm of `complexToRealEuclidean (Fin q) z` equals
`∑ k, Complex.normSq (z k)`. -/
theorem sum_normSq_eq_norm_sq_complexToRealEuclidean (q : ℕ) (z : Fin q → ℂ) :
    ‖complexToRealEuclidean (Fin q) z‖ ^ 2 = ∑ k : Fin q, Complex.normSq (z k) := by
  rw [← real_inner_self_eq_norm_sq, inner_complexToRealEuclidean]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply, neg_mul, sub_neg_eq_add]

private lemma norm_sq_complexToRealEuclidean_eq {q : ℕ} (z : Fin q → ℂ) :
    ‖complexToRealEuclidean (Fin q) z‖ ^ 2 = ∑ k : Fin q, Complex.normSq (z k) :=
  sum_normSq_eq_norm_sq_complexToRealEuclidean q z

/-- Convolution of two proper complex Gaussian laws with positive semidefinite covariances adds
their means and covariances. -/
theorem properComplexGaussianMeasure_conv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : ι → ℂ) {C₁ C₂ : Matrix ι ι ℂ} (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef) :
    properComplexGaussianMeasure m₁ C₁ ∗ properComplexGaussianMeasure m₂ C₂ =
      properComplexGaussianMeasure (m₁ + m₂) (C₁ + C₂) := by
  let e := complexToRealEuclidean ι
  have hS₁ : (complexGaussianRealCovariance C₁).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff C₁).2 hC₁
  have hS₂ : (complexGaussianRealCovariance C₂).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff C₂).2 hC₂
  have hconv := Measure.map_conv_continuousLinearMap
    (μ := multivariateGaussian (e m₁) (complexGaussianRealCovariance C₁))
    (ν := multivariateGaussian (e m₂) (complexGaussianRealCovariance C₂))
    ((complexToRealEuclidean ι).symm : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] (ι → ℂ))
  simp only [ContinuousLinearEquiv.coe_coe] at hconv
  rw [properComplexGaussianMeasure_def, properComplexGaussianMeasure_def, ← hconv,
    multivariateGaussian_conv_multivariateGaussian (e m₁) (e m₂) hS₁ hS₂,
    properComplexGaussianMeasure_def, map_add]
  have hCsum : complexGaussianRealCovariance (C₁ + C₂) =
      complexGaussianRealCovariance C₁ + complexGaussianRealCovariance C₂ := by
    simp [complexGaussianRealCovariance_def, Matrix.realify_add, smul_add]
  rw [hCsum]

/-- Translating a proper complex Gaussian random vector by a deterministic vector `μ` adds `μ` to
its mean while keeping its covariance unchanged. -/
theorem map_add_properComplexGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ m : ι → ℂ) {C : Matrix ι ι ℂ} (hC : C.PosSemidef) :
    (properComplexGaussianMeasure m C).map (fun n ↦ μ + n) =
      properComplexGaussianMeasure (μ + m) C := by
  let e := complexToRealEuclidean ι
  have hS : (complexGaussianRealCovariance C).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff C).2 hC
  have hcomp : (fun n : ι → ℂ ↦ μ + n) =
      (e.symm : EuclideanSpace ℝ (ι ⊕ ι) → ι → ℂ) ∘ (fun z ↦ e μ + (1 : ℝ) • z) ∘ e := by
    funext n; simp [e]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    map_complexToRealEuclidean_properComplexGaussianMeasure,
    map_add_smul_multivariateGaussian (e m) hS (e μ) 1,
    one_smul, one_pow, one_smul, ← map_add, properComplexGaussianMeasure_def]

/-- Under $Y \sim \mathcal{CN}(\mu, c \mathbb{I}_q)$ with $c > 0$, the scaled squared norm
$\frac{2}{c}\|\underline{Y}\|^2$ follows the noncentral chi-squared law
$\chi^2_{2q}(\frac{2}{c}\|\mu\|^2)$. -/
theorem map_scaled_normSq_properComplexGaussianMeasure (q : ℕ) (μ : Fin q → ℂ) {c : ℝ}
    (hc : 0 < c) :
    (properComplexGaussianMeasure μ (c • (1 : Matrix (Fin q) (Fin q) ℂ))).map
        (fun y ↦ (2 / c) * ∑ k : Fin q, Complex.normSq (y k)) =
      noncentralChiSquaredMeasure (2 * (q : ℝ))
        ⟨(2 / c) * ∑ k : Fin q, Complex.normSq (μ k),
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)⟩ := by
  classical
  let e := complexToRealEuclidean (Fin q)
  let α : ℝ := Real.sqrt (2 / c)
  have hα_sq : α ^ 2 = 2 / c := Real.sq_sqrt (by positivity)
  have hcov : complexGaussianRealCovariance (c • (1 : Matrix (Fin q) (Fin q) ℂ)) =
      (c / 2) • (1 : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℝ) := by
    rw [complexGaussianRealCovariance_def, Matrix.realify_smul, Matrix.realify_one, smul_smul]
    congr 1; ring
  have hS : ((c / 2) • (1 : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℝ)).PosSemidef :=
    (Matrix.PosSemidef.one).smul (by positivity)
  have hfun : (fun y : Fin q → ℂ ↦ (2 / c) * ∑ k : Fin q, Complex.normSq (y k)) =
      (fun u : EuclideanSpace ℝ (Fin q ⊕ Fin q) ↦ ‖u‖ ^ 2) ∘
        (fun z : EuclideanSpace ℝ (Fin q ⊕ Fin q) ↦ 0 + α • z) ∘ e := by
    funext y
    dsimp only [Function.comp_apply, e]
    rw [zero_add, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hα_sq,
      norm_sq_complexToRealEuclidean_eq]
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    map_complexToRealEuclidean_properComplexGaussianMeasure, hcov,
    map_add_smul_multivariateGaussian (e μ) hS 0 α, zero_add,
    smul_smul, hα_sq, show (2 / c) * (c / 2) = 1 by field_simp [hc.ne'], one_smul,
    map_norm_sq_multivariateGaussian_noncentral]
  have hcard : (Fintype.card (Fin q ⊕ Fin q) : ℝ) = 2 * (q : ℝ) := by
    simp [Fintype.card_sum, two_mul]
  have hnoncent : ‖α • e μ‖₊ ^ 2 =
      ⟨(2 / c) * ∑ k : Fin q, Complex.normSq (μ k),
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)⟩ := by
    apply NNReal.eq
    dsimp only [e]
    simp only [NNReal.coe_pow, coe_nnNorm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hα_sq,
      norm_sq_complexToRealEuclidean_eq]
    rfl
  rw [hcard, hnoncent]

/-- Under zero-mean unit-covariance proper complex Gaussian noise
$N \sim \mathcal{CN}(0, \mathbb{I}_q)$, the scaled energy $2\|\underline{N}\|^2$ has central
chi-squared law $\chi^2_{2q}$. -/
theorem map_two_mul_normSq_properComplexGaussianMeasure_zero (q : ℕ) :
    (properComplexGaussianMeasure (0 : Fin q → ℂ) (1 : Matrix (Fin q) (Fin q) ℂ)).map
        (fun y ↦ 2 * ∑ k : Fin q, Complex.normSq (y k)) =
      chiSquaredMeasure (2 * (q : ℝ)) := by
  have h := map_scaled_normSq_properComplexGaussianMeasure q (0 : Fin q → ℂ) zero_lt_one
  simp only [one_smul, div_one, Pi.zero_apply, Complex.normSq_zero, Finset.sum_const_zero,
    mul_zero] at h
  rw [h]
  exact noncentralChiSquaredMeasure_zero_noncentrality (2 * (q : ℝ))

/-- Under signal-plus-noise $\underline{Y} = \mu + \underline{N}$ with
$\underline{N} \sim \mathcal{CN}(0, \mathbb{I}_q)$, the scaled energy $2\|\underline{Y}\|^2$
has noncentral chi-squared law $\chi^2_{2q}(2\|\mu\|^2)$. -/
theorem map_two_mul_normSq_shift_properComplexGaussianMeasure (q : ℕ) (μ : Fin q → ℂ) :
    (properComplexGaussianMeasure (0 : Fin q → ℂ) (1 : Matrix (Fin q) (Fin q) ℂ)).map
        (fun n ↦ 2 * ∑ k : Fin q, Complex.normSq (μ k + n k)) =
      noncentralChiSquaredMeasure (2 * (q : ℝ))
        ⟨2 * ∑ k : Fin q, Complex.normSq (μ k),
          mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)⟩ := by
  have hcomp : (fun n : Fin q → ℂ ↦ 2 * ∑ k : Fin q, Complex.normSq (μ k + n k)) =
      (fun y : Fin q → ℂ ↦ (2 / 1 : ℝ) * ∑ k : Fin q, Complex.normSq (y k)) ∘
        (fun n ↦ μ + n) := by
    funext n; simp
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_add_properComplexGaussianMeasure μ 0 Matrix.PosSemidef.one, add_zero]
  simpa using map_scaled_normSq_properComplexGaussianMeasure q μ zero_lt_one

/-- **False-alarm probability under proper complex AWGN `N ~ CN(0, I_q)`**: for
`energyThresholdFeedback ν`,
`P[‖N‖² > ν] = 1 - cdf (chiSquaredMeasure (2 * q)) (2 * ν)`. -/
theorem falseAlarmProb_eq_one_sub_cdf (q : ℕ) (ν : ℝ) :
    (properComplexGaussianMeasure (0 : Fin q → ℂ) (1 : Matrix (Fin q) (Fin q) ℂ)).real
        {n | energyThresholdFeedback ν n = true} =
      1 - cdf (chiSquaredMeasure (2 * (q : ℝ))) (2 * ν) := by
  let μ₀ := properComplexGaussianMeasure (0 : Fin q → ℂ) (1 : Matrix (Fin q) (Fin q) ℂ)
  have hle : {n : Fin q → ℂ | 2 * ∑ k : Fin q, Complex.normSq (n k) ≤ 2 * ν} =
      (fun n ↦ 2 * ∑ k : Fin q, Complex.normSq (n k)) ⁻¹' Iic (2 * ν) := rfl
  have hcompl : {n : Fin q → ℂ | energyThresholdFeedback ν n = true} =
      {n : Fin q → ℂ | 2 * ∑ k : Fin q, Complex.normSq (n k) ≤ 2 * ν}ᶜ := by
    ext n; simp [energyThresholdFeedback_eq_true_iff]
  have hm_f : Measurable fun n : Fin q → ℂ ↦ 2 * ∑ k : Fin q, Complex.normSq (n k) :=
    Measurable.const_mul (Finset.measurable_sum Finset.univ fun _ _ ↦
      Complex.continuous_normSq.measurable.comp (measurable_pi_apply _)) 2
  have hm : MeasurableSet {n : Fin q → ℂ | 2 * ∑ k : Fin q, Complex.normSq (n k) ≤ 2 * ν} :=
    measurableSet_Iic.preimage hm_f
  have hcdf : μ₀.real {n : Fin q → ℂ | 2 * ∑ k : Fin q, Complex.normSq (n k) ≤ 2 * ν} =
      cdf (chiSquaredMeasure (2 * (q : ℝ))) (2 * ν) := by
    rw [hle, Measure.real_def, ← Measure.map_apply hm_f measurableSet_Iic,
      map_two_mul_normSq_properComplexGaussianMeasure_zero, ← Measure.real_def]
    let _ := isProbabilityMeasure_chiSquaredMeasure (by positivity : 0 ≤ 2 * (q : ℝ))
    exact (cdf_eq_real (chiSquaredMeasure (2 * (q : ℝ))) (2 * ν)).symm
  rw [hcompl, measureReal_compl hm, probReal_univ, hcdf]

/-- **Miss-detection probability for deterministic pilot `μ` under `N ~ CN(0, I_q)`**: for
`energyThresholdFeedback ν` on `μ + N`,
`P[‖μ + N‖² ≤ ν] = cdf (noncentralChiSquaredMeasure (2 * q) (2 * ‖μ‖²)) (2 * ν)`. -/
theorem missDetectionProb_eq_cdf (q : ℕ) (μ : Fin q → ℂ) (ν : ℝ) :
    (properComplexGaussianMeasure (0 : Fin q → ℂ) (1 : Matrix (Fin q) (Fin q) ℂ)).real
        {n | energyThresholdFeedback ν (fun k ↦ μ k + n k) = false} =
      cdf (noncentralChiSquaredMeasure (2 * (q : ℝ))
        ⟨2 * ∑ k : Fin q, Complex.normSq (μ k),
          mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)⟩)
        (2 * ν) := by
  let μ₀ := properComplexGaussianMeasure (0 : Fin q → ℂ) (1 : Matrix (Fin q) (Fin q) ℂ)
  let l : ℝ≥0 := ⟨2 * ∑ k : Fin q, Complex.normSq (μ k),
    mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)⟩
  have hm_f : Measurable fun n : Fin q → ℂ ↦ 2 * ∑ k : Fin q, Complex.normSq (μ k + n k) :=
    Measurable.const_mul (Finset.measurable_sum Finset.univ fun k _ ↦
      Complex.continuous_normSq.measurable.comp
        ((measurable_const.add (measurable_pi_apply k)))) 2
  have hset : {n : Fin q → ℂ | energyThresholdFeedback ν (fun k ↦ μ k + n k) = false} =
      (fun n ↦ 2 * ∑ k : Fin q, Complex.normSq (μ k + n k)) ⁻¹' Iic (2 * ν) := by
    ext n; simp [energyThresholdFeedback_def]
  rw [hset, Measure.real_def, ← Measure.map_apply hm_f measurableSet_Iic,
    map_two_mul_normSq_shift_properComplexGaussianMeasure, ← Measure.real_def]
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure (by positivity : 0 ≤ 2 * (q : ℝ)) l
  exact (cdf_eq_real (noncentralChiSquaredMeasure (2 * (q : ℝ)) l) (2 * ν)).symm

private lemma measurableSet_gbpFeedback_eq {M q : ℕ} (ν : ℝ) (X : Matrix (Fin M) (Fin q) ℂ)
    (s : Fin M) (z : Bool) :
    MeasurableSet {n : Fin q → ℂ | energyThresholdFeedback ν (gbpChannelOutput s X n) = z} := by
  have hm_norm : Measurable fun n : Fin q → ℂ ↦
      ∑ k : Fin q, Complex.normSq (gbpChannelOutput s X n k) :=
    Finset.measurable_sum Finset.univ fun k _ ↦ by
      simp_rw [gbpChannelOutput_apply]
      exact Complex.continuous_normSq.measurable.comp
        (measurable_const.add (measurable_pi_apply k))
  cases z
  · have hset : {n : Fin q → ℂ | energyThresholdFeedback ν (gbpChannelOutput s X n) = false} =
        (fun n ↦ ∑ k : Fin q, Complex.normSq (gbpChannelOutput s X n k)) ⁻¹' Iic ν := by
      ext n; simp [energyThresholdFeedback_def]
    rw [hset]
    exact measurableSet_Iic.preimage hm_norm
  · have hset : {n : Fin q → ℂ | energyThresholdFeedback ν (gbpChannelOutput s X n) = true} =
        ((fun n ↦ ∑ k : Fin q, Complex.normSq (gbpChannelOutput s X n k)) ⁻¹' Iic ν)ᶜ := by
      ext n; simp [energyThresholdFeedback_eq_true_iff]
    rw [hset]
    exact (measurableSet_Iic.preimage hm_norm).compl

/-- Physical GBP AWGN energy-threshold feedback `PMF Bool` kernel induced on state $s \in
\mathrm{Fin}\,M$ and space-time matrix $X \in \mathbb{C}^{M \times q}$ by pushing forward
$\underline{N} \sim \mathcal{CN}(\mathbf{0}, \mathbb{I}_q)$ through
`energyThresholdFeedback ν (gbpChannelOutput s X N)`. -/
def gbpMatrixFeedbackPMF {M q : ℕ} (ν : ℝ) (X : Matrix (Fin M) (Fin q) ℂ) (s : Fin M) :
    PMF Bool :=
  let μ₀ := properComplexGaussianMeasure (0 : Fin q → ℂ) (1 : Matrix (Fin q) (Fin q) ℂ)
  PMF.ofFintype
    (fun z ↦ μ₀ {n | energyThresholdFeedback ν (gbpChannelOutput s X n) = z})
    (by
      rw [Fintype.sum_bool]
      have hdisj : Disjoint
          {n : Fin q → ℂ | energyThresholdFeedback ν (gbpChannelOutput s X n) = true}
          {n : Fin q → ℂ | energyThresholdFeedback ν (gbpChannelOutput s X n) = false} :=
        Set.disjoint_left.2 fun n ht hf ↦ Bool.noConfusion (ht.symm.trans hf)
      have hunion :
          {n : Fin q → ℂ | energyThresholdFeedback ν (gbpChannelOutput s X n) = true} ∪
            {n : Fin q → ℂ | energyThresholdFeedback ν (gbpChannelOutput s X n) = false} =
          Set.univ := by
        ext n; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
        exact (Bool.dichotomy _).symm
      rw [← measure_union hdisj (measurableSet_gbpFeedback_eq ν X s false), hunion, measure_univ])

/-- Definitional unfolding of `gbpMatrixFeedbackPMF`. -/
lemma gbpMatrixFeedbackPMF_def {M q : ℕ} (ν : ℝ) (X : Matrix (Fin M) (Fin q) ℂ) (s : Fin M)
    (z : Bool) :
    gbpMatrixFeedbackPMF ν X s z =
      (properComplexGaussianMeasure (0 : Fin q → ℂ) (1 : Matrix (Fin q) (Fin q) ℂ))
        {n | energyThresholdFeedback ν (gbpChannelOutput s X n) = z} := by
  rw [gbpMatrixFeedbackPMF, PMF.ofFintype_apply]

/-- `toReal` evaluation of `gbpMatrixFeedbackPMF` equals the `properComplexGaussianMeasure`
probability of the threshold-feedback event. -/
@[simp, grind =]
lemma gbpMatrixFeedbackPMF_toReal {M q : ℕ} (ν : ℝ) (X : Matrix (Fin M) (Fin q) ℂ) (s : Fin M)
    (z : Bool) :
    (gbpMatrixFeedbackPMF ν X s z).toReal =
      (properComplexGaussianMeasure (0 : Fin q → ℂ) (1 : Matrix (Fin q) (Fin q) ℂ)).real
        {n | energyThresholdFeedback ν (gbpChannelOutput s X n) = z} := by
  rw [gbpMatrixFeedbackPMF_def, Measure.real_def]

/-- Miss-detection probability `(gbpMatrixFeedbackPMF ν X s false).toReal` equals the noncentral
chi-squared CDF at `2 * ν` with noncentrality `2 * ‖X_s‖²`. -/
theorem gbpMatrixFeedbackPMF_toReal_false {M q : ℕ} (ν : ℝ) (X : Matrix (Fin M) (Fin q) ℂ)
    (s : Fin M) :
    (gbpMatrixFeedbackPMF ν X s false).toReal =
      cdf (noncentralChiSquaredMeasure (2 * (q : ℝ))
        ⟨2 * ∑ k : Fin q, Complex.normSq (X s k),
          mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)⟩)
        (2 * ν) := by
  rw [gbpMatrixFeedbackPMF_toReal]
  simp_rw [gbpChannelOutput_eq_row_add]
  exact missDetectionProb_eq_cdf q (X s) ν

/-- Detection probability `(gbpMatrixFeedbackPMF ν X s true).toReal` equals `1` minus the
noncentral chi-squared CDF at `2 * ν`. -/
theorem gbpMatrixFeedbackPMF_toReal_true {M q : ℕ} (ν : ℝ) (X : Matrix (Fin M) (Fin q) ℂ)
    (s : Fin M) :
    (gbpMatrixFeedbackPMF ν X s true).toReal =
      1 - cdf (noncentralChiSquaredMeasure (2 * (q : ℝ))
        ⟨2 * ∑ k : Fin q, Complex.normSq (X s k),
          mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)⟩)
        (2 * ν) := by
  have hsum : (gbpMatrixFeedbackPMF ν X s true).toReal +
      (gbpMatrixFeedbackPMF ν X s false).toReal = 1 := by
    simpa [Fintype.sum_bool] using (gbpMatrixFeedbackPMF ν X s).sum_toReal_eq_one
  rw [gbpMatrixFeedbackPMF_toReal_false] at hsum
  linarith

/-- On an unprobed row $X_s = 0$, `(gbpMatrixFeedbackPMF ν X s true).toReal` equals the central
chi-squared false-alarm probability `1 - F_{χ²_{2q}}(2ν)`. -/
theorem gbpMatrixFeedbackPMF_zero_row_toReal_true {M q : ℕ} (ν : ℝ) (X : Matrix (Fin M) (Fin q) ℂ)
    (s : Fin M) (hs : X s = 0) :
    (gbpMatrixFeedbackPMF ν X s true).toReal =
      1 - cdf (chiSquaredMeasure (2 * (q : ℝ))) (2 * ν) := by
  rw [gbpMatrixFeedbackPMF_toReal]
  have hset : {n : Fin q → ℂ | energyThresholdFeedback ν (gbpChannelOutput s X n) = true} =
      {n : Fin q → ℂ | energyThresholdFeedback ν n = true} := by
    ext n; simp [gbpChannelOutput_eq_row_add, hs]
  rw [hset]
  exact falseAlarmProb_eq_one_sub_cdf q ν

/-- On the zero matrix $X = 0$, `gbpMatrixFeedbackPMF ν 0 s` is independent of the channel state
$s$. -/
theorem gbpMatrixFeedbackPMF_zero_eq {M q : ℕ} (ν : ℝ) (s s' : Fin M) :
    gbpMatrixFeedbackPMF ν (0 : Matrix (Fin M) (Fin q) ℂ) s =
      gbpMatrixFeedbackPMF ν (0 : Matrix (Fin M) (Fin q) ℂ) s' := by
  ext z
  simp [gbpMatrixFeedbackPMF_def, gbpChannelOutput_eq_row_add]

/-- **Gaussian-input received energy distribution (`line 702` note)**:
under $Y \sim \mathcal{CN}(\mathbf{0}, (1 + \eta)\mathbb{I}_q)$ ($\eta \ge 0$),
$2\|\underline{Y}\|^2$ follows the scaled central chi-squared law $(1 + \eta) \cdot \chi^2_{2q}$. -/
theorem map_two_mul_normSq_gaussianInput_eq (q : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (properComplexGaussianMeasure (0 : Fin q → ℂ) ((1 + η) • (1 : Matrix (Fin q) (Fin q) ℂ))).map
        (fun y ↦ 2 * ∑ k : Fin q, Complex.normSq (y k)) =
      (chiSquaredMeasure (2 * (q : ℝ))).map ((1 + η) * ·) := by
  have hc : 0 < 1 + η := by linarith
  have hbase := map_scaled_normSq_properComplexGaussianMeasure q (0 : Fin q → ℂ) hc
  simp only [Pi.zero_apply, Complex.normSq_zero, Finset.sum_const_zero, mul_zero] at hbase
  have hcent : noncentralChiSquaredMeasure (2 * (q : ℝ)) ⟨0, le_rfl⟩ =
      chiSquaredMeasure (2 * (q : ℝ)) :=
    noncentralChiSquaredMeasure_zero_noncentrality (2 * (q : ℝ))
  rw [hcent] at hbase
  have hcomp : (fun y : Fin q → ℂ ↦ 2 * ∑ k : Fin q, Complex.normSq (y k)) =
      (fun t : ℝ ↦ (1 + η) * t) ∘
        (fun y : Fin q → ℂ ↦ (2 / (1 + η)) * ∑ k : Fin q, Complex.normSq (y k)) := by
    funext y; simp only [Function.comp_apply]; field_simp [hc.ne']
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hbase]

/-- **Convolution derivation of Gaussian-input received energy (`line 702` note)**:
for independent zero-mean Gaussian signal $X_m \sim \mathcal{CN}(\mathbf{0}, \eta \mathbb{I}_q)$
and AWGN $N \sim \mathcal{CN}(\mathbf{0}, \mathbb{I}_q)$ ($\eta \ge 0$), the convolved output law
$\mathcal{CN}(\mathbf{0}, \eta \mathbb{I}_q) * \mathcal{CN}(\mathbf{0}, \mathbb{I}_q)$ pushes
$2\|\underline{Y}\|^2$ forward to the scaled central chi-squared law $(1 + \eta)\chi^2_{2q}$. -/
theorem map_two_mul_normSq_gaussianInput_conv_eq (q : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    ((properComplexGaussianMeasure (0 : Fin q → ℂ) (η • (1 : Matrix (Fin q) (Fin q) ℂ))) ∗
        properComplexGaussianMeasure (0 : Fin q → ℂ) (1 : Matrix (Fin q) (Fin q) ℂ)).map
        (fun y ↦ 2 * ∑ k : Fin q, Complex.normSq (y k)) =
      (chiSquaredMeasure (2 * (q : ℝ))).map ((1 + η) * ·) := by
  have hsmul : (η • (1 : Matrix (Fin q) (Fin q) ℂ)).PosSemidef := Matrix.PosSemidef.one.smul hη
  rw [properComplexGaussianMeasure_conv 0 0 hsmul Matrix.PosSemidef.one, zero_add,
    show η • (1 : Matrix (Fin q) (Fin q) ℂ) + 1 = (1 + η) • 1 by rw [add_smul, one_smul, add_comm]]
  exact map_two_mul_normSq_gaussianInput_eq q hη

/-- **Variance separation for Gaussian input vs. noncentral chi-squared (`line 702` note)**:
For all `q ≥ 1` and `σ² > 0` (`η = σ² / q`), the variance of the scaled central law
`(1 + σ²/q) · χ²_{2q}` strictly exceeds the variance of both `χ²_{2q}(σ²)` and `χ²_{2q}(2σ²)`. -/
theorem gaussianInput_chiSquared_variance_ne_noncentral {q : ℕ} (hq : 0 < q) {σsq : ℝ}
    (hσ : 0 < σsq) :
    let η := σsq / (q : ℝ)
    let lawScaled := (chiSquaredMeasure (2 * (q : ℝ))).map ((1 + η) * ·)
    variance id lawScaled ≠
        variance id (noncentralChiSquaredMeasure (2 * (q : ℝ)) ⟨σsq, hσ.le⟩) ∧
      variance id lawScaled ≠
        variance id (noncentralChiSquaredMeasure (2 * (q : ℝ)) ⟨2 * σsq, by linarith⟩) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hk : (0 : ℝ) ≤ 2 * (q : ℝ) := by positivity
  let _ := isProbabilityMeasure_chiSquaredMeasure hk
  let η : ℝ := σsq / (q : ℝ)
  let l₁ : ℝ≥0 := ⟨σsq, hσ.le⟩
  let l₂ : ℝ≥0 := ⟨2 * σsq, by linarith⟩
  have hscale : ((chiSquaredMeasure (2 * (q : ℝ))).map ((1 + η) * ·)) =
      (chiSquaredMeasure (2 * (q : ℝ))).map (fun x ↦ 0 + (1 + η) * x) := by
    congr 1; funext x; ring
  have hvar_scaled : variance id ((chiSquaredMeasure (2 * (q : ℝ))).map ((1 + η) * ·)) =
      (1 + η) ^ 2 * (4 * (q : ℝ)) := by
    rw [hscale, variance_id_map_affine, variance_id_chiSquaredMeasure hk]; ring
  have hvar1 : variance id (noncentralChiSquaredMeasure (2 * (q : ℝ)) l₁) =
      4 * (q : ℝ) + 4 * σsq := by
    rw [variance_id_noncentralChiSquaredMeasure hk l₁]
    change 2 * (2 * (q : ℝ) + 2 * σsq) = 4 * (q : ℝ) + 4 * σsq; ring
  have hvar2 : variance id (noncentralChiSquaredMeasure (2 * (q : ℝ)) l₂) =
      4 * (q : ℝ) + 8 * σsq := by
    rw [variance_id_noncentralChiSquaredMeasure hk l₂]
    change 2 * (2 * (q : ℝ) + 2 * (2 * σsq)) = 4 * (q : ℝ) + 8 * σsq; ring
  have hdiff : (1 + η) ^ 2 * (4 * (q : ℝ)) =
      4 * (q : ℝ) + 8 * σsq + 4 * σsq ^ 2 / (q : ℝ) := by
    dsimp [η]; field_simp [hq_pos.ne']; ring
  have hpos_q : 0 < 4 * σsq ^ 2 / (q : ℝ) := by positivity
  change variance id ((chiSquaredMeasure (2 * (q : ℝ))).map ((1 + η) * ·)) ≠
      variance id (noncentralChiSquaredMeasure (2 * (q : ℝ)) l₁) ∧
    variance id ((chiSquaredMeasure (2 * (q : ℝ))).map ((1 + η) * ·)) ≠
      variance id (noncentralChiSquaredMeasure (2 * (q : ℝ)) l₂)
  refine ⟨?_, ?_⟩ <;> [rw [hvar_scaled, hvar1, hdiff]; rw [hvar_scaled, hvar2, hdiff]] <;> linarith

/-- False-alarm tail bound at $q = 1, 2\nu = 6$: $0 < 1 - F_{\chi^2_2}(6) \le 1 / 20$. -/
theorem one_sub_cdf_chiSquaredMeasure_two_six_bounds :
    0 < 1 - cdf (chiSquaredMeasure 2) 6 ∧ 1 - cdf (chiSquaredMeasure 2) 6 ≤ 1 / 20 := by
  rw [chiSquaredMeasure_two, cdf_expMeasure_eq (by norm_num)]
  split_ifs with h0
  · rw [show -(1 / 2 * (6 : ℝ)) = -3 by norm_num, sub_sub_cancel]
    refine ⟨Real.exp_pos (-3), ?_⟩
    rw [Real.exp_neg]
    have hgt := Real.exp_one_gt_d9
    have h20 : (1 / 20 : ℝ)⁻¹ ≤ Real.exp 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have hpow : (2.718 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      linarith [show (1 / 20 : ℝ)⁻¹ < (2.718 : ℝ) ^ 3 by norm_num]
    exact (inv_le_comm₀ (Real.exp_pos 3) (by norm_num)).2 h20
  · exact absurd (by norm_num : (0 : ℝ) ≤ 6) h0

private lemma hasSum_ite_range_nat (w : ℕ → ℝ) (k : ℕ) :
    HasSum (fun n : ℕ ↦ if n ∈ Finset.range k then w n else 0) (∑ n ∈ Finset.range k, w n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfn : (fun n : ℕ ↦ if n ∈ Finset.range (k + 1) then w n else 0) =
        fun n : ℕ ↦ (if n ∈ Finset.range k then w n else 0) + (if n = k then w k else 0) := by
      ext n; by_cases hnk : n = k
      · subst hnk; simp
      · have hmem : n ∈ Finset.range (k + 1) ↔ n ∈ Finset.range k := by simp; omega
        by_cases hm : n ∈ Finset.range k <;> simp [hmem, hm, hnk]
    rw [hfn, Finset.sum_range_succ]; exact ih.add (hasSum_ite_eq k (w k))

/-- Noncentral chi-squared miss-detection bound at $q = 1, b = 32, 2\nu = 6$:
$0 < F_{\chi^2_2(32)}(6) \le 1 / 20$. -/
theorem cdf_noncentralChiSquaredMeasure_two_thirty_two_six_bounds :
    0 < cdf (noncentralChiSquaredMeasure 2 32) 6 ∧
      cdf (noncentralChiSquaredMeasure 2 32) 6 ≤ 1 / 20 := by
  have hsum := hasSum_cdf_noncentralChiSquaredMeasure (k := 2) (by norm_num) 32 6
  let w : ℕ → ℝ := fun n ↦ Real.exp (-(32 : ℝ) / 2) * ((32 : ℝ) / 2) ^ n / (n.factorial : ℝ)
  have hw_nn : ∀ n : ℕ, 0 ≤ w n := fun n ↦ by dsimp only [w]; positivity
  have hpos : 0 < cdf (noncentralChiSquaredMeasure 2 32) 6 := by
    have hnn : ∀ n : ℕ, 0 ≤ w n * cdf (chiSquaredMeasure (2 + 2 * (n : ℝ))) 6 := fun n ↦ by
      let _ := isProbabilityMeasure_chiSquaredMeasure (by positivity : (0 : ℝ) ≤ 2 + 2 * (n : ℝ))
      exact mul_nonneg (hw_nn n) (cdf_nonneg _ _)
    have hle0 := sum_le_hasSum ({0} : Finset ℕ) (fun n _ ↦ hnn n) hsum
    rw [Finset.sum_singleton] at hle0
    have hc2 : 0 < cdf (chiSquaredMeasure 2) 6 := by
      linarith [one_sub_cdf_chiSquaredMeasure_two_six_bounds.2]
    have hw0 : 0 < w 0 * cdf (chiSquaredMeasure (2 + 2 * ((0 : ℕ) : ℝ))) 6 := by
      rw [show (2 : ℝ) + 2 * ((0 : ℕ) : ℝ) = 2 by norm_num]
      exact mul_pos (by dsimp [w]; positivity) hc2
    exact hw0.trans_le hle0
  have hpois : HasSum w 1 := by
    have hexp : HasSum (fun n : ℕ ↦ ((32 : ℝ) / 2) ^ n / (n.factorial : ℝ))
        (Real.exp ((32 : ℝ) / 2)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp ((32 : ℝ) / 2)
    have hmul := hexp.mul_left (Real.exp (-(32 : ℝ) / 2))
    rwa [← Real.exp_add, show -(32 : ℝ) / 2 + 32 / 2 = 0 by ring, Real.exp_zero,
      show (fun n : ℕ ↦ Real.exp (-(32 : ℝ) / 2) * (((32 : ℝ) / 2) ^ n / (n.factorial : ℝ))) =
        w by ext n; dsimp [w]; ring] at hmul
  have hcdf14 : cdf (chiSquaredMeasure 14) 6 = 1 - (1553 / 80 : ℝ) * Real.exp (-3) := by
    rw [cdf_chiSquaredMeasure_eq (by norm_num), show (14 : ℝ) / 2 = ((7 : ℕ) : ℝ) by norm_num,
      regularizedGamma_natCast (by decide) (by positivity)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two]
    norm_num [Nat.factorial]; ring
  have hcdf_le : ∀ n : ℕ, 6 ≤ n →
      cdf (chiSquaredMeasure (2 + 2 * (n : ℝ))) 6 ≤ cdf (chiSquaredMeasure 14) 6 := fun n hn ↦ by
    have hn_r : (6 : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
    rw [← noncentralChiSquaredMeasure_zero_noncentrality (2 + 2 * (n : ℝ)),
      ← noncentralChiSquaredMeasure_zero_noncentrality 14]
    exact cdf_noncentralChiSquaredMeasure_le (by norm_num) (by linarith) le_rfl 6
  have hterm_le : ∀ n : ℕ,
      w n * cdf (chiSquaredMeasure (2 + 2 * (n : ℝ))) 6 ≤
        w n * cdf (chiSquaredMeasure 14) 6 + if n ∈ Finset.range 6 then w n else 0 := fun n ↦ by
    by_cases hn : n ∈ Finset.range 6
    · simp only [hn, ↓reduceIte]
      let _ := isProbabilityMeasure_chiSquaredMeasure (by positivity : (0 : ℝ) ≤ 2 + 2 * (n : ℝ))
      let _ := isProbabilityMeasure_chiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 14)
      nlinarith [hw_nn n, cdf_le_one (chiSquaredMeasure (2 + 2 * (n : ℝ))) 6,
        cdf_nonneg (chiSquaredMeasure 14) 6]
    · simp only [hn, ↓reduceIte, add_zero]
      exact mul_le_mul_of_nonneg_left (hcdf_le n (Nat.le_of_not_lt (Finset.mem_range.not.1 hn)))
        (hw_nn n)
  have hsum_rhs : HasSum
      (fun n : ℕ ↦ w n * cdf (chiSquaredMeasure 14) 6 + if n ∈ Finset.range 6 then w n else 0)
      (cdf (chiSquaredMeasure 14) 6 + ∑ n ∈ Finset.range 6, w n) := by
    have h1 := hpois.mul_right (cdf (chiSquaredMeasure 14) 6)
    rw [one_mul] at h1; exact h1.add (hasSum_ite_range_nat w 6)
  have hle_tot := hasSum_le hterm_le hsum hsum_rhs
  have hexp3_lt : Real.exp 3 < 2009 / 100 := by
    have hlt := Real.exp_one_lt_d9
    rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have hpow : Real.exp 1 ^ 3 < (2.7183 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.7183 : ℝ) ^ 3 < 2009 / 100 by norm_num]
  have hcdf14_lt : cdf (chiSquaredMeasure 14) 6 < 1 / 25 := by
    rw [hcdf14, Real.exp_neg]
    have hinv_gt : (2009 / 100 : ℝ)⁻¹ < (Real.exp 3)⁻¹ := inv_strictAnti₀ (Real.exp_pos 3) hexp3_lt
    linarith [mul_lt_mul_of_pos_left hinv_gt (by norm_num : (0 : ℝ) < 1553 / 80)]
  have htail_lt : (∑ n ∈ Finset.range 6, w n) < 1 / 100 := by
    have hsum6 : (∑ n ∈ Finset.range 6, w n) = (184447 / 15 : ℝ) * Real.exp (-16) := by
      simp only [w, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num [Nat.factorial]; ring
    rw [hsum6, Real.exp_neg]
    have hgt := Real.exp_one_gt_d9
    have hexp16_gt : (2000000 : ℝ) < Real.exp 16 := by
      rw [show (16 : ℝ) = (16 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have hpow : (5 / 2 : ℝ) ^ 16 < Real.exp 1 ^ 16 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      linarith [show (2000000 : ℝ) < (5 / 2 : ℝ) ^ 16 by norm_num]
    have hinv_lt : (Real.exp 16)⁻¹ < (2000000 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hexp16_gt
    linarith [mul_lt_mul_of_pos_left hinv_lt (by norm_num : (0 : ℝ) < 184447 / 15)]
  exact ⟨hpos, by linarith⟩

/-- **Concrete CDF discrepancy for Gaussian input (`line 702` note)**:
at $q = 1$ and energy evaluation point $6$ ($\nu = 3$ with $2\nu = 6$, satisfying $P_{\mathrm{FA}} <
1 / 2$ under both unscaled and $2\nu$-scaled conventions), the CDF of $\chi^2_2(32)$ is strictly
less than both the unscaled-power Gaussian-input CDF $(1 + 32)\chi^2_2$ ($\sigma_m^2 = 32$) and
the equal-mean $2\sigma_m^2$-repaired Gaussian-input CDF $(1 + 16)\chi^2_2$ ($\sigma_m^2 = 16$,
$2\sigma_m^2 = 32$). -/
theorem gaussianInput_chiSquared_cdf_ne_noncentral_witness :
    1 - cdf (chiSquaredMeasure 2) 6 < 1 / 2 ∧
      1 - cdf (chiSquaredMeasure 2) 3 < 1 / 2 ∧
      cdf (noncentralChiSquaredMeasure 2 32) 6 <
        cdf ((chiSquaredMeasure 2).map (33 * ·)) 6 ∧
      cdf (noncentralChiSquaredMeasure 2 32) 6 <
        cdf ((chiSquaredMeasure 2).map (17 * ·)) 6 := by
  let _ := isProbabilityMeasure_chiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 2)
  have hfa6 : 1 - cdf (chiSquaredMeasure 2) 6 < 1 / 2 := by
    linarith [one_sub_cdf_chiSquaredMeasure_two_six_bounds.2]
  have hfa3 : 1 - cdf (chiSquaredMeasure 2) 3 < 1 / 2 := by
    rw [chiSquaredMeasure_two, cdf_expMeasure_eq (by norm_num)]
    split_ifs with h0
    · rw [show -(1 / 2 * (3 : ℝ)) = -(3 / 2) by norm_num, sub_sub_cancel, Real.exp_neg]
      have hge := Real.add_one_le_exp (3 / 2 : ℝ)
      linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 2)
        (by linarith : (5 / 2 : ℝ) ≤ Real.exp (3 / 2))]
    · exact absurd (by norm_num : (0 : ℝ) ≤ 3) h0
  have hscaled_cdf : ∀ {c : ℝ}, 0 < c →
      cdf ((chiSquaredMeasure 2).map (c * ·)) 6 = 1 - Real.exp (-(3 / c)) := fun {c} hc ↦ by
    rw [cdf_eq_real, Measure.real_def, Measure.map_apply (by fun_prop) measurableSet_Iic,
      show ((c * ·) ⁻¹' Iic (6 : ℝ)) = Iic (6 / c) by
        ext x; simp only [mem_preimage, mem_Iic, le_div_iff₀' hc],
      ← Measure.real_def, ← cdf_eq_real, chiSquaredMeasure_two, cdf_expMeasure_eq (by norm_num)]
    split_ifs with h0
    · congr 2; ring
    · exact absurd (div_nonneg (by norm_num) hc.le) h0
  have h33 : (1 / 12 : ℝ) ≤ cdf ((chiSquaredMeasure 2).map (33 * ·)) 6 := by
    rw [hscaled_cdf (by norm_num), show (3 : ℝ) / 33 = 1 / 11 by norm_num, Real.exp_neg]
    have hge := Real.add_one_le_exp (1 / 11 : ℝ)
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 12 / 11)
      (by linarith : (12 / 11 : ℝ) ≤ Real.exp (1 / 11))]
  have h17 : (3 / 20 : ℝ) ≤ cdf ((chiSquaredMeasure 2).map (17 * ·)) 6 := by
    rw [hscaled_cdf (by norm_num), Real.exp_neg]
    have hge := Real.add_one_le_exp (3 / 17 : ℝ)
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 20 / 17)
      (by linarith : (20 / 17 : ℝ) ≤ Real.exp (3 / 17))]
  have hnc := cdf_noncentralChiSquaredMeasure_two_thirty_two_six_bounds.2
  exact ⟨hfa6, hfa3, by linarith, by linarith⟩

/-- **Concrete $2\nu$ vs. unscaled $\nu$ false-alarm discrepancy (`\label{eq:PFA}` note)**:
at $q = 1$ and $\nu = 3$ (where both the physical false-alarm probability $e^{-3}$ and the unscaled
expression $1 - F_{\chi^2_2}(3) = e^{-3/2}$ lie strictly below $1/2$), the true AWGN false-alarm
probability strictly differs from $1 - F_{\chi^2_2}(\nu)$. -/
theorem falseAlarmProb_ne_unscaled_chiSquared_cdf :
    let μ₀ := properComplexGaussianMeasure (0 : Fin 1 → ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)
    μ₀.real {n | energyThresholdFeedback 3 n = true} < 1 / 2 ∧
      1 - cdf (chiSquaredMeasure 2) 3 < 1 / 2 ∧
      μ₀.real {n | energyThresholdFeedback 3 n = true} ≠ 1 - cdf (chiSquaredMeasure 2) 3 := by
  have hphys := falseAlarmProb_eq_one_sub_cdf 1 3
  rw [show (2 : ℝ) * (1 : ℕ) = 2 by norm_num, show (2 : ℝ) * 3 = 6 by norm_num] at hphys
  have h6 : 1 - cdf (chiSquaredMeasure 2) 6 = Real.exp (-3) := by
    rw [chiSquaredMeasure_two, cdf_expMeasure_eq (by norm_num)]
    split_ifs with h0
    · rw [show -(1 / 2 * (6 : ℝ)) = -3 by norm_num, sub_sub_cancel]
    · exact absurd (by norm_num : (0 : ℝ) ≤ 6) h0
  have h3 : 1 - cdf (chiSquaredMeasure 2) 3 = Real.exp (-(3 / 2)) := by
    rw [chiSquaredMeasure_two, cdf_expMeasure_eq (by norm_num)]
    split_ifs with h0
    · rw [show -(1 / 2 * (3 : ℝ)) = -(3 / 2) by norm_num, sub_sub_cancel]
    · exact absurd (by norm_num : (0 : ℝ) ≤ 3) h0
  have hw := gaussianInput_chiSquared_cdf_ne_noncentral_witness
  have hlt : Real.exp (-3) < Real.exp (-(3 / 2)) := Real.exp_strictMono (by norm_num)
  exact ⟨hphys.trans_lt hw.1, hw.2.1, by rw [hphys, h6, h3]; exact hlt.ne⟩

end GaussianChiSquared

end Papers.arxiv_2508_20997

end
