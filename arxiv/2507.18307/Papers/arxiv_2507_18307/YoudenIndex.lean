module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Krukowski, "ROC curves for LDA
   classifiers", arXiv:2507.18307, https://arxiv.org/abs/2507.18307. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2507_18307.ClassifierAndHalfspace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Optimal Youden Threshold and Two-Feature Bivariate LDA Benchmark

This module formalizes Youden's $J$-index, its derivative analysis and unique global maximization
at $\theta_{\mathrm{Youden}} = 0$ for linear discriminant analysis (LDA) classifiers, the
corresponding optimal false positive and true positive rates and maximal Youden index, and an
explicit correlated two-feature bivariate normal LDA benchmark from Mateusz Krukowski, *ROC curves
for LDA classifiers* (`arXiv:2507.18307`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_18307.youdenJ` and `Papers.arxiv_2507_18307.youdenArgmax`: Youden's
  $J$-index $J(\theta) = \mathrm{TPR}(\theta) - \mathrm{FPR}(\theta)$ and the set of maximizing
  thresholds $\arg\max_{\theta \in \Theta} J(\theta)$.
* `Papers.arxiv_2507_18307.inner_ldaAlpha_midpoint_add_ldaBeta`: midpoint algebraic identity
  $\langle \alpha, \frac{1}{2}(\mu_0 + \mu_1) \rangle + \beta = 0$ locating the decision boundary
  at threshold $\theta = 0$.
* `Papers.arxiv_2507_18307.hasDerivAt_youdenJ_ldaLaw`,
  `Papers.arxiv_2507_18307.deriv_youdenJ_ldaLaw_pos_of_neg`,
  `Papers.arxiv_2507_18307.deriv_youdenJ_ldaLaw_zero`,
  `Papers.arxiv_2507_18307.deriv_youdenJ_ldaLaw_neg_of_pos`, and
  `Papers.arxiv_2507_18307.deriv_youdenJ_ldaLaw_eq_zero_iff`: closed-form derivative of $J$ with
  respect to $\theta$ and its strict sign change across $\theta = 0$.
* `Papers.arxiv_2507_18307.strictMonoOn_youdenJ_ldaLaw_Iic` and
  `Papers.arxiv_2507_18307.strictAntiOn_youdenJ_ldaLaw_Ici`: strict increase of $J$ on
  $(-\infty, 0]$ and strict decrease of $J$ on $[0, \infty)$.
* `Papers.arxiv_2507_18307.youdenArgmax_ldaLaw_eq_singleton_zero`,
  `Papers.arxiv_2507_18307.fpr_ldaLaw_zero`, `Papers.arxiv_2507_18307.tpr_ldaLaw_zero`,
  `Papers.arxiv_2507_18307.youdenJ_ldaLaw_zero`, and
  `Papers.arxiv_2507_18307.youden_optimal_threshold_and_rates_ldaLaw`: unique optimality of
  $\theta_{\mathrm{Youden}} = 0$, closed-form expressions for $\mathrm{FPR}(0)$, $\mathrm{TPR}(0)$,
  and $J(0)$, and strict positivity $J(0) > 0$.
* `Papers.arxiv_2507_18307.bivCov`, `Papers.arxiv_2507_18307.bivEigenvectorMatrix`,
  `Papers.arxiv_2507_18307.bivEigenvalueDiag`, `Papers.arxiv_2507_18307.bivMeanNeg`,
  `Papers.arxiv_2507_18307.bivMeanPos`, and
  `Papers.arxiv_2507_18307.bivariate_lda_benchmark_nonvacuous`: concrete correlated two-feature
  (`Fin 2`) Gaussian LDA model with unbalanced priors witnessing joint intended-domain
  satisfiability of all hypotheses and closed-form Youden quantities.

## Source correspondence

* Section 2, Youden's $J$-index $J(\theta) := \mathrm{TPR}(\theta) - \mathrm{FPR}(\theta)$ and
  Youden threshold $\theta_{\mathrm{Youden}} := \arg\max_{\theta \in \Theta} (\mathrm{TPR}(\theta)
  - \mathrm{FPR}(\theta))$ (lines 302–306): `youdenJ`, `youdenJ_mem_Icc`, `youdenArgmax`.
* Section 2, Theorem 5 and proof (lines 308–341): `youdenJ_ldaLaw_eq`,
  `inner_ldaAlpha_midpoint_add_ldaBeta`, `hasDerivAt_youdenJ_ldaLaw`,
  `deriv_youdenJ_ldaLaw_eq_exp_factor`, `deriv_youdenJ_ldaLaw_eq_zero_iff`,
  `strictMonoOn_youdenJ_ldaLaw_Iic`, `strictAntiOn_youdenJ_ldaLaw_Ici`,
  `youdenJ_ldaLaw_lt_zero_of_ne`, `isMaxOn_youdenJ_ldaLaw_zero`, `isMaxOn_youdenJ_ldaLaw_iff`,
  `youdenArgmax_ldaLaw_eq_singleton_zero`, `existsUnique_isMaxOn_youdenJ_ldaLaw`,
  `isGreatest_range_youdenJ_ldaLaw`, `fpr_ldaLaw_zero`, `tpr_ldaLaw_zero`, `youdenJ_ldaLaw_zero`,
  `youdenJ_ldaLaw_zero_pos`, `youden_optimal_threshold_and_rates_ldaLaw` (retaining the exact
  Gaussian density normalization $(2\pi)^{-1/2}$ in `gaussianPDFReal 0 1`, whereas an intermediate
  proof display on line 326 writes $(2\pi)^{-1}$ without affecting the critical-point equation).
* Section 3, two-feature multivariate normal LDA workflow (lines 344–421): `bivCov`,
  `bivEigenvectorMatrix`, `bivEigenvalueDiag`, `bivMeanNeg`, `bivMeanPos`,
  `bivariate_lda_benchmark_nonvacuous` (Section 3 illustrates the two-feature formulas empirically
  via an external `scikit-learn` breast cancer script; here we instantiate the exact analytical
  two-feature pipeline on a concrete correlated positive-definite `Fin 2` Gaussian mixture).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix

namespace Papers.arxiv_2507_18307

/-! ### Youden's J-index and maximizing threshold set -/

/-- Youden's $J$-index $J(\theta) = \mathrm{TPR}(\theta) - \mathrm{FPR}(\theta)$ of a score
function $f$ at threshold $\theta$ under joint feature-label law $P$. -/
def youdenJ {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n) × Fin 2))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) : ℝ :=
  tpr P f θ - fpr P f θ

/-- Defining formula for `youdenJ`. -/
theorem youdenJ_def {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n) × Fin 2))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) :
    youdenJ P f θ = tpr P f θ - fpr P f θ := by
  rfl

/-- Youden's $J$-index is bounded below by $-1$. -/
theorem neg_one_le_youdenJ {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n) × Fin 2))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) :
    -1 ≤ youdenJ P f θ := by
  rw [youdenJ_def]
  linarith [tpr_nonneg P f θ, fpr_le_one P f θ]

/-- Youden's $J$-index is bounded above by $1$. -/
theorem youdenJ_le_one {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n) × Fin 2))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) :
    youdenJ P f θ ≤ 1 := by
  rw [youdenJ_def]
  linarith [tpr_le_one P f θ, fpr_nonneg P f θ]

/-- Youden's $J$-index always lies in $[-1, 1]$. -/
theorem youdenJ_mem_Icc {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n) × Fin 2))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) :
    youdenJ P f θ ∈ Set.Icc (-1) 1 :=
  ⟨neg_one_le_youdenJ P f θ, youdenJ_le_one P f θ⟩

/-- Set of Youden-optimal thresholds $\arg\max_{\theta \in \Theta} (\mathrm{TPR}(\theta) -
\mathrm{FPR}(\theta))$ over a threshold domain $\Theta \subseteq \mathbb{R}$. -/
def youdenArgmax {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n) × Fin 2))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (Θ : Set ℝ) : Set ℝ :=
  {θ ∈ Θ | IsMaxOn (youdenJ P f) Θ θ}

/-- Defining formula for `youdenArgmax`. -/
theorem youdenArgmax_def {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n) × Fin 2))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (Θ : Set ℝ) :
    youdenArgmax P f Θ = {θ ∈ Θ | IsMaxOn (youdenJ P f) Θ θ} := by
  rfl

/-- Membership characterization for `youdenArgmax`. -/
@[simp, grind =]
theorem mem_youdenArgmax_iff {n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin n) × Fin 2))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (Θ : Set ℝ) (θ : ℝ) :
    θ ∈ youdenArgmax P f Θ ↔ θ ∈ Θ ∧ IsMaxOn (youdenJ P f) Θ θ := by
  rfl

/-! ### Closed-form Youden index, midpoint identity, and derivative analysis for LDA -/

/-- Closed-form expression for Youden's $J$-index $J(\theta)$ under the LDA Gaussian mixture law
in terms of the standard normal cumulative distribution function $\Phi$. -/
theorem youdenJ_ldaLaw_eq {n : ℕ} {p₀ p₁ : ℝ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef)
    (hspec : IsSpectralDecomp S Q Λ) (hμ : μ₁ ≠ μ₀) (θ : ℝ) :
    youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) θ =
      cdf (gaussianReal 0 1)
        (-(⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S - θ) /
          ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) -
      cdf (gaussianReal 0 1)
        (-(⟪ldaAlpha μ₀ μ₁ S, μ₁⟫ + ldaBeta μ₀ μ₁ S - θ) /
          ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) := by
  rw [youdenJ_def, tpr_ldaLaw hp₁ hS hspec hμ θ, fpr_ldaLaw hp₀ hS hspec hμ θ]
  ring

/-- Midpoint identity $\langle \alpha, \frac{1}{2}(\mu_0 + \mu_1) \rangle + \beta = 0$: the LDA
affine score vanishes at the midpoint between the two class means. -/
theorem inner_ldaAlpha_midpoint_add_ldaBeta {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (μ₀ μ₁ : EuclideanSpace ℝ (Fin n)) :
    ⟪ldaAlpha μ₀ μ₁ S, (1 / 2 : ℝ) • (μ₀ + μ₁)⟫ + ldaBeta μ₀ μ₁ S = 0 := by
  have h₀ := inner_ldaAlpha_left_add_ldaBeta μ₀ μ₁ hS
  have h₁ := inner_ldaAlpha_right_add_ldaBeta μ₀ μ₁ hS
  rw [inner_smul_right, inner_add_right]
  linarith

/-- Standardized negative-class projection identity
$(\langle \alpha, \mu_0 \rangle + \beta) / \|\sqrt{\Lambda} Q^T \alpha\| =
-\frac{1}{2} \|\sqrt{\Lambda} Q^T \alpha\|$. -/
private theorem div_norm_inner_ldaAlpha_left {n : ℕ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) :
    (⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S) /
        ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ =
      -(‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ / 2) := by
  have hpos : 0 < ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ :=
    norm_sqrt_ldaAlpha_pos hS hspec hμ
  rw [inner_ldaAlpha_left_add_ldaBeta μ₀ μ₁ hS, inner_ldaAlpha_sub_eq_norm_sq hS hspec μ₀ μ₁]
  field_simp [hpos.ne']

/-- Standardized positive-class projection identity
$(\langle \alpha, \mu_1 \rangle + \beta) / \|\sqrt{\Lambda} Q^T \alpha\| =
\frac{1}{2} \|\sqrt{\Lambda} Q^T \alpha\|$. -/
private theorem div_norm_inner_ldaAlpha_right {n : ℕ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) :
    (⟪ldaAlpha μ₀ μ₁ S, μ₁⟫ + ldaBeta μ₀ μ₁ S) /
        ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ =
      ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ / 2 := by
  have hpos : 0 < ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ :=
    norm_sqrt_ldaAlpha_pos hS hspec hμ
  rw [inner_ldaAlpha_right_add_ldaBeta μ₀ μ₁ hS, inner_ldaAlpha_sub_eq_norm_sq hS hspec μ₀ μ₁]
  field_simp [hpos.ne']

/-- Derivative of Youden's $J$-index $J(\theta)$ with respect to the threshold $\theta$ under the
LDA model, expressed in terms of the standard normal density $\phi$. -/
theorem hasDerivAt_youdenJ_ldaLaw {n : ℕ} {p₀ p₁ : ℝ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef)
    (hspec : IsSpectralDecomp S Q Λ) (hμ : μ₁ ≠ μ₀) (θ : ℝ) :
    HasDerivAt (youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S))
      ((gaussianPDFReal 0 1
          (θ / ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ -
            (⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S) /
              ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) -
        gaussianPDFReal 0 1
          (θ / ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ -
            (⟪ldaAlpha μ₀ μ₁ S, μ₁⟫ + ldaBeta μ₀ μ₁ S) /
              ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖)) /
        ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) θ := by
  set g : ℝ := ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖
  set c₀ : ℝ := ⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S
  set c₁ : ℝ := ⟪ldaAlpha μ₀ μ₁ S, μ₁⟫ + ldaBeta μ₀ μ₁ S
  have hu₀ : HasDerivAt (fun t : ℝ ↦ t / g - c₀ / g) (1 / g) θ := by
    simpa using ((hasDerivAt_id θ).div_const g).sub_const (c₀ / g)
  have hu₁ : HasDerivAt (fun t : ℝ ↦ t / g - c₁ / g) (1 / g) θ := by
    simpa using ((hasDerivAt_id θ).div_const g).sub_const (c₁ / g)
  have hd₀ : HasDerivAt (fun t : ℝ ↦ cdf (gaussianReal 0 1) (t / g - c₀ / g))
      (gaussianPDFReal 0 1 (θ / g - c₀ / g) * (1 / g)) θ :=
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (θ / g - c₀ / g)).comp θ hu₀
  have hd₁ : HasDerivAt (fun t : ℝ ↦ cdf (gaussianReal 0 1) (t / g - c₁ / g))
      (gaussianPDFReal 0 1 (θ / g - c₁ / g) * (1 / g)) θ :=
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (θ / g - c₁ / g)).comp θ hu₁
  have hsub := hd₀.sub hd₁
  have hderiv_eq :
      gaussianPDFReal 0 1 (θ / g - c₀ / g) * (1 / g) -
          gaussianPDFReal 0 1 (θ / g - c₁ / g) * (1 / g) =
        (gaussianPDFReal 0 1 (θ / g - c₀ / g) - gaussianPDFReal 0 1 (θ / g - c₁ / g)) / g := by
    ring
  rw [hderiv_eq] at hsub
  refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  change youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) t =
    cdf (gaussianReal 0 1) (t / g - c₀ / g) - cdf (gaussianReal 0 1) (t / g - c₁ / g)
  rw [youdenJ_ldaLaw_eq hp₀ hp₁ hS hspec hμ t]
  have harg₀ : -(c₀ - t) / g = t / g - c₀ / g := by ring
  have harg₁ : -(c₁ - t) / g = t / g - c₁ / g := by ring
  rw [harg₀, harg₁]

/-- Exponential factorization of the derivative of Youden's $J$-index:
$\frac{d}{d\theta} J(\theta) = \frac{\phi(\theta / \|\gamma\| - \delta_0)}{\|\gamma\|}
(1 - e^\theta)$, where $\gamma = \sqrt{\Lambda} Q^T \alpha$ and
$\delta_0 = (\langle \alpha, \mu_0 \rangle + \beta) / \|\gamma\|$. -/
theorem deriv_youdenJ_ldaLaw_eq_exp_factor {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) (θ : ℝ) :
    deriv (youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S)) θ =
      gaussianPDFReal 0 1
        (θ / ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ -
          (⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S) /
            ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) /
        ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ *
        (1 - Real.exp θ) := by
  set g : ℝ := ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖
  have hg : 0 < g := norm_sqrt_ldaAlpha_pos hS hspec hμ
  rw [(hasDerivAt_youdenJ_ldaLaw hp₀ hp₁ hS hspec hμ θ).deriv]
  have h₀ : (⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S) / g = -(g / 2) :=
    div_norm_inner_ldaAlpha_left hS hspec hμ
  have h₁ : (⟪ldaAlpha μ₀ μ₁ S, μ₁⟫ + ldaBeta μ₀ μ₁ S) / g = g / 2 :=
    div_norm_inner_ldaAlpha_right hS hspec hμ
  have hpdf₀ := congrFun (gaussianPDFReal_def 0 1)
    (θ / g - (⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S) / g)
  have hpdf₁ := congrFun (gaussianPDFReal_def 0 1)
    (θ / g - (⟪ldaAlpha μ₀ μ₁ S, μ₁⟫ + ldaBeta μ₀ μ₁ S) / g)
  have hexp : -(θ / g - g / 2) ^ 2 / (2 * (1 : ℝ)) =
      -(θ / g - -(g / 2)) ^ 2 / (2 * (1 : ℝ)) + θ := by
    field_simp [hg.ne']
    ring
  rw [hpdf₀, hpdf₁]
  simp only [NNReal.coe_one, sub_zero]
  rw [h₀, h₁, hexp, Real.exp_add]
  ring

/-- For negative thresholds $\theta < 0$, the derivative of Youden's $J$-index under the LDA model
is strictly positive. -/
theorem deriv_youdenJ_ldaLaw_pos_of_neg {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) {θ : ℝ} (hθ : θ < 0) :
    0 < deriv (youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S)) θ := by
  rw [deriv_youdenJ_ldaLaw_eq_exp_factor hp₀ hp₁ hS hspec hμ θ]
  have hpdf : 0 < gaussianPDFReal 0 1
      (θ / ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ -
        (⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S) /
          ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) :=
    gaussianPDFReal_pos 0 1 _ one_ne_zero
  have hg : 0 < ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ :=
    norm_sqrt_ldaAlpha_pos hS hspec hμ
  have hexp : 0 < 1 - Real.exp θ := sub_pos.mpr (Real.exp_lt_one_iff.mpr hθ)
  exact mul_pos (div_pos hpdf hg) hexp

/-- At threshold $\theta = 0$, the derivative of Youden's $J$-index under the LDA model vanishes. -/
theorem deriv_youdenJ_ldaLaw_zero {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) :
    deriv (youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S)) 0 = 0 := by
  rw [deriv_youdenJ_ldaLaw_eq_exp_factor hp₀ hp₁ hS hspec hμ 0, Real.exp_zero, sub_self, mul_zero]

/-- For positive thresholds $\theta > 0$, the derivative of Youden's $J$-index under the LDA model
is strictly negative. -/
theorem deriv_youdenJ_ldaLaw_neg_of_pos {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) {θ : ℝ} (hθ : 0 < θ) :
    deriv (youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S)) θ < 0 := by
  rw [deriv_youdenJ_ldaLaw_eq_exp_factor hp₀ hp₁ hS hspec hμ θ]
  have hpdf : 0 < gaussianPDFReal 0 1
      (θ / ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ -
        (⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S) /
          ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) :=
    gaussianPDFReal_pos 0 1 _ one_ne_zero
  have hg : 0 < ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ :=
    norm_sqrt_ldaAlpha_pos hS hspec hμ
  have hexp : 1 - Real.exp θ < 0 := sub_neg.mpr (Real.one_lt_exp_iff.mpr hθ)
  exact mul_neg_of_pos_of_neg (div_pos hpdf hg) hexp

/-- The derivative of Youden's $J$-index under the LDA model vanishes if and only if $\theta = 0$.
-/
theorem deriv_youdenJ_ldaLaw_eq_zero_iff {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) {θ : ℝ} :
    deriv (youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S)) θ = 0 ↔ θ = 0 := by
  constructor
  · intro h0
    rcases lt_trichotomy θ 0 with hlt | rfl | hgt
    · exact absurd h0 (deriv_youdenJ_ldaLaw_pos_of_neg hp₀ hp₁ hS hspec hμ hlt).ne'
    · rfl
    · exact absurd h0 (deriv_youdenJ_ldaLaw_neg_of_pos hp₀ hp₁ hS hspec hμ hgt).ne
  · rintro rfl
    exact deriv_youdenJ_ldaLaw_zero hp₀ hp₁ hS hspec hμ

/-- Youden's $J$-index is strictly increasing on $(-\infty, 0]$ under the LDA model. -/
theorem strictMonoOn_youdenJ_ldaLaw_Iic {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) :
    StrictMonoOn (youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S)) (Set.Iic 0) := by
  have hdiff : Differentiable ℝ (youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S)) :=
    fun θ ↦ (hasDerivAt_youdenJ_ldaLaw hp₀ hp₁ hS hspec hμ θ).differentiableAt
  refine strictMonoOn_of_deriv_pos (convex_Iic 0) hdiff.continuous.continuousOn fun θ hθ ↦ ?_
  rw [interior_Iic] at hθ
  exact deriv_youdenJ_ldaLaw_pos_of_neg hp₀ hp₁ hS hspec hμ hθ

/-- Youden's $J$-index is strictly decreasing on $[0, \infty)$ under the LDA model. -/
theorem strictAntiOn_youdenJ_ldaLaw_Ici {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) :
    StrictAntiOn (youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S)) (Set.Ici 0) := by
  have hdiff : Differentiable ℝ (youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S)) :=
    fun θ ↦ (hasDerivAt_youdenJ_ldaLaw hp₀ hp₁ hS hspec hμ θ).differentiableAt
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hdiff.continuous.continuousOn fun θ hθ ↦ ?_
  rw [interior_Ici] at hθ
  exact deriv_youdenJ_ldaLaw_neg_of_pos hp₀ hp₁ hS hspec hμ hθ

/-! ### Optimal Youden threshold $\theta_{\mathrm{Youden}} = 0$, rates at zero, and maximal index -/

/-- For every nonzero threshold $\theta \neq 0$, Youden's $J$-index under the LDA model is strictly
smaller than its value at $\theta = 0$. -/
theorem youdenJ_ldaLaw_lt_zero_of_ne {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) {θ : ℝ} (hθ : θ ≠ 0) :
    youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) θ <
      youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) 0 := by
  rcases lt_or_gt_of_ne hθ with hneg | hpos
  · exact strictMonoOn_youdenJ_ldaLaw_Iic hp₀ hp₁ hS hspec hμ hneg.le le_rfl hneg
  · exact strictAntiOn_youdenJ_ldaLaw_Ici hp₀ hp₁ hS hspec hμ le_rfl hpos.le hpos

/-- Threshold $\theta = 0$ maximizes Youden's $J$-index over `ldaThresholdSpace`. -/
theorem isMaxOn_youdenJ_ldaLaw_zero {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) :
    IsMaxOn (youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S)) ldaThresholdSpace 0 := by
  intro θ _
  by_cases hθ : θ = 0
  · subst hθ
    exact le_rfl
  · exact (youdenJ_ldaLaw_lt_zero_of_ne hp₀ hp₁ hS hspec hμ hθ).le

/-- A threshold $\theta$ maximizes Youden's $J$-index over `ldaThresholdSpace` if and only if
$\theta = 0$. -/
theorem isMaxOn_youdenJ_ldaLaw_iff {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) {θ : ℝ} :
    IsMaxOn (youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S)) ldaThresholdSpace θ ↔ θ = 0 := by
  constructor
  · intro hmax
    by_contra hne
    exact (youdenJ_ldaLaw_lt_zero_of_ne hp₀ hp₁ hS hspec hμ hne).not_ge
      (hmax (mem_ldaThresholdSpace 0))
  · rintro rfl
    exact isMaxOn_youdenJ_ldaLaw_zero hp₀ hp₁ hS hspec hμ

/-- The Youden argmax set over `ldaThresholdSpace` is the singleton $\{0\}$. -/
theorem youdenArgmax_ldaLaw_eq_singleton_zero {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) :
    youdenArgmax (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) ldaThresholdSpace = {0} := by
  ext θ
  simp [isMaxOn_youdenJ_ldaLaw_iff hp₀ hp₁ hS hspec hμ]

/-- Existence and uniqueness of the threshold maximizing Youden's $J$-index over
`ldaThresholdSpace`. -/
theorem existsUnique_isMaxOn_youdenJ_ldaLaw {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) :
    ∃! θ : ℝ, IsMaxOn (youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S)) ldaThresholdSpace θ := by
  refine ⟨0, isMaxOn_youdenJ_ldaLaw_zero hp₀ hp₁ hS hspec hμ, fun θ hθ ↦ ?_⟩
  exact (isMaxOn_youdenJ_ldaLaw_iff hp₀ hp₁ hS hspec hμ).mp hθ

/-- The value $J(0)$ is the greatest element of the range of Youden's $J$-index under the LDA
model. -/
theorem isGreatest_range_youdenJ_ldaLaw {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) :
    IsGreatest (Set.range (youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S)))
      (youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) 0) := by
  refine ⟨⟨0, rfl⟩, ?_⟩
  rintro _ ⟨θ, rfl⟩
  exact isMaxOn_youdenJ_ldaLaw_zero hp₀ hp₁ hS hspec hμ (mem_ldaThresholdSpace θ)

/-- False positive rate $\mathrm{FPR}(0)$ at the Youden-optimal threshold $\theta = 0$ under the
LDA model. -/
theorem fpr_ldaLaw_zero {n : ℕ} {p₀ p₁ : ℝ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hp₀ : 0 < p₀) (hS : S.PosDef)
    (hspec : IsSpectralDecomp S Q Λ) (hμ : μ₁ ≠ μ₀) :
    fpr (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) 0 =
      1 - cdf (gaussianReal 0 1)
        (-(⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S) /
          ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) := by
  simpa using fpr_ldaLaw (p₁ := p₁) hp₀ hS hspec hμ 0

/-- True positive rate $\mathrm{TPR}(0)$ at the Youden-optimal threshold $\theta = 0$ under the
LDA model. -/
theorem tpr_ldaLaw_zero {n : ℕ} {p₀ p₁ : ℝ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hp₁ : 0 < p₁) (hS : S.PosDef)
    (hspec : IsSpectralDecomp S Q Λ) (hμ : μ₁ ≠ μ₀) :
    tpr (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) 0 =
      1 - cdf (gaussianReal 0 1)
        (-(⟪ldaAlpha μ₀ μ₁ S, μ₁⟫ + ldaBeta μ₀ μ₁ S) /
          ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) := by
  simpa using tpr_ldaLaw (p₀ := p₀) hp₁ hS hspec hμ 0

/-- Maximal value $J(0)$ of Youden's $J$-index at the optimal threshold $\theta = 0$ under the LDA
model. -/
theorem youdenJ_ldaLaw_zero {n : ℕ} {p₀ p₁ : ℝ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef)
    (hspec : IsSpectralDecomp S Q Λ) (hμ : μ₁ ≠ μ₀) :
    youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) 0 =
      cdf (gaussianReal 0 1)
        (-(⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S) /
          ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) -
      cdf (gaussianReal 0 1)
        (-(⟪ldaAlpha μ₀ μ₁ S, μ₁⟫ + ldaBeta μ₀ μ₁ S) /
          ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) := by
  simpa using youdenJ_ldaLaw_eq hp₀ hp₁ hS hspec hμ 0

/-- Symmetric representation $J(0) = 2 \Phi(\frac{1}{2} \|\sqrt{\Lambda} Q^T \alpha\|) - 1$ of the
maximal Youden $J$-index in terms of the Mahalanobis separation norm. -/
theorem youdenJ_ldaLaw_zero_eq_two_mul_cdf_sub_one {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) :
    youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) 0 =
      2 * cdf (gaussianReal 0 1)
        (‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ / 2) - 1 := by
  rw [youdenJ_ldaLaw_zero hp₀ hp₁ hS hspec hμ, neg_div, neg_div,
    div_norm_inner_ldaAlpha_left hS hspec hμ, div_norm_inner_ldaAlpha_right hS hspec hμ,
    neg_neg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

/-- The maximal Youden $J$-index $J(0)$ under the LDA model with distinct class means is strictly
positive. -/
theorem youdenJ_ldaLaw_zero_pos {n : ℕ} {p₀ p₁ : ℝ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef)
    (hspec : IsSpectralDecomp S Q Λ) (hμ : μ₁ ≠ μ₀) :
    0 < youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) 0 := by
  have hg : 0 < ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ :=
    norm_sqrt_ldaAlpha_pos hS hspec hμ
  rw [youdenJ_ldaLaw_zero hp₀ hp₁ hS hspec hμ, neg_div, neg_div,
    div_norm_inner_ldaAlpha_left hS hspec hμ, div_norm_inner_ldaAlpha_right hS hspec hμ, neg_neg]
  exact sub_pos.mpr
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith))

/-- Complete characterization of the Youden-optimal threshold $\theta_{\mathrm{Youden}} = 0$, the
corresponding rates $\mathrm{FPR}(0)$ and $\mathrm{TPR}(0)$, and the maximal Youden index $J(0)$
for the LDA classifier. -/
theorem youden_optimal_threshold_and_rates_ldaLaw {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef)
    (hspec : IsSpectralDecomp S Q Λ) (hμ : μ₁ ≠ μ₀) :
    youdenArgmax (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) ldaThresholdSpace = {0} ∧
      fpr (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) 0 =
        1 - cdf (gaussianReal 0 1)
          (-(⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S) /
            ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) ∧
      tpr (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) 0 =
        1 - cdf (gaussianReal 0 1)
          (-(⟪ldaAlpha μ₀ μ₁ S, μ₁⟫ + ldaBeta μ₀ μ₁ S) /
            ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) ∧
      youdenJ (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) 0 =
        cdf (gaussianReal 0 1)
          (-(⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S) /
            ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) -
        cdf (gaussianReal 0 1)
          (-(⟪ldaAlpha μ₀ μ₁ S, μ₁⟫ + ldaBeta μ₀ μ₁ S) /
            ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) :=
  ⟨youdenArgmax_ldaLaw_eq_singleton_zero hp₀ hp₁ hS hspec hμ,
    fpr_ldaLaw_zero hp₀ hS hspec hμ,
    tpr_ldaLaw_zero hp₁ hS hspec hμ,
    youdenJ_ldaLaw_zero hp₀ hp₁ hS hspec hμ⟩

/-! ### Concrete correlated two-feature (`Fin 2`) bivariate normal LDA benchmark -/

/-- Correlated two-feature covariance matrix $\begin{pmatrix} 5 & 3 \\ 3 & 5 \end{pmatrix}$ with
eigenvalues $8$ and $2$ and determinant $16$. -/
def bivCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 5 else 3

/-- Defining formula for `bivCov`. -/
theorem bivCov_def :
    bivCov = Matrix.of fun i j ↦ if i = j then 5 else 3 := by
  rfl

/-- Entrywise evaluation of `bivCov`. -/
@[simp, grind =]
theorem bivCov_apply (i j : Fin 2) :
    bivCov i j = if i = j then 5 else 3 := by
  rfl

/-- Orthogonal eigenvector matrix $\frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$
diagonalizing `bivCov`. -/
def bivEigenvectorMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -(1 / √2) else 1 / √2

/-- Defining formula for `bivEigenvectorMatrix`. -/
theorem bivEigenvectorMatrix_def :
    bivEigenvectorMatrix = Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -(1 / √2) else 1 / √2 := by
  rfl

/-- Entrywise evaluation of `bivEigenvectorMatrix`. -/
@[simp, grind =]
theorem bivEigenvectorMatrix_apply (i j : Fin 2) :
    bivEigenvectorMatrix i j = if i = 1 ∧ j = 1 then -(1 / √2) else 1 / √2 := by
  rfl

/-- Diagonal eigenvalue matrix $\mathrm{diag}(8, 2)$ of `bivCov`. -/
def bivEigenvalueDiag : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![8, 2]

/-- Defining formula for `bivEigenvalueDiag`. -/
theorem bivEigenvalueDiag_def :
    bivEigenvalueDiag = Matrix.diagonal ![8, 2] := by
  rfl

/-- Negative-class mean vector $\mu_0 = (1, 2)^T \in \mathbb{R}^2$. -/
def bivMeanNeg : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 2]

/-- Defining formula for `bivMeanNeg`. -/
theorem bivMeanNeg_def :
    bivMeanNeg = WithLp.toLp 2 ![1, 2] := by
  rfl

/-- Positive-class mean vector $\mu_1 = (5, 2)^T \in \mathbb{R}^2$. -/
def bivMeanPos : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![5, 2]

/-- Defining formula for `bivMeanPos`. -/
theorem bivMeanPos_def :
    bivMeanPos = WithLp.toLp 2 ![5, 2] := by
  rfl

/-- The correlated covariance matrix `bivCov` is not diagonal. -/
theorem not_isDiag_bivCov : ¬ bivCov.IsDiag := by
  intro h
  have h01 : bivCov 0 1 = 0 := h (by decide : (0 : Fin 2) ≠ 1)
  norm_num at h01

/-- `bivCov` is symmetric (`IsHermitian`). -/
theorem isHermitian_bivCov : bivCov.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `bivCov` is strictly positive definite. -/
theorem posDef_bivCov : bivCov.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos isHermitian_bivCov fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i
    fin_cases i <;> simp [h]
  have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    rcases hne with h0 | h1
    · have h0pos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 1)]
    · have h1pos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0)]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
    bivCov_apply, ↓reduceIte, one_ne_zero, zero_ne_one]
  nlinarith [sq_nonneg (x 0 + x 1)]

/-- `bivEigenvectorMatrix` is an orthogonal $2 \times 2$ matrix. -/
theorem bivEigenvectorMatrix_mem_orthogonalGroup :
    bivEigenvectorMatrix ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by positivity)
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;>
    linarith

private theorem bivCov_eq_spectral_mul :
    bivCov = bivEigenvectorMatrix * bivEigenvalueDiag * bivEigenvectorMatrixᵀ := by
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by positivity)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bivEigenvalueDiag_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;>
    linarith

/-- Orthogonal spectral decomposition `bivCov = bivEigenvectorMatrix * bivEigenvalueDiag *
bivEigenvectorMatrixᵀ`. -/
theorem isSpectralDecomp_bivCov :
    IsSpectralDecomp bivCov bivEigenvectorMatrix bivEigenvalueDiag :=
  isSpectralDecomp_of_orthogonal_isDiag_eq
    bivEigenvectorMatrix_mem_orthogonalGroup (Matrix.isDiag_diagonal _) bivCov_eq_spectral_mul

/-- The positive and negative class means in the bivariate benchmark are distinct. -/
theorem bivMeanPos_ne_bivMeanNeg : bivMeanPos ≠ bivMeanNeg := by
  intro h
  have h0 : bivMeanPos.ofLp 0 = bivMeanNeg.ofLp 0 := congrFun (congrArg WithLp.ofLp h) 0
  norm_num [bivMeanPos_def, bivMeanNeg_def] at h0

/-- The mean separation vector $\mu_1 - \mu_0 = (4, 0)^T$ is not an eigenvector of `bivCov`. -/
theorem not_exists_eigenvector_bivMeanSub :
    ¬ ∃ c : ℝ, bivCov *ᵥ (bivMeanPos - bivMeanNeg).ofLp = c • (bivMeanPos - bivMeanNeg).ofLp := by
  rintro ⟨c, hc⟩
  have h1 := congrFun hc 1
  simp [bivMeanPos_def, bivMeanNeg_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
  norm_num at h1

/-- Explicit LDA normal vector $\alpha = \Sigma^{-1}(\mu_1 - \mu_0) = (5/4, -3/4)^T$ for the
bivariate benchmark. -/
theorem ldaAlpha_biv :
    ldaAlpha bivMeanNeg bivMeanPos bivCov = WithLp.toLp 2 ![5 / 4, -(3 / 4)] := by
  have hmul : bivCov⁻¹ * bivCov = 1 :=
    bivCov.nonsing_inv_mul (isUnit_iff_ne_zero.mpr posDef_bivCov.det_pos.ne')
  have hsub : bivMeanPos - bivMeanNeg =
      bivCov.toEuclideanLin (WithLp.toLp 2 ![5 / 4, -(3 / 4)]) := by
    ext i
    fin_cases i <;>
      simp [bivMeanPos_def, bivMeanNeg_def, Matrix.toEuclideanLin, Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  rw [ldaAlpha_def, hsub]
  calc bivCov⁻¹.toEuclideanLin (bivCov.toEuclideanLin (WithLp.toLp 2 ![5 / 4, -(3 / 4)]))
      = (bivCov⁻¹ * bivCov).toEuclideanLin (WithLp.toLp 2 ![5 / 4, -(3 / 4)]) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    _ = (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (WithLp.toLp 2 ![5 / 4, -(3 / 4)]) := by
        rw [hmul]
    _ = WithLp.toLp 2 ![5 / 4, -(3 / 4)] := by simp

/-- Explicit LDA intercept $\beta = -9/4$ for the bivariate benchmark. -/
theorem ldaBeta_biv :
    ldaBeta bivMeanNeg bivMeanPos bivCov = -(9 / 4) := by
  have hmid := inner_ldaAlpha_midpoint_add_ldaBeta posDef_bivCov bivMeanNeg bivMeanPos
  rw [ldaAlpha_biv] at hmid
  have hinner :
      ⟪(WithLp.toLp 2 ![5 / 4, -(3 / 4)] : EuclideanSpace ℝ (Fin 2)),
          (1 / 2 : ℝ) • (bivMeanNeg + bivMeanPos)⟫ = 9 / 4 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      bivMeanNeg_def, bivMeanPos_def]
    norm_num
  linarith

/-- Explicit spectral Mahalanobis norm $\|\sqrt{\Lambda} Q^T \alpha\| = \sqrt{5}$ for the bivariate
benchmark. -/
theorem norm_sqrt_biv :
    ‖(CFC.sqrt bivEigenvalueDiag * bivEigenvectorMatrixᵀ).toEuclideanLin
        (ldaAlpha bivMeanNeg bivMeanPos bivCov)‖ = √5 := by
  have hsq := inner_ldaAlpha_sub_eq_norm_sq posDef_bivCov isSpectralDecomp_bivCov
    bivMeanNeg bivMeanPos
  have hinner :
      ⟪ldaAlpha bivMeanNeg bivMeanPos bivCov, bivMeanPos - bivMeanNeg⟫ = 5 := by
    rw [ldaAlpha_biv]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      bivMeanNeg_def, bivMeanPos_def]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), ← hsq, hinner]

/-- Closed-form optimal false positive rate $\mathrm{FPR}(0) = 1 - \Phi(\sqrt{5}/2)$ for the
bivariate benchmark with prior weights $p_0 = 3/5$, $p_1 = 2/5$. -/
theorem fpr_biv_zero :
    fpr (ldaLaw (3 / 5) (2 / 5) bivMeanNeg bivMeanPos bivCov)
        (ldaScore bivMeanNeg bivMeanPos bivCov) 0 =
      1 - cdf (gaussianReal 0 1) (√5 / 2) := by
  rw [fpr_ldaLaw_zero (by norm_num : (0 : ℝ) < 3 / 5) posDef_bivCov isSpectralDecomp_bivCov
    bivMeanPos_ne_bivMeanNeg, norm_sqrt_biv, ldaAlpha_biv, ldaBeta_biv]
  congr 2
  have hinner :
      ⟪(WithLp.toLp 2 ![5 / 4, -(3 / 4)] : EuclideanSpace ℝ (Fin 2)), bivMeanNeg⟫ = -(1 / 4) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, bivMeanNeg_def]
    norm_num
  have hsq5 : √5 * √5 = 5 := Real.mul_self_sqrt (by positivity)
  rw [hinner]
  field_simp
  linarith

/-- Closed-form optimal true positive rate $\mathrm{TPR}(0) = 1 - \Phi(-\sqrt{5}/2)$ for the
bivariate benchmark with prior weights $p_0 = 3/5$, $p_1 = 2/5$. -/
theorem tpr_biv_zero :
    tpr (ldaLaw (3 / 5) (2 / 5) bivMeanNeg bivMeanPos bivCov)
        (ldaScore bivMeanNeg bivMeanPos bivCov) 0 =
      1 - cdf (gaussianReal 0 1) (-√5 / 2) := by
  rw [tpr_ldaLaw_zero (by norm_num : (0 : ℝ) < 2 / 5) posDef_bivCov isSpectralDecomp_bivCov
    bivMeanPos_ne_bivMeanNeg, norm_sqrt_biv, ldaAlpha_biv, ldaBeta_biv]
  congr 2
  have hinner :
      ⟪(WithLp.toLp 2 ![5 / 4, -(3 / 4)] : EuclideanSpace ℝ (Fin 2)), bivMeanPos⟫ = 19 / 4 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, bivMeanPos_def]
    norm_num
  have hsq5 : √5 * √5 = 5 := Real.mul_self_sqrt (by positivity)
  rw [hinner]
  field_simp
  linarith

/-- Joint intended-domain non-vacuity and closed-form verification for the correlated two-feature
(`Fin 2`) bivariate Gaussian LDA model with unbalanced priors $p_0 = 3/5$, $p_1 = 2/5$. -/
theorem bivariate_lda_benchmark_nonvacuous :
    IsProbabilityMeasure (ldaLaw (3 / 5) (2 / 5) bivMeanNeg bivMeanPos bivCov) ∧
      bivCov.PosDef ∧
      ¬ bivCov.IsDiag ∧
      IsSpectralDecomp bivCov bivEigenvectorMatrix bivEigenvalueDiag ∧
      bivMeanPos ≠ bivMeanNeg ∧
      youdenArgmax (ldaLaw (3 / 5) (2 / 5) bivMeanNeg bivMeanPos bivCov)
        (ldaScore bivMeanNeg bivMeanPos bivCov) ldaThresholdSpace = {0} ∧
      fpr (ldaLaw (3 / 5) (2 / 5) bivMeanNeg bivMeanPos bivCov)
        (ldaScore bivMeanNeg bivMeanPos bivCov) 0 =
        1 - cdf (gaussianReal 0 1) (√5 / 2) ∧
      tpr (ldaLaw (3 / 5) (2 / 5) bivMeanNeg bivMeanPos bivCov)
        (ldaScore bivMeanNeg bivMeanPos bivCov) 0 =
        1 - cdf (gaussianReal 0 1) (-√5 / 2) ∧
      0 < youdenJ (ldaLaw (3 / 5) (2 / 5) bivMeanNeg bivMeanPos bivCov)
        (ldaScore bivMeanNeg bivMeanPos bivCov) 0 :=
  ⟨isProbabilityMeasure_ldaLaw bivMeanNeg bivMeanPos bivCov
      (by norm_num) (by norm_num) (by norm_num),
    posDef_bivCov,
    not_isDiag_bivCov,
    isSpectralDecomp_bivCov,
    bivMeanPos_ne_bivMeanNeg,
    youdenArgmax_ldaLaw_eq_singleton_zero (by norm_num) (by norm_num) posDef_bivCov
      isSpectralDecomp_bivCov bivMeanPos_ne_bivMeanNeg,
    fpr_biv_zero,
    tpr_biv_zero,
    youdenJ_ldaLaw_zero_pos (by norm_num) (by norm_num) posDef_bivCov
      isSpectralDecomp_bivCov bivMeanPos_ne_bivMeanNeg⟩

end Papers.arxiv_2507_18307
