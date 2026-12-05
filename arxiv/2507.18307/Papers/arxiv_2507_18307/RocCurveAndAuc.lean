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
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Quantile
public import PaperLib.Statistics.Classification.BinormalRoc
public import PaperLib.Statistics.Classification.RocAuc
public import Papers.arxiv_2507_18307.ClassifierAndHalfspace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Theoretical ROC Curve, AUC Formulas, Monotonicity, and Concavity for LDA Classifiers

This module formalizes the closed-form Receiver Operating Characteristic (ROC) curve of the Linear
Discriminant Analysis (LDA) classifier family, its Area Under the Curve (AUC) integral
representations and distributional Mann–Whitney equivalence, and its strict monotonicity, strict
concavity, and endpoint limits from Mateusz Krukowski, *ROC curves for LDA classifiers*
(`arXiv:2507.18307`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_18307.fpr_ldaLaw_mem_Ioo`,
  `Papers.arxiv_2507_18307.tpr_ldaLaw_mem_Ioo`, and
  `Papers.arxiv_2507_18307.range_fpr_ldaLaw`: strict $(0, 1)$ bounds and surjectivity onto
  $(0, 1)$ of the LDA false positive rate and true positive rate across real thresholds.
* `Papers.arxiv_2507_18307.ldaRocCurve`,
  `Papers.arxiv_2507_18307.tpr_ldaLaw_eq_one_sub_cdf_quantile_fpr`,
  `Papers.arxiv_2507_18307.tpr_ldaLaw_eq_ldaRocCurve_fpr`, and
  `Papers.arxiv_2507_18307.rocCurveSet_ldaLaw_eq_image`: closed-form LDA ROC curve
  $u \mapsto 1 - \Phi(\Phi^{-1}(1 - u) - \delta)$ and identification of the LDA ROC curve set in
  $\mathbb{R}^2$ with its graph over $(0, 1)$.
* `Papers.arxiv_2507_18307.ldaAuc`,
  `Papers.arxiv_2507_18307.ldaAuc_eq_one_sub_intervalIntegral`,
  `Papers.arxiv_2507_18307.ldaAuc_eq_one_sub_integral_gaussianPDFReal`,
  `Papers.arxiv_2507_18307.ldaAuc_mem_Ioo`, and
  `Papers.arxiv_2507_18307.ldaAuc_eq_distributionalAuc`: integral formulas for the LDA area
  under the curve, strict $(1/2, 1)$ discrimination bounds, and equivalence with
  `ProbabilityTheory.distributionalAuc` for the pushforward LDA score laws.
* `Papers.arxiv_2507_18307.hasDerivAt_quantile_gaussianReal_zero_one`,
  `Papers.arxiv_2507_18307.hasDerivAt_ldaRocCurve`,
  `Papers.arxiv_2507_18307.deriv_ldaRocCurve_pos`,
  `Papers.arxiv_2507_18307.hasDerivAt_deriv_ldaRocCurve_logDeriv`,
  `Papers.arxiv_2507_18307.deriv_gaussianPDFReal_zero_one_div`,
  `Papers.arxiv_2507_18307.hasDerivAt_deriv_ldaRocCurve`, and
  `Papers.arxiv_2507_18307.deriv2_ldaRocCurve_neg`: first and second derivatives of the LDA ROC
  curve on $(0, 1)$.
* `Papers.arxiv_2507_18307.strictMonoOn_ldaRocCurve`,
  `Papers.arxiv_2507_18307.strictConcaveOn_ldaRocCurve`,
  `Papers.arxiv_2507_18307.concaveOn_ldaRocCurve`,
  `Papers.arxiv_2507_18307.strictMonoOn_and_concaveOn_ldaRocCurve`,
  `Papers.arxiv_2507_18307.tendsto_ldaRocCurve_nhdsGT_zero`, and
  `Papers.arxiv_2507_18307.tendsto_ldaRocCurve_nhdsLT_one`: strict monotonicity, strict
  concavity, concavity, and boundary limits at $0^+$ and $1^-$.

## Source correspondence

* Section 2, Corollary 3 and Equation (4) (lines 253–269): `fpr_ldaLaw_mem_Ioo`,
  `tpr_ldaLaw_mem_Ioo`, `range_fpr_ldaLaw`, `range_tpr_ldaLaw`, `ldaRocCurve`,
  `ldaRocCurve_mem_Ioo`, `tpr_ldaLaw_eq_one_sub_cdf_quantile_fpr`,
  `tpr_ldaLaw_eq_ldaRocCurve_fpr`, `rocCurveSet_ldaLaw_eq_image`.
* Section 2, AUC formulas (lines 271–277): `ldaAuc`, `intervalIntegrable_cdf_quantile_sub`,
  `intervalIntegrable_ldaRocCurve`, `integrableOn_ldaRocCurve_Ioo`, `ldaAuc_eq_setIntegral_Ioo`,
  `ldaAuc_eq_one_sub_intervalIntegral`, `integrable_cdf_sub_mul_gaussianPDFReal`,
  `ldaAuc_eq_one_sub_integral_gaussianPDFReal`, `ldaAuc_mem_Ioo`, `ldaAuc_eq_distributionalAuc`,
  `ldaRocCurve_eq_binormalRocCurve`, `ldaAuc_eq_cdf_div_sqrt_two`.
* Section 2, Theorem 4 (lines 281–300): `hasDerivAt_quantile_gaussianReal_zero_one`,
  `hasDerivAt_ldaRocCurve`, `deriv_ldaRocCurve_pos`, `hasDerivAt_deriv_ldaRocCurve_logDeriv`,
  `deriv_deriv_ldaRocCurve_eq_logDeriv`, `deriv_gaussianPDFReal_zero_one_div`,
  `hasDerivAt_deriv_ldaRocCurve`, `deriv2_ldaRocCurve_neg`, `strictMonoOn_ldaRocCurve`,
  `strictConcaveOn_ldaRocCurve`, `concaveOn_ldaRocCurve`,
  `strictMonoOn_and_concaveOn_ldaRocCurve`, `tendsto_ldaRocCurve_nhdsGT_zero`,
  `tendsto_ldaRocCurve_nhdsLT_one`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Topology Matrix

namespace Papers.arxiv_2507_18307

/-! ### Standard normal CDF and quantile preliminaries -/

private theorem continuous_cdf_gaussianReal_zero_one :
    Continuous (cdf (gaussianReal 0 1)) :=
  Differentiable.continuous fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).differentiableAt

private theorem cdf_quantile_gaussianReal_zero_one {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile u) = u :=
  Measure.cdf_quantile (gaussianReal 0 1) continuous_cdf_gaussianReal_zero_one hu.1 hu.2

private theorem quantile_eq_of_cdf_gaussianReal_zero_one_eq {x u : ℝ}
    (hx : cdf (gaussianReal 0 1) x = u) (hu : u ∈ Set.Ioo 0 1) :
    (gaussianReal 0 1).quantile u = x :=
  Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1)
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _) hx hu

private theorem one_sub_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    1 - u ∈ Set.Ioo 0 1 :=
  ⟨by linarith [hu.2], by linarith [hu.1]⟩

private theorem ldaSeparation_eq_norm {n : ℕ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) :
    ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
        ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ =
      ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ := by
  have hσ : 0 < ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ :=
    norm_sqrt_ldaAlpha_pos hS hspec hμ
  rw [inner_ldaAlpha_sub_eq_norm_sq hS hspec μ₀ μ₁, sq, mul_div_cancel_right₀ _ hσ.ne']

private theorem ldaSeparation_pos {n : ℕ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) :
    0 < ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
      ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ := by
  rw [ldaSeparation_eq_norm hS hspec hμ]
  exact norm_sqrt_ldaAlpha_pos hS hspec hμ

/-! ### Open unit-interval bounds, functional LDA ROC curve, and ROC graph identity -/

/-- Under the LDA model with $p_0 > 0$, positive-definite covariance $S$, spectral decomposition
$S = Q \Lambda Q^T$, and distinct class means $\mu_1 \neq \mu_0$, the false positive rate
$\mathrm{FPR}(\theta)$ lies strictly in $(0, 1)$ for every threshold $\theta \in \mathbb{R}$. -/
theorem fpr_ldaLaw_mem_Ioo {n : ℕ} {p₀ p₁ : ℝ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hp₀ : 0 < p₀) (hS : S.PosDef)
    (hspec : IsSpectralDecomp S Q Λ) (hμ : μ₁ ≠ μ₀) (θ : ℝ) :
    fpr (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) θ ∈ Set.Ioo 0 1 := by
  rw [fpr_ldaLaw hp₀ hS hspec hμ θ]
  set z : ℝ := -(⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S - θ) /
    ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖
  exact ⟨by linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z],
    by linarith [TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z]⟩

/-- Under the LDA model with $p_1 > 0$, positive-definite covariance $S$, spectral decomposition
$S = Q \Lambda Q^T$, and distinct class means $\mu_1 \neq \mu_0$, the true positive rate
$\mathrm{TPR}(\theta)$ lies strictly in $(0, 1)$ for every threshold $\theta \in \mathbb{R}$. -/
theorem tpr_ldaLaw_mem_Ioo {n : ℕ} {p₀ p₁ : ℝ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hp₁ : 0 < p₁) (hS : S.PosDef)
    (hspec : IsSpectralDecomp S Q Λ) (hμ : μ₁ ≠ μ₀) (θ : ℝ) :
    tpr (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) θ ∈ Set.Ioo 0 1 := by
  rw [tpr_ldaLaw hp₁ hS hspec hμ θ]
  set z : ℝ := -(⟪ldaAlpha μ₀ μ₁ S, μ₁⟫ + ldaBeta μ₀ μ₁ S - θ) /
    ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖
  exact ⟨by linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z],
    by linarith [TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z]⟩

/-- As the threshold $\theta$ ranges over $\mathbb{R}$, the LDA false positive rate maps
$\mathbb{R}$ surjectively onto the open interval $(0, 1)$. -/
theorem range_fpr_ldaLaw {n : ℕ} {p₀ p₁ : ℝ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hp₀ : 0 < p₀) (hS : S.PosDef)
    (hspec : IsSpectralDecomp S Q Λ) (hμ : μ₁ ≠ μ₀) :
    Set.range (fpr (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S)) = Set.Ioo 0 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨θ, rfl⟩
    exact fpr_ldaLaw_mem_Ioo hp₀ hS hspec hμ θ
  · intro u hu
    set σ : ℝ := ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖
    have hσ : 0 < σ := norm_sqrt_ldaAlpha_pos hS hspec hμ
    let θ : ℝ := ⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S +
      σ * (gaussianReal 0 1).quantile (1 - u)
    refine ⟨θ, ?_⟩
    have harg : -(⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S - θ) / σ =
        (gaussianReal 0 1).quantile (1 - u) := by
      have hnum : -(⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S - θ) =
          σ * (gaussianReal 0 1).quantile (1 - u) := by
        dsimp [θ]
        ring
      rw [hnum, mul_div_cancel_left₀ _ hσ.ne']
    rw [fpr_ldaLaw hp₀ hS hspec hμ θ, harg,
      cdf_quantile_gaussianReal_zero_one (one_sub_mem_Ioo hu)]
    ring

/-- As the threshold $\theta$ ranges over $\mathbb{R}$, the LDA true positive rate maps
$\mathbb{R}$ surjectively onto the open interval $(0, 1)$. -/
theorem range_tpr_ldaLaw {n : ℕ} {p₀ p₁ : ℝ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hp₁ : 0 < p₁) (hS : S.PosDef)
    (hspec : IsSpectralDecomp S Q Λ) (hμ : μ₁ ≠ μ₀) :
    Set.range (tpr (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S)) = Set.Ioo 0 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨θ, rfl⟩
    exact tpr_ldaLaw_mem_Ioo hp₁ hS hspec hμ θ
  · intro u hu
    set σ : ℝ := ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖
    have hσ : 0 < σ := norm_sqrt_ldaAlpha_pos hS hspec hμ
    let θ : ℝ := ⟪ldaAlpha μ₀ μ₁ S, μ₁⟫ + ldaBeta μ₀ μ₁ S +
      σ * (gaussianReal 0 1).quantile (1 - u)
    refine ⟨θ, ?_⟩
    have harg : -(⟪ldaAlpha μ₀ μ₁ S, μ₁⟫ + ldaBeta μ₀ μ₁ S - θ) / σ =
        (gaussianReal 0 1).quantile (1 - u) := by
      have hnum : -(⟪ldaAlpha μ₀ μ₁ S, μ₁⟫ + ldaBeta μ₀ μ₁ S - θ) =
          σ * (gaussianReal 0 1).quantile (1 - u) := by
        dsimp [θ]
        ring
      rw [hnum, mul_div_cancel_left₀ _ hσ.ne']
    rw [tpr_ldaLaw hp₁ hS hspec hμ θ, harg,
      cdf_quantile_gaussianReal_zero_one (one_sub_mem_Ioo hu)]
    ring

/-- Theoretical ROC curve function of the LDA classifier family:
$u \mapsto 1 - \Phi\!\left(\Phi^{-1}(1 - u) -
\frac{\langle \alpha, \mu_1 - \mu_0 \rangle}{\|\sqrt{\Lambda} Q^T \alpha\|}\right)$. -/
noncomputable def ldaRocCurve {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) : ℝ :=
  1 - cdf (gaussianReal 0 1)
    ((gaussianReal 0 1).quantile (1 - u) -
      ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
        ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖)

/-- Defining formula for `ldaRocCurve`. -/
theorem ldaRocCurve_def {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) :
    ldaRocCurve μ₀ μ₁ S Q Λ u =
      1 - cdf (gaussianReal 0 1)
        ((gaussianReal 0 1).quantile (1 - u) -
          ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
            ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) := by
  rfl

/-- `ldaRocCurve` is strictly positive at every real argument. -/
theorem ldaRocCurve_pos {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) :
    0 < ldaRocCurve μ₀ μ₁ S Q Λ u := by
  rw [ldaRocCurve_def]
  linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero
    ((gaussianReal 0 1).quantile (1 - u) -
      ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
        ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖)]

/-- `ldaRocCurve` is strictly bounded above by $1$ at every real argument. -/
theorem ldaRocCurve_lt_one {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) :
    ldaRocCurve μ₀ μ₁ S Q Λ u < 1 := by
  rw [ldaRocCurve_def]
  linarith [TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero
    ((gaussianReal 0 1).quantile (1 - u) -
      ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
        ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖)]

/-- `ldaRocCurve` takes values strictly in $(0, 1)$ for every real argument $u$. -/
theorem ldaRocCurve_mem_Ioo {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) :
    ldaRocCurve μ₀ μ₁ S Q Λ u ∈ Set.Ioo 0 1 :=
  ⟨ldaRocCurve_pos μ₀ μ₁ S Q Λ u, ldaRocCurve_lt_one μ₀ μ₁ S Q Λ u⟩

/-- Explicit functional dependence of the LDA true positive rate on the false positive rate:
$\mathrm{TPR}(\theta) = 1 - \Phi\!\left(\Phi^{-1}(1 - \mathrm{FPR}(\theta)) -
\frac{\langle \alpha, \mu_1 - \mu_0 \rangle}{\|\sqrt{\Lambda} Q^T \alpha\|}\right)$. -/
theorem tpr_ldaLaw_eq_one_sub_cdf_quantile_fpr {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef)
    (hspec : IsSpectralDecomp S Q Λ) (hμ : μ₁ ≠ μ₀) (θ : ℝ) :
    tpr (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) θ =
      1 - cdf (gaussianReal 0 1)
        ((gaussianReal 0 1).quantile
            (1 - fpr (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) θ) -
          ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
            ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) := by
  set σ : ℝ := ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖
  set z₀ : ℝ := -(⟪ldaAlpha μ₀ μ₁ S, μ₀⟫ + ldaBeta μ₀ μ₁ S - θ) / σ
  have hfpr_mem : 1 - fpr (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) θ ∈ Set.Ioo 0 1 :=
    one_sub_mem_Ioo (fpr_ldaLaw_mem_Ioo hp₀ hS hspec hμ θ)
  have hcdf_eq : cdf (gaussianReal 0 1) z₀ =
      1 - fpr (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) θ := by
    have h := fpr_ldaLaw (p₁ := p₁) hp₀ hS hspec hμ θ
    linarith
  have hquant : (gaussianReal 0 1).quantile
      (1 - fpr (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) θ) = z₀ :=
    quantile_eq_of_cdf_gaussianReal_zero_one_eq hcdf_eq hfpr_mem
  have hshift : -(⟪ldaAlpha μ₀ μ₁ S, μ₁⟫ + ldaBeta μ₀ μ₁ S - θ) / σ =
      z₀ - ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ / σ := by
    dsimp [z₀]
    rw [inner_sub_right]
    ring
  rw [tpr_ldaLaw hp₁ hS hspec hμ θ, hquant, hshift]

/-- Functional ROC identity $\mathrm{TPR}(\theta) = \mathrm{ldaRocCurve}(\mathrm{FPR}(\theta))$
under the LDA model. -/
theorem tpr_ldaLaw_eq_ldaRocCurve_fpr {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef)
    (hspec : IsSpectralDecomp S Q Λ) (hμ : μ₁ ≠ μ₀) (θ : ℝ) :
    tpr (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) θ =
      ldaRocCurve μ₀ μ₁ S Q Λ (fpr (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) θ) := by
  rw [ldaRocCurve_def, tpr_ldaLaw_eq_one_sub_cdf_quantile_fpr hp₀ hp₁ hS hspec hμ θ]

/-- The LDA ROC curve set $\{(\mathrm{FPR}(\theta), \mathrm{TPR}(\theta)) \mid \theta \in
\Theta_{\mathrm{LDA}}\}$ equals the graph of `ldaRocCurve` over the open interval $(0, 1)$. -/
theorem rocCurveSet_ldaLaw_eq_image {n : ℕ} {p₀ p₁ : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)} {S Q Λ : Matrix (Fin n) (Fin n) ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hS : S.PosDef)
    (hspec : IsSpectralDecomp S Q Λ) (hμ : μ₁ ≠ μ₀) :
    rocCurveSet (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) ldaThresholdSpace =
      (fun u ↦ (u, ldaRocCurve μ₀ μ₁ S Q Λ u)) '' Set.Ioo 0 1 := by
  rw [rocCurveSet_eq_image, ldaThresholdSpace_def]
  have hcomp : (fun θ : ℝ ↦
        (fpr (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) θ,
          tpr (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) θ)) =
      (fun u ↦ (u, ldaRocCurve μ₀ μ₁ S Q Λ u)) ∘
        fpr (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) := by
    funext θ
    exact Prod.ext rfl (tpr_ldaLaw_eq_ldaRocCurve_fpr hp₀ hp₁ hS hspec hμ θ)
  rw [hcomp, Set.image_comp, Set.image_univ, range_fpr_ldaLaw hp₀ hS hspec hμ]

/-! ### Area Under the Curve (AUC) formulas, strict bounds, and distributional AUC equivalence -/

/-- Theoretical Area Under the ROC Curve (AUC) of the LDA classifier family, defined as the
interval integral $\int_0^1 \mathrm{ldaRocCurve}(u)\,du$. -/
noncomputable def ldaAuc {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, ldaRocCurve μ₀ μ₁ S Q Λ u

/-- Defining formula for `ldaAuc`. -/
theorem ldaAuc_def {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) :
    ldaAuc μ₀ μ₁ S Q Λ = ∫ u in (0 : ℝ)..1, ldaRocCurve μ₀ μ₁ S Q Λ u := by
  rfl

private theorem measurable_cdf_quantile_sub (c : ℝ) :
    Measurable (fun u : ℝ ↦
      cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - u) - c)) :=
  continuous_cdf_gaussianReal_zero_one.measurable.comp
    ((((gaussianReal 0 1).measurable_quantile).comp
      (measurable_const.sub measurable_id)).sub measurable_const)

private theorem integrableOn_cdf_quantile_sub (c : ℝ) {s : Set ℝ} (hs : volume s ≠ ⊤) :
    IntegrableOn (fun u : ℝ ↦
      cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - u) - c)) s volume := by
  have : Fact (volume s < ⊤) := ⟨hs.lt_top⟩
  refine Integrable.of_bound (measurable_cdf_quantile_sub c).aestronglyMeasurable 1 ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (cdf_nonneg (gaussianReal 0 1) _)]
  exact cdf_le_one (gaussianReal 0 1) _

/-- Interval integrability on $[0, 1]$ of $u \mapsto \Phi(\Phi^{-1}(1 - u) - c)$. -/
theorem intervalIntegrable_cdf_quantile_sub (c : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦
      cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - u) - c)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact integrableOn_cdf_quantile_sub c measure_Ioc_lt_top.ne

/-- Lebesgue integrability of `ldaRocCurve` on the open unit interval $(0, 1)$. -/
theorem integrableOn_ldaRocCurve_Ioo {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) :
    IntegrableOn (ldaRocCurve μ₀ μ₁ S Q Λ) (Set.Ioo 0 1) volume := by
  rw [funext (ldaRocCurve_def μ₀ μ₁ S Q Λ)]
  exact (integrableOn_const measure_Ioo_lt_top.ne).sub
    (integrableOn_cdf_quantile_sub _ measure_Ioo_lt_top.ne)

/-- Interval integrability of `ldaRocCurve` on $[0, 1]$. -/
theorem intervalIntegrable_ldaRocCurve {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) :
    IntervalIntegrable (ldaRocCurve μ₀ μ₁ S Q Λ) volume 0 1 := by
  rw [funext (ldaRocCurve_def μ₀ μ₁ S Q Λ)]
  exact intervalIntegrable_const.sub (intervalIntegrable_cdf_quantile_sub _)

/-- Representation of `ldaAuc` as a Lebesgue set integral over the open interval $(0, 1)$. -/
theorem ldaAuc_eq_setIntegral_Ioo {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) :
    ldaAuc μ₀ μ₁ S Q Λ = ∫ u in Set.Ioo 0 1, ldaRocCurve μ₀ μ₁ S Q Λ u := by
  rw [ldaAuc_def, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- First closed-form integral formula for the LDA AUC:
$\mathrm{AUC} = 1 - \int_0^1 \Phi\!\left(\Phi^{-1}(1 - u) -
\frac{\langle \alpha, \mu_1 - \mu_0 \rangle}{\|\sqrt{\Lambda} Q^T \alpha\|}\right) du$. -/
theorem ldaAuc_eq_one_sub_intervalIntegral {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) :
    ldaAuc μ₀ μ₁ S Q Λ =
      1 - ∫ u in (0 : ℝ)..1, cdf (gaussianReal 0 1)
        ((gaussianReal 0 1).quantile (1 - u) -
          ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
            ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) := by
  rw [ldaAuc_def, funext (ldaRocCurve_def μ₀ μ₁ S Q Λ),
    intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegrable_cdf_quantile_sub _)]
  simp

/-- Lebesgue integrability over $\mathbb{R}$ of $v \mapsto \Phi(v - c) \phi(v)$ for every shift
$c \in \mathbb{R}$, where $\Phi$ and $\phi$ are the standard normal CDF and PDF. -/
theorem integrable_cdf_sub_mul_gaussianPDFReal (c : ℝ) :
    Integrable (fun v : ℝ ↦ cdf (gaussianReal 0 1) (v - c) * gaussianPDFReal 0 1 v) volume := by
  refine (integrable_gaussianPDFReal 0 1).mono' ?_ ?_
  · exact ((continuous_cdf_gaussianReal_zero_one.comp
      (continuous_id.sub continuous_const)).measurable.mul
      (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable
  · filter_upwards with v
    rw [norm_mul, Real.norm_of_nonneg (cdf_nonneg (gaussianReal 0 1) _),
      Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 v)]
    exact mul_le_of_le_one_left (gaussianPDFReal_nonneg 0 1 v) (cdf_le_one (gaussianReal 0 1) _)

/-- Second closed-form integral formula for the LDA AUC via the quantile substitution
$v = \Phi^{-1}(1 - u)$:
$\mathrm{AUC} = 1 - \int_{-\infty}^{\infty} \Phi\!\left(v -
\frac{\langle \alpha, \mu_1 - \mu_0 \rangle}{\|\sqrt{\Lambda} Q^T \alpha\|}\right) \phi(v)\,dv$. -/
theorem ldaAuc_eq_one_sub_integral_gaussianPDFReal {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) :
    ldaAuc μ₀ μ₁ S Q Λ =
      1 - ∫ v : ℝ, cdf (gaussianReal 0 1)
        (v - ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
          ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) *
        gaussianPDFReal 0 1 v := by
  set c : ℝ := ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
    ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖
  let h : ℝ → ℝ := fun v ↦ cdf (gaussianReal 0 1) (v - c)
  have hh_meas : AEStronglyMeasurable h ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map
      (gaussianReal 0 1).quantile) :=
    (continuous_cdf_gaussianReal_zero_one.comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable
  rw [ldaAuc_eq_one_sub_intervalIntegral]
  congr 1
  calc ∫ u in (0 : ℝ)..1, h ((gaussianReal 0 1).quantile (1 - u))
      = ∫ u in (1 - 1 : ℝ)..(1 - 0), h ((gaussianReal 0 1).quantile u) :=
        intervalIntegral.integral_comp_sub_left (fun u ↦ h ((gaussianReal 0 1).quantile u)) 1
    _ = ∫ u in Set.Ioo (0 : ℝ) 1, h ((gaussianReal 0 1).quantile u) := by
        rw [sub_self, sub_zero, intervalIntegral.integral_of_le zero_le_one,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
    _ = ∫ v, h v ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).map (gaussianReal 0 1).quantile) :=
        (integral_map ((gaussianReal 0 1).measurable_quantile).aemeasurable hh_meas).symm
    _ = ∫ v, h v ∂(gaussianReal 0 1) := by
        rw [Measure.map_quantile_volume_Ioo (gaussianReal 0 1)]
    _ = ∫ v : ℝ, h v * gaussianPDFReal 0 1 v := by
        rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
        exact integral_congr_ae (ae_of_all _ fun v ↦ mul_comm _ _)

/-- For positive-definite covariance $S$, spectral decomposition $S = Q \Lambda Q^T$, and distinct
class means $\mu_1 \neq \mu_0$, the LDA ROC curve lies strictly above the chance diagonal on
$(0, 1)$: $u < \mathrm{ldaRocCurve}(u)$ for every $u \in (0, 1)$. -/
theorem lt_ldaRocCurve_of_mem_Ioo {n : ℕ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    u < ldaRocCurve μ₀ μ₁ S Q Λ u := by
  have hδ : 0 < ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
      ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ :=
    ldaSeparation_pos hS hspec hμ
  set q : ℝ := (gaussianReal 0 1).quantile (1 - u)
  have hlt : cdf (gaussianReal 0 1)
      (q - ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
        ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) <
      cdf (gaussianReal 0 1) q :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith)
  rw [cdf_quantile_gaussianReal_zero_one (one_sub_mem_Ioo hu)] at hlt
  rw [ldaRocCurve_def]
  linarith

private theorem intervalIntegral_zero_one_id : ∫ u in (0 : ℝ)..1, u = 1 / 2 := by
  have hsymm : ∫ u in (0 : ℝ)..1, (1 - u) = ∫ u in (0 : ℝ)..1, u := by
    simpa using intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u) 1 (a := 0) (b := 1)
  have hsum : (∫ u in (0 : ℝ)..1, u) + ∫ u in (0 : ℝ)..1, (1 - u) = 1 := by
    rw [← intervalIntegral.integral_add (continuous_id'.intervalIntegrable 0 1)
      (intervalIntegrable_const.sub (continuous_id'.intervalIntegrable 0 1))]
    simp
  linarith

/-- For positive-definite covariance $S$, spectral decomposition $S = Q \Lambda Q^T$, and distinct
class means $\mu_1 \neq \mu_0$, the LDA AUC strictly exceeds the chance level $1 / 2$. -/
theorem half_lt_ldaAuc {n : ℕ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) :
    1 / 2 < ldaAuc μ₀ μ₁ S Q Λ := by
  have hpos : 0 < ∫ u in (0 : ℝ)..1, (ldaRocCurve μ₀ μ₁ S Q Λ u - u) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((intervalIntegrable_ldaRocCurve μ₀ μ₁ S Q Λ).sub
        (continuous_id'.intervalIntegrable 0 1))
      (fun u hu ↦ sub_pos.mpr (lt_ldaRocCurve_of_mem_Ioo hS hspec hμ hu))
      zero_lt_one
  rw [intervalIntegral.integral_sub (intervalIntegrable_ldaRocCurve μ₀ μ₁ S Q Λ)
    (continuous_id'.intervalIntegrable 0 1), ← ldaAuc_def, intervalIntegral_zero_one_id] at hpos
  linarith

/-- The LDA AUC is strictly bounded above by $1$. -/
theorem ldaAuc_lt_one {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) :
    ldaAuc μ₀ μ₁ S Q Λ < 1 := by
  have hpos : 0 < ∫ u in (0 : ℝ)..1, (1 - ldaRocCurve μ₀ μ₁ S Q Λ u) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_const.sub (intervalIntegrable_ldaRocCurve μ₀ μ₁ S Q Λ))
      (fun u _ ↦ sub_pos.mpr (ldaRocCurve_lt_one μ₀ μ₁ S Q Λ u))
      zero_lt_one
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (intervalIntegrable_ldaRocCurve μ₀ μ₁ S Q Λ), ← ldaAuc_def] at hpos
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hpos
  linarith

/-- For positive-definite covariance $S$, spectral decomposition $S = Q \Lambda Q^T$, and distinct
class means $\mu_1 \neq \mu_0$, the LDA AUC lies strictly in $(1 / 2, 1)$. -/
theorem ldaAuc_mem_Ioo {n : ℕ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) :
    1 / 2 < ldaAuc μ₀ μ₁ S Q Λ ∧ ldaAuc μ₀ μ₁ S Q Λ < 1 :=
  ⟨half_lt_ldaAuc hS hspec hμ, ldaAuc_lt_one μ₀ μ₁ S Q Λ⟩

private theorem map_ldaScore_multivariateGaussian {n : ℕ} (μ μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (multivariateGaussian μ S).map (ldaScore μ₀ μ₁ S) =
      gaussianReal (⟪ldaAlpha μ₀ μ₁ S, μ⟫ + ldaBeta μ₀ μ₁ S)
        (⟪ldaAlpha μ₀ μ₁ S, S.toEuclideanLin (ldaAlpha μ₀ μ₁ S)⟫).toNNReal := by
  have hcomp : ldaScore μ₀ μ₁ S =
      (fun t : ℝ ↦ t + ldaBeta μ₀ μ₁ S) ∘ (fun x ↦ ⟪ldaAlpha μ₀ μ₁ S, x⟫) := by
    ext x
    exact ldaScore_eq_inner_ldaAlpha_add_ldaBeta μ₀ μ₁ hS x
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.map_inner_multivariateGaussian μ (ldaAlpha μ₀ μ₁ S) hS.posSemidef,
    gaussianReal_map_add_const]

/-- Equivalence between the geometric ROC integral `ldaAuc` and the Mann–Whitney distributional AUC
`ProbabilityTheory.distributionalAuc` of the positive and negative LDA score distributions. -/
theorem ldaAuc_eq_distributionalAuc {n : ℕ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) :
    ldaAuc μ₀ μ₁ S Q Λ =
      ProbabilityTheory.distributionalAuc
        ((multivariateGaussian μ₁ S).map (ldaScore μ₀ μ₁ S))
        ((multivariateGaussian μ₀ S).map (ldaScore μ₀ μ₁ S)) := by
  set α : EuclideanSpace ℝ (Fin n) := ldaAlpha μ₀ μ₁ S
  set β : ℝ := ldaBeta μ₀ μ₁ S
  set σ : ℝ := ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin α‖
  set δ : ℝ := ⟪α, μ₁ - μ₀⟫ / σ
  have hσ : 0 < σ := norm_sqrt_ldaAlpha_pos hS hspec hμ
  set v : ℝ≥0 := (⟪α, S.toEuclideanLin α⟫).toNNReal
  have hv_eq : (v : ℝ) = σ ^ 2 := by
    have hsq := norm_sqrt_mul_transpose_toEuclideanLin_sq hS.posSemidef hspec α
    rw [Real.coe_toNNReal _ (by rw [← hsq]; positivity), hsq]
  have hv_div : v / NNReal.mk (σ ^ 2) (sq_nonneg σ) = 1 := by
    apply NNReal.eq
    push_cast
    rw [hv_eq, div_self (pow_ne_zero 2 hσ.ne')]
  let g : ℝ → ℝ := fun y ↦ (y - (⟪α, μ₁⟫ + β)) / σ
  have hg_mono : StrictMono g := fun a b hab ↦
    div_lt_div_of_pos_right (sub_lt_sub_right hab _) hσ
  have hmap_g (m : ℝ) :
      (gaussianReal m v).map g = gaussianReal ((m - (⟪α, μ₁⟫ + β)) / σ) 1 := by
    have hg_comp : g = (· / σ) ∘ (· - (⟪α, μ₁⟫ + β)) := rfl
    rw [hg_comp, ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_sub_const, gaussianReal_map_div_const, hv_div]
  have hmap₁ : ((multivariateGaussian μ₁ S).map (ldaScore μ₀ μ₁ S)).map g =
      gaussianReal 0 1 := by
    rw [map_ldaScore_multivariateGaussian μ₁ μ₀ μ₁ hS, hmap_g, sub_self, zero_div]
  have hmap₀ : ((multivariateGaussian μ₀ S).map (ldaScore μ₀ μ₁ S)).map g =
      gaussianReal (-δ) 1 := by
    rw [map_ldaScore_multivariateGaussian μ₀ μ₀ μ₁ hS, hmap_g]
    congr 1
    dsimp [δ]
    rw [inner_sub_right]
    ring
  have hinner (x : ℝ) :
      ∫ y : ℝ, ProbabilityTheory.rocIndicator x y ∂(gaussianReal (-δ) 1) =
        cdf (gaussianReal 0 1) (x + δ) := by
    have : NullSingletonClass (gaussianReal (-δ) 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hae : (fun y : ℝ ↦ ProbabilityTheory.rocIndicator x y) =ᵐ[gaussianReal (-δ) 1]
        (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [(gaussianReal (-δ) 1).ae_ne x] with y hy
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · rw [ProbabilityTheory.rocIndicator_of_lt hlt, Set.indicator_of_mem hlt.le]
      · rw [ProbabilityTheory.rocIndicator_of_gt hgt,
          Set.indicator_of_notMem (not_le.mpr hgt)]
    rw [integral_congr_ae hae, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one,
      ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (-δ) one_ne_zero x]
    simp [sub_neg_eq_add]
  have hsymm : ∫ x : ℝ, cdf (gaussianReal 0 1) (x + δ) ∂(gaussianReal 0 1) =
      1 - ∫ x : ℝ, cdf (gaussianReal 0 1) (x - δ) * gaussianPDFReal 0 1 x := by
    have hneg : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ cdf (gaussianReal 0 1) (x + δ))
        ((gaussianReal 0 1).map (fun x : ℝ ↦ -x)) :=
      (continuous_cdf_gaussianReal_zero_one.comp
        (continuous_id.add continuous_const)).aestronglyMeasurable
    have hone : ∫ _ : ℝ, (1 : ℝ) ∂(gaussianReal 0 1) = 1 := by simp
    calc ∫ x : ℝ, cdf (gaussianReal 0 1) (x + δ) ∂(gaussianReal 0 1)
        = ∫ x : ℝ, cdf (gaussianReal 0 1) (x + δ) ∂((gaussianReal 0 1).map (fun x ↦ -x)) := by
          rw [hneg]
      _ = ∫ x : ℝ, cdf (gaussianReal 0 1) (-x + δ) ∂(gaussianReal 0 1) :=
          integral_map measurable_neg.aemeasurable hmeas
      _ = ∫ x : ℝ, (1 - cdf (gaussianReal 0 1) (x - δ)) ∂(gaussianReal 0 1) := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [show -x + δ = -(x - δ) by ring, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
      _ = (∫ _ : ℝ, (1 : ℝ) ∂(gaussianReal 0 1)) -
            ∫ x : ℝ, cdf (gaussianReal 0 1) (x - δ) ∂(gaussianReal 0 1) := by
          refine integral_sub (integrable_const 1) ?_
          refine Integrable.of_bound
            (continuous_cdf_gaussianReal_zero_one.comp
              (continuous_id.sub continuous_const)).aestronglyMeasurable 1 ?_
          filter_upwards with x
          rw [Real.norm_of_nonneg (cdf_nonneg (gaussianReal 0 1) _)]
          exact cdf_le_one (gaussianReal 0 1) _
      _ = 1 - ∫ x : ℝ, cdf (gaussianReal 0 1) (x - δ) * gaussianPDFReal 0 1 x := by
          rw [hone, integral_gaussianReal_eq_integral_smul one_ne_zero]
          congr 1
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          exact mul_comm _ _
  have : IsFiniteMeasure ((multivariateGaussian μ₀ S).map (ldaScore μ₀ μ₁ S)) := by
    rw [map_ldaScore_multivariateGaussian μ₀ μ₀ μ₁ hS]
    infer_instance
  rw [← ProbabilityTheory.distributionalAuc_map_strictMono _ _ hg_mono, hmap₁, hmap₀,
    ProbabilityTheory.distributionalAuc_def,
    integral_prod _ (ProbabilityTheory.integrable_rocIndicator _ _)]
  simp_rw [hinner]
  rw [hsymm, ldaAuc_eq_one_sub_integral_gaussianPDFReal]

/-- On $(0, 1)$, `ldaRocCurve` coincides with the canonical binormal ROC curve
`ProbabilityTheory.binormalRocCurve δ` at separation parameter
$\delta = \frac{\langle \alpha, \mu_1 - \mu_0 \rangle}{\|\sqrt{\Lambda} Q^T \alpha\|}$. -/
theorem ldaRocCurve_eq_binormalRocCurve {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    ldaRocCurve μ₀ μ₁ S Q Λ u =
      ProbabilityTheory.binormalRocCurve
        (⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
          ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) u := by
  set δ : ℝ := ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
    ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖
  have hq : (gaussianReal 0 1).quantile (1 - u) = -(gaussianReal 0 1).quantile u := by
    refine quantile_eq_of_cdf_gaussianReal_zero_one_eq ?_ (one_sub_mem_Ioo hu)
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      cdf_quantile_gaussianReal_zero_one hu]
  rw [ldaRocCurve_def, ProbabilityTheory.binormalRocCurve_of_mem_Ioo δ hu, hq,
    ← TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  congr 2
  dsimp [δ]
  ring

/-- Closed-form Mahalanobis formula for the LDA AUC:
$\mathrm{AUC} = \Phi\!\left(\frac{\langle \alpha, \mu_1 - \mu_0 \rangle}
{\sqrt{2}\,\|\sqrt{\Lambda} Q^T \alpha\|}\right)$. -/
theorem ldaAuc_eq_cdf_div_sqrt_two {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) :
    ldaAuc μ₀ μ₁ S Q Λ =
      cdf (gaussianReal 0 1)
        ((⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
          ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) / √2) := by
  set δ : ℝ := ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
    ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖
  have hset : Set.EqOn (ldaRocCurve μ₀ μ₁ S Q Λ) (ProbabilityTheory.binormalRocCurve δ)
      (Set.Ioo 0 1) :=
    fun u hu ↦ ldaRocCurve_eq_binormalRocCurve μ₀ μ₁ S Q Λ hu
  rw [ldaAuc_eq_setIntegral_Ioo, setIntegral_congr_fun measurableSet_Ioo hset,
    setIntegral_congr_set Ioo_ae_eq_Icc,
    ProbabilityTheory.setIntegral_binormalRocCurve_Icc,
    ProbabilityTheory.distributionalAuc_gaussianReal_binormal]

/-! ### Derivatives, monotonicity, concavity, and endpoint limits of the LDA ROC curve -/

/-- Derivative of the standard normal quantile function $\Phi^{-1}$ on $(0, 1)$:
$(\Phi^{-1})'(t) = \frac{1}{\phi(\Phi^{-1}(t))}$. -/
theorem hasDerivAt_quantile_gaussianReal_zero_one {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (gaussianReal 0 1).quantile
      (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile t))⁻¹ t := by
  have hy : 2 * t - 1 ∈ Set.Ioo (-1) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
  have herf : HasDerivAt (fun u : ℝ ↦ √2 * Real.erfInv (2 * u - 1))
      (√2 * (√π / 2 * Real.exp (Real.erfInv (2 * t - 1) ^ 2) * 2)) t :=
    ((Real.hasDerivAt_erfInv hy).comp t hlin).const_mul √2
  have hval : √2 * (√π / 2 * Real.exp (Real.erfInv (2 * t - 1) ^ 2) * 2) =
      (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile t))⁻¹ := by
    set q : ℝ := (gaussianReal 0 1).quantile t
    have hq : q = √2 * Real.erfInv (2 * t - 1) :=
      TauCeti.Probability.quantile_gaussianReal_zero_one ht
    have hq_sq : q ^ 2 / 2 = Real.erfInv (2 * t - 1) ^ 2 := by
      rw [hq, mul_pow, Real.sq_sqrt zero_le_two, mul_div_cancel_left₀ _ two_ne_zero]
    rw [TauCeti.Probability.gaussianPDFReal_zero_one q, mul_inv, inv_inv, ← Real.exp_neg,
      neg_neg, hq_sq, Real.sqrt_mul zero_le_two]
    ring
  rw [hval] at herf
  refine herf.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact TauCeti.Probability.quantile_gaussianReal_zero_one hu

/-- First derivative of `ldaRocCurve` at $u \in (0, 1)$:
$\frac{d}{du}\mathrm{ldaRocCurve}(u) =
\frac{\phi(\Phi^{-1}(1 - u) - \delta)}{\phi(\Phi^{-1}(1 - u))}$, where
$\delta = \frac{\langle \alpha, \mu_1 - \mu_0 \rangle}{\|\sqrt{\Lambda} Q^T \alpha\|}$. -/
theorem hasDerivAt_ldaRocCurve {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    HasDerivAt (ldaRocCurve μ₀ μ₁ S Q Λ)
      (gaussianPDFReal 0 1
          ((gaussianReal 0 1).quantile (1 - u) -
            ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
              ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) /
        gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (1 - u))) u := by
  set δ : ℝ := ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
    ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖
  set q : ℝ := (gaussianReal 0 1).quantile (1 - u)
  have hsub : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1) u :=
    (hasDerivAt_id' u).const_sub 1
  have hq : HasDerivAt (fun w : ℝ ↦ (gaussianReal 0 1).quantile (1 - w) - δ)
      ((gaussianPDFReal 0 1 q)⁻¹ * -1) u :=
    (HasDerivAt.comp u (hasDerivAt_quantile_gaussianReal_zero_one (one_sub_mem_Ioo hu))
      hsub).sub_const δ
  have hcdf : HasDerivAt
      (fun w : ℝ ↦ cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - w) - δ))
      (gaussianPDFReal 0 1 (q - δ) * ((gaussianPDFReal 0 1 q)⁻¹ * -1)) u :=
    HasDerivAt.comp u (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (q - δ)) hq
  rw [funext (ldaRocCurve_def μ₀ μ₁ S Q Λ)]
  convert hcdf.const_sub 1 using 1
  rw [div_eq_mul_inv]
  ring

/-- Closed-form expression for `deriv (ldaRocCurve μ₀ μ₁ S Q Λ) u` at $u \in (0, 1)$. -/
theorem deriv_ldaRocCurve_eq {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    deriv (ldaRocCurve μ₀ μ₁ S Q Λ) u =
      gaussianPDFReal 0 1
          ((gaussianReal 0 1).quantile (1 - u) -
            ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
              ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) /
        gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (1 - u)) :=
  (hasDerivAt_ldaRocCurve μ₀ μ₁ S Q Λ hu).deriv

/-- Strict positivity of the first derivative of `ldaRocCurve` on $(0, 1)$. -/
theorem deriv_ldaRocCurve_pos {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    0 < deriv (ldaRocCurve μ₀ μ₁ S Q Λ) u := by
  rw [deriv_ldaRocCurve_eq μ₀ μ₁ S Q Λ hu]
  exact div_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) (gaussianPDFReal_pos 0 1 _ one_ne_zero)

/-- Continuity of `ldaRocCurve` on the open interval $(0, 1)$. -/
theorem continuousOn_ldaRocCurve {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) :
    ContinuousOn (ldaRocCurve μ₀ μ₁ S Q Λ) (Set.Ioo 0 1) :=
  fun _ hu ↦ (hasDerivAt_ldaRocCurve μ₀ μ₁ S Q Λ hu).continuousAt.continuousWithinAt

/-- Quotient-rule formula for the second derivative of `ldaRocCurve` at $u \in (0, 1)$ in terms of
the logarithmic derivative $\phi' / \phi$ of the standard normal density:
$\frac{d^2}{du^2}\mathrm{ldaRocCurve}(u) =
\frac{\phi(\Phi^{-1}(1 - u) - \delta)}{\phi(\Phi^{-1}(1 - u))^2}
\left(\frac{\phi'(\Phi^{-1}(1 - u))}{\phi(\Phi^{-1}(1 - u))} -
\frac{\phi'(\Phi^{-1}(1 - u) - \delta)}{\phi(\Phi^{-1}(1 - u) - \delta)}\right)$. -/
theorem hasDerivAt_deriv_ldaRocCurve_logDeriv {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    HasDerivAt (deriv (ldaRocCurve μ₀ μ₁ S Q Λ))
      ((gaussianPDFReal 0 1
            ((gaussianReal 0 1).quantile (1 - u) -
              ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
                ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) /
          (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (1 - u))) ^ 2) *
        (deriv (gaussianPDFReal 0 1) ((gaussianReal 0 1).quantile (1 - u)) /
            gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (1 - u)) -
          deriv (gaussianPDFReal 0 1)
              ((gaussianReal 0 1).quantile (1 - u) -
                ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
                  ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) /
            gaussianPDFReal 0 1
              ((gaussianReal 0 1).quantile (1 - u) -
                ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
                  ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖))) u := by
  set δ : ℝ := ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
    ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖
  set q : ℝ := (gaussianReal 0 1).quantile (1 - u)
  have hφq_ne : gaussianPDFReal 0 1 q ≠ 0 := (gaussianPDFReal_pos 0 1 q one_ne_zero).ne'
  have hφqδ_ne : gaussianPDFReal 0 1 (q - δ) ≠ 0 :=
    (gaussianPDFReal_pos 0 1 (q - δ) one_ne_zero).ne'
  have hsub : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1) u :=
    (hasDerivAt_id' u).const_sub 1
  have hq : HasDerivAt (fun w : ℝ ↦ (gaussianReal 0 1).quantile (1 - w))
      ((gaussianPDFReal 0 1 q)⁻¹ * -1) u :=
    HasDerivAt.comp u (hasDerivAt_quantile_gaussianReal_zero_one (one_sub_mem_Ioo hu)) hsub
  have hpdf (z : ℝ) : HasDerivAt (gaussianPDFReal 0 1) (deriv (gaussianPDFReal 0 1) z) z :=
    (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z).differentiableAt.hasDerivAt
  have hnum : HasDerivAt
      (fun w : ℝ ↦ gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (1 - w) - δ))
      (deriv (gaussianPDFReal 0 1) (q - δ) * ((gaussianPDFReal 0 1 q)⁻¹ * -1)) u :=
    HasDerivAt.comp (h₂ := gaussianPDFReal 0 1) u (hpdf (q - δ)) (hq.sub_const δ)
  have hden : HasDerivAt
      (fun w : ℝ ↦ gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (1 - w)))
      (deriv (gaussianPDFReal 0 1) q * ((gaussianPDFReal 0 1 q)⁻¹ * -1)) u :=
    HasDerivAt.comp (h₂ := gaussianPDFReal 0 1) u (hpdf q) hq
  have hquot := hnum.div hden hφq_ne
  have hval :
      (deriv (gaussianPDFReal 0 1) (q - δ) * ((gaussianPDFReal 0 1 q)⁻¹ * -1) *
            gaussianPDFReal 0 1 q -
          gaussianPDFReal 0 1 (q - δ) *
            (deriv (gaussianPDFReal 0 1) q * ((gaussianPDFReal 0 1 q)⁻¹ * -1))) /
        gaussianPDFReal 0 1 q ^ 2 =
      (gaussianPDFReal 0 1 (q - δ) / gaussianPDFReal 0 1 q ^ 2) *
        (deriv (gaussianPDFReal 0 1) q / gaussianPDFReal 0 1 q -
          deriv (gaussianPDFReal 0 1) (q - δ) / gaussianPDFReal 0 1 (q - δ)) := by
    field_simp [hφq_ne, hφqδ_ne]
    ring
  rw [hval] at hquot
  refine hquot.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with w hw
  exact deriv_ldaRocCurve_eq μ₀ μ₁ S Q Λ hw

/-- `deriv` form of the logarithmic-derivative second-derivative formula for `ldaRocCurve` on
$(0, 1)$. -/
theorem deriv_deriv_ldaRocCurve_eq_logDeriv {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    deriv (deriv (ldaRocCurve μ₀ μ₁ S Q Λ)) u =
      (gaussianPDFReal 0 1
            ((gaussianReal 0 1).quantile (1 - u) -
              ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
                ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) /
          (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (1 - u))) ^ 2) *
        (deriv (gaussianPDFReal 0 1) ((gaussianReal 0 1).quantile (1 - u)) /
            gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (1 - u)) -
          deriv (gaussianPDFReal 0 1)
              ((gaussianReal 0 1).quantile (1 - u) -
                ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
                  ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) /
            gaussianPDFReal 0 1
              ((gaussianReal 0 1).quantile (1 - u) -
                ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
                  ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖)) :=
  (hasDerivAt_deriv_ldaRocCurve_logDeriv μ₀ μ₁ S Q Λ hu).deriv

/-- Logarithmic derivative identity $\frac{\phi'(t)}{\phi(t)} = -t$ for the standard normal
probability density function $\phi = \mathrm{gaussianPDFReal}\;0\;1$. -/
theorem deriv_gaussianPDFReal_zero_one_div (t : ℝ) :
    deriv (gaussianPDFReal 0 1) t / gaussianPDFReal 0 1 t = -t := by
  have hd : deriv (gaussianPDFReal 0 1) t = -t * gaussianPDFReal 0 1 t := by
    simpa using (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t).deriv
  rw [hd, mul_div_cancel_right₀ _ (gaussianPDFReal_pos 0 1 t one_ne_zero).ne']

/-- Second derivative of `ldaRocCurve` at $u \in (0, 1)$:
$\frac{d^2}{du^2}\mathrm{ldaRocCurve}(u) =
-\frac{\phi(\Phi^{-1}(1 - u) - \delta)}{\phi(\Phi^{-1}(1 - u))^2}\,\delta$. -/
theorem hasDerivAt_deriv_ldaRocCurve {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    HasDerivAt (deriv (ldaRocCurve μ₀ μ₁ S Q Λ))
      (-(gaussianPDFReal 0 1
            ((gaussianReal 0 1).quantile (1 - u) -
              ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
                ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) /
          (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (1 - u))) ^ 2) *
        (⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
          ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖)) u := by
  convert hasDerivAt_deriv_ldaRocCurve_logDeriv μ₀ μ₁ S Q Λ hu using 1
  rw [deriv_gaussianPDFReal_zero_one_div, deriv_gaussianPDFReal_zero_one_div]
  ring

/-- Closed-form expression for `deriv (deriv (ldaRocCurve μ₀ μ₁ S Q Λ)) u` at $u \in (0, 1)$. -/
theorem deriv_deriv_ldaRocCurve_eq {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    deriv (deriv (ldaRocCurve μ₀ μ₁ S Q Λ)) u =
      -(gaussianPDFReal 0 1
            ((gaussianReal 0 1).quantile (1 - u) -
              ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
                ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) /
          (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (1 - u))) ^ 2) *
        (⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
          ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) :=
  (hasDerivAt_deriv_ldaRocCurve μ₀ μ₁ S Q Λ hu).deriv

/-- For positive-definite covariance $S$, spectral decomposition $S = Q \Lambda Q^T$, and distinct
class means $\mu_1 \neq \mu_0$, the second derivative of `ldaRocCurve` is strictly negative at
every $u \in (0, 1)$. -/
theorem deriv2_ldaRocCurve_neg {n : ℕ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    deriv (deriv (ldaRocCurve μ₀ μ₁ S Q Λ)) u < 0 := by
  rw [deriv_deriv_ldaRocCurve_eq μ₀ μ₁ S Q Λ hu]
  have hδ : 0 < ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
      ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖ :=
    ldaSeparation_pos hS hspec hμ
  have hnum : 0 < gaussianPDFReal 0 1
      ((gaussianReal 0 1).quantile (1 - u) -
        ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
          ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) :=
    gaussianPDFReal_pos 0 1 _ one_ne_zero
  have hden : 0 < (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (1 - u))) ^ 2 :=
    sq_pos_of_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero)
  have hprod : 0 < (gaussianPDFReal 0 1
      ((gaussianReal 0 1).quantile (1 - u) -
        ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
          ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) /
      (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (1 - u))) ^ 2) *
      (⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
        ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖) :=
    mul_pos (div_pos hnum hden) hδ
  linarith

/-- The LDA ROC curve is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_ldaRocCurve {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) :
    StrictMonoOn (ldaRocCurve μ₀ μ₁ S Q Λ) (Set.Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) (continuousOn_ldaRocCurve μ₀ μ₁ S Q Λ) ?_
  intro u hu
  rw [interior_Ioo] at hu
  exact deriv_ldaRocCurve_pos μ₀ μ₁ S Q Λ hu

/-- For positive-definite covariance $S$, spectral decomposition $S = Q \Lambda Q^T$, and distinct
class means $\mu_1 \neq \mu_0$, the LDA ROC curve is strictly concave on $(0, 1)$. -/
theorem strictConcaveOn_ldaRocCurve {n : ℕ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) :
    StrictConcaveOn ℝ (Set.Ioo 0 1) (ldaRocCurve μ₀ μ₁ S Q Λ) :=
  strictConcaveOn_of_deriv2_neg' (convex_Ioo 0 1) (continuousOn_ldaRocCurve μ₀ μ₁ S Q Λ)
    fun _ hu ↦ deriv2_ldaRocCurve_neg hS hspec hμ hu

/-- For positive-definite covariance $S$, spectral decomposition $S = Q \Lambda Q^T$, and distinct
class means $\mu_1 \neq \mu_0$, the LDA ROC curve is concave on $(0, 1)$. -/
theorem concaveOn_ldaRocCurve {n : ℕ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) :
    ConcaveOn ℝ (Set.Ioo 0 1) (ldaRocCurve μ₀ μ₁ S Q Λ) :=
  (strictConcaveOn_ldaRocCurve hS hspec hμ).concaveOn

/-- Combined monotonicity and concavity of the LDA ROC curve on $(0, 1)$. -/
theorem strictMonoOn_and_concaveOn_ldaRocCurve {n : ℕ} {μ₀ μ₁ : EuclideanSpace ℝ (Fin n)}
    {S Q Λ : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hspec : IsSpectralDecomp S Q Λ)
    (hμ : μ₁ ≠ μ₀) :
    StrictMonoOn (ldaRocCurve μ₀ μ₁ S Q Λ) (Set.Ioo 0 1) ∧
      ConcaveOn ℝ (Set.Ioo 0 1) (ldaRocCurve μ₀ μ₁ S Q Λ) :=
  ⟨strictMonoOn_ldaRocCurve μ₀ μ₁ S Q Λ, concaveOn_ldaRocCurve hS hspec hμ⟩

/-- As the false positive rate $u$ approaches $0$ from above, $\mathrm{ldaRocCurve}(u) \to 0$. -/
theorem tendsto_ldaRocCurve_nhdsGT_zero {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto (ldaRocCurve μ₀ μ₁ S Q Λ) (𝓝[>] 0) (𝓝 0) := by
  set δ : ℝ := ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
    ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖
  have hsub : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝 0) (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      simp only [Set.mem_Iio]
      linarith
  have hquant : Tendsto (gaussianReal 0 1).quantile (𝓝[<] 1) atTop :=
    EReal.tendsto_coe_nhds_top_iff.mp
      (Measure.tendsto_quantile_nhdsLT_one_of_cdf_lt_one (gaussianReal 0 1)
        (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero))
  have hshift : Tendsto (fun x : ℝ ↦ x - δ) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-δ) tendsto_id
  have hcdf : Tendsto
      (fun u : ℝ ↦ cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - u) - δ))
      (𝓝[>] 0) (𝓝 1) :=
    (tendsto_cdf_atTop (gaussianReal 0 1)).comp (hshift.comp (hquant.comp hsub))
  rw [funext (ldaRocCurve_def μ₀ μ₁ S Q Λ)]
  have hlim : Tendsto
      (fun u : ℝ ↦ 1 - cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - u) - δ))
      (𝓝[>] 0) (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub hcdf
  rwa [sub_self] at hlim

/-- As the false positive rate $u$ approaches $1$ from below, $\mathrm{ldaRocCurve}(u) \to 1$. -/
theorem tendsto_ldaRocCurve_nhdsLT_one {n : ℕ} (μ₀ μ₁ : EuclideanSpace ℝ (Fin n))
    (S Q Λ : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto (ldaRocCurve μ₀ μ₁ S Q Λ) (𝓝[<] 1) (𝓝 1) := by
  set δ : ℝ := ⟪ldaAlpha μ₀ μ₁ S, μ₁ - μ₀⟫ /
    ‖(CFC.sqrt Λ * Qᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ S)‖
  have hsub : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u (hu : u < 1)
      simp only [Set.mem_Ioi]
      linarith
  have hquant : Tendsto (gaussianReal 0 1).quantile (𝓝[>] 0) atBot :=
    EReal.tendsto_coe_nhds_bot_iff.mp
      (Measure.tendsto_quantile_nhdsGT_zero_of_cdf_pos (gaussianReal 0 1)
        (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero))
  have hshift : Tendsto (fun x : ℝ ↦ x - δ) atBot atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-δ) tendsto_id
  have hcdf : Tendsto
      (fun u : ℝ ↦ cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - u) - δ))
      (𝓝[<] 1) (𝓝 0) :=
    (tendsto_cdf_atBot (gaussianReal 0 1)).comp (hshift.comp (hquant.comp hsub))
  rw [funext (ldaRocCurve_def μ₀ μ₁ S Q Λ)]
  have hlim : Tendsto
      (fun u : ℝ ↦ 1 - cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - u) - δ))
      (𝓝[<] 1) (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hcdf
  rwa [sub_zero] at hlim

/-! ### Non-degenerate concrete two-dimensional benchmark instantiation -/

/-- Joint consistency and non-vacuity witness on $\mathbb{R}^2$: two distinct class means
$\mu_0 = 0$ and $\mu_1 = e_0$ with identity covariance $S = I_2$ satisfy all LDA spectral and
prior hypotheses simultaneously, yielding a strictly increasing, strictly concave ROC curve over
$(0, 1)$ with AUC strictly in $(1 / 2, 1)$. -/
theorem exists_twoDim_ldaRocCurve_benchmark :
    ∃ (p₀ p₁ : ℝ) (μ₀ μ₁ : EuclideanSpace ℝ (Fin 2)) (S Q Λ : Matrix (Fin 2) (Fin 2) ℝ),
      0 < p₀ ∧ 0 < p₁ ∧ p₀ + p₁ = 1 ∧ S.PosDef ∧ IsSpectralDecomp S Q Λ ∧ μ₁ ≠ μ₀ ∧
      rocCurveSet (ldaLaw p₀ p₁ μ₀ μ₁ S) (ldaScore μ₀ μ₁ S) ldaThresholdSpace =
        (fun u ↦ (u, ldaRocCurve μ₀ μ₁ S Q Λ u)) '' Set.Ioo 0 1 ∧
      StrictMonoOn (ldaRocCurve μ₀ μ₁ S Q Λ) (Set.Ioo 0 1) ∧
      StrictConcaveOn ℝ (Set.Ioo 0 1) (ldaRocCurve μ₀ μ₁ S Q Λ) ∧
      (1 / 2 < ldaAuc μ₀ μ₁ S Q Λ ∧ ldaAuc μ₀ μ₁ S Q Λ < 1) ∧
      ldaAuc μ₀ μ₁ S Q Λ = cdf (gaussianReal 0 1) (1 / √2) := by
  let μ₀ : EuclideanSpace ℝ (Fin 2) := 0
  let μ₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hS : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hspec : IsSpectralDecomp (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 :=
    isSpectralDecomp_of_orthogonal_isDiag_eq (Submonoid.one_mem _) Matrix.isDiag_one (by simp)
  have hμ : μ₁ ≠ μ₀ := by
    intro h
    have hinner : ⟪μ₁, μ₁⟫ = ⟪μ₀, μ₁⟫ := by rw [h]
    simp [μ₀, μ₁] at hinner
  have hdelta : ⟪ldaAlpha μ₀ μ₁ 1, μ₁ - μ₀⟫ /
      ‖(CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).toEuclideanLin
        (ldaAlpha μ₀ μ₁ 1)‖ = 1 := by
    have hnorm : ‖(CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ 1)‖ = 1 := by
      have hsq : ‖(CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) *
          (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ 1)‖ ^ 2 = 1 := by
        rw [norm_sqrt_mul_transpose_toEuclideanLin_sq hS.posSemidef hspec]
        simp [ldaAlpha_def, μ₀, μ₁]
      nlinarith [norm_nonneg ((CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).toEuclideanLin (ldaAlpha μ₀ μ₁ 1))]
    rw [hnorm, div_one]
    simp [ldaAlpha_def, μ₀, μ₁]
  have hauc : ldaAuc μ₀ μ₁ 1 1 1 = cdf (gaussianReal 0 1) (1 / √2) := by
    rw [ldaAuc_eq_cdf_div_sqrt_two, hdelta]
  exact ⟨1 / 2, 1 / 2, μ₀, μ₁, 1, 1, 1, by norm_num, by norm_num, by norm_num, hS, hspec, hμ,
    rocCurveSet_ldaLaw_eq_image (by norm_num) (by norm_num) hS hspec hμ,
    strictMonoOn_ldaRocCurve μ₀ μ₁ 1 1 1,
    strictConcaveOn_ldaRocCurve hS hspec hμ,
    ldaAuc_mem_Ioo hS hspec hμ,
    hauc⟩

end Papers.arxiv_2507_18307
