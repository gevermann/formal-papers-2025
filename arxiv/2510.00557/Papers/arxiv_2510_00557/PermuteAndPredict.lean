module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvyn K. Bladen, D. Richard Cutler, Alan
   Wisler, "Mathematical Theory of Collinearity Effects on Machine Learning Variable Importance
   Measures", arXiv:2510.00557 (v1), https://arxiv.org/abs/2510.00557. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00557.LatentModel

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Permute-and-Predict Variable Importance, Collinearity Invariance, and Small-Sample Bias

Formalization under standard Lean axioms of the Permute-and-Predict (PaP) variable importance
functional, population and sample-matrix closed-form derivations under the equicorrelated latent
linear regression model, uniform random permutation fixed-point combinatorics, Bessel-type
finite-sample adjustment, standardization invariance, Drop-and-Predict comparison, and negative
coefficient sign analysis from `arXiv:2510.00557v1`.

## Main declarations

- **General loss-difference PaP functional & coordinate/column perturbations**:
  `Papers.arxiv_2510_00557.papImportance`, `Papers.arxiv_2510_00557.replaceCoord`,
  `Papers.arxiv_2510_00557.replaceCoord_dotProduct`, `Papers.arxiv_2510_00557.permuteColumn`,
  `Papers.arxiv_2510_00557.permuteColumn_mulVec_apply`,
  `Papers.arxiv_2510_00557.popPapImportance`, `Papers.arxiv_2510_00557.samplePapImportance`.
- **Population permuted validation MSE & closed-form PaP importance**:
  `Papers.arxiv_2510_00557.popMseLoss_replaceCoord_eq`,
  `Papers.arxiv_2510_00557.popPapImportance_dotProduct_eq_abs`,
  `Papers.arxiv_2510_00557.popPapImportance_latentPredictors_eq_abs_variance`,
  `Papers.arxiv_2510_00557.popPapImportance_latentPredictors_eq_abs`,
  `Papers.arxiv_2510_00557.popPapImportance_latentPredictors_of_nonneg_variance`,
  `Papers.arxiv_2510_00557.popPapImportance_latentPredictors_of_nonneg`,
  `Papers.arxiv_2510_00557.popPapImportance_twoLatentVectors_eq_abs`,
  `Papers.arxiv_2510_00557.popPapImportance_twoLatentVectors_of_nonneg`.
- **Sample-matrix permuted MSE, fixed-point combinatorics & Bessel small-sample adjustment**:
  `Papers.arxiv_2510_00557.sampleMseLoss_permuteColumn_eq`,
  `Papers.arxiv_2510_00557.samplePapImportance_permuteColumn_eq_abs`,
  `Papers.arxiv_2510_00557.sampleMseLoss_permuteColumn_of_derangement`,
  `Papers.arxiv_2510_00557.samplePapImportance_of_derangement`,
  `Papers.arxiv_2510_00557.samplePapImportance_of_derangement_of_nonneg`,
  `Papers.arxiv_2510_00557.exists_derangement_fin`,
  `Papers.arxiv_2510_00557.sum_card_fixedPoints_perm_fin`,
  `Papers.arxiv_2510_00557.sum_card_movedPoints_perm_fin`,
  `Papers.arxiv_2510_00557.uniformPerm_expected_sampleMseLoss_diff`,
  `Papers.arxiv_2510_00557.sqrt_uniformPerm_expected_sampleMseLoss_diff`,
  `Papers.arxiv_2510_00557.besselAdjustedPap`,
  `Papers.arxiv_2510_00557.tendsto_besselAdjustedPap_atTop`.
- **Drop-and-Predict comparison & predictor standardization invariance**:
  `Papers.arxiv_2510_00557.dropCoord`, `Papers.arxiv_2510_00557.popDapImportance`,
  `Papers.arxiv_2510_00557.popMseLoss_dropCoord_eq`,
  `Papers.arxiv_2510_00557.popMseLoss_replaceCoord_sub_eq_two_mul_dropCoord_sub`,
  `Papers.arxiv_2510_00557.popPapImportance_eq_sqrt_two_mul_popDapImportance`,
  `Papers.arxiv_2510_00557.popPapImportance_of_variance_eq_one`,
  `Papers.arxiv_2510_00557.standardizedLatentPredictors`,
  `Papers.arxiv_2510_00557.popPapImportance_standardizedLatentPredictors_eq_abs`.
- **Negative-slope Gaussian product-space counterexample**:
  `Papers.arxiv_2510_00557.negSlopeSampleSpace`, `Papers.arxiv_2510_00557.negSlopeMeasure`,
  `Papers.arxiv_2510_00557.negSlopeSamplePapImportance_eq_abs_formula`,
  `Papers.arxiv_2510_00557.negSlopeSamplePapImportance_ne_unabs_formula`.

## Source correspondence

From `main.tex` (`arXiv:2510.00557v1`):

- `\label{ss2:pap}`, `\label{eq:pap_og}`:
  `papImportance`, `replaceCoord`, `replaceCoord_dotProduct`, `permuteColumn`,
  `permuteColumn_mulVec_apply`, `popPapImportance`, `samplePapImportance`.
- `\label{eq:pap_perm}`:
  `popMseLoss_replaceCoord_eq`, `sampleMseLoss_permuteColumn_eq`,
  `sampleMseLoss_permuteColumn_of_derangement`.
- `\label{th:pap}`, `\label{eq:pap}`:
  `popPapImportance_latentPredictors_eq_abs_variance`, `popPapImportance_latentPredictors_eq_abs`,
  `popPapImportance_latentPredictors_of_nonneg_variance`,
  `popPapImportance_latentPredictors_of_nonneg`, `popPapImportance_twoLatentVectors_eq_abs`,
  `popPapImportance_twoLatentVectors_of_nonneg`, `samplePapImportance_of_derangement`,
  `samplePapImportance_of_derangement_of_nonneg`.
- Concluding remarks of `\label{ss2:pap}` (standardization invariance and Drop-and-Predict):
  `popPapImportance_of_variance_eq_one`, `standardizedLatentPredictors`,
  `variance_standardizedLatentPredictors_eq_one`,
  `popPapImportance_standardizedLatentPredictors_eq_abs`, `dropCoord`, `popDapImportance`,
  `popMseLoss_dropCoord_eq`, `popMseLoss_replaceCoord_sub_eq_two_mul_dropCoord_sub`,
  `popPapImportance_eq_sqrt_two_mul_popDapImportance`.
- `\label{s3:ss_bias}`, `\label{eq:pap_bias}`:
  `sum_card_fixedPoints_perm_fin`, `sum_card_movedPoints_perm_fin`,
  `uniformPerm_expected_sampleMseLoss_diff`, `sqrt_uniformPerm_expected_sampleMseLoss_diff`,
  `besselAdjustedPap`, `besselAdjustedPap_of_nonneg`, `besselAdjustedPap_mono`,
  `tendsto_besselAdjustedPap_atTop`.

## Formalization Notes

- **Principal square root and $|\beta_i|$ vs. $\beta_i$ in `\label{th:pap}` / `\label{eq:pap}`
  (and `\label{eq:pap_bias}`)**:
  In `arXiv:2510.00557v1`, `\label{def:pap}` defines $\mathrm{PaP}_i$ as the principal square root
  of the validation loss difference, which reduces under `\label{eq:imp_og}` and
  `\label{eq:pap_perm}` to $\sqrt{2\beta_i^2 \mathrm{Var}(\mathbf{x}^v_i)} =
  |\beta_i|\sqrt{2\mathrm{Var}(\mathbf{x}^v_i)}$. The displayed equation `\label{eq:pap}` (and
  similarly `\label{eq:pap_bias}`) omits the absolute value bars around $\beta_i$, writing
  $\beta_i\sqrt{2\mathrm{Var}(\mathbf{x}^v_i)} = \beta_i\sqrt{2(1 + (p - 1)\Delta^2)}$ (whereas the
  immediately following prose notes that $\mathrm{PaP}_i$ depends on "the magnitude of the
  coefficient $\beta_i$"). When $\beta_i < 0$ and $\mathrm{Var}(\mathbf{x}^v_i) > 0$, the literal
  displayed right-hand side is strictly negative while $\mathrm{PaP}_i > 0$. Both the general
  signed-magnitude formula with $|\beta_i|$ and the literal nonnegative-coefficient specialization
  ($0 \le \beta_i$) are proved below, together with a concrete Gaussian product-space
  counterexample (`negSlopeSamplePapImportance_ne_unabs_formula`) satisfying all standing
  assumptions ($p = 3$, $n = 2$, $\Delta = 1/2 \in [0, 1)$, $\varepsilon_k \sim \mathcal{N}(0, 0.1)$
  independent of $\mathbf{Z} \sim \mathcal{N}(\mathbf{0}, \mathbf{I})$, $\beta = (-1, -1, -1)$).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal

namespace Papers.arxiv_2510_00557

/-! ### 1. General Loss-Difference PaP Functional and Coordinate/Column Perturbations -/

section DefinitionsAndLinearDecomposition

/-- General Permute-and-Predict variable importance functional
$\sqrt{\mathscr{L}(\hat{f}_{\mathrm{perm}}, y) - \mathscr{L}(\hat{f}, y)}$ defined as the square
root of the excess validation loss induced by perturbing a predictor. -/
noncomputable def papImportance {α γ : Type*} (loss : γ → α → ℝ) (fHat fHatPerm : γ)
    (yVal : α) : ℝ :=
  √(loss fHatPerm yVal - loss fHat yVal)

lemma papImportance_def {α γ : Type*} (loss : γ → α → ℝ) (fHat fHatPerm : γ) (yVal : α) :
    papImportance loss fHat fHatPerm yVal = √(loss fHatPerm yVal - loss fHat yVal) := rfl

@[simp, grind =]
lemma papImportance_apply {α γ : Type*} (loss : γ → α → ℝ) (fHat fHatPerm : γ) (yVal : α) :
    papImportance loss fHat fHatPerm yVal = √(loss fHatPerm yVal - loss fHat yVal) := rfl

/-- `papImportance` is always nonnegative. -/
theorem papImportance_nonneg {α γ : Type*} (loss : γ → α → ℝ) (fHat fHatPerm : γ) (yVal : α) :
    0 ≤ papImportance loss fHat fHatPerm yVal :=
  Real.sqrt_nonneg _

/-- When the perturbed predictor coincides with the original predictor, `papImportance` vanishes. -/
lemma papImportance_self {α γ : Type*} (loss : γ → α → ℝ) (fHat : γ) (yVal : α) :
    papImportance loss fHat fHat yVal = 0 := by
  simp

/-- Whenever the perturbed loss does not exceed the baseline loss, `papImportance` equals zero. -/
lemma papImportance_eq_zero_of_le {α γ : Type*} {loss : γ → α → ℝ} {fHat fHatPerm : γ} {yVal : α}
    (hle : loss fHatPerm yVal ≤ loss fHat yVal) :
    papImportance loss fHat fHatPerm yVal = 0 := by
  rw [papImportance_def]
  exact Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hle)

/-- Squaring `papImportance` recovers the raw validation loss excess whenever the perturbed loss is
at least the baseline loss. -/
theorem sq_papImportance {α γ : Type*} {loss : γ → α → ℝ} {fHat fHatPerm : γ} {yVal : α}
    (hle : loss fHat yVal ≤ loss fHatPerm yVal) :
    papImportance loss fHat fHatPerm yVal ^ 2 = loss fHatPerm yVal - loss fHat yVal := by
  rw [papImportance_def]
  exact Real.sq_sqrt (sub_nonneg.mpr hle)

/-- Population coordinate replacement: replaces coordinate $i \in \kappa$ of a predictor vector
$x : \kappa \to \mathbb{R}$ by a scalar $x_{\mathrm{perm}} \in \mathbb{R}$, leaving all other
coordinates unchanged. -/
def replaceCoord {κ : Type*} [DecidableEq κ] (x : κ → ℝ) (i : κ) (xPerm : ℝ) : κ → ℝ :=
  Function.update x i xPerm

lemma replaceCoord_def {κ : Type*} [DecidableEq κ] (x : κ → ℝ) (i : κ) (xPerm : ℝ) :
    replaceCoord x i xPerm = Function.update x i xPerm := rfl

@[simp, grind =]
lemma replaceCoord_apply {κ : Type*} [DecidableEq κ] (x : κ → ℝ) (i : κ) (xPerm : ℝ) (j : κ) :
    replaceCoord x i xPerm j = if j = i then xPerm else x j := by
  rw [replaceCoord_def, Function.update_apply]

lemma replaceCoord_same {κ : Type*} [DecidableEq κ] (x : κ → ℝ) (i : κ) (xPerm : ℝ) :
    replaceCoord x i xPerm i = xPerm := by simp

lemma replaceCoord_of_ne {κ : Type*} [DecidableEq κ] (x : κ → ℝ) {i j : κ} (xPerm : ℝ)
    (hji : j ≠ i) : replaceCoord x i xPerm j = x j := by simp [hji]

@[simp]
lemma replaceCoord_self {κ : Type*} [DecidableEq κ] (x : κ → ℝ) (i : κ) :
    replaceCoord x i (x i) = x := by
  ext j
  by_cases hji : j = i <;> simp [hji]

/-- Linear-predictor decomposition under single-coordinate replacement:
$\mathrm{replaceCoord}(x, i, x_{\mathrm{perm}}) \cdot \hat{\beta} =
  x \cdot \hat{\beta} - \hat{\beta}_i x_i + \hat{\beta}_i x_{\mathrm{perm}}$. -/
theorem replaceCoord_dotProduct {κ : Type*} [Fintype κ] [DecidableEq κ] (x : κ → ℝ)
    (βHat : κ → ℝ) (i : κ) (xPerm : ℝ) :
    replaceCoord x i xPerm ⬝ᵥ βHat = x ⬝ᵥ βHat - βHat i * x i + βHat i * xPerm := by
  simp only [dotProduct]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ replaceCoord x i xPerm j * βHat j)
      (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ x j * βHat j) (Finset.mem_univ i)]
  have hrest : (∑ j ∈ Finset.univ.erase i, replaceCoord x i xPerm j * βHat j) =
      ∑ j ∈ Finset.univ.erase i, x j * βHat j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [replaceCoord_of_ne x xPerm (Finset.ne_of_mem_erase hj)]
  rw [replaceCoord_same, hrest]
  ring

/-- Sample-matrix single-column permutation: permutes column $i \in \kappa$ of an
$|\iota| \times |\kappa|$ validation design matrix $\mathbf{X}$ along $\pi \in \mathrm{Perm}(\iota)$
while leaving all remaining columns fixed. -/
def permuteColumn {ι κ : Type*} [DecidableEq κ] (X : Matrix ι κ ℝ) (i : κ)
    (π : Equiv.Perm ι) : Matrix ι κ ℝ :=
  Matrix.of fun k j ↦ if j = i then X (π k) i else X k j

lemma permuteColumn_def {ι κ : Type*} [DecidableEq κ] (X : Matrix ι κ ℝ) (i : κ)
    (π : Equiv.Perm ι) :
    permuteColumn X i π = Matrix.of fun k j ↦ if j = i then X (π k) i else X k j := rfl

@[simp, grind =]
lemma permuteColumn_apply {ι κ : Type*} [DecidableEq κ] (X : Matrix ι κ ℝ) (i : κ)
    (π : Equiv.Perm ι) (k : ι) (j : κ) :
    permuteColumn X i π k j = if j = i then X (π k) i else X k j := rfl

/-- Permuting column $i$ by the identity permutation leaves the design matrix unchanged. -/
@[simp]
theorem permuteColumn_refl {ι κ : Type*} [DecidableEq κ] (X : Matrix ι κ ℝ) (i : κ) :
    permuteColumn X i 1 = X := by
  ext k j
  by_cases hji : j = i <;> simp [hji]

/-- Permuting column $i$ by $\pi$ and then by $\pi^{-1}$ recovers the original matrix. -/
@[simp]
theorem permuteColumn_symm_permuteColumn {ι κ : Type*} [DecidableEq κ] (X : Matrix ι κ ℝ)
    (i : κ) (π : Equiv.Perm ι) : permuteColumn (permuteColumn X i π) i π⁻¹ = X := by
  ext k j
  by_cases hji : j = i <;> simp [hji]

/-- Row $k$ of `permuteColumn X i π` equals `replaceCoord` applied to row $k$ of `X` with
replacement value `X (π k) i`. -/
lemma permuteColumn_row {ι κ : Type*} [DecidableEq κ] (X : Matrix ι κ ℝ) (i : κ)
    (π : Equiv.Perm ι) (k : ι) :
    (fun j : κ ↦ permuteColumn X i π k j) = replaceCoord (fun j : κ ↦ X k j) i (X (π k) i) := by
  ext j; simp

/-- Observation-wise linear prediction decomposition under single-column permutation:
$(\mathbf{X}_{\pi(i)} \hat{\beta})_k =
  (\mathbf{X} \hat{\beta})_k - \hat{\beta}_i X_{k,i} + \hat{\beta}_i X_{\pi(k), i}$. -/
theorem permuteColumn_mulVec_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (βHat : κ → ℝ) (i : κ) (π : Equiv.Perm ι) (k : ι) :
    (permuteColumn X i π *ᵥ βHat) k =
      (X *ᵥ βHat) k - βHat i * X k i + βHat i * X (π k) i := by
  change (fun j : κ ↦ permuteColumn X i π k j) ⬝ᵥ βHat =
    (fun j : κ ↦ X k j) ⬝ᵥ βHat - βHat i * X k i + βHat i * X (π k) i
  rw [permuteColumn_row, replaceCoord_dotProduct]

/-- Population mean-squared-error specialization of `papImportance` for predictor random vector
$X : \Omega \to (\kappa \to \mathbb{R})$, coordinate $i \in \kappa$, permuted coordinate random
variable $X_{\mathrm{perm}} : \Omega \to \mathbb{R}$, and response $Y : \Omega \to \mathbb{R}$. -/
noncomputable def popPapImportance {Ω κ : Type*} [MeasurableSpace Ω] [DecidableEq κ]
    (fHat : (κ → ℝ) → ℝ) (X : Ω → (κ → ℝ)) (i : κ) (XPerm : Ω → ℝ) (Y : Ω → ℝ)
    (μ : Measure Ω) : ℝ :=
  papImportance
    (fun (g : (κ → ℝ) × ℝ → ℝ) y ↦ popMseLoss g (fun ω ↦ (X ω, XPerm ω)) y μ)
    (fun x ↦ fHat x.1) (fun x ↦ fHat (replaceCoord x.1 i x.2)) Y

lemma popPapImportance_eq_papImportance {Ω κ : Type*} [MeasurableSpace Ω] [DecidableEq κ]
    (fHat : (κ → ℝ) → ℝ) (X : Ω → (κ → ℝ)) (i : κ) (XPerm : Ω → ℝ) (Y : Ω → ℝ)
    (μ : Measure Ω) :
    popPapImportance fHat X i XPerm Y μ =
      papImportance (fun (g : (κ → ℝ) × ℝ → ℝ) y ↦ popMseLoss g (fun ω ↦ (X ω, XPerm ω)) y μ)
        (fun x ↦ fHat x.1) (fun x ↦ fHat (replaceCoord x.1 i x.2)) Y := rfl

lemma popPapImportance_def {Ω κ : Type*} [MeasurableSpace Ω] [DecidableEq κ]
    (fHat : (κ → ℝ) → ℝ) (X : Ω → (κ → ℝ)) (i : κ) (XPerm : Ω → ℝ) (Y : Ω → ℝ)
    (μ : Measure Ω) :
    popPapImportance fHat X i XPerm Y μ =
      √(popMseLoss (fun x : (κ → ℝ) × ℝ ↦ fHat (replaceCoord x.1 i x.2))
          (fun ω ↦ (X ω, XPerm ω)) Y μ - popMseLoss fHat X Y μ) := by
  rw [popPapImportance, papImportance_def]
  repeat rw [popMseLoss_def]

@[simp, grind =]
lemma popPapImportance_apply {Ω κ : Type*} [MeasurableSpace Ω] [DecidableEq κ]
    (fHat : (κ → ℝ) → ℝ) (X : Ω → (κ → ℝ)) (i : κ) (XPerm : Ω → ℝ) (Y : Ω → ℝ)
    (μ : Measure Ω) :
    popPapImportance fHat X i XPerm Y μ =
      √(popMseLoss (fun x : (κ → ℝ) × ℝ ↦ fHat (replaceCoord x.1 i x.2))
          (fun ω ↦ (X ω, XPerm ω)) Y μ - popMseLoss fHat X Y μ) :=
  popPapImportance_def fHat X i XPerm Y μ

theorem popPapImportance_nonneg {Ω κ : Type*} [MeasurableSpace Ω] [DecidableEq κ]
    (fHat : (κ → ℝ) → ℝ) (X : Ω → (κ → ℝ)) (i : κ) (XPerm : Ω → ℝ) (Y : Ω → ℝ)
    (μ : Measure Ω) : 0 ≤ popPapImportance fHat X i XPerm Y μ :=
  papImportance_nonneg _ _ _ _

/-- Sample-matrix mean-squared-error specialization of `papImportance` for a learned predictor
$\hat{f} : \mathrm{Matrix}\,\iota\,\kappa\,\mathbb{R} \to (\iota \to \mathbb{R})$, random validation
matrix $\mathbf{X}$, column $i \in \kappa$, row permutation $\pi \in \mathrm{Perm}(\iota)$, and
response vector $\mathbf{y}$. -/
noncomputable def samplePapImportance {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq κ] (fHat : Matrix ι κ ℝ → (ι → ℝ)) (X : Ω → Matrix ι κ ℝ) (i : κ)
    (π : Equiv.Perm ι) (y : Ω → (ι → ℝ)) (μ : Measure Ω) : ℝ :=
  papImportance (fun g yv ↦ sampleMseLoss g X yv μ)
    fHat (fun M ↦ fHat (permuteColumn M i π)) y

lemma samplePapImportance_def {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq κ]
    (fHat : Matrix ι κ ℝ → (ι → ℝ)) (X : Ω → Matrix ι κ ℝ) (i : κ) (π : Equiv.Perm ι)
    (y : Ω → (ι → ℝ)) (μ : Measure Ω) :
    samplePapImportance fHat X i π y μ =
      papImportance (fun g yv ↦ sampleMseLoss g X yv μ)
        fHat (fun M ↦ fHat (permuteColumn M i π)) y := rfl

@[simp, grind =]
lemma samplePapImportance_apply {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq κ]
    (fHat : Matrix ι κ ℝ → (ι → ℝ)) (X : Ω → Matrix ι κ ℝ) (i : κ) (π : Equiv.Perm ι)
    (y : Ω → (ι → ℝ)) (μ : Measure Ω) :
    samplePapImportance fHat X i π y μ =
      √(sampleMseLoss (fun M ↦ fHat (permuteColumn M i π)) X y μ -
        sampleMseLoss fHat X y μ) := by
  rw [samplePapImportance_def, papImportance_def]

theorem samplePapImportance_nonneg {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq κ]
    (fHat : Matrix ι κ ℝ → (ι → ℝ)) (X : Ω → Matrix ι κ ℝ) (i : κ) (π : Equiv.Perm ι)
    (y : Ω → (ι → ℝ)) (μ : Measure Ω) : 0 ≤ samplePapImportance fHat X i π y μ :=
  papImportance_nonneg _ _ _ _

lemma samplePapImportance_refl {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq κ]
    (fHat : Matrix ι κ ℝ → (ι → ℝ)) (X : Ω → Matrix ι κ ℝ) (i : κ) (y : Ω → (ι → ℝ))
    (μ : Measure Ω) : samplePapImportance fHat X i 1 y μ = 0 := by
  simp

end DefinitionsAndLinearDecomposition

/-! ### 2. Population Permuted Validation MSE and Closed-Form PaP Importance -/

section PopulationPermutedMSEAndClosedForm

private lemma popMseLoss_dotProduct_of_eq {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype κ] (X : Ω → (κ → ℝ)) {βHat β : κ → ℝ} {ε : Ω → ℝ} (hβ : βHat = β)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) :
    popMseLoss (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) X (fun ω ↦ X ω ⬝ᵥ β + ε ω) μ = variance ε μ := by
  subst hβ
  rw [popMseLoss_def]
  have hsq : ∀ ω, (X ω ⬝ᵥ βHat - (X ω ⬝ᵥ βHat + ε ω)) ^ 2 = ε ω ^ 2 := fun _ ↦ by ring
  simp_rw [hsq]
  exact (variance_of_integral_eq_zero hεL2.aemeasurable hεMean).symm

/-- Second moment of $-b U + b V - \varepsilon$ for centered pairwise-independent `L²` random
variables $U, V, \varepsilon$ on a probability space. -/
private lemma integral_sq_permuted_residual {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U V ε : Ω → ℝ} (b : ℝ)
    (hUL2 : MemLp U 2 μ) (hVL2 : MemLp V 2 μ) (hεL2 : MemLp ε 2 μ)
    (hUMean : ∫ ω, U ω ∂μ = 0) (hVMean : ∫ ω, V ω ∂μ = 0) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hIndepUV : U ⟂ᵢ[μ] V) (hIndepUε : U ⟂ᵢ[μ] ε) (hIndepVε : V ⟂ᵢ[μ] ε) :
    ∫ ω, (-b * U ω + b * V ω - ε ω) ^ 2 ∂μ =
      variance ε μ + b ^ 2 * (variance U μ + variance V μ) := by
  let A : Ω → ℝ := fun ω ↦ -b * U ω
  let B : Ω → ℝ := fun ω ↦ b * V ω
  have hAL2 : MemLp A 2 μ := hUL2.const_mul (-b)
  have hBL2 : MemLp B 2 μ := hVL2.const_mul b
  have hABL2 : MemLp (A + B) 2 μ := hAL2.add hBL2
  have hResL2 : MemLp (A + B - ε) 2 μ := hABL2.sub hεL2
  have hAMean : ∫ ω, A ω ∂μ = 0 := by
    change ∫ ω, -b * U ω ∂μ = 0; rw [integral_const_mul, hUMean, mul_zero]
  have hBMean : ∫ ω, B ω ∂μ = 0 := by
    change ∫ ω, b * V ω ∂μ = 0; rw [integral_const_mul, hVMean, mul_zero]
  have hABMean : ∫ ω, (A + B) ω ∂μ = 0 := by
    change ∫ ω, (A ω + B ω) ∂μ = 0
    rw [integral_add (hAL2.integrable one_le_two) (hBL2.integrable one_le_two), hAMean, hBMean,
      add_zero]
  have hResMean : ∫ ω, (A + B - ε) ω ∂μ = 0 := by
    change ∫ ω, ((A + B) ω - ε ω) ∂μ = 0
    rw [integral_sub (hABL2.integrable one_le_two) (hεL2.integrable one_le_two), hABMean, hεMean,
      sub_zero]
  have hpt : ∀ ω, (-b * U ω + b * V ω - ε ω) ^ 2 = (A + B - ε) ω ^ 2 := fun _ ↦ rfl
  simp_rw [hpt]
  rw [← variance_of_integral_eq_zero hResL2.aemeasurable hResMean, variance_sub hABL2 hεL2,
    covariance_add_left hAL2 hBL2 hεL2, variance_add hAL2 hBL2]
  have hcovAε : covariance A ε μ = 0 := by
    change covariance (fun ω ↦ -b * U ω) ε μ = 0
    rw [covariance_const_mul_left, hIndepUε.covariance_eq_zero hUL2 hεL2, mul_zero]
  have hcovBε : covariance B ε μ = 0 := by
    change covariance (fun ω ↦ b * V ω) ε μ = 0
    rw [covariance_const_mul_left, hIndepVε.covariance_eq_zero hVL2 hεL2, mul_zero]
  have hcovAB : covariance A B μ = 0 := by
    change covariance (fun ω ↦ -b * U ω) (fun ω ↦ b * V ω) μ = 0
    rw [covariance_const_mul_left, covariance_const_mul_right,
      hIndepUV.covariance_eq_zero hUL2 hVL2, mul_zero, mul_zero]
  have hvarA : variance A μ = b ^ 2 * variance U μ := by
    change variance (fun ω ↦ -b * U ω) μ = b ^ 2 * variance U μ; rw [variance_const_mul, neg_sq]
  have hvarB : variance B μ = b ^ 2 * variance V μ := by
    change variance (fun ω ↦ b * V ω) μ = b ^ 2 * variance V μ; rw [variance_const_mul]
  rw [hcovAε, hcovBε, hcovAB, hvarA, hvarB]
  ring

/-- Population permuted validation MSE under exact parameter recovery ($\hat{\beta} = \beta$) and
centered pairwise-independent $X_i$, $X_{\mathrm{perm}}$, and $\varepsilon$ with matching variance
$\mathrm{Var}(X_{\mathrm{perm}}) = \mathrm{Var}(X_i)$:
$\mathrm{MSE}(\hat{f}(X_{\pi(i)}), Y) =
  \mathrm{Var}(\varepsilon) + 2 \hat{\beta}_i^2 \mathrm{Var}(X_i)$. -/
theorem popMseLoss_replaceCoord_eq {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {X : Ω → (κ → ℝ)} {XPerm : Ω → ℝ}
    {ε : Ω → ℝ} {βHat β : κ → ℝ} {i : κ} (hβ : βHat = β)
    (hXiL2 : MemLp (fun ω ↦ X ω i) 2 μ) (hXPermL2 : MemLp XPerm 2 μ) (hεL2 : MemLp ε 2 μ)
    (hXiMean : ∫ ω, X ω i ∂μ = 0) (hXPermMean : ∫ ω, XPerm ω ∂μ = 0) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hVarEq : variance XPerm μ = variance (fun ω ↦ X ω i) μ)
    (hIndepXX : (fun ω ↦ X ω i) ⟂ᵢ[μ] XPerm) (hIndepXε : (fun ω ↦ X ω i) ⟂ᵢ[μ] ε)
    (hIndepPermε : XPerm ⟂ᵢ[μ] ε) :
    popMseLoss (fun p : (κ → ℝ) × ℝ ↦ replaceCoord p.1 i p.2 ⬝ᵥ βHat)
        (fun ω ↦ (X ω, XPerm ω)) (fun ω ↦ X ω ⬝ᵥ β + ε ω) μ =
      variance ε μ + 2 * βHat i ^ 2 * variance (fun ω ↦ X ω i) μ := by
  subst hβ
  rw [popMseLoss_def]
  have hpt : ∀ ω, (replaceCoord (X ω) i (XPerm ω) ⬝ᵥ βHat - (X ω ⬝ᵥ βHat + ε ω)) ^ 2 =
      (-(βHat i) * X ω i + βHat i * XPerm ω - ε ω) ^ 2 := fun ω ↦ by
    rw [replaceCoord_dotProduct]; ring
  simp_rw [hpt]
  rw [integral_sq_permuted_residual (βHat i) hXiL2 hXPermL2 hεL2 hXiMean hXPermMean hεMean
      hIndepXX hIndepXε hIndepPermε, hVarEq]
  ring

/-- General population PaP closed form for any linear model $Y = X \cdot \beta + \varepsilon$ under
$\hat{\beta} = \beta$: $\mathrm{PaP}_i = |\beta_i| \sqrt{2 \mathrm{Var}(X_i)}$. -/
theorem popPapImportance_dotProduct_eq_abs {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {X : Ω → (κ → ℝ)} {XPerm : Ω → ℝ}
    {ε : Ω → ℝ} {βHat β : κ → ℝ} {i : κ} (hβ : βHat = β)
    (hXiL2 : MemLp (fun ω ↦ X ω i) 2 μ) (hXPermL2 : MemLp XPerm 2 μ) (hεL2 : MemLp ε 2 μ)
    (hXiMean : ∫ ω, X ω i ∂μ = 0) (hXPermMean : ∫ ω, XPerm ω ∂μ = 0) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hVarEq : variance XPerm μ = variance (fun ω ↦ X ω i) μ)
    (hIndepXX : (fun ω ↦ X ω i) ⟂ᵢ[μ] XPerm) (hIndepXε : (fun ω ↦ X ω i) ⟂ᵢ[μ] ε)
    (hIndepPermε : XPerm ⟂ᵢ[μ] ε) :
    popPapImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) X i XPerm (fun ω ↦ X ω ⬝ᵥ β + ε ω) μ =
      |β i| * √(2 * variance (fun ω ↦ X ω i) μ) := by
  rw [popPapImportance_def,
    popMseLoss_replaceCoord_eq hβ hXiL2 hXPermL2 hεL2 hXiMean hXPermMean hεMean hVarEq
      hIndepXX hIndepXε hIndepPermε,
    popMseLoss_dotProduct_of_eq X hβ hεL2 hεMean, hβ]
  have hsub : variance ε μ + 2 * β i ^ 2 * variance (fun ω ↦ X ω i) μ - variance ε μ =
      β i ^ 2 * (2 * variance (fun ω ↦ X ω i) μ) := by ring
  rw [hsub, Real.sqrt_mul (sq_nonneg (β i)), Real.sqrt_sq_eq_abs]

/-- Nonnegative-slope specialization of `popPapImportance_dotProduct_eq_abs`: when $0 \le \beta_i$,
$\mathrm{PaP}_i = \beta_i \sqrt{2 \mathrm{Var}(X_i)}$. -/
theorem popPapImportance_dotProduct_of_nonneg {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {X : Ω → (κ → ℝ)} {XPerm : Ω → ℝ}
    {ε : Ω → ℝ} {βHat β : κ → ℝ} {i : κ} (hβ : βHat = β) (hβi : 0 ≤ β i)
    (hXiL2 : MemLp (fun ω ↦ X ω i) 2 μ) (hXPermL2 : MemLp XPerm 2 μ) (hεL2 : MemLp ε 2 μ)
    (hXiMean : ∫ ω, X ω i ∂μ = 0) (hXPermMean : ∫ ω, XPerm ω ∂μ = 0) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hVarEq : variance XPerm μ = variance (fun ω ↦ X ω i) μ)
    (hIndepXX : (fun ω ↦ X ω i) ⟂ᵢ[μ] XPerm) (hIndepXε : (fun ω ↦ X ω i) ⟂ᵢ[μ] ε)
    (hIndepPermε : XPerm ⟂ᵢ[μ] ε) :
    popPapImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) X i XPerm (fun ω ↦ X ω ⬝ᵥ β + ε ω) μ =
      β i * √(2 * variance (fun ω ↦ X ω i) μ) := by
  rw [popPapImportance_dotProduct_eq_abs hβ hXiL2 hXPermL2 hεL2 hXiMean hXPermMean hεMean hVarEq
      hIndepXX hIndepXε hIndepPermε, abs_of_nonneg hβi]

/-- Sharp signed-magnitude population PaP closed form in variance form under the equicorrelated
latent regression model ($\hat{\beta} = \beta$):
$\mathrm{PaP}_i = |\beta_i| \sqrt{2 \mathrm{Var}(X_i)}$. -/
theorem popPapImportance_latentPredictors_eq_abs_variance {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ]
    {Z : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ] (Δ : ℝ) {XPerm : Ω → ℝ} {ε : Ω → ℝ}
    {βHat β : κ → ℝ} {i : κ} (hβ : βHat = β)
    (hXPermL2 : MemLp XPerm 2 μ) (hXPermMean : ∫ ω, XPerm ω ∂μ = 0)
    (hVarEq : variance XPerm μ = variance (fun ω ↦ latentPredictors Z Δ ω i) μ)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hIndepXX : (fun ω ↦ latentPredictors Z Δ ω i) ⟂ᵢ[μ] XPerm)
    (hIndepXε : (fun ω ↦ latentPredictors Z Δ ω i) ⟂ᵢ[μ] ε) (hIndepPermε : XPerm ⟂ᵢ[μ] ε) :
    popPapImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (latentPredictors Z Δ) i XPerm
        (latentResponse Z Δ β ε) μ =
      |β i| * √(2 * variance (fun ω ↦ latentPredictors Z Δ ω i) μ) := by
  rw [latentResponse_def]
  exact popPapImportance_dotProduct_eq_abs hβ
    (memLp_two_latentPredictors IsStandardLatentVector.memLp_two Δ i) hXPermL2 hεL2
    (integral_latentPredictors_eq_zero IsStandardLatentVector.memLp_two
      IsStandardLatentVector.mean_zero Δ i)
    hXPermMean hεMean hVarEq hIndepXX hIndepXε hIndepPermε

/-- Sharp signed-magnitude population PaP closed form in $(p, \Delta)$ form under the
equicorrelated latent regression model ($\hat{\beta} = \beta$):
$\mathrm{PaP}_i = |\beta_i| \sqrt{2(1 + (p - 1)\Delta^2)}$. -/
theorem popPapImportance_latentPredictors_eq_abs {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ]
    {Z : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ] (Δ : ℝ) {XPerm : Ω → ℝ} {ε : Ω → ℝ}
    {βHat β : κ → ℝ} {i : κ} (hβ : βHat = β)
    (hXPermL2 : MemLp XPerm 2 μ) (hXPermMean : ∫ ω, XPerm ω ∂μ = 0)
    (hVarEq : variance XPerm μ = variance (fun ω ↦ latentPredictors Z Δ ω i) μ)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hIndepXX : (fun ω ↦ latentPredictors Z Δ ω i) ⟂ᵢ[μ] XPerm)
    (hIndepXε : (fun ω ↦ latentPredictors Z Δ ω i) ⟂ᵢ[μ] ε) (hIndepPermε : XPerm ⟂ᵢ[μ] ε) :
    popPapImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (latentPredictors Z Δ) i XPerm
        (latentResponse Z Δ β ε) μ =
      |β i| * √(2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2)) := by
  rw [popPapImportance_latentPredictors_eq_abs_variance Δ hβ hXPermL2 hXPermMean hVarEq hεL2
      hεMean hIndepXX hIndepXε hIndepPermε, variance_latentPredictors Δ i]

/-- Literal source formula for population PaP in variance form when $0 \le \beta_i$:
$\mathrm{PaP}_i = \beta_i \sqrt{2 \mathrm{Var}(X_i)}$. -/
theorem popPapImportance_latentPredictors_of_nonneg_variance {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ]
    {Z : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ] (Δ : ℝ) {XPerm : Ω → ℝ} {ε : Ω → ℝ}
    {βHat β : κ → ℝ} {i : κ} (hβ : βHat = β) (hβi : 0 ≤ β i)
    (hXPermL2 : MemLp XPerm 2 μ) (hXPermMean : ∫ ω, XPerm ω ∂μ = 0)
    (hVarEq : variance XPerm μ = variance (fun ω ↦ latentPredictors Z Δ ω i) μ)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hIndepXX : (fun ω ↦ latentPredictors Z Δ ω i) ⟂ᵢ[μ] XPerm)
    (hIndepXε : (fun ω ↦ latentPredictors Z Δ ω i) ⟂ᵢ[μ] ε) (hIndepPermε : XPerm ⟂ᵢ[μ] ε) :
    popPapImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (latentPredictors Z Δ) i XPerm
        (latentResponse Z Δ β ε) μ =
      β i * √(2 * variance (fun ω ↦ latentPredictors Z Δ ω i) μ) := by
  rw [popPapImportance_latentPredictors_eq_abs_variance Δ hβ hXPermL2 hXPermMean hVarEq hεL2
      hεMean hIndepXX hIndepXε hIndepPermε, abs_of_nonneg hβi]

/-- Literal source formula for population PaP in $(p, \Delta)$ form when $0 \le \beta_i$:
$\mathrm{PaP}_i = \beta_i \sqrt{2(1 + (p - 1)\Delta^2)}$. -/
theorem popPapImportance_latentPredictors_of_nonneg {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ]
    {Z : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ] (Δ : ℝ) {XPerm : Ω → ℝ} {ε : Ω → ℝ}
    {βHat β : κ → ℝ} {i : κ} (hβ : βHat = β) (hβi : 0 ≤ β i)
    (hXPermL2 : MemLp XPerm 2 μ) (hXPermMean : ∫ ω, XPerm ω ∂μ = 0)
    (hVarEq : variance XPerm μ = variance (fun ω ↦ latentPredictors Z Δ ω i) μ)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hIndepXX : (fun ω ↦ latentPredictors Z Δ ω i) ⟂ᵢ[μ] XPerm)
    (hIndepXε : (fun ω ↦ latentPredictors Z Δ ω i) ⟂ᵢ[μ] ε) (hIndepPermε : XPerm ⟂ᵢ[μ] ε) :
    popPapImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (latentPredictors Z Δ) i XPerm
        (latentResponse Z Δ β ε) μ =
      β i * √(2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2)) := by
  rw [popPapImportance_latentPredictors_eq_abs Δ hβ hXPermL2 hXPermMean hVarEq hεL2 hεMean
      hIndepXX hIndepXε hIndepPermε, abs_of_nonneg hβi]

/-- Measurability of the linear coordinate projection $z \mapsto (z \mathbf{A})_i$. -/
private lemma measurable_latentPredictors_coord {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Δ : ℝ) (i : κ) : Measurable (fun z : κ → ℝ ↦ (z ᵥ* collinearityMatrix κ Δ) i) := by
  change Measurable (fun z : κ → ℝ ↦ ∑ m : κ, z m * collinearityMatrix κ Δ m i)
  exact Finset.measurable_sum Finset.univ fun m _ ↦ (measurable_pi_apply m).mul measurable_const

/-- Two-latent-vector population PaP closed form: given two independent standard latent vectors
$Z, Z'$ both independent of centered `L²` noise $\varepsilon$, drawing the permuted coordinate as
$X'_i = (Z' \mathbf{A})_i$ discharges all predictor moment and variance conditions automatically
and yields $\mathrm{PaP}_i = |\beta_i| \sqrt{2(1 + (p - 1)\Delta^2)}$. -/
theorem popPapImportance_twoLatentVectors_eq_abs {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ]
    {Z Z' : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ] [IsStandardLatentVector Z' μ]
    (Δ : ℝ) {ε : Ω → ℝ} {βHat β : κ → ℝ} (i : κ) (hβ : βHat = β)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hZZ' : Z ⟂ᵢ[μ] Z') (hZε : Z ⟂ᵢ[μ] ε) (hZ'ε : Z' ⟂ᵢ[μ] ε) :
    popPapImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (latentPredictors Z Δ) i
        (fun ω ↦ latentPredictors Z' Δ ω i) (latentResponse Z Δ β ε) μ =
      |β i| * √(2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2)) := by
  have hmeas := measurable_latentPredictors_coord (κ := κ) Δ i
  have hVarEq : variance (fun ω ↦ latentPredictors Z' Δ ω i) μ =
      variance (fun ω ↦ latentPredictors Z Δ ω i) μ := by
    rw [variance_latentPredictors (Z := Z') Δ i, variance_latentPredictors (Z := Z) Δ i]
  exact popPapImportance_latentPredictors_eq_abs Δ hβ
    (memLp_two_latentPredictors (Z := Z') IsStandardLatentVector.memLp_two Δ i)
    (integral_latentPredictors_eq_zero (Z := Z') IsStandardLatentVector.memLp_two
      IsStandardLatentVector.mean_zero Δ i)
    hVarEq hεL2 hεMean (hZZ'.comp hmeas hmeas) (hZε.comp hmeas measurable_id)
    (hZ'ε.comp hmeas measurable_id)

/-- Nonnegative-slope version of `popPapImportance_twoLatentVectors_eq_abs`: when $0 \le \beta_i$,
$\mathrm{PaP}_i = \beta_i \sqrt{2(1 + (p - 1)\Delta^2)}$. -/
theorem popPapImportance_twoLatentVectors_of_nonneg {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ]
    {Z Z' : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ] [IsStandardLatentVector Z' μ]
    (Δ : ℝ) {ε : Ω → ℝ} {βHat β : κ → ℝ} (i : κ) (hβ : βHat = β) (hβi : 0 ≤ β i)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hZZ' : Z ⟂ᵢ[μ] Z') (hZε : Z ⟂ᵢ[μ] ε) (hZ'ε : Z' ⟂ᵢ[μ] ε) :
    popPapImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (latentPredictors Z Δ) i
        (fun ω ↦ latentPredictors Z' Δ ω i) (latentResponse Z Δ β ε) μ =
      β i * √(2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2)) := by
  rw [popPapImportance_twoLatentVectors_eq_abs Δ i hβ hεL2 hεMean hZZ' hZε hZ'ε,
    abs_of_nonneg hβi]

end PopulationPermutedMSEAndClosedForm

/-! ### 3. Sample-Matrix Permuted MSE, Fixed-Point Combinatorics, and Bessel Adjustment -/

section SampleMatrixPermutedMSEAndBessel

private lemma one_add_card_sub_one_mul_sq_pos {κ : Type*} [Fintype κ] (i : κ) (Δ : ℝ) :
    0 < 1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2 := by
  have : Nonempty κ := ⟨i⟩
  have hp1 : (0 : ℝ) ≤ (Fintype.card κ : ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast (Fintype.card_pos (α := κ)))
  positivity

/-- Measurability of the $(k, i)$ entry projection $M \mapsto (M \mathbf{A})_{k, i}$ on
`Matrix ι κ ℝ`. -/
private lemma measurable_latentSamplePredictors_entry {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (Δ : ℝ) (k : ι) (i : κ) :
    Measurable (fun M : Matrix ι κ ℝ ↦ (M * collinearityMatrix κ Δ) k i) := by
  change Measurable (fun M : Matrix ι κ ℝ ↦ ∑ m : κ, M k m * collinearityMatrix κ Δ m i)
  refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
  have hentry : Measurable (fun M : Matrix ι κ ℝ ↦ M k m) :=
    (measurable_pi_apply m).comp (measurable_pi_apply k)
  exact hentry.mul measurable_const

/-- Exact sample-average validation MSE on an $n \times p$ design matrix (`0 < n`) after permuting
column $i$ by an arbitrary permutation $\pi \in \mathrm{Perm}(\mathrm{Fin}\,n)$: if $\pi$ moves
$m = |\{k \mid \pi(k) \ne k\}|$ observations, then
$\mathrm{MSE}(\hat{f}(\mathbf{X}_{\pi(i)}), \mathbf{y}) =
  v + \frac{m}{n} \cdot 2 \beta_i^2 (1 + (p - 1)\Delta^2)$. -/
theorem sampleMseLoss_permuteColumn_eq {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ} (hn : 0 < n)
    (Z : Ω → Matrix (Fin n) κ ℝ) [IsStandardLatentSample Z μ] (Δ : ℝ) (i : κ)
    (π : Equiv.Perm (Fin n)) {βHat β : κ → ℝ} {ε : Ω → (Fin n → ℝ)} {v : ℝ}
    (hβ : βHat = β) (hIndepZε : Z ⟂ᵢ[μ] ε)
    (hεL2 : ∀ k : Fin n, MemLp (fun ω ↦ ε ω k) 2 μ)
    (hεMean : ∀ k : Fin n, ∫ ω, ε ω k ∂μ = 0)
    (hεVar : ∀ k : Fin n, variance (fun ω ↦ ε ω k) μ = v) :
    sampleMseLoss (fun M : Matrix (Fin n) κ ℝ ↦ permuteColumn M i π *ᵥ βHat)
        (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ =
      v + (((Finset.univ.filter fun k : Fin n ↦ π k ≠ k).card : ℝ) / (n : ℝ)) *
        (2 * β i ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2)) := by
  subst hβ
  rw [sampleMseLoss_def]
  let rowX : Fin n → Ω → ℝ := fun k ω ↦ latentSamplePredictors Z Δ ω k i
  have hrowX_eq : ∀ k : Fin n,
      rowX k = fun ω ↦ latentPredictors (fun ω' j ↦ Z ω' k j) Δ ω i := fun k ↦ by
    ext ω; exact congr_fun (latentSamplePredictors_row Z Δ ω k) i
  have hrowX_L2 : ∀ k : Fin n, MemLp (rowX k) 2 μ := fun k ↦ by
    let _ := IsStandardLatentSample.row_isStandardLatentVector (Z := Z) (μ := μ) k
    rw [hrowX_eq k]; exact memLp_two_latentPredictors IsStandardLatentVector.memLp_two Δ i
  have hrowX_mean : ∀ k : Fin n, ∫ ω, rowX k ω ∂μ = 0 := fun k ↦ by
    let _ := IsStandardLatentSample.row_isStandardLatentVector (Z := Z) (μ := μ) k
    rw [hrowX_eq k]
    exact integral_latentPredictors_eq_zero IsStandardLatentVector.memLp_two
      IsStandardLatentVector.mean_zero Δ i
  have hrowX_var : ∀ k : Fin n,
      variance (rowX k) μ = 1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2 := fun k ↦ by
    let _ := IsStandardLatentSample.row_isStandardLatentVector (Z := Z) (μ := μ) k
    rw [hrowX_eq k]; exact variance_latentPredictors Δ i
  have hterm_pt : ∀ (ω : Ω) (k : Fin n),
      ((permuteColumn (latentSamplePredictors Z Δ ω) i π *ᵥ βHat) k -
          latentSampleResponse Z Δ βHat ε ω k) ^ 2 =
        (-(βHat i) * rowX k ω + βHat i * rowX (π k) ω - ε ω k) ^ 2 := fun ω k ↦ by
    rw [permuteColumn_mulVec_apply, latentSampleResponse_def]
    change ((latentSamplePredictors Z Δ ω *ᵥ βHat) k -
        βHat i * latentSamplePredictors Z Δ ω k i +
        βHat i * latentSamplePredictors Z Δ ω (π k) i -
        ((latentSamplePredictors Z Δ ω *ᵥ βHat) k + ε ω k)) ^ 2 =
      (-(βHat i) * rowX k ω + βHat i * rowX (π k) ω - ε ω k) ^ 2
    dsimp [rowX]; ring
  simp_rw [hterm_pt]
  have hterm_int_L2 : ∀ k : Fin n,
      Integrable (fun ω ↦ (-(βHat i) * rowX k ω + βHat i * rowX (π k) ω - ε ω k) ^ 2) μ :=
    fun k ↦ (((hrowX_L2 k).const_mul (-(βHat i))).add
      ((hrowX_L2 (π k)).const_mul (βHat i)) |>.sub (hεL2 k)).integrable_sq
  rw [integral_const_mul, integral_finsetSum Finset.univ
    (f := fun k ω ↦ (-(βHat i) * rowX k ω + βHat i * rowX (π k) ω - ε ω k) ^ 2)
    fun k _ ↦ hterm_int_L2 k]
  let excess : ℝ := 2 * βHat i ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2)
  have hrow_eval : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      ∫ ω, (-(βHat i) * rowX k ω + βHat i * rowX (π k) ω - ε ω k) ^ 2 ∂μ =
        v + if π k ≠ k then excess else 0 := fun k _ ↦ by
    split_ifs with hπk
    · have hind_rows : rowX k ⟂ᵢ[μ] rowX (π k) := by
        have hZrows := IsStandardLatentSample.indepFun_rows (Z := Z) (μ := μ) (Ne.symm hπk)
        have hmeas := measurable_latentPredictors_coord (κ := κ) Δ i
        rw [hrowX_eq k, hrowX_eq (π k), latentPredictors_def, latentPredictors_def]
        exact hZrows.comp hmeas hmeas
      have hind_k_ε : rowX k ⟂ᵢ[μ] (fun ω ↦ ε ω k) := by
        change (fun ω ↦ latentSamplePredictors Z Δ ω k i) ⟂ᵢ[μ] (fun ω ↦ ε ω k)
        rw [latentSamplePredictors_def]
        exact hIndepZε.comp (measurable_latentSamplePredictors_entry Δ k i) (measurable_pi_apply k)
      have hind_πk_ε : rowX (π k) ⟂ᵢ[μ] (fun ω ↦ ε ω k) := by
        change (fun ω ↦ latentSamplePredictors Z Δ ω (π k) i) ⟂ᵢ[μ] (fun ω ↦ ε ω k)
        rw [latentSamplePredictors_def]
        exact hIndepZε.comp (measurable_latentSamplePredictors_entry Δ (π k) i)
          (measurable_pi_apply k)
      rw [integral_sq_permuted_residual (βHat i) (hrowX_L2 k) (hrowX_L2 (π k)) (hεL2 k)
          (hrowX_mean k) (hrowX_mean (π k)) (hεMean k) hind_rows hind_k_ε hind_πk_ε,
        hεVar k, hrowX_var k, hrowX_var (π k)]
      dsimp [excess]; ring
    · push Not at hπk
      rw [add_zero]
      have hcancel : ∀ ω,
          (-(βHat i) * rowX k ω + βHat i * rowX (π k) ω - ε ω k) ^ 2 = ε ω k ^ 2 := fun ω ↦ by
        rw [hπk]; ring
      simp_rw [hcancel]
      rw [← variance_of_integral_eq_zero (hεL2 k).aemeasurable (hεMean k), hεVar k]
  rw [Finset.sum_congr rfl hrow_eval, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  dsimp [excess]; field_simp [hn_ne]

/-- Sample-matrix PaP closed form for any permutation $\pi \in \mathrm{Perm}(\mathrm{Fin}\,n)$
(`0 < n`): if $\pi$ moves $m = |\{k \mid \pi(k) \ne k\}|$ rows, then
$\mathrm{PaP}_i(\pi) = |\beta_i| \sqrt{2(1 + (p - 1)\Delta^2)} \sqrt{m / n}$. -/
theorem samplePapImportance_permuteColumn_eq_abs {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ} (hn : 0 < n)
    (Z : Ω → Matrix (Fin n) κ ℝ) [IsStandardLatentSample Z μ] (Δ : ℝ) (i : κ)
    (π : Equiv.Perm (Fin n)) {βHat β : κ → ℝ} {ε : Ω → (Fin n → ℝ)} {v : ℝ}
    (hβ : βHat = β) (hIndepZε : Z ⟂ᵢ[μ] ε)
    (hεL2 : ∀ k : Fin n, MemLp (fun ω ↦ ε ω k) 2 μ)
    (hεMean : ∀ k : Fin n, ∫ ω, ε ω k ∂μ = 0)
    (hεVar : ∀ k : Fin n, variance (fun ω ↦ ε ω k) μ = v) :
    samplePapImportance (fun M : Matrix (Fin n) κ ℝ ↦ M *ᵥ βHat)
        (latentSamplePredictors Z Δ) i π (latentSampleResponse Z Δ β ε) μ =
      |β i| * √(2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2)) *
        √(((Finset.univ.filter fun k : Fin n ↦ π k ≠ k).card : ℝ) / (n : ℝ)) := by
  rw [samplePapImportance_apply,
    sampleMseLoss_permuteColumn_eq hn Z Δ i π hβ hIndepZε hεL2 hεMean hεVar,
    sampleMseLoss_latentSamplePredictors_of_eq hn Z Δ hβ hεL2 hεMean hεVar]
  have h2V_nonneg : 0 ≤ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2) :=
    mul_nonneg (by norm_num) (one_add_card_sub_one_mul_sq_pos i Δ).le
  set m : ℝ := ((Finset.univ.filter fun k : Fin n ↦ π k ≠ k).card : ℝ)
  have hsub : v + (m / (n : ℝ)) * (2 * β i ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2)) - v =
      (β i ^ 2 * (2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2))) * (m / (n : ℝ)) := by ring
  rw [hsub, Real.sqrt_mul (mul_nonneg (sq_nonneg (β i)) h2V_nonneg),
    Real.sqrt_mul (sq_nonneg (β i)), Real.sqrt_sq_eq_abs]

/-- Sample-matrix permuted validation MSE when $\pi \in \mathrm{Perm}(\mathrm{Fin}\,n)$ is a
derangement ($\forall k, \pi(k) \ne k$):
$\mathrm{MSE}(\hat{f}(\mathbf{X}_{\pi(i)}), \mathbf{y}) =
  v + 2 \beta_i^2 (1 + (p - 1)\Delta^2)$. -/
theorem sampleMseLoss_permuteColumn_of_derangement {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ} (hn : 0 < n)
    (Z : Ω → Matrix (Fin n) κ ℝ) [IsStandardLatentSample Z μ] (Δ : ℝ) (i : κ)
    {π : Equiv.Perm (Fin n)} (hDer : ∀ k : Fin n, π k ≠ k)
    {βHat β : κ → ℝ} {ε : Ω → (Fin n → ℝ)} {v : ℝ} (hβ : βHat = β) (hIndepZε : Z ⟂ᵢ[μ] ε)
    (hεL2 : ∀ k : Fin n, MemLp (fun ω ↦ ε ω k) 2 μ)
    (hεMean : ∀ k : Fin n, ∫ ω, ε ω k ∂μ = 0)
    (hεVar : ∀ k : Fin n, variance (fun ω ↦ ε ω k) μ = v) :
    sampleMseLoss (fun M : Matrix (Fin n) κ ℝ ↦ permuteColumn M i π *ᵥ βHat)
        (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ =
      v + 2 * β i ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2) := by
  rw [sampleMseLoss_permuteColumn_eq hn Z Δ i π hβ hIndepZε hεL2 hεMean hεVar]
  have hfilter : (Finset.univ.filter fun k : Fin n ↦ π k ≠ k) = Finset.univ :=
    Finset.filter_eq_self.mpr fun k _ ↦ hDer k
  rw [hfilter, Finset.card_univ, Fintype.card_fin, div_self (Nat.cast_ne_zero.mpr hn.ne'), one_mul]

/-- Sharp signed-magnitude sample-matrix PaP closed form when $\pi$ is a derangement
($\forall k, \pi(k) \ne k$): $\mathrm{PaP}_i = |\beta_i| \sqrt{2(1 + (p - 1)\Delta^2)}$. -/
theorem samplePapImportance_of_derangement {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ} (hn : 0 < n)
    (Z : Ω → Matrix (Fin n) κ ℝ) [IsStandardLatentSample Z μ] (Δ : ℝ) (i : κ)
    {π : Equiv.Perm (Fin n)} (hDer : ∀ k : Fin n, π k ≠ k)
    {βHat β : κ → ℝ} {ε : Ω → (Fin n → ℝ)} {v : ℝ} (hβ : βHat = β) (hIndepZε : Z ⟂ᵢ[μ] ε)
    (hεL2 : ∀ k : Fin n, MemLp (fun ω ↦ ε ω k) 2 μ)
    (hεMean : ∀ k : Fin n, ∫ ω, ε ω k ∂μ = 0)
    (hεVar : ∀ k : Fin n, variance (fun ω ↦ ε ω k) μ = v) :
    samplePapImportance (fun M : Matrix (Fin n) κ ℝ ↦ M *ᵥ βHat)
        (latentSamplePredictors Z Δ) i π (latentSampleResponse Z Δ β ε) μ =
      |β i| * √(2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2)) := by
  rw [samplePapImportance_permuteColumn_eq_abs hn Z Δ i π hβ hIndepZε hεL2 hεMean hεVar]
  have hfilter : (Finset.univ.filter fun k : Fin n ↦ π k ≠ k) = Finset.univ :=
    Finset.filter_eq_self.mpr fun k _ ↦ hDer k
  rw [hfilter, Finset.card_univ, Fintype.card_fin, div_self (Nat.cast_ne_zero.mpr hn.ne'),
    Real.sqrt_one, mul_one]

/-- Nonnegative-slope sample-matrix PaP closed form when $\pi$ is a derangement and $0 \le \beta_i$:
$\mathrm{PaP}_i = \beta_i \sqrt{2(1 + (p - 1)\Delta^2)}$. -/
theorem samplePapImportance_of_derangement_of_nonneg {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ} (hn : 0 < n)
    (Z : Ω → Matrix (Fin n) κ ℝ) [IsStandardLatentSample Z μ] (Δ : ℝ) (i : κ)
    {π : Equiv.Perm (Fin n)} (hDer : ∀ k : Fin n, π k ≠ k)
    {βHat β : κ → ℝ} {ε : Ω → (Fin n → ℝ)} {v : ℝ}
    (hβ : βHat = β) (hβi : 0 ≤ β i) (hIndepZε : Z ⟂ᵢ[μ] ε)
    (hεL2 : ∀ k : Fin n, MemLp (fun ω ↦ ε ω k) 2 μ)
    (hεMean : ∀ k : Fin n, ∫ ω, ε ω k ∂μ = 0)
    (hεVar : ∀ k : Fin n, variance (fun ω ↦ ε ω k) μ = v) :
    samplePapImportance (fun M : Matrix (Fin n) κ ℝ ↦ M *ᵥ βHat)
        (latentSamplePredictors Z Δ) i π (latentSampleResponse Z Δ β ε) μ =
      β i * √(2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2)) := by
  rw [samplePapImportance_of_derangement hn Z Δ i hDer hβ hIndepZε hεL2 hεMean hεVar,
    abs_of_nonneg hβi]

/-- Non-vacuity of the derangement hypothesis for every validation sample size $n \ge 2$:
`Fin n` admits a fixed-point-free permutation $\pi \in \mathrm{Perm}(\mathrm{Fin}\,n)$. -/
theorem exists_derangement_fin {n : ℕ} (hn : 2 ≤ n) :
    ∃ π : Equiv.Perm (Fin n), ∀ k : Fin n, π k ≠ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let u : Fin (m + 2) := ⟨1, by omega⟩
  refine ⟨Equiv.addRight u, fun k hk ↦ ?_⟩
  have hu : u = 0 := by
    have hadd : k + u = k + 0 := by rw [add_zero]; exact hk
    exact add_left_cancel hadd
  have hval : (u : ℕ) = ((0 : Fin (m + 2)) : ℕ) := congr_arg Fin.val hu
  simp [u] at hval

/-- Burnside fixed-point sum for `Equiv.Perm (Fin n)` (`1 ≤ n`): the total number of fixed points
summed over all $n!$ permutations equals $|\mathrm{Perm}(\mathrm{Fin}\,n)| = n!$, so a uniform
random permutation fixes on average exactly $1$ observation. -/
theorem sum_card_fixedPoints_perm_fin {n : ℕ} (hn : 1 ≤ n) :
    (∑ π : Equiv.Perm (Fin n), (Finset.univ.filter fun k : Fin n ↦ π k = k).card) =
      Fintype.card (Equiv.Perm (Fin n)) := by
  let k₀ : Fin n := ⟨0, hn⟩
  have hswap_sum :
      (∑ π : Equiv.Perm (Fin n), (Finset.univ.filter fun k : Fin n ↦ π k = k).card) =
        ∑ k : Fin n, (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π k = k).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  rw [hswap_sum]
  have hbij_card : ∀ k : Fin n,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π k = k).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π k₀ = k).card := fun k ↦ by
    refine Finset.card_bij (fun π _ ↦ π * Equiv.swap k₀ k) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      exact ⟨Finset.mem_univ _, by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hπ.2]⟩
    · intro π₁ _ π₂ _ hmul
      exact mul_right_cancel hmul
    · intro π' hπ'
      rw [Finset.mem_filter] at hπ'
      refine ⟨π' * Equiv.swap k₀ k, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right, hπ'.2]⟩
      · ext x; simp
  simp_rw [hbij_card]
  simpa using (Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (t := (Finset.univ : Finset (Fin n))) (g := fun π : Equiv.Perm (Fin n) ↦ π k₀))

/-- Exact combinatorial moved-point sum over all permutations in `Equiv.Perm (Fin n)` (`1 ≤ n`):
$\sum_{\pi \in S_n} |\{k \mid \pi(k) \ne k\}| = |S_n| \cdot (n - 1)$. -/
theorem sum_card_movedPoints_perm_fin {n : ℕ} (hn : 1 ≤ n) :
    (∑ π : Equiv.Perm (Fin n),
        ((Finset.univ.filter fun k : Fin n ↦ π k ≠ k).card : ℝ)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ((n : ℝ) - 1) := by
  have hpart : ∀ π : Equiv.Perm (Fin n),
      ((Finset.univ.filter fun k : Fin n ↦ π k ≠ k).card : ℝ) +
        ((Finset.univ.filter fun k : Fin n ↦ π k = k).card : ℝ) = (n : ℝ) := fun π ↦ by
    let s₁ := Finset.univ.filter fun k : Fin n ↦ π k ≠ k
    let s₂ := Finset.univ.filter fun k : Fin n ↦ π k = k
    have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦
      (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2
    have hunion : s₁ ∪ s₂ = Finset.univ := by
      ext k; by_cases hk : π k = k <;> simp [s₁, s₂, hk]
    have hnat : s₁.card + s₂.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hnat
  have hsum_add :
      (∑ π : Equiv.Perm (Fin n), ((Finset.univ.filter fun k : Fin n ↦ π k ≠ k).card : ℝ)) +
        (∑ π : Equiv.Perm (Fin n), ((Finset.univ.filter fun k : Fin n ↦ π k = k).card : ℝ)) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (n : ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hpart]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hfixed_real :
      (∑ π : Equiv.Perm (Fin n), ((Finset.univ.filter fun k : Fin n ↦ π k = k).card : ℝ)) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast sum_card_fixedPoints_perm_fin hn
  linarith

/-- Uniform random permutation expectation of the sample-average validation MSE excess (`1 ≤ n`):
averaging over all $\pi \in \mathrm{Perm}(\mathrm{Fin}\,n)$ yields the finite-sample factor
$\frac{n - 1}{n}$:
$\frac{1}{|S_n|} \sum_{\pi \in S_n}
  \bigl(\mathrm{MSE}(\hat{f}(\mathbf{X}_{\pi(i)}), \mathbf{y}) -
    \mathrm{MSE}(\hat{f}(\mathbf{X}), \mathbf{y})\bigr)
  = \frac{n - 1}{n} \cdot 2 \beta_i^2 (1 + (p - 1)\Delta^2)$. -/
theorem uniformPerm_expected_sampleMseLoss_diff {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ} (hn : 1 ≤ n)
    (Z : Ω → Matrix (Fin n) κ ℝ) [IsStandardLatentSample Z μ] (Δ : ℝ) (i : κ)
    {βHat β : κ → ℝ} {ε : Ω → (Fin n → ℝ)} {v : ℝ} (hβ : βHat = β) (hIndepZε : Z ⟂ᵢ[μ] ε)
    (hεL2 : ∀ k : Fin n, MemLp (fun ω ↦ ε ω k) 2 μ)
    (hεMean : ∀ k : Fin n, ∫ ω, ε ω k ∂μ = 0)
    (hεVar : ∀ k : Fin n, variance (fun ω ↦ ε ω k) μ = v) :
    (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
        ∑ π : Equiv.Perm (Fin n),
          (sampleMseLoss (fun M : Matrix (Fin n) κ ℝ ↦ permuteColumn M i π *ᵥ βHat)
              (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ -
            sampleMseLoss (fun M : Matrix (Fin n) κ ℝ ↦ M *ᵥ βHat)
              (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ) =
      (((n : ℝ) - 1) / (n : ℝ)) *
        (2 * β i ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2)) := by
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  let E : ℝ := 2 * β i ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2)
  have hterm : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      sampleMseLoss (fun M : Matrix (Fin n) κ ℝ ↦ permuteColumn M i π *ᵥ βHat)
          (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ -
        sampleMseLoss (fun M : Matrix (Fin n) κ ℝ ↦ M *ᵥ βHat)
          (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ =
        (((Finset.univ.filter fun k : Fin n ↦ π k ≠ k).card : ℝ) / (n : ℝ)) * E := fun π _ ↦ by
    rw [sampleMseLoss_permuteColumn_eq hn_pos Z Δ i π hβ hIndepZε hεL2 hεMean hεVar,
      sampleMseLoss_latentSamplePredictors_of_eq hn_pos Z Δ hβ hεL2 hεMean hεVar]
    dsimp [E]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div,
    sum_card_movedPoints_perm_fin hn]
  have hcard_ne : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos (α := Equiv.Perm (Fin n))).ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  dsimp [E]; field_simp [hcard_ne, hn_ne]

/-- Square root of the uniform-permutation expected validation MSE excess (`1 ≤ n`):
$\sqrt{\frac{1}{|S_n|} \sum_{\pi \in S_n} (\mathrm{MSE}_{\pi} - \mathrm{MSE}_0)} =
  |\beta_i| \sqrt{2(1 + (p - 1)\Delta^2)} \sqrt{\frac{n - 1}{n}}$. -/
theorem sqrt_uniformPerm_expected_sampleMseLoss_diff {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ} (hn : 1 ≤ n)
    (Z : Ω → Matrix (Fin n) κ ℝ) [IsStandardLatentSample Z μ] (Δ : ℝ) (i : κ)
    {βHat β : κ → ℝ} {ε : Ω → (Fin n → ℝ)} {v : ℝ} (hβ : βHat = β) (hIndepZε : Z ⟂ᵢ[μ] ε)
    (hεL2 : ∀ k : Fin n, MemLp (fun ω ↦ ε ω k) 2 μ)
    (hεMean : ∀ k : Fin n, ∫ ω, ε ω k ∂μ = 0)
    (hεVar : ∀ k : Fin n, variance (fun ω ↦ ε ω k) μ = v) :
    √((1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
        ∑ π : Equiv.Perm (Fin n),
          (sampleMseLoss (fun M : Matrix (Fin n) κ ℝ ↦ permuteColumn M i π *ᵥ βHat)
              (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ -
            sampleMseLoss (fun M : Matrix (Fin n) κ ℝ ↦ M *ᵥ βHat)
              (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ)) =
      |β i| * √(2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2)) *
        √(((n : ℝ) - 1) / (n : ℝ)) := by
  rw [uniformPerm_expected_sampleMseLoss_diff hn Z Δ i hβ hIndepZε hεL2 hεMean hεVar]
  have h2V_nonneg : 0 ≤ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2) :=
    mul_nonneg (by norm_num) (one_add_card_sub_one_mul_sq_pos i Δ).le
  have hreord :
      (((n : ℝ) - 1) / (n : ℝ)) * (2 * β i ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2)) =
        (β i ^ 2 * (2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2))) *
          (((n : ℝ) - 1) / (n : ℝ)) := by ring
  rw [hreord, Real.sqrt_mul (mul_nonneg (sq_nonneg (β i)) h2V_nonneg),
    Real.sqrt_mul (sq_nonneg (β i)), Real.sqrt_sq_eq_abs]

/-- Bessel-adjusted finite-sample PaP importance formula
$|\beta_i| \sqrt{2 \mathrm{Var}(X_i)} \cdot \frac{n - 1}{n}$ accounting for small-sample downward
bias at validation sample size $n$. -/
noncomputable def besselAdjustedPap (β_i varX : ℝ) (n : ℕ) : ℝ :=
  |β_i| * √(2 * varX) * (((n : ℝ) - 1) / (n : ℝ))

lemma besselAdjustedPap_def (β_i varX : ℝ) (n : ℕ) :
    besselAdjustedPap β_i varX n = |β_i| * √(2 * varX) * (((n : ℝ) - 1) / (n : ℝ)) := rfl

@[simp, grind =]
lemma besselAdjustedPap_apply (β_i varX : ℝ) (n : ℕ) :
    besselAdjustedPap β_i varX n = |β_i| * √(2 * varX) * (((n : ℝ) - 1) / (n : ℝ)) := rfl

/-- Literal nonnegative-slope Bessel-adjusted PaP formula: when $0 \le \beta_i$,
`besselAdjustedPap β_i varX n = β_i * √(2 * varX) * ((n - 1) / n)`. -/
theorem besselAdjustedPap_of_nonneg {β_i : ℝ} (hβ : 0 ≤ β_i) (varX : ℝ) (n : ℕ) :
    besselAdjustedPap β_i varX n = β_i * √(2 * varX) * (((n : ℝ) - 1) / (n : ℝ)) := by
  rw [besselAdjustedPap_def, abs_of_nonneg hβ]

/-- Nonnegativity of `besselAdjustedPap` for every validation sample size $n \ge 1$. -/
theorem besselAdjustedPap_nonneg (β_i varX : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ besselAdjustedPap β_i varX n := by
  rw [besselAdjustedPap_def]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  positivity

/-- Strict positivity of `besselAdjustedPap` whenever $\beta_i \ne 0$, $\mathrm{Var}(X_i) > 0$,
and $n \ge 2$. -/
theorem besselAdjustedPap_pos {β_i varX : ℝ} {n : ℕ} (hβ : β_i ≠ 0) (hVar : 0 < varX)
    (hn : 2 ≤ n) : 0 < besselAdjustedPap β_i varX n := by
  rw [besselAdjustedPap_def]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (mul_pos (abs_pos.mpr hβ) (Real.sqrt_pos.mpr (by linarith)))
    (div_pos (by linarith) (by linarith))

/-- Monotonicity of `besselAdjustedPap` in the validation sample size $n \ge 1$. -/
theorem besselAdjustedPap_mono (β_i varX : ℝ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    besselAdjustedPap β_i varX m ≤ besselAdjustedPap β_i varX n := by
  rw [besselAdjustedPap_def, besselAdjustedPap_def]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hm.trans hmn))
  have hmn_real : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hfrac : ((m : ℝ) - 1) / (m : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) := by
    rw [div_le_div_iff₀ hm_pos hn_pos]; linarith
  exact mul_le_mul_of_nonneg_left hfrac (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))

/-- `besselAdjustedPap` is bounded above by the asymptotic population limit
$|\beta_i| \sqrt{2 \mathrm{Var}(X_i)}$ for every $n \in \mathbb{N}$. -/
theorem besselAdjustedPap_le_limit (β_i varX : ℝ) (n : ℕ) :
    besselAdjustedPap β_i varX n ≤ |β_i| * √(2 * varX) := by
  rw [besselAdjustedPap_def]
  have hfrac_le : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := by
    by_cases hn : n = 0
    · subst hn; norm_num
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]; linarith
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hfrac_le

/-- Large-sample consistency: as $n \to \infty$, `besselAdjustedPap β_i varX n` converges to the
asymptotic population PaP value $|\beta_i| \sqrt{2 \mathrm{Var}(X_i)}$. -/
theorem tendsto_besselAdjustedPap_atTop (β_i varX : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ besselAdjustedPap β_i varX n) Filter.atTop
      (nhds (|β_i| * √(2 * varX))) := by
  have hfrac_eq : (fun n : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ)) =ᶠ[Filter.atTop]
      fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hfrac_lim : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ)) Filter.atTop (nhds 1) := by
    refine Filter.Tendsto.congr' hfrac_eq.symm ?_
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  simpa [besselAdjustedPap_def, mul_one] using hfrac_lim.const_mul (|β_i| * √(2 * varX))

end SampleMatrixPermutedMSEAndBessel

/-! ### 4. Predictor Standardization Invariance and Drop-and-Predict Comparison -/

section StandardizationAndDropAndPredict

/-- Standardization invariance of population PaP: whenever predictor $X_i$ is standardized to unit
variance ($\mathrm{Var}(X_i) = 1$), $\mathrm{PaP}_i = |\beta_i| \sqrt{2}$, independent of the
covariance structure among predictors. -/
theorem popPapImportance_of_variance_eq_one {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {X : Ω → (κ → ℝ)} {XPerm : Ω → ℝ}
    {ε : Ω → ℝ} {βHat β : κ → ℝ} {i : κ} (hβ : βHat = β)
    (hXiL2 : MemLp (fun ω ↦ X ω i) 2 μ) (hXPermL2 : MemLp XPerm 2 μ) (hεL2 : MemLp ε 2 μ)
    (hXiMean : ∫ ω, X ω i ∂μ = 0) (hXPermMean : ∫ ω, XPerm ω ∂μ = 0) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hStd : variance (fun ω ↦ X ω i) μ = 1)
    (hVarEq : variance XPerm μ = variance (fun ω ↦ X ω i) μ)
    (hIndepXX : (fun ω ↦ X ω i) ⟂ᵢ[μ] XPerm) (hIndepXε : (fun ω ↦ X ω i) ⟂ᵢ[μ] ε)
    (hIndepPermε : XPerm ⟂ᵢ[μ] ε) :
    popPapImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) X i XPerm (fun ω ↦ X ω ⬝ᵥ β + ε ω) μ =
      |β i| * √2 := by
  rw [popPapImportance_dotProduct_eq_abs hβ hXiL2 hXPermL2 hεL2 hXiMean hXPermMean hεMean hVarEq
      hIndepXX hIndepXε hIndepPermε, hStd, mul_one]

/-- Nonnegative-slope version of `popPapImportance_of_variance_eq_one`: when $0 \le \beta_i$ and
$\mathrm{Var}(X_i) = 1$, $\mathrm{PaP}_i = \beta_i \sqrt{2}$. -/
theorem popPapImportance_of_variance_eq_one_of_nonneg {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {X : Ω → (κ → ℝ)}
    {XPerm : Ω → ℝ} {ε : Ω → ℝ} {βHat β : κ → ℝ} {i : κ} (hβ : βHat = β) (hβi : 0 ≤ β i)
    (hXiL2 : MemLp (fun ω ↦ X ω i) 2 μ) (hXPermL2 : MemLp XPerm 2 μ) (hεL2 : MemLp ε 2 μ)
    (hXiMean : ∫ ω, X ω i ∂μ = 0) (hXPermMean : ∫ ω, XPerm ω ∂μ = 0) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hStd : variance (fun ω ↦ X ω i) μ = 1)
    (hVarEq : variance XPerm μ = variance (fun ω ↦ X ω i) μ)
    (hIndepXX : (fun ω ↦ X ω i) ⟂ᵢ[μ] XPerm) (hIndepXε : (fun ω ↦ X ω i) ⟂ᵢ[μ] ε)
    (hIndepPermε : XPerm ⟂ᵢ[μ] ε) :
    popPapImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) X i XPerm (fun ω ↦ X ω ⬝ᵥ β + ε ω) μ =
      β i * √2 := by
  rw [popPapImportance_of_variance_eq_one hβ hXiL2 hXPermL2 hεL2 hXiMean hXPermMean hεMean hStd
      hVarEq hIndepXX hIndepXε hIndepPermε, abs_of_nonneg hβi]

/-- Standardized equicorrelated predictor vector
$\tilde{X}(\omega)_j = \frac{(Z(\omega)\mathbf{A})_j}{\sqrt{1 + (p - 1)\Delta^2}}$, rescaling every
coordinate of `latentPredictors Z Δ` to unit marginal variance while preserving equicorrelation. -/
noncomputable def standardizedLatentPredictors {Ω κ : Type*} [Fintype κ] [DecidableEq κ]
    (Z : Ω → (κ → ℝ)) (Δ : ℝ) (ω : Ω) (j : κ) : ℝ :=
  latentPredictors Z Δ ω j / √(1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2)

lemma standardizedLatentPredictors_def {Ω κ : Type*} [Fintype κ] [DecidableEq κ]
    (Z : Ω → (κ → ℝ)) (Δ : ℝ) :
    standardizedLatentPredictors Z Δ =
      fun ω j ↦ latentPredictors Z Δ ω j / √(1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2) := rfl

@[simp, grind =]
lemma standardizedLatentPredictors_apply {Ω κ : Type*} [Fintype κ] [DecidableEq κ]
    (Z : Ω → (κ → ℝ)) (Δ : ℝ) (ω : Ω) (j : κ) :
    standardizedLatentPredictors Z Δ ω j =
      latentPredictors Z Δ ω j / √(1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2) := rfl

/-- Every coordinate of `standardizedLatentPredictors Z Δ` has exact unit variance
$\mathrm{Var}(\tilde{X}_i) = 1$ for all $\Delta \in \mathbb{R}$. -/
theorem variance_standardizedLatentPredictors_eq_one {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ]
    {Z : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ] (Δ : ℝ) (i : κ) :
    variance (fun ω ↦ standardizedLatentPredictors Z Δ ω i) μ = 1 := by
  have hden_pos := one_add_card_sub_one_mul_sq_pos i Δ
  have hpt : (fun ω ↦ standardizedLatentPredictors Z Δ ω i) =
      fun ω ↦ (√(1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2))⁻¹ * latentPredictors Z Δ ω i := by
    ext ω; rw [standardizedLatentPredictors_apply, div_eq_inv_mul]
  rw [hpt, variance_const_mul, variance_latentPredictors Δ i, inv_pow,
    Real.sq_sqrt hden_pos.le, inv_mul_cancel₀ hden_pos.ne']

/-- Exact collinearity invariance for standardized equicorrelated predictors: for every
$\Delta \in \mathbb{R}$, population PaP on `standardizedLatentPredictors Z Δ` equals
$|\beta_i| \sqrt{2}$, completely independent of $\Delta$. -/
theorem popPapImportance_standardizedLatentPredictors_eq_abs {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ]
    {Z Z' : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ] [IsStandardLatentVector Z' μ]
    (Δ : ℝ) {ε : Ω → ℝ} {βHat β : κ → ℝ} (i : κ) (hβ : βHat = β)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hZZ' : Z ⟂ᵢ[μ] Z') (hZε : Z ⟂ᵢ[μ] ε) (hZ'ε : Z' ⟂ᵢ[μ] ε) :
    popPapImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (standardizedLatentPredictors Z Δ) i
        (fun ω ↦ standardizedLatentPredictors Z' Δ ω i)
        (fun ω ↦ standardizedLatentPredictors Z Δ ω ⬝ᵥ β + ε ω) μ =
      |β i| * √2 := by
  let s : ℝ := √(1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2)
  have hmeas_std : Measurable (fun z : κ → ℝ ↦ (z ᵥ* collinearityMatrix κ Δ) i / s) :=
    (measurable_latentPredictors_coord (κ := κ) Δ i).div_const s
  have hL2_Z : MemLp (fun ω ↦ standardizedLatentPredictors Z Δ ω i) 2 μ := by
    have hmul := (memLp_two_latentPredictors (Z := Z) (μ := μ) IsStandardLatentVector.memLp_two Δ
      i).mul_const s⁻¹
    simpa [standardizedLatentPredictors_apply, s, div_eq_mul_inv] using hmul
  have hL2_Z' : MemLp (fun ω ↦ standardizedLatentPredictors Z' Δ ω i) 2 μ := by
    have hmul := (memLp_two_latentPredictors (Z := Z') (μ := μ) IsStandardLatentVector.memLp_two Δ
      i).mul_const s⁻¹
    simpa [standardizedLatentPredictors_apply, s, div_eq_mul_inv] using hmul
  have hMean_Z : ∫ ω, standardizedLatentPredictors Z Δ ω i ∂μ = 0 := by
    change ∫ ω, latentPredictors Z Δ ω i / s ∂μ = 0
    rw [integral_div, integral_latentPredictors_eq_zero IsStandardLatentVector.memLp_two
      IsStandardLatentVector.mean_zero Δ i, zero_div]
  have hMean_Z' : ∫ ω, standardizedLatentPredictors Z' Δ ω i ∂μ = 0 := by
    change ∫ ω, latentPredictors Z' Δ ω i / s ∂μ = 0
    rw [integral_div, integral_latentPredictors_eq_zero (Z := Z') IsStandardLatentVector.memLp_two
      IsStandardLatentVector.mean_zero Δ i, zero_div]
  have hStd_Z := variance_standardizedLatentPredictors_eq_one (Z := Z) (μ := μ) Δ i
  have hStd_Z' := variance_standardizedLatentPredictors_eq_one (Z := Z') (μ := μ) Δ i
  have hindZZ' : (fun ω ↦ standardizedLatentPredictors Z Δ ω i) ⟂ᵢ[μ]
      (fun ω ↦ standardizedLatentPredictors Z' Δ ω i) := by
    rw [standardizedLatentPredictors_def, standardizedLatentPredictors_def,
      latentPredictors_def, latentPredictors_def]
    exact hZZ'.comp hmeas_std hmeas_std
  have hindZε : (fun ω ↦ standardizedLatentPredictors Z Δ ω i) ⟂ᵢ[μ] ε := by
    rw [standardizedLatentPredictors_def, latentPredictors_def]
    exact hZε.comp hmeas_std measurable_id
  have hindZ'ε : (fun ω ↦ standardizedLatentPredictors Z' Δ ω i) ⟂ᵢ[μ] ε := by
    rw [standardizedLatentPredictors_def, latentPredictors_def]
    exact hZ'ε.comp hmeas_std measurable_id
  exact popPapImportance_of_variance_eq_one hβ hL2_Z hL2_Z' hεL2 hMean_Z hMean_Z' hεMean hStd_Z
    (hStd_Z'.trans hStd_Z.symm) hindZZ' hindZε hindZ'ε

/-- Drop-and-Predict coordinate perturbation: zeroes out coordinate $i \in \kappa$ of a predictor
vector $x : \kappa \to \mathbb{R}$ while keeping all remaining coordinates unchanged. -/
def dropCoord {κ : Type*} [DecidableEq κ] (x : κ → ℝ) (i : κ) : κ → ℝ :=
  Function.update x i 0

lemma dropCoord_def {κ : Type*} [DecidableEq κ] (x : κ → ℝ) (i : κ) :
    dropCoord x i = Function.update x i 0 := rfl

@[simp, grind =]
lemma dropCoord_apply {κ : Type*} [DecidableEq κ] (x : κ → ℝ) (i j : κ) :
    dropCoord x i j = if j = i then 0 else x j := by
  rw [dropCoord_def, Function.update_apply]

lemma dropCoord_eq_replaceCoord_zero {κ : Type*} [DecidableEq κ] (x : κ → ℝ) (i : κ) :
    dropCoord x i = replaceCoord x i 0 := rfl

/-- Linear-predictor decomposition under Drop-and-Predict:
$\mathrm{dropCoord}(x, i) \cdot \hat{\beta} = x \cdot \hat{\beta} - \hat{\beta}_i x_i$. -/
theorem dropCoord_dotProduct {κ : Type*} [Fintype κ] [DecidableEq κ] (x : κ → ℝ)
    (βHat : κ → ℝ) (i : κ) : dropCoord x i ⬝ᵥ βHat = x ⬝ᵥ βHat - βHat i * x i := by
  rw [dropCoord_eq_replaceCoord_zero, replaceCoord_dotProduct, mul_zero, add_zero]

/-- Population Drop-and-Predict (DaP) variable importance functional
$\sqrt{\mathrm{MSE}(\hat{f} \circ \mathrm{dropCoord}_i, Y) - \mathrm{MSE}(\hat{f}, Y)}$. -/
noncomputable def popDapImportance {Ω κ : Type*} [MeasurableSpace Ω] [DecidableEq κ]
    (fHat : (κ → ℝ) → ℝ) (X : Ω → (κ → ℝ)) (i : κ) (Y : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  papImportance (fun g y ↦ popMseLoss g X y μ) fHat (fun x ↦ fHat (dropCoord x i)) Y

lemma popDapImportance_def {Ω κ : Type*} [MeasurableSpace Ω] [DecidableEq κ]
    (fHat : (κ → ℝ) → ℝ) (X : Ω → (κ → ℝ)) (i : κ) (Y : Ω → ℝ) (μ : Measure Ω) :
    popDapImportance fHat X i Y μ =
      papImportance (fun g y ↦ popMseLoss g X y μ) fHat (fun x ↦ fHat (dropCoord x i)) Y := rfl

@[simp, grind =]
lemma popDapImportance_apply {Ω κ : Type*} [MeasurableSpace Ω] [DecidableEq κ]
    (fHat : (κ → ℝ) → ℝ) (X : Ω → (κ → ℝ)) (i : κ) (Y : Ω → ℝ) (μ : Measure Ω) :
    popDapImportance fHat X i Y μ =
      √(popMseLoss (fun x ↦ fHat (dropCoord x i)) X Y μ - popMseLoss fHat X Y μ) := by
  rw [popDapImportance_def, papImportance_def]

theorem popDapImportance_nonneg {Ω κ : Type*} [MeasurableSpace Ω] [DecidableEq κ]
    (fHat : (κ → ℝ) → ℝ) (X : Ω → (κ → ℝ)) (i : κ) (Y : Ω → ℝ) (μ : Measure Ω) :
    0 ≤ popDapImportance fHat X i Y μ :=
  papImportance_nonneg _ _ _ _

/-- Population Drop-and-Predict validation MSE under $\hat{\beta} = \beta$ and centered independent
$X_i$ and $\varepsilon$:
$\mathrm{MSE}(\hat{f}(\mathrm{dropCoord}_i(X)), Y) =
  \mathrm{Var}(\varepsilon) + \hat{\beta}_i^2 \mathrm{Var}(X_i)$. -/
theorem popMseLoss_dropCoord_eq {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {X : Ω → (κ → ℝ)} {ε : Ω → ℝ}
    {βHat β : κ → ℝ} {i : κ} (hβ : βHat = β)
    (hXiL2 : MemLp (fun ω ↦ X ω i) 2 μ) (hεL2 : MemLp ε 2 μ)
    (hXiMean : ∫ ω, X ω i ∂μ = 0) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hIndepXε : (fun ω ↦ X ω i) ⟂ᵢ[μ] ε) :
    popMseLoss (fun x : κ → ℝ ↦ dropCoord x i ⬝ᵥ βHat) X (fun ω ↦ X ω ⬝ᵥ β + ε ω) μ =
      variance ε μ + βHat i ^ 2 * variance (fun ω ↦ X ω i) μ := by
  subst hβ
  rw [popMseLoss_def]
  let U : Ω → ℝ := fun ω ↦ -(βHat i) * X ω i
  have hUL2 : MemLp U 2 μ := hXiL2.const_mul (-(βHat i))
  have hUMean : ∫ ω, U ω ∂μ = 0 := by
    change ∫ ω, -(βHat i) * X ω i ∂μ = 0; rw [integral_const_mul, hXiMean, mul_zero]
  have hResMean : ∫ ω, (U - ε) ω ∂μ = 0 := by
    change ∫ ω, (U ω - ε ω) ∂μ = 0
    rw [integral_sub (hUL2.integrable one_le_two) (hεL2.integrable one_le_two), hUMean, hεMean,
      sub_zero]
  have hpt : ∀ ω, (dropCoord (X ω) i ⬝ᵥ βHat - (X ω ⬝ᵥ βHat + ε ω)) ^ 2 = (U - ε) ω ^ 2 :=
    fun ω ↦ by rw [dropCoord_dotProduct]; change _ = (-(βHat i) * X ω i - ε ω) ^ 2; ring
  simp_rw [hpt]
  have hcovUε : covariance U ε μ = 0 := by
    change covariance (fun ω ↦ -(βHat i) * X ω i) ε μ = 0
    rw [covariance_const_mul_left, hIndepXε.covariance_eq_zero hXiL2 hεL2, mul_zero]
  have hvarU : variance U μ = βHat i ^ 2 * variance (fun ω ↦ X ω i) μ := by
    change variance (fun ω ↦ -(βHat i) * X ω i) μ = _; rw [variance_const_mul, neg_sq]
  rw [← variance_of_integral_eq_zero (hUL2.sub hεL2).aemeasurable hResMean,
    variance_sub hUL2 hεL2, hcovUε, hvarU]
  ring

/-- Raw MSE excess ratio between Permute-and-Predict and Drop-and-Predict:
permuting coordinate $i$ produces exactly twice the validation MSE excess of dropping coordinate
$i$ ($\Delta\mathrm{MSE}_{\mathrm{PaP}} = 2 \Delta\mathrm{MSE}_{\mathrm{DaP}}$). -/
theorem popMseLoss_replaceCoord_sub_eq_two_mul_dropCoord_sub {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {X : Ω → (κ → ℝ)}
    {XPerm : Ω → ℝ} {ε : Ω → ℝ} {βHat β : κ → ℝ} {i : κ} (hβ : βHat = β)
    (hXiL2 : MemLp (fun ω ↦ X ω i) 2 μ) (hXPermL2 : MemLp XPerm 2 μ) (hεL2 : MemLp ε 2 μ)
    (hXiMean : ∫ ω, X ω i ∂μ = 0) (hXPermMean : ∫ ω, XPerm ω ∂μ = 0) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hVarEq : variance XPerm μ = variance (fun ω ↦ X ω i) μ)
    (hIndepXX : (fun ω ↦ X ω i) ⟂ᵢ[μ] XPerm) (hIndepXε : (fun ω ↦ X ω i) ⟂ᵢ[μ] ε)
    (hIndepPermε : XPerm ⟂ᵢ[μ] ε) :
    popMseLoss (fun p : (κ → ℝ) × ℝ ↦ replaceCoord p.1 i p.2 ⬝ᵥ βHat)
        (fun ω ↦ (X ω, XPerm ω)) (fun ω ↦ X ω ⬝ᵥ β + ε ω) μ -
      popMseLoss (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) X (fun ω ↦ X ω ⬝ᵥ β + ε ω) μ =
    2 * (popMseLoss (fun x : κ → ℝ ↦ dropCoord x i ⬝ᵥ βHat) X (fun ω ↦ X ω ⬝ᵥ β + ε ω) μ -
      popMseLoss (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) X (fun ω ↦ X ω ⬝ᵥ β + ε ω) μ) := by
  rw [popMseLoss_replaceCoord_eq hβ hXiL2 hXPermL2 hεL2 hXiMean hXPermMean hεMean hVarEq
      hIndepXX hIndepXε hIndepPermε,
    popMseLoss_dropCoord_eq hβ hXiL2 hεL2 hXiMean hεMean hIndepXε,
    popMseLoss_dotProduct_of_eq X hβ hεL2 hεMean]
  ring

/-- Closed-form population Drop-and-Predict importance under $\hat{\beta} = \beta$:
$\mathrm{DaP}_i = |\beta_i| \sqrt{\mathrm{Var}(X_i)}$. -/
theorem popDapImportance_dotProduct_eq_abs {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {X : Ω → (κ → ℝ)} {ε : Ω → ℝ}
    {βHat β : κ → ℝ} {i : κ} (hβ : βHat = β)
    (hXiL2 : MemLp (fun ω ↦ X ω i) 2 μ) (hεL2 : MemLp ε 2 μ)
    (hXiMean : ∫ ω, X ω i ∂μ = 0) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hIndepXε : (fun ω ↦ X ω i) ⟂ᵢ[μ] ε) :
    popDapImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) X i (fun ω ↦ X ω ⬝ᵥ β + ε ω) μ =
      |β i| * √(variance (fun ω ↦ X ω i) μ) := by
  rw [popDapImportance_apply, popMseLoss_dropCoord_eq hβ hXiL2 hεL2 hXiMean hεMean hIndepXε,
    popMseLoss_dotProduct_of_eq X hβ hεL2 hεMean, hβ]
  have hsub : variance ε μ + β i ^ 2 * variance (fun ω ↦ X ω i) μ - variance ε μ =
      β i ^ 2 * variance (fun ω ↦ X ω i) μ := by ring
  rw [hsub, Real.sqrt_mul (sq_nonneg (β i)), Real.sqrt_sq_eq_abs]

/-- Closed-form population Drop-and-Predict importance on `latentPredictors Z Δ`:
$\mathrm{DaP}_i = |\beta_i| \sqrt{1 + (p - 1)\Delta^2}$. -/
theorem popDapImportance_latentPredictors_eq_abs {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ]
    {Z : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ] (Δ : ℝ) {ε : Ω → ℝ} {βHat β : κ → ℝ}
    {i : κ} (hβ : βHat = β) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hIndepXε : (fun ω ↦ latentPredictors Z Δ ω i) ⟂ᵢ[μ] ε) :
    popDapImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (latentPredictors Z Δ) i
        (latentResponse Z Δ β ε) μ =
      |β i| * √(1 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2) := by
  rw [latentResponse_def,
    popDapImportance_dotProduct_eq_abs hβ
      (memLp_two_latentPredictors IsStandardLatentVector.memLp_two Δ i) hεL2
      (integral_latentPredictors_eq_zero IsStandardLatentVector.memLp_two
        IsStandardLatentVector.mean_zero Δ i) hεMean hIndepXε,
    variance_latentPredictors Δ i]

/-- Square-root importance ratio between Permute-and-Predict and Drop-and-Predict:
$\mathrm{PaP}_i = \sqrt{2} \cdot \mathrm{DaP}_i$. -/
theorem popPapImportance_eq_sqrt_two_mul_popDapImportance {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {X : Ω → (κ → ℝ)}
    {XPerm : Ω → ℝ} {ε : Ω → ℝ} {βHat β : κ → ℝ} {i : κ} (hβ : βHat = β)
    (hXiL2 : MemLp (fun ω ↦ X ω i) 2 μ) (hXPermL2 : MemLp XPerm 2 μ) (hεL2 : MemLp ε 2 μ)
    (hXiMean : ∫ ω, X ω i ∂μ = 0) (hXPermMean : ∫ ω, XPerm ω ∂μ = 0) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hVarEq : variance XPerm μ = variance (fun ω ↦ X ω i) μ)
    (hIndepXX : (fun ω ↦ X ω i) ⟂ᵢ[μ] XPerm) (hIndepXε : (fun ω ↦ X ω i) ⟂ᵢ[μ] ε)
    (hIndepPermε : XPerm ⟂ᵢ[μ] ε) :
    popPapImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) X i XPerm (fun ω ↦ X ω ⬝ᵥ β + ε ω) μ =
      √2 * popDapImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) X i (fun ω ↦ X ω ⬝ᵥ β + ε ω) μ := by
  rw [popPapImportance_dotProduct_eq_abs hβ hXiL2 hXPermL2 hεL2 hXiMean hXPermMean hεMean hVarEq
      hIndepXX hIndepXε hIndepPermε,
    popDapImportance_dotProduct_eq_abs hβ hXiL2 hεL2 hXiMean hεMean hIndepXε,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

end StandardizationAndDropAndPredict

/-! ### 5. Standing-Assumption Gaussian Counterexample for Negative Coefficients ($\beta_i < 0$) -/

section NegativeCoefficientCounterexample

/-- Standard Gaussian latent matrix law on $2 \times 3$ matrices (`n = 2`, `p = 3`), obtained as
the pushforward of the product standard normal measure onto `Matrix (Fin 2) (Fin 3) ℝ`. -/
noncomputable def negSlopeLatentMeasure : Measure (Matrix (Fin 2) (Fin 3) ℝ) :=
  (Measure.pi fun _ : Fin 2 × Fin 3 ↦ gaussianReal 0 1).map
    (prodPiMeasurableEquivMatrix (Fin 2) (Fin 3))

instance instIsProbabilityMeasureNegSlopeLatentMeasure :
    IsProbabilityMeasure negSlopeLatentMeasure := by
  rw [negSlopeLatentMeasure]
  exact (Measure.isProbabilityMeasure_map_iff
    (prodPiMeasurableEquivMatrix (Fin 2) (Fin 3)).measurable.aemeasurable).mpr inferInstance

/-- Independent Gaussian noise vector law $\bigotimes_{k \in \mathrm{Fin}\,2} \mathcal{N}(0, 0.1)$
with error variance $v = 1/10 = 0.1$. -/
noncomputable def negSlopeNoiseMeasure : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (1 / 10 : ℝ≥0)

instance instIsProbabilityMeasureNegSlopeNoiseMeasure :
    IsProbabilityMeasure negSlopeNoiseMeasure := by
  rw [negSlopeNoiseMeasure]; infer_instance

/-- Concrete product sample space carrying the $2 \times 3$ standard Gaussian latent matrix and
independent $2$-dimensional $\mathcal{N}(0, 0.1)$ noise vector. -/
abbrev negSlopeSampleSpace : Type := Matrix (Fin 2) (Fin 3) ℝ × (Fin 2 → ℝ)

/-- Product probability measure $\mu_{\mathbf{Z}} \otimes \mu_{\varepsilon}$ on
`negSlopeSampleSpace`. -/
noncomputable def negSlopeMeasure : Measure negSlopeSampleSpace :=
  negSlopeLatentMeasure.prod negSlopeNoiseMeasure

instance instIsProbabilityMeasureNegSlopeMeasure : IsProbabilityMeasure negSlopeMeasure := by
  rw [negSlopeMeasure]; infer_instance

/-- Latent matrix random variable $\mathbf{Z}(\omega) = \omega_1$ on `negSlopeSampleSpace`. -/
def negSlopeLatent : negSlopeSampleSpace → Matrix (Fin 2) (Fin 3) ℝ := Prod.fst

/-- Noise vector random variable $\varepsilon(\omega) = \omega_2$ on `negSlopeSampleSpace`. -/
def negSlopeNoise : negSlopeSampleSpace → (Fin 2 → ℝ) := Prod.snd

/-- Negative regression slope vector $\beta = (-1, -1, -1) \in \mathbb{R}^3$. -/
def negSlopeBeta : Fin 3 → ℝ := fun _ ↦ -1

/-- Derangement $\mathrm{swap}(0, 1) \in \mathrm{Perm}(\mathrm{Fin}\,2)$ permuting the two
validation observations. -/
def negSlopePerm : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- `negSlopeLatent` satisfies `IsStandardLatentSample` under `negSlopeMeasure`. -/
instance instIsStandardLatentSampleNegSlope :
    IsStandardLatentSample negSlopeLatent negSlopeMeasure :=
  IsStandardLatentSample.of_hasLaw_gaussianMatrix
    (measurePreserving_fst (μ := negSlopeLatentMeasure) (ν := negSlopeNoiseMeasure)).hasLaw

/-- Collinearity parameter $\Delta = 1/2$ lies in the standing domain $[0, 1)$. -/
lemma negSlopeDelta_mem_Ico : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by constructor <;> norm_num

/-- `negSlopeLatent` and `negSlopeNoise` are independent under `negSlopeMeasure`. -/
theorem negSlopeLatent_indep_negSlopeNoise :
    negSlopeLatent ⟂ᵢ[negSlopeMeasure] negSlopeNoise := by
  rw [negSlopeMeasure, negSlopeLatent, negSlopeNoise]
  exact indepFun_prod measurable_id measurable_id

/-- Each noise coordinate $\varepsilon_k$ ($k \in \mathrm{Fin}\,2$) has exact Gaussian law
$\mathcal{N}(0, 1/10)$ under `negSlopeMeasure`. -/
theorem hasLaw_negSlopeNoise_coord (k : Fin 2) :
    HasLaw (fun ω : negSlopeSampleSpace ↦ negSlopeNoise ω k)
      (gaussianReal 0 (1 / 10 : ℝ≥0)) negSlopeMeasure := by
  have hmp_snd : MeasurePreserving negSlopeNoise negSlopeMeasure negSlopeNoiseMeasure :=
    measurePreserving_snd
  have hmp_eval : MeasurePreserving (fun e : Fin 2 → ℝ ↦ e k) negSlopeNoiseMeasure
      (gaussianReal 0 (1 / 10 : ℝ≥0)) :=
    measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 (1 / 10 : ℝ≥0)) k
  exact (hmp_eval.comp hmp_snd).hasLaw

/-- The noise coordinates $(\varepsilon_0, \varepsilon_1)$ are mutually independent under
`negSlopeMeasure`. -/
theorem iIndepFun_negSlopeNoise :
    iIndepFun (fun (k : Fin 2) (ω : negSlopeSampleSpace) ↦ negSlopeNoise ω k) negSlopeMeasure := by
  have hlaw_snd : HasLaw negSlopeNoise
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (1 / 10 : ℝ≥0)) negSlopeMeasure :=
    (measurePreserving_snd (μ := negSlopeLatentMeasure) (ν := negSlopeNoiseMeasure)).hasLaw
  exact (iIndepFun_iff_hasLaw_pi_pi hasLaw_negSlopeNoise_coord).mpr hlaw_snd

lemma memLp_two_negSlopeNoise (k : Fin 2) :
    MemLp (fun ω ↦ negSlopeNoise ω k) 2 negSlopeMeasure :=
  (hasLaw_negSlopeNoise_coord k).memLp (memLp_id_gaussianReal 2)

lemma integral_negSlopeNoise_eq_zero (k : Fin 2) :
    ∫ ω, negSlopeNoise ω k ∂negSlopeMeasure = 0 := by
  rw [(hasLaw_negSlopeNoise_coord k).integral_eq, integral_id_gaussianReal]

lemma variance_negSlopeNoise_eq (k : Fin 2) :
    variance (fun ω ↦ negSlopeNoise ω k) negSlopeMeasure = 1 / 10 := by
  rw [(hasLaw_negSlopeNoise_coord k).variance_eq, variance_id_gaussianReal]; norm_num

/-- `negSlopePerm = Equiv.swap 0 1` is a derangement of `Fin 2`. -/
lemma negSlopePerm_derangement (k : Fin 2) : negSlopePerm k ≠ k := by
  fin_cases k <;> decide

/-- On the Gaussian product space ($n = 2$, $p = 3$, $\Delta = 1/2$, $v = 1/10$,
$\beta = (-1, -1, -1)$, $\hat{\beta} = \beta$, $\pi = \mathrm{swap}(0, 1)$), `samplePapImportance`
equals the signed-magnitude formula $|\beta_0| \sqrt{2(1 + (3 - 1)(1/2)^2)} = \sqrt{3}$. -/
theorem negSlopeSamplePapImportance_eq_abs_formula :
    samplePapImportance (fun M : Matrix (Fin 2) (Fin 3) ℝ ↦ M *ᵥ negSlopeBeta)
        (latentSamplePredictors negSlopeLatent (1 / 2)) 0 negSlopePerm
        (latentSampleResponse negSlopeLatent (1 / 2) negSlopeBeta negSlopeNoise)
        negSlopeMeasure =
      |negSlopeBeta 0| * √(2 * (1 + ((Fintype.card (Fin 3) : ℝ) - 1) * (1 / 2 : ℝ) ^ 2)) :=
  samplePapImportance_of_derangement (by decide : 0 < 2) negSlopeLatent (1 / 2) 0
    negSlopePerm_derangement rfl negSlopeLatent_indep_negSlopeNoise memLp_two_negSlopeNoise
    integral_negSlopeNoise_eq_zero variance_negSlopeNoise_eq

/-- Explicit numerical evaluation $\mathrm{PaP}_0 = \sqrt{3}$ on the negative-slope Gaussian
instance. -/
theorem negSlopeSamplePapImportance_eq_sqrt_three :
    samplePapImportance (fun M : Matrix (Fin 2) (Fin 3) ℝ ↦ M *ᵥ negSlopeBeta)
        (latentSamplePredictors negSlopeLatent (1 / 2)) 0 negSlopePerm
        (latentSampleResponse negSlopeLatent (1 / 2) negSlopeBeta negSlopeNoise)
        negSlopeMeasure = √3 := by
  rw [negSlopeSamplePapImportance_eq_abs_formula]
  have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
  have hbeta : |negSlopeBeta 0| = 1 := by simp [negSlopeBeta]
  rw [hcard, hbeta, one_mul]
  congr 1; norm_num

/-- Counterexample to the un-absoluted formula when $\beta_0 = -1 < 0$: under all standing
Gaussian latent-regression assumptions ($n = 2$, $p = 3$, $\Delta = 1/2 \in [0, 1)$,
$\varepsilon_k \overset{\mathrm{iid}}{\sim} \mathcal{N}(0, 1/10)$ independent of
$\mathbf{Z} \sim \mathcal{N}(\mathbf{0}, \mathbf{I})$, $\hat{\beta} = \beta$), the true
`samplePapImportance` is $\sqrt{3} > 0$, whereas the literal expression without $|\cdot|$ evaluates
to $-\sqrt{3} < 0$. -/
theorem negSlopeSamplePapImportance_ne_unabs_formula :
    samplePapImportance (fun M : Matrix (Fin 2) (Fin 3) ℝ ↦ M *ᵥ negSlopeBeta)
        (latentSamplePredictors negSlopeLatent (1 / 2)) 0 negSlopePerm
        (latentSampleResponse negSlopeLatent (1 / 2) negSlopeBeta negSlopeNoise)
        negSlopeMeasure ≠
      negSlopeBeta 0 * √(2 * (1 + ((Fintype.card (Fin 3) : ℝ) - 1) * (1 / 2 : ℝ) ^ 2)) := by
  intro heq
  rw [negSlopeSamplePapImportance_eq_sqrt_three] at heq
  have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
  have hbeta : negSlopeBeta 0 = -1 := rfl
  have hrhs : negSlopeBeta 0 * √(2 * (1 + ((Fintype.card (Fin 3) : ℝ) - 1) * (1 / 2 : ℝ) ^ 2)) =
      -√3 := by
    rw [hcard, hbeta]
    have harg : (2 : ℝ) * (1 + (3 - 1) * (1 / 2 : ℝ) ^ 2) = 3 := by norm_num
    rw [harg]; ring
  rw [hrhs] at heq
  have hpos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

end NegativeCoefficientCounterexample

end Papers.arxiv_2510_00557
