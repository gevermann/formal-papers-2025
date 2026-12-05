module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Garcia Rasines, G. Alastair Young,
   "Sampling models for selective inference", arXiv:2502.02213,
   https://arxiv.org/abs/2502.02213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Selective Inference: Core Definitions, Examples 1–2, and Bayesian Regimes

This module formalizes Section 1 (*Introduction*) and Section 2 (*The conditional approach to
selective inference*) of Daniel García Rasines and G. Alastair Young,
*Sampling models for selective inference* (`arXiv:2502.02213`, `sn-article.tex:132-187`).

## Main declarations

- `Papers.arxiv_2502_02213.selectionProb`: marginal selection probability
  $\varphi(\theta) = \mathbb{E}_\theta[p(Y)] = \int f(y; \theta) p(y) \, d\mu(y)$
  (`sn-article.tex:178`).
- `Papers.arxiv_2502_02213.selectiveDensity`: frequentist selective density
  $f_S(y; \theta) = f(y; \theta) p(y) / \varphi(\theta)$ (`sn-article.tex:178`).
- `Papers.arxiv_2502_02213.indicatorSelection` / `randomisedSelection`: deterministic indicator
  and independent-noise randomised selection mechanisms (`sn-article.tex:140-144`).
- `Papers.arxiv_2502_02213.fileDrawerDetSelection` / `fileDrawerRandSelection` /
  `fileDrawer_selectiveExpectation_gt`: Example 1 (*File drawer problem*,
  `sn-article.tex:142-146`) and publication-bias selective expectation inflation.
- `Papers.arxiv_2502_02213.subDesignMatrix` / `regressionProjectionParam` /
  `regressionProjectionParam_sq_dist_eq`: Example 2 (*Regression model*,
  `sn-article.tex:148-150`, `273-280`), the selected-covariate projection parameter
  $\psi_s = (X(s)^T X(s))^{-1} X(s)^T \mu$ and its least-squares optimality.
- `Papers.arxiv_2502_02213.selectionProb_prod` / `selectiveDensity_prod`: Fisher's weighted
  sampling factorization for independent observations under product selection rules
  $p(y_1, y_2) = w_1(y_1) w_2(y_2)$ (`sn-article.tex:152-155`).
- `Papers.arxiv_2502_02213.bayesianPosterior` / `fixedRegimePosterior` / `randomRegimePosterior` /
  `randomRegimePosterior_eq_bayesianPosterior`: Bayesian fixed-parameter vs. random-parameter
  selective regimes (`sn-article.tex:162-174`).
-/

public section

namespace Papers.arxiv_2502_02213

open MeasureTheory Matrix
open scoped BigOperators Matrix

universe u v w

/-! ### Section 1 & Section 2: General Selection Framework and Selective Distribution -/

/-- A function $p : \mathcal{Y} \to \mathbb{R}$ is a valid selection function if it takes values in
$[0, 1]$ everywhere (`sn-article.tex:138-140`). -/
def IsSelectionFunction {𝒴 : Type u} (p : 𝒴 → ℝ) : Prop :=
  ∀ y, 0 ≤ p y ∧ p y ≤ 1

lemma isSelectionFunction_def {𝒴 : Type u} (p : 𝒴 → ℝ) :
    IsSelectionFunction p = ∀ y, 0 ≤ p y ∧ p y ≤ 1 := by rfl

@[simp]
lemma isSelectionFunction_iff {𝒴 : Type u} (p : 𝒴 → ℝ) :
    IsSelectionFunction p ↔ ∀ y, 0 ≤ p y ∧ p y ≤ 1 := by rfl

/-- A family of $m$ selection probability functions $p_i : \mathcal{Y} \to [0, 1]$ ($i \in \iota$)
selecting at most one parameter of interest $\psi_i(\theta)$ after observing $Y = y$, so that
$p_i(y) \ge 0$ and $\sum_{i} p_i(y) \le 1$ (`sn-article.tex:138-140`). -/
def IsMultiSelectionFamily {𝒴 : Type u} {ι : Type v} [Fintype ι] (p : ι → 𝒴 → ℝ) : Prop :=
  (∀ i y, 0 ≤ p i y) ∧ ∀ y, ∑ i : ι, p i y ≤ 1

lemma isMultiSelectionFamily_def {𝒴 : Type u} {ι : Type v} [Fintype ι] (p : ι → 𝒴 → ℝ) :
    IsMultiSelectionFamily p = ((∀ i y, 0 ≤ p i y) ∧ ∀ y, ∑ i : ι, p i y ≤ 1) := by rfl

@[simp]
lemma isMultiSelectionFamily_iff {𝒴 : Type u} {ι : Type v} [Fintype ι] (p : ι → 𝒴 → ℝ) :
    IsMultiSelectionFamily p ↔ (∀ i y, 0 ≤ p i y) ∧ ∀ y, ∑ i : ι, p i y ≤ 1 := by rfl

/-- Every component $p_i$ of a multi-parameter selection family is a valid $[0, 1]$-valued
selection function (`sn-article.tex:138-140`). -/
theorem IsMultiSelectionFamily.isSelectionFunction {𝒴 : Type u} {ι : Type v} [Fintype ι]
    {p : ι → 𝒴 → ℝ} (hp : IsMultiSelectionFamily p) (i : ι) :
    IsSelectionFunction (p i) := by
  rw [isMultiSelectionFamily_iff] at hp
  rw [isSelectionFunction_iff]
  intro y
  refine ⟨hp.1 i y, ?_⟩
  have hle : p i y ≤ ∑ j : ι, p j y :=
    Finset.single_le_sum (fun j _ ↦ hp.1 j y) (Finset.mem_univ i)
  exact hle.trans (hp.2 y)

/-- Deterministic indicator selection function $p(y) = \mathbf{1}\{y \in E\}$ associated with a
selection event $E \subseteq \mathcal{Y}$ (`sn-article.tex:140-150`). -/
noncomputable def indicatorSelection {𝒴 : Type u} (E : Set 𝒴) (y : 𝒴) : ℝ :=
  E.indicator (fun _ ↦ (1 : ℝ)) y

lemma indicatorSelection_def {𝒴 : Type u} (E : Set 𝒴) :
    indicatorSelection E = E.indicator (fun _ ↦ (1 : ℝ)) := by rfl

@[simp]
lemma indicatorSelection_apply {𝒴 : Type u} (E : Set 𝒴) (y : 𝒴) :
    indicatorSelection E y = E.indicator (fun _ ↦ (1 : ℝ)) y := by rfl

/-- An indicator selection function takes values in $[0, 1]$ (`sn-article.tex:140`). -/
theorem isSelectionFunction_indicatorSelection {𝒴 : Type u} (E : Set 𝒴) :
    IsSelectionFunction (indicatorSelection E) := by
  rw [isSelectionFunction_iff]
  intro y
  by_cases hy : y ∈ E
  · simp [Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem hy]

/-- Randomised selection function $p(y) = \mathbb{P}_W((y, W) \in E)$ when selection depends on data
$y$ and an independent noise variable $W \sim \nu_W$ (`sn-article.tex:140-144`). -/
noncomputable def randomisedSelection {𝒴 : Type u} {𝒲 : Type v} [MeasurableSpace 𝒲]
    (νW : Measure 𝒲) (E : Set (𝒴 × 𝒲)) (y : 𝒴) : ℝ :=
  (νW {w : 𝒲 | (y, w) ∈ E}).toReal

lemma randomisedSelection_def {𝒴 : Type u} {𝒲 : Type v} [MeasurableSpace 𝒲]
    (νW : Measure 𝒲) (E : Set (𝒴 × 𝒲)) :
    randomisedSelection νW E = fun y ↦ (νW {w : 𝒲 | (y, w) ∈ E}).toReal := by rfl

@[simp]
lemma randomisedSelection_apply {𝒴 : Type u} {𝒲 : Type v} [MeasurableSpace 𝒲]
    (νW : Measure 𝒲) (E : Set (𝒴 × 𝒲)) (y : 𝒴) :
    randomisedSelection νW E y = (νW {w : 𝒲 | (y, w) ∈ E}).toReal := by rfl

/-- Under a probability distribution $\nu_W$ for the independent noise $W$, the randomised selection
function takes values in $[0, 1]$ (`sn-article.tex:140`). -/
theorem isSelectionFunction_randomisedSelection {𝒴 : Type u} {𝒲 : Type v} [MeasurableSpace 𝒲]
    (νW : Measure 𝒲) [IsProbabilityMeasure νW] (E : Set (𝒴 × 𝒲)) :
    IsSelectionFunction (randomisedSelection νW E) := by
  rw [isSelectionFunction_iff]
  intro y
  rw [randomisedSelection_apply]
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hle : νW {w : 𝒲 | (y, w) ∈ E} ≤ 1 := prob_le_one
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- The marginal selection probability $\varphi(\theta) = \mathbb{E}_\theta[p(Y)] =
\int_{\mathcal{Y}} f(y; \theta) p(y) \, d\mu(y)$ under parameter $\theta$
(`sn-article.tex:178`). -/
noncomputable def selectionProb {𝒴 : Type u} {Θ : Type v} [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (p : 𝒴 → ℝ) (θ : Θ) : ℝ :=
  ∫ y, f θ y * p y ∂μ

lemma selectionProb_def {𝒴 : Type u} {Θ : Type v} [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (p : 𝒴 → ℝ) :
    selectionProb μ f p = fun θ ↦ ∫ y, f θ y * p y ∂μ := by rfl

@[simp]
lemma selectionProb_apply {𝒴 : Type u} {Θ : Type v} [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (p : 𝒴 → ℝ) (θ : Θ) :
    selectionProb μ f p θ = ∫ y, f θ y * p y ∂μ := by rfl

/-- The frequentist selective density (or probability mass function)
$f_S(y; \theta) = \frac{f(y; \theta) p(y)}{\varphi(\theta)}$ (`sn-article.tex:178`). -/
noncomputable def selectiveDensity {𝒴 : Type u} {Θ : Type v} [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (p : 𝒴 → ℝ) (θ : Θ) (y : 𝒴) : ℝ :=
  f θ y * p y / selectionProb μ f p θ

lemma selectiveDensity_def {𝒴 : Type u} {Θ : Type v} [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (p : 𝒴 → ℝ) :
    selectiveDensity μ f p = fun θ y ↦ f θ y * p y / selectionProb μ f p θ := by rfl

@[simp]
lemma selectiveDensity_apply {𝒴 : Type u} {Θ : Type v} [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (p : 𝒴 → ℝ) (θ : Θ) (y : 𝒴) :
    selectiveDensity μ f p θ y = f θ y * p y / selectionProb μ f p θ := by rfl

/-- When $f(\cdot; \theta) \ge 0$ and $p \ge 0$, the selection probability $\varphi(\theta)$ is
nonnegative (`sn-article.tex:178`). -/
theorem selectionProb_nonneg {𝒴 : Type u} {Θ : Type v} [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (p : 𝒴 → ℝ) (θ : Θ)
    (hf : ∀ y, 0 ≤ f θ y) (hp : ∀ y, 0 ≤ p y) :
    0 ≤ selectionProb μ f p θ := by
  rw [selectionProb_apply]
  exact integral_nonneg fun y ↦ mul_nonneg (hf y) (hp y)

/-- When $f(\cdot; \theta) \ge 0$, $p \ge 0$, and $\varphi(\theta) > 0$, the selective density
$f_S(y; \theta)$ is nonnegative everywhere (`sn-article.tex:178`). -/
theorem selectiveDensity_nonneg {𝒴 : Type u} {Θ : Type v} [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (p : 𝒴 → ℝ) (θ : Θ)
    (hf : ∀ y, 0 ≤ f θ y) (hp : ∀ y, 0 ≤ p y) (hφ : 0 < selectionProb μ f p θ) (y : 𝒴) :
    0 ≤ selectiveDensity μ f p θ y := by
  rw [selectiveDensity_apply]
  exact div_nonneg (mul_nonneg (hf y) (hp y)) hφ.le

/-- When $\varphi(\theta) \neq 0$, the selective density $f_S(y; \theta)$ integrates to $1$ with
respect to $\mu$ (`sn-article.tex:178-180`). -/
theorem integral_selectiveDensity {𝒴 : Type u} {Θ : Type v} [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (p : 𝒴 → ℝ) (θ : Θ)
    (hφ : selectionProb μ f p θ ≠ 0) :
    ∫ y, selectiveDensity μ f p θ y ∂μ = 1 := by
  simp only [selectiveDensity_apply]
  rw [integral_div, ← selectionProb_apply, div_self hφ]

/-- Selective expectation $\mathbb{E}_\theta[g(Y) \mid S] = \int g(y) f_S(y; \theta) \, d\mu(y)$
equals $\frac{1}{\varphi(\theta)} \int g(y) f(y; \theta) p(y) \, d\mu(y)$
(`sn-article.tex:178-180`). -/
theorem integral_mul_selectiveDensity {𝒴 : Type u} {Θ : Type v} [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (p : 𝒴 → ℝ) (θ : Θ) (g : 𝒴 → ℝ) :
    ∫ y, g y * selectiveDensity μ f p θ y ∂μ =
      (∫ y, g y * (f θ y * p y) ∂μ) / selectionProb μ f p θ := by
  simp only [selectiveDensity_apply, ← mul_div_assoc, integral_div]

/-! ### Example 1: File Drawer Problem (`\label{EX: file_drawer}`, `sn-article.tex:142-146`) -/

/-- Deterministic selection function in Example 1 (*File drawer problem*,
`sn-article.tex:142-144`): given full data $y = (y_{(1)}, y_{(2)})$,
reject $H_0 : \theta = 0$ and select $\theta$ for inference whenever $T(y_{(1)}) > t$. -/
noncomputable def fileDrawerDetSelection {𝒴₁ : Type u} {𝒴₂ : Type v}
    (T : 𝒴₁ → ℝ) (t : ℝ) (y : 𝒴₁ × 𝒴₂) : ℝ :=
  indicatorSelection {z : 𝒴₁ × 𝒴₂ | t < T z.1} y

lemma fileDrawerDetSelection_def {𝒴₁ : Type u} {𝒴₂ : Type v} (T : 𝒴₁ → ℝ) (t : ℝ) :
    fileDrawerDetSelection (𝒴₂ := 𝒴₂) T t =
      indicatorSelection {z : 𝒴₁ × 𝒴₂ | t < T z.1} := by rfl

@[simp]
lemma fileDrawerDetSelection_apply {𝒴₁ : Type u} {𝒴₂ : Type v}
    (T : 𝒴₁ → ℝ) (t : ℝ) (y : 𝒴₁ × 𝒴₂) :
    fileDrawerDetSelection T t y =
      indicatorSelection {z : 𝒴₁ × 𝒴₂ | t < T z.1} y := by rfl

/-- Randomised selection function in Example 1 (*File drawer problem*,
`sn-article.tex:142-144`): $p(y) = \mathbb{P}_W(T(y_1, \ldots, y_{n_1}) + W > t)$ for independent
noise $W \sim \nu_W$. -/
noncomputable def fileDrawerRandSelection {𝒴₁ : Type u} {𝒴₂ : Type v}
    (νW : Measure ℝ) (T : 𝒴₁ → ℝ) (t : ℝ) (y : 𝒴₁ × 𝒴₂) : ℝ :=
  (νW {w : ℝ | t < T y.1 + w}).toReal

lemma fileDrawerRandSelection_def {𝒴₁ : Type u} {𝒴₂ : Type v}
    (νW : Measure ℝ) (T : 𝒴₁ → ℝ) (t : ℝ) :
    fileDrawerRandSelection (𝒴₂ := 𝒴₂) νW T t =
      fun y ↦ (νW {w : ℝ | t < T y.1 + w}).toReal := by rfl

@[simp]
lemma fileDrawerRandSelection_apply {𝒴₁ : Type u} {𝒴₂ : Type v}
    (νW : Measure ℝ) (T : 𝒴₁ → ℝ) (t : ℝ) (y : 𝒴₁ × 𝒴₂) :
    fileDrawerRandSelection νW T t y = (νW {w : ℝ | t < T y.1 + w}).toReal := by rfl

/-- Pointwise excess of the file-drawer integrand: for every $y = (y_{(1)}, y_{(2)})$ with
$f(y; \theta) \ge 0$, $(T(y_{(1)}) - t) f(y; \theta) \mathbf{1}\{T(y_{(1)}) > t\} \ge 0$, with
strict positivity whenever $T(y_{(1)}) > t$ and $f(y; \theta) > 0$ (`sn-article.tex:143-146`). -/
theorem fileDrawer_excess_nonneg {𝒴₁ : Type u} {𝒴₂ : Type v} {Θ : Type w}
    (f : Θ → 𝒴₁ × 𝒴₂ → ℝ) (T : 𝒴₁ → ℝ) (t : ℝ) (θ : Θ) (y : 𝒴₁ × 𝒴₂)
    (hf : 0 ≤ f θ y) :
    0 ≤ (T y.1 - t) * (f θ y * fileDrawerDetSelection T t y) := by
  rw [fileDrawerDetSelection_apply, indicatorSelection_apply]
  by_cases hy : t < T y.1
  · have hmem : y ∈ {z : 𝒴₁ × 𝒴₂ | t < T z.1} := hy
    rw [Set.indicator_of_mem hmem, mul_one]
    exact mul_nonneg (sub_nonneg.mpr hy.le) hf
  · have hmem : y ∉ {z : 𝒴₁ × 𝒴₂ | t < T z.1} := hy
    rw [Set.indicator_of_notMem hmem, mul_zero, mul_zero]

/-- Publication bias / file drawer effect (`sn-article.tex:142-146`): when the selection rule is
$p(y) = \mathbf{1}\{T(y_{(1)}) > t\}$ for a nonnegative density $f(\cdot; \theta) \ge 0$ with
positive selection probability $\varphi(\theta) > 0$, the selective expectation
$\mathbb{E}_\theta[T(Y_{(1)}) \mid S]$ strictly exceeds the threshold $t$ (so under the null
$\theta = 0$ with $t \ge 0$, published selective estimates strictly overstate $0$). -/
theorem fileDrawer_selectiveExpectation_gt {𝒴₁ : Type u} {𝒴₂ : Type v} {Θ : Type w}
    [MeasurableSpace 𝒴₁] [MeasurableSpace 𝒴₂]
    (μ : Measure (𝒴₁ × 𝒴₂)) (f : Θ → 𝒴₁ × 𝒴₂ → ℝ) (T : 𝒴₁ → ℝ) (t : ℝ) (θ : Θ)
    (hf : ∀ y, 0 ≤ f θ y)
    (hφ : 0 < selectionProb μ f (fileDrawerDetSelection T t) θ)
    (hintT : Integrable (fun y : 𝒴₁ × 𝒴₂ ↦ T y.1 * (f θ y * fileDrawerDetSelection T t y)) μ)
    (hint1 : Integrable (fun y : 𝒴₁ × 𝒴₂ ↦ f θ y * fileDrawerDetSelection T t y) μ) :
    t < ∫ y : 𝒴₁ × 𝒴₂, T y.1 * selectiveDensity μ f (fileDrawerDetSelection T t) θ y ∂μ := by
  rw [integral_mul_selectiveDensity, lt_div_iff₀ hφ]
  have heq :
      (fun y : 𝒴₁ × 𝒴₂ ↦ (T y.1 - t) * (f θ y * fileDrawerDetSelection T t y)) =
        fun y ↦ T y.1 * (f θ y * fileDrawerDetSelection T t y) -
          t * (f θ y * fileDrawerDetSelection T t y) := by
    ext y; ring
  have hint_ex : Integrable
      (fun y : 𝒴₁ × 𝒴₂ ↦ (T y.1 - t) * (f θ y * fileDrawerDetSelection T t y)) μ := by
    rw [heq]
    exact hintT.sub (hint1.const_mul t)
  have hnn : 0 ≤ fun y : 𝒴₁ × 𝒴₂ ↦ (T y.1 - t) * (f θ y * fileDrawerDetSelection T t y) :=
    fun y ↦ fileDrawer_excess_nonneg f T t θ y (hf y)
  have hnonneg_int :
      0 ≤ ∫ y : 𝒴₁ × 𝒴₂, (T y.1 - t) * (f θ y * fileDrawerDetSelection T t y) ∂μ :=
    integral_nonneg hnn
  have hstrict :
      0 < ∫ y : 𝒴₁ × 𝒴₂, (T y.1 - t) * (f θ y * fileDrawerDetSelection T t y) ∂μ := by
    refine lt_of_le_of_ne hnonneg_int fun hzero ↦ ?_
    have hae : (fun y : 𝒴₁ × 𝒴₂ ↦
        (T y.1 - t) * (f θ y * fileDrawerDetSelection T t y)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg hnn hint_ex).mp hzero.symm
    have hae_sel : (fun y : 𝒴₁ × 𝒴₂ ↦ f θ y * fileDrawerDetSelection T t y) =ᵐ[μ] 0 := by
      filter_upwards [hae] with y hy
      change (T y.1 - t) * (f θ y * fileDrawerDetSelection T t y) = 0 at hy
      by_cases hgt : t < T y.1
      · exact (mul_eq_zero.mp hy).resolve_left (sub_pos.mpr hgt).ne'
      · have hnot : y ∉ {z : 𝒴₁ × 𝒴₂ | t < T z.1} := hgt
        simp [fileDrawerDetSelection_apply, indicatorSelection_apply, Set.indicator_of_notMem hnot]
    have hφ0 : selectionProb μ f (fileDrawerDetSelection T t) θ = 0 := by
      rw [selectionProb_apply, integral_congr_ae hae_sel]
      simp
    linarith
  have hdiff :
      (∫ y : 𝒴₁ × 𝒴₂, (T y.1 - t) * (f θ y * fileDrawerDetSelection T t y) ∂μ) =
        (∫ y : 𝒴₁ × 𝒴₂, T y.1 * (f θ y * fileDrawerDetSelection T t y) ∂μ) -
          t * selectionProb μ f (fileDrawerDetSelection T t) θ := by
    rw [heq, integral_sub hintT (hint1.const_mul t), integral_const_mul, selectionProb_apply]
  linarith

/-! ### Example 2: Regression Model After Variable Selection (`sn-article.tex:148-150`) -/

/-- The sub-design matrix $X(s) \in \mathbb{R}^{n \times |s|}$ containing the columns of the design
matrix $X \in \mathbb{R}^{n \times p}$ indexed by the selected covariate subset
$s \subseteq \{1, \ldots, p\}$ (`\label{EX: regression}`, `sn-article.tex:148-150`). -/
def subDesignMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (s : Finset (Fin p)) :
    Matrix (Fin n) s ℝ :=
  X.submatrix id Subtype.val

lemma subDesignMatrix_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (s : Finset (Fin p)) :
    subDesignMatrix X s = X.submatrix id Subtype.val := by rfl

@[simp]
lemma subDesignMatrix_apply {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (s : Finset (Fin p))
    (i : Fin n) (j : s) :
    subDesignMatrix X s i j = X i j.1 := by rfl

/-- The selected-model projection parameter
$\psi_s = (X(s)^T X(s))^{-1} X(s)^T \mu \in \mathbb{R}^{|s|}$ representing the coefficients of the
best linear predictor of $Y$ given only the selected covariates $s$, where
$\mu = \mathbb{E}_\theta[Y \mid X] \in \mathbb{R}^n$ (`\label{EX: regression}`,
`sn-article.tex:148-150`, `279`). -/
noncomputable def regressionProjectionParam {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (s : Finset (Fin p)) (μ : Fin n → ℝ) : s → ℝ :=
  (((subDesignMatrix X s)ᵀ * subDesignMatrix X s)⁻¹ * (subDesignMatrix X s)ᵀ) *ᵥ μ

lemma regressionProjectionParam_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (s : Finset (Fin p)) (μ : Fin n → ℝ) :
    regressionProjectionParam X s μ =
      (((subDesignMatrix X s)ᵀ * subDesignMatrix X s)⁻¹ * (subDesignMatrix X s)ᵀ) *ᵥ μ := by rfl

@[simp]
lemma regressionProjectionParam_apply {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (s : Finset (Fin p)) (μ : Fin n → ℝ) (j : s) :
    regressionProjectionParam X s μ j =
      ((((subDesignMatrix X s)ᵀ * subDesignMatrix X s)⁻¹ * (subDesignMatrix X s)ᵀ) *ᵥ μ) j := by
  rfl

/-- The selection function $p(y) = \mathbf{1}\{y \in E(s)\}$ in Example 2
(`\label{EX: regression}`, `sn-article.tex:148-150`, `279`), where $E(s) = \{y \in \mathbb{R}^n \mid
\hat{s}(y) = s\}$ is the set of response vectors for which the variable-selection algorithm outputs
the selected subset $s$. -/
noncomputable def regressionSelectionFunction {n p : ℕ}
    (selector : (Fin n → ℝ) → Finset (Fin p)) (s : Finset (Fin p)) (y : Fin n → ℝ) : ℝ :=
  indicatorSelection {y' : Fin n → ℝ | selector y' = s} y

lemma regressionSelectionFunction_def {n p : ℕ}
    (selector : (Fin n → ℝ) → Finset (Fin p)) (s : Finset (Fin p)) :
    regressionSelectionFunction selector s =
      indicatorSelection {y' : Fin n → ℝ | selector y' = s} := by rfl

@[simp]
lemma regressionSelectionFunction_apply {n p : ℕ}
    (selector : (Fin n → ℝ) → Finset (Fin p)) (s : Finset (Fin p)) (y : Fin n → ℝ) :
    regressionSelectionFunction selector s y =
      indicatorSelection {y' : Fin n → ℝ | selector y' = s} y := by rfl

/-- When $X(s)^T X(s)$ is invertible, the projection parameter
$\psi_s = (X(s)^T X(s))^{-1} X(s)^T \mu$ satisfies the normal equation
$(X(s)^T X(s)) \psi_s = X(s)^T \mu$ (`sn-article.tex:149`, `279`). -/
theorem regressionProjectionParam_normal_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (s : Finset (Fin p)) (μ : Fin n → ℝ)
    (hG : IsUnit ((subDesignMatrix X s)ᵀ * subDesignMatrix X s).det) :
    ((subDesignMatrix X s)ᵀ * subDesignMatrix X s) *ᵥ regressionProjectionParam X s μ =
      (subDesignMatrix X s)ᵀ *ᵥ μ := by
  rw [regressionProjectionParam_def, mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hG, Matrix.one_mul]

/-- Orthogonality of the projection residual: $X(s)^T (\mu - X(s) \psi_s) = 0$ whenever
$X(s)^T X(s)$ is invertible (`sn-article.tex:149`, `279`). -/
theorem regressionProjectionParam_residual_ortho {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (s : Finset (Fin p)) (μ : Fin n → ℝ)
    (hG : IsUnit ((subDesignMatrix X s)ᵀ * subDesignMatrix X s).det) :
    (subDesignMatrix X s)ᵀ *ᵥ (μ - subDesignMatrix X s *ᵥ regressionProjectionParam X s μ) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, regressionProjectionParam_normal_eq X s μ hG, sub_self]

/-- Pythagorean least-squares identity for the projection parameter $\psi_s$ (`sn-article.tex:149`,
`279`): for any coefficient vector $\beta \in \mathbb{R}^{|s|}$,
$\|\mu - X(s)\beta\|_2^2 = \|\mu - X(s)\psi_s\|_2^2 + \|X(s)(\psi_s - \beta)\|_2^2$, proving that
$\psi_s$ is the best linear predictor of $\mu = \mathbb{E}_\theta[Y \mid X]$ given the selected
covariates $s$. -/
theorem regressionProjectionParam_sq_dist_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (s : Finset (Fin p)) (μ : Fin n → ℝ) (β : s → ℝ)
    (hG : IsUnit ((subDesignMatrix X s)ᵀ * subDesignMatrix X s).det) :
    dotProduct (μ - subDesignMatrix X s *ᵥ β) (μ - subDesignMatrix X s *ᵥ β) =
      dotProduct (μ - subDesignMatrix X s *ᵥ regressionProjectionParam X s μ)
        (μ - subDesignMatrix X s *ᵥ regressionProjectionParam X s μ) +
      dotProduct (subDesignMatrix X s *ᵥ (regressionProjectionParam X s μ - β))
        (subDesignMatrix X s *ᵥ (regressionProjectionParam X s μ - β)) := by
  set Xs := subDesignMatrix X s
  set ψ := regressionProjectionParam X s μ
  set r := μ - Xs *ᵥ ψ
  set d := Xs *ᵥ (ψ - β)
  have hdecomp : μ - Xs *ᵥ β = r + d := by
    dsimp [r, d]
    rw [mulVec_sub]
    abel
  have hortho : dotProduct r d = 0 := by
    dsimp [d]
    rw [dotProduct_mulVec, ← mulVec_transpose]
    have hr0 : Xsᵀ *ᵥ r = 0 := regressionProjectionParam_residual_ortho X s μ hG
    rw [hr0, zero_dotProduct]
  have hortho' : dotProduct d r = 0 := by
    rw [dotProduct_comm, hortho]
  rw [hdecomp, add_dotProduct, dotProduct_add, dotProduct_add, hortho, hortho', add_zero, zero_add]

/-- Global least-squares optimality of the selected-model projection parameter $\psi_s$
(`sn-article.tex:149`, `279`): for every coefficient vector $\beta \in \mathbb{R}^{|s|}$,
$\|\mu - X(s)\psi_s\|_2^2 \le \|\mu - X(s)\beta\|_2^2$. -/
theorem regressionProjectionParam_sq_dist_le {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (s : Finset (Fin p)) (μ : Fin n → ℝ) (β : s → ℝ)
    (hG : IsUnit ((subDesignMatrix X s)ᵀ * subDesignMatrix X s).det) :
    dotProduct (μ - subDesignMatrix X s *ᵥ regressionProjectionParam X s μ)
      (μ - subDesignMatrix X s *ᵥ regressionProjectionParam X s μ) ≤
      dotProduct (μ - subDesignMatrix X s *ᵥ β) (μ - subDesignMatrix X s *ᵥ β) := by
  rw [regressionProjectionParam_sq_dist_eq X s μ β hG]
  have hnn :
      0 ≤ dotProduct (subDesignMatrix X s *ᵥ (regressionProjectionParam X s μ - β))
        (subDesignMatrix X s *ᵥ (regressionProjectionParam X s μ - β)) := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  linarith

/-! ### Fisher's Weighted Distribution Factorization (`sn-article.tex:152-155`) -/

/-- Weighted marginal density $g(y_i; \theta) = \frac{f_i(y_i; \theta) w_i(y_i)}{\varphi_i(\theta)}$
in Fisher's model (`sn-article.tex:152-155`). -/
noncomputable def fisherWeightedDensity {𝒴 : Type u} {Θ : Type v} [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (w : 𝒴 → ℝ) (θ : Θ) (y : 𝒴) : ℝ :=
  selectiveDensity μ f w θ y

lemma fisherWeightedDensity_def {𝒴 : Type u} {Θ : Type v} [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (w : 𝒴 → ℝ) :
    fisherWeightedDensity μ f w = selectiveDensity μ f w := by rfl

@[simp]
lemma fisherWeightedDensity_apply {𝒴 : Type u} {Θ : Type v} [MeasurableSpace 𝒴]
    (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (w : 𝒴 → ℝ) (θ : Θ) (y : 𝒴) :
    fisherWeightedDensity μ f w θ y = selectiveDensity μ f w θ y := by rfl

/-- When observations $(Y_1, Y_2)$ are independent with joint density
$f(y_1, y_2; \theta) = f_1(y_1; \theta) f_2(y_2; \theta)$ on $\mu_1 \times \mu_2$ and the selection
function factorizes as $p(y_1, y_2) = w_1(y_1) w_2(y_2)$, the marginal selection probability
factorizes as $\varphi(\theta) = \varphi_1(\theta) \varphi_2(\theta)$ (`sn-article.tex:154`). -/
theorem selectionProb_prod {𝒴₁ : Type u} {𝒴₂ : Type v} {Θ : Type w}
    [MeasurableSpace 𝒴₁] [MeasurableSpace 𝒴₂]
    (μ₁ : Measure 𝒴₁) (μ₂ : Measure 𝒴₂) [SFinite μ₁] [SFinite μ₂]
    (f₁ : Θ → 𝒴₁ → ℝ) (f₂ : Θ → 𝒴₂ → ℝ) (w₁ : 𝒴₁ → ℝ) (w₂ : 𝒴₂ → ℝ) (θ : Θ) :
    selectionProb (μ₁.prod μ₂) (fun θ' y ↦ f₁ θ' y.1 * f₂ θ' y.2)
      (fun y ↦ w₁ y.1 * w₂ y.2) θ =
      selectionProb μ₁ f₁ w₁ θ * selectionProb μ₂ f₂ w₂ θ := by
  simp only [selectionProb_apply]
  have hrew :
      (fun y : 𝒴₁ × 𝒴₂ ↦ (f₁ θ y.1 * f₂ θ y.2) * (w₁ y.1 * w₂ y.2)) =
        fun y : 𝒴₁ × 𝒴₂ ↦ (fun y₁ ↦ f₁ θ y₁ * w₁ y₁) y.1 *
          (fun y₂ ↦ f₂ θ y₂ * w₂ y₂) y.2 := by
    ext y; ring
  rw [hrew, integral_prod_mul (μ := μ₁) (ν := μ₂)
    (fun y₁ ↦ f₁ θ y₁ * w₁ y₁) (fun y₂ ↦ f₂ θ y₂ * w₂ y₂)]

/-- Factorization of the selective distribution under multiplicative recording weights
(`sn-article.tex:154`): when $Y_1, Y_2$ are independent and $p(y_1, y_2) = w_1(y_1) w_2(y_2)$,
the selective density factorizes into the product of the individual Fisher weighted densities
$f_S(y_1, y_2; \theta) = g_1(y_1; \theta) g_2(y_2; \theta)$. -/
theorem selectiveDensity_prod {𝒴₁ : Type u} {𝒴₂ : Type v} {Θ : Type w}
    [MeasurableSpace 𝒴₁] [MeasurableSpace 𝒴₂]
    (μ₁ : Measure 𝒴₁) (μ₂ : Measure 𝒴₂) [SFinite μ₁] [SFinite μ₂]
    (f₁ : Θ → 𝒴₁ → ℝ) (f₂ : Θ → 𝒴₂ → ℝ) (w₁ : 𝒴₁ → ℝ) (w₂ : 𝒴₂ → ℝ)
    (θ : Θ) (y : 𝒴₁ × 𝒴₂) :
    selectiveDensity (μ₁.prod μ₂) (fun θ' z ↦ f₁ θ' z.1 * f₂ θ' z.2)
      (fun z ↦ w₁ z.1 * w₂ z.2) θ y =
      fisherWeightedDensity μ₁ f₁ w₁ θ y.1 * fisherWeightedDensity μ₂ f₂ w₂ θ y.2 := by
  simp only [selectiveDensity_apply, fisherWeightedDensity_apply]
  rw [selectionProb_prod]
  ring

/-! ### Section 2: Bayesian Fixed-Parameter vs. Random-Parameter Regimes -/

/-- The standard (unadjusted) Bayesian posterior density
$\pi(\theta \mid y) = \frac{\pi(\theta) f(y; \theta)}
{\int_\Theta \pi(\tilde\theta) f(y; \tilde\theta) \, d\nu(\tilde\theta)}$
with respect to prior density $\pi$ on $(\Theta, \nu)$ (`sn-article.tex:162-171`). -/
noncomputable def bayesianPosterior {𝒴 : Type u} {Θ : Type v} [MeasurableSpace Θ]
    (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝒴 → ℝ) (y : 𝒴) (θ : Θ) : ℝ :=
  π θ * f θ y / ∫ θ', π θ' * f θ' y ∂ν

lemma bayesianPosterior_def {𝒴 : Type u} {Θ : Type v} [MeasurableSpace Θ]
    (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝒴 → ℝ) :
    bayesianPosterior ν π f = fun y θ ↦ π θ * f θ y / ∫ θ', π θ' * f θ' y ∂ν := by rfl

@[simp]
lemma bayesianPosterior_apply {𝒴 : Type u} {Θ : Type v} [MeasurableSpace Θ]
    (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝒴 → ℝ) (y : 𝒴) (θ : Θ) :
    bayesianPosterior ν π f y θ = π θ * f θ y / ∫ θ', π θ' * f θ' y ∂ν := by rfl

/-- Posterior density in the Bayesian *fixed-parameter regime* (`sn-article.tex:164-167`):
$\theta$ is sampled from $\pi(\theta)$, fixed, and $Y$ is sampled conditionally on $\theta$ until
$\psi_1$ is selected, yielding posterior density proportional to
$\pi(\theta) \frac{f(y; \theta)}{\mathbb{P}(I = 1 \mid \theta)}$. -/
noncomputable def fixedRegimePosterior {𝒴 : Type u} {Θ : Type v}
    [MeasurableSpace 𝒴] [MeasurableSpace Θ]
    (μ : Measure 𝒴) (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝒴 → ℝ) (p : 𝒴 → ℝ)
    (y : 𝒴) (θ : Θ) : ℝ :=
  (π θ * (f θ y / selectionProb μ f p θ)) /
    ∫ θ', π θ' * (f θ' y / selectionProb μ f p θ') ∂ν

lemma fixedRegimePosterior_def {𝒴 : Type u} {Θ : Type v}
    [MeasurableSpace 𝒴] [MeasurableSpace Θ]
    (μ : Measure 𝒴) (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝒴 → ℝ) (p : 𝒴 → ℝ) :
    fixedRegimePosterior μ ν π f p =
      fun y θ ↦ (π θ * (f θ y / selectionProb μ f p θ)) /
        ∫ θ', π θ' * (f θ' y / selectionProb μ f p θ') ∂ν := by rfl

@[simp]
lemma fixedRegimePosterior_apply {𝒴 : Type u} {Θ : Type v}
    [MeasurableSpace 𝒴] [MeasurableSpace Θ]
    (μ : Measure 𝒴) (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝒴 → ℝ) (p : 𝒴 → ℝ)
    (y : 𝒴) (θ : Θ) :
    fixedRegimePosterior μ ν π f p y θ =
      (π θ * (f θ y / selectionProb μ f p θ)) /
        ∫ θ', π θ' * (f θ' y / selectionProb μ f p θ') ∂ν := by rfl

/-- Posterior density in the Bayesian *random-parameter regime* (`sn-article.tex:168-172`):
pairs $(\theta, Y)$ are sampled jointly from $\pi(\theta) f(y; \theta)$ until $\psi_1$ is selected
with probability $p(y) = \mathbb{P}(I = 1 \mid y)$, and then conditioned on $Y = y$. -/
noncomputable def randomRegimePosterior {𝒴 : Type u} {Θ : Type v} [MeasurableSpace Θ]
    (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝒴 → ℝ) (p : 𝒴 → ℝ) (y : 𝒴) (θ : Θ) : ℝ :=
  (π θ * f θ y * p y) / ∫ θ', (π θ' * f θ' y * p y) ∂ν

lemma randomRegimePosterior_def {𝒴 : Type u} {Θ : Type v} [MeasurableSpace Θ]
    (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝒴 → ℝ) (p : 𝒴 → ℝ) :
    randomRegimePosterior ν π f p =
      fun y θ ↦ (π θ * f θ y * p y) / ∫ θ', (π θ' * f θ' y * p y) ∂ν := by rfl

@[simp]
lemma randomRegimePosterior_apply {𝒴 : Type u} {Θ : Type v} [MeasurableSpace Θ]
    (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝒴 → ℝ) (p : 𝒴 → ℝ) (y : 𝒴) (θ : Θ) :
    randomRegimePosterior ν π f p y θ =
      (π θ * f θ y * p y) / ∫ θ', (π θ' * f θ' y * p y) ∂ν := by rfl

/-- In the Bayesian *fixed-parameter regime*, the posterior density starting from the selective
likelihood $f_S(y; \theta) = f(y; \theta) p(y) / \varphi(\theta)$ equals `fixedRegimePosterior`
whenever $p(y) \neq 0$, because $p(y)$ cancels between numerator and denominator
(`sn-article.tex:165-167`). -/
theorem fixedRegimePosterior_eq_of_selectiveDensity {𝒴 : Type u} {Θ : Type v}
    [MeasurableSpace 𝒴] [MeasurableSpace Θ]
    (μ : Measure 𝒴) (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝒴 → ℝ) (p : 𝒴 → ℝ)
    (y : 𝒴) (hp : p y ≠ 0) (θ : Θ) :
    (π θ * selectiveDensity μ f p θ y) / (∫ θ', π θ' * selectiveDensity μ f p θ' y ∂ν) =
      fixedRegimePosterior μ ν π f p y θ := by
  simp only [selectiveDensity_apply, fixedRegimePosterior_apply]
  have hrew :
      (fun θ' : Θ ↦ π θ' * (f θ' y * p y / selectionProb μ f p θ')) =
        fun θ' : Θ ↦ (π θ' * (f θ' y / selectionProb μ f p θ')) * p y := by
    ext θ'; ring
  have hnum :
      π θ * (f θ y * p y / selectionProb μ f p θ) =
        (π θ * (f θ y / selectionProb μ f p θ)) * p y := by
    ring
  rw [hrew, integral_mul_const, hnum, mul_div_mul_right _ _ hp]

/-- Proportionality law for the fixed-parameter Bayesian posterior (`sn-article.tex:166`):
$\frac{\pi(\theta_1 \mid y, I = 1)}{\pi(\theta_2 \mid y, I = 1)} =
\frac{\pi(\theta_1) f(y; \theta_1) / \mathbb{P}(I = 1 \mid \theta_1)}
     {\pi(\theta_2) f(y; \theta_2) / \mathbb{P}(I = 1 \mid \theta_2)}$
whenever the marginal normalizing integral is nonzero. -/
theorem fixedRegimePosterior_ratio {𝒴 : Type u} {Θ : Type v}
    [MeasurableSpace 𝒴] [MeasurableSpace Θ]
    (μ : Measure 𝒴) (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝒴 → ℝ) (p : 𝒴 → ℝ)
    (y : 𝒴) (θ₁ θ₂ : Θ)
    (hZ : (∫ θ', π θ' * (f θ' y / selectionProb μ f p θ') ∂ν) ≠ 0) :
    fixedRegimePosterior μ ν π f p y θ₁ / fixedRegimePosterior μ ν π f p y θ₂ =
      (π θ₁ * (f θ₁ y / selectionProb μ f p θ₁)) /
        (π θ₂ * (f θ₂ y / selectionProb μ f p θ₂)) := by
  simp only [fixedRegimePosterior_apply]
  exact div_div_div_cancel_right₀ hZ _ _

/-- In the Bayesian *random-parameter regime*, conditioning on selection is redundant
(`sn-article.tex:168-172`): $\pi(\theta \mid y, I = 1) = \pi(\theta \mid y)$ for every observed $y$
with positive selection probability $p(y) \neq 0$. -/
theorem randomRegimePosterior_eq_bayesianPosterior {𝒴 : Type u} {Θ : Type v}
    [MeasurableSpace Θ] (ν : Measure Θ) (π : Θ → ℝ) (f : Θ → 𝒴 → ℝ) (p : 𝒴 → ℝ)
    (y : 𝒴) (hp : p y ≠ 0) (θ : Θ) :
    randomRegimePosterior ν π f p y θ = bayesianPosterior ν π f y θ := by
  simp only [randomRegimePosterior_apply, bayesianPosterior_apply]
  rw [integral_mul_const, mul_div_mul_right _ _ hp]

end Papers.arxiv_2502_02213
