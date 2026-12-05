/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar, "Active
   Nonparametric Two-Sample Testing by Betting on Heterogeneous Data Sources", arXiv:2512.22403,
   https://arxiv.org/abs/2512.22403v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.CoinBetting.OnlineNewton

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Moments.Azuma

/-!
# Problem Formulation, Discrepancy Metrics, and Conditional Product Sampling

Core mathematical definitions and probabilistic infrastructure for active nonparametric two-sample
testing across `K` heterogeneous data sources (`arXiv:2512.22403`, `arXiv_v0.tex`, Section II and
Section VI-F):

1. **Hypotheses and test-function discrepancies**: `GlobalNull`, `GlobalAlt`,
   `IsBoundedTestClass`, `IsSymmetricTestClass`, `pairMean`, `discrepancy`, `IsWitnessFunc`,
   `IsOptimalSource`, `suboptGap`, `supStd`, `supSecMomStd`, `supSqVar`, together with moment
   inequalities (`supSecMomStd_sq_le`, `supSecMomStd_le_add`, `sqrt_supSecMomStd_le`).
2. **Conditional paired sampling and Fubini disintegration**: `IsConditionalPairedSource`,
   `IsPredStrategy`, `IsBetStrategy`, and the conditional product disintegration theorem
   `IsConditionalPairedSource.condExp_indicator_prod_ae_eq` together with the exponential
   Hoeffding supermartingale `IsConditionalPairedSource.supermartingale_indicator_exp_hoeffding`.

## Main declarations

- `Papers.arxiv_2512_22403.GlobalNull`, `Papers.arxiv_2512_22403.GlobalAlt`
- `Papers.arxiv_2512_22403.IsBoundedTestClass`, `Papers.arxiv_2512_22403.IsSymmetricTestClass`
- `Papers.arxiv_2512_22403.discrepancy`, `Papers.arxiv_2512_22403.IsWitnessFunc`,
  `Papers.arxiv_2512_22403.IsOptimalSource`, `Papers.arxiv_2512_22403.suboptGap`
- `Papers.arxiv_2512_22403.supStd`, `Papers.arxiv_2512_22403.supSecMomStd`,
  `Papers.arxiv_2512_22403.supSqVar`
- `Papers.arxiv_2512_22403.supSecMomStd_sq_le`, `Papers.arxiv_2512_22403.supSecMomStd_le_add`,
  `Papers.arxiv_2512_22403.sqrt_supSecMomStd_le`
- `Papers.arxiv_2512_22403.IsConditionalPairedSource`,
  `Papers.arxiv_2512_22403.IsPredStrategy`, `Papers.arxiv_2512_22403.IsBetStrategy`
- `Papers.arxiv_2512_22403.IsConditionalPairedSource.condExp_indicator_prod_ae_eq`,
  `Papers.arxiv_2512_22403.IsConditionalPairedSource.supermartingale_indicator_exp_hoeffding`

## Source correspondence

- `arXiv:2512.22403` (`arXiv_v0.tex`): Section II (`\label{sec:problem_form}`),
  Assumptions 1–3 (`\label{a:positive_subopt_gap}`, `\label{a:distinguishability}`,
  `\label{a:symmetric_G}`), Definition 1 (`\label{def:ASN2T}`),
  `\label{eq:optimal_pred}`, and Lemma 12 (`\label{le:basic_ineq}`).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2512_22403

/-! ### Hypotheses, Bounded Test Classes, and Source Discrepancy Metrics -/

section SymmetricTestClass

variable {𝒳 : Type*}

/-- Symmetry assumption on `𝒢`: closure under negation `g ↦ -g`. -/
def IsSymmetricTestClass (𝒢 : Set (𝒳 → ℝ)) : Prop :=
  ∀ g ∈ 𝒢, -g ∈ 𝒢

lemma isSymmetricTestClass_def (𝒢 : Set (𝒳 → ℝ)) :
    IsSymmetricTestClass 𝒢 = ∀ g ∈ 𝒢, -g ∈ 𝒢 :=
  rfl

end SymmetricTestClass

section HypothesesAndMetrics

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {K : ℕ}

/-- Global null hypothesis: paired distributions match across all `K` data sources. -/
def GlobalNull (P₁ P₂ : Fin K → Measure 𝒳) : Prop :=
  ∀ k, P₁ k = P₂ k

lemma globalNull_def (P₁ P₂ : Fin K → Measure 𝒳) :
    GlobalNull P₁ P₂ = ∀ k, P₁ k = P₂ k :=
  rfl

/-- Global alternative hypothesis: at least one data source has distinct paired distributions. -/
def GlobalAlt (P₁ P₂ : Fin K → Measure 𝒳) : Prop :=
  ∃ k, P₁ k ≠ P₂ k

lemma globalAlt_def (P₁ P₂ : Fin K → Measure 𝒳) :
    GlobalAlt P₁ P₂ = ∃ k, P₁ k ≠ P₂ k :=
  rfl

lemma globalAlt_iff_not_globalNull (P₁ P₂ : Fin K → Measure 𝒳) :
    GlobalAlt P₁ P₂ ↔ ¬ GlobalNull P₁ P₂ := by
  simp [GlobalAlt, GlobalNull]

/-- Nonempty test-function class `𝒢` of measurable functions taking values in `[-1 / 2, 1 / 2]`. -/
def IsBoundedTestClass (𝒢 : Set (𝒳 → ℝ)) : Prop :=
  𝒢.Nonempty ∧ ∀ g ∈ 𝒢, Measurable g ∧ ∀ x, g x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)

lemma isBoundedTestClass_def (𝒢 : Set (𝒳 → ℝ)) :
    IsBoundedTestClass 𝒢 =
      (𝒢.Nonempty ∧ ∀ g ∈ 𝒢, Measurable g ∧ ∀ x, g x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
  rfl

lemma IsBoundedTestClass.nonempty {𝒢 : Set (𝒳 → ℝ)} (h𝒢 : IsBoundedTestClass 𝒢) :
    𝒢.Nonempty :=
  h𝒢.1

lemma IsBoundedTestClass.measurable_of_mem {𝒢 : Set (𝒳 → ℝ)} (h𝒢 : IsBoundedTestClass 𝒢)
    {g : 𝒳 → ℝ} (hg : g ∈ 𝒢) : Measurable g :=
  (h𝒢.2 g hg).1

lemma IsBoundedTestClass.mem_Icc_of_mem {𝒢 : Set (𝒳 → ℝ)} (h𝒢 : IsBoundedTestClass 𝒢)
    {g : 𝒳 → ℝ} (hg : g ∈ 𝒢) (x : 𝒳) : g x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
  (h𝒢.2 g hg).2 x

lemma IsBoundedTestClass.abs_le_half {𝒢 : Set (𝒳 → ℝ)} (h𝒢 : IsBoundedTestClass 𝒢)
    {g : 𝒳 → ℝ} (hg : g ∈ 𝒢) (x : 𝒳) : |g x| ≤ 1 / 2 :=
  abs_le.mpr ⟨by linarith [(h𝒢.mem_Icc_of_mem hg x).1], (h𝒢.mem_Icc_of_mem hg x).2⟩

lemma IsBoundedTestClass.sub_mem_Icc {𝒢 : Set (𝒳 → ℝ)} (h𝒢 : IsBoundedTestClass 𝒢)
    {g : 𝒳 → ℝ} (hg : g ∈ 𝒢) (x₁ x₂ : 𝒳) : g x₁ - g x₂ ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1 := h𝒢.mem_Icc_of_mem hg x₁
  have h2 := h𝒢.mem_Icc_of_mem hg x₂
  exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

lemma IsBoundedTestClass.abs_sub_le_one {𝒢 : Set (𝒳 → ℝ)} (h𝒢 : IsBoundedTestClass 𝒢)
    {g : 𝒳 → ℝ} (hg : g ∈ 𝒢) (x₁ x₂ : 𝒳) : |g x₁ - g x₂| ≤ 1 :=
  abs_le.mpr (h𝒢.sub_mem_Icc hg x₁ x₂)

/-- Expected test-function difference `𝔼[g(X_{k,1}) - g(X_{k,2})]` on source `k`. -/
noncomputable def pairMean (P₁ P₂ : Fin K → Measure 𝒳) (k : Fin K) (g : 𝒳 → ℝ) : ℝ :=
  (∫ x, g x ∂P₁ k) - ∫ x, g x ∂P₂ k

lemma pairMean_def (P₁ P₂ : Fin K → Measure 𝒳) (k : Fin K) (g : 𝒳 → ℝ) :
    pairMean P₁ P₂ k g = (∫ x, g x ∂P₁ k) - ∫ x, g x ∂P₂ k :=
  rfl

/-- Expected squared difference `𝔼[(g(X_{k,1}) - g(X_{k,2})) ^ 2]` under `P_{k,1} × P_{k,2}`. -/
noncomputable def pairSecondMoment (P₁ P₂ : Fin K → Measure 𝒳) (k : Fin K) (g : 𝒳 → ℝ) : ℝ :=
  ∫ p : 𝒳 × 𝒳, (g p.1 - g p.2) ^ 2 ∂((P₁ k).prod (P₂ k))

lemma pairSecondMoment_def (P₁ P₂ : Fin K → Measure 𝒳) (k : Fin K) (g : 𝒳 → ℝ) :
    pairSecondMoment P₁ P₂ k g = ∫ p : 𝒳 × 𝒳, (g p.1 - g p.2) ^ 2 ∂((P₁ k).prod (P₂ k)) :=
  rfl

/-- Variance `Var(g(X_{k,1}) - g(X_{k,2}))` under `P_{k,1} × P_{k,2}`. -/
noncomputable def pairVar (P₁ P₂ : Fin K → Measure 𝒳) (k : Fin K) (g : 𝒳 → ℝ) : ℝ :=
  ∫ p : 𝒳 × 𝒳, ((g p.1 - g p.2) - pairMean P₁ P₂ k g) ^ 2 ∂((P₁ k).prod (P₂ k))

lemma pairVar_def (P₁ P₂ : Fin K → Measure 𝒳) (k : Fin K) (g : 𝒳 → ℝ) :
    pairVar P₁ P₂ k g =
      ∫ p : 𝒳 × 𝒳, ((g p.1 - g p.2) - pairMean P₁ P₂ k g) ^ 2 ∂((P₁ k).prod (P₂ k)) :=
  rfl

/-- Variance of the squared difference `Var((g(X_{k,1}) - g(X_{k,2})) ^ 2)` under
`P_{k,1} × P_{k,2}`. -/
noncomputable def pairSqVar (P₁ P₂ : Fin K → Measure 𝒳) (k : Fin K) (g : 𝒳 → ℝ) : ℝ :=
  ∫ p : 𝒳 × 𝒳,
    ((g p.1 - g p.2) ^ 2 - pairSecondMoment P₁ P₂ k g) ^ 2 ∂((P₁ k).prod (P₂ k))

lemma pairSqVar_def (P₁ P₂ : Fin K → Measure 𝒳) (k : Fin K) (g : 𝒳 → ℝ) :
    pairSqVar P₁ P₂ k g =
      ∫ p : 𝒳 × 𝒳,
        ((g p.1 - g p.2) ^ 2 - pairSecondMoment P₁ P₂ k g) ^ 2 ∂((P₁ k).prod (P₂ k)) :=
  rfl

/-- `𝒢`-integral probability metric discrepancy `D^{(k)}_𝒢` on source `k`. -/
noncomputable def discrepancy (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ))
    (k : Fin K) : ℝ :=
  sSup ((fun g ↦ pairMean P₁ P₂ k g) '' 𝒢)

lemma discrepancy_def (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ)) (k : Fin K) :
    discrepancy P₁ P₂ 𝒢 k = sSup ((fun g ↦ pairMean P₁ P₂ k g) '' 𝒢) :=
  rfl

/-- Witness function `g* ∈ 𝒢` attaining the supremum discrepancy `D^{(k)}_𝒢`. -/
def IsWitnessFunc (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ)) (k : Fin K)
    (gStar : 𝒳 → ℝ) : Prop :=
  gStar ∈ 𝒢 ∧ pairMean P₁ P₂ k gStar = discrepancy P₁ P₂ 𝒢 k

lemma isWitnessFunc_def (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ)) (k : Fin K)
    (gStar : 𝒳 → ℝ) :
    IsWitnessFunc P₁ P₂ 𝒢 k gStar = (gStar ∈ 𝒢 ∧ pairMean P₁ P₂ k gStar = discrepancy P₁ P₂ 𝒢 k) :=
  rfl

/-- Source `aStar` achieves the largest discrepancy `D^{(a*)}_𝒢 = max_k D^{(k)}_𝒢`. -/
def IsOptimalSource (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ))
    (aStar : Fin K) : Prop :=
  ∀ k, discrepancy P₁ P₂ 𝒢 k ≤ discrepancy P₁ P₂ 𝒢 aStar

lemma isOptimalSource_def (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ)) (aStar : Fin K) :
    IsOptimalSource P₁ P₂ 𝒢 aStar = ∀ k, discrepancy P₁ P₂ 𝒢 k ≤ discrepancy P₁ P₂ 𝒢 aStar :=
  rfl

/-- Sub-optimality gap `r = D^{(a*)}_𝒢 - sup_{k ≠ a*} D^{(k)}_𝒢`. -/
noncomputable def suboptGap (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ))
    (aStar : Fin K) : ℝ :=
  discrepancy P₁ P₂ 𝒢 aStar - sSup (discrepancy P₁ P₂ 𝒢 '' {k : Fin K | k ≠ aStar})

lemma suboptGap_def (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ)) (aStar : Fin K) :
    suboptGap P₁ P₂ 𝒢 aStar =
      discrepancy P₁ P₂ 𝒢 aStar - sSup (discrepancy P₁ P₂ 𝒢 '' {k : Fin K | k ≠ aStar}) :=
  rfl

/-- Maximal standard deviation `σ_k = √(sup_{g ∈ 𝒢} Var(g(X_{k,1}) - g(X_{k,2})))`. -/
noncomputable def supStd (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ)) (k : Fin K) : ℝ :=
  Real.sqrt (sSup ((fun g ↦ pairVar P₁ P₂ k g) '' 𝒢))

lemma supStd_def (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ)) (k : Fin K) :
    supStd P₁ P₂ 𝒢 k = Real.sqrt (sSup ((fun g ↦ pairVar P₁ P₂ k g) '' 𝒢)) :=
  rfl

/-- Maximal root second moment `tildeσ_k = √(sup_{g ∈ 𝒢} 𝔼[(g(X_{k,1}) - g(X_{k,2})) ^ 2])`. -/
noncomputable def supSecMomStd (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ))
    (k : Fin K) : ℝ :=
  Real.sqrt (sSup ((fun g ↦ pairSecondMoment P₁ P₂ k g) '' 𝒢))

lemma supSecMomStd_def (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ)) (k : Fin K) :
    supSecMomStd P₁ P₂ 𝒢 k = Real.sqrt (sSup ((fun g ↦ pairSecondMoment P₁ P₂ k g) '' 𝒢)) :=
  rfl

/-- Maximal squared-difference variance `γ_k = sup_{g ∈ 𝒢} Var((g(X_{k,1}) - g(X_{k,2})) ^ 2)`. -/
noncomputable def supSqVar (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ))
    (k : Fin K) : ℝ :=
  sSup ((fun g ↦ pairSqVar P₁ P₂ k g) '' 𝒢)

lemma supSqVar_def (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ)) (k : Fin K) :
    supSqVar P₁ P₂ 𝒢 k = sSup ((fun g ↦ pairSqVar P₁ P₂ k g) '' 𝒢) :=
  rfl

section MetricBounds

variable {P₁ P₂ : Fin K → Measure 𝒳} {𝒢 : Set (𝒳 → ℝ)}

private lemma integrable_of_bounded (μ : Measure 𝒳) [IsProbabilityMeasure μ] {g : 𝒳 → ℝ}
    (hm : Measurable g) (hb : ∀ x, |g x| ≤ 1 / 2) : Integrable g μ :=
  Integrable.of_bound hm.aestronglyMeasurable (1 / 2) (ae_of_all _ fun x ↦ by
    simpa only [Real.norm_eq_abs] using hb x)

lemma pairMean_neg (k : Fin K) (g : 𝒳 → ℝ) :
    pairMean P₁ P₂ k (-g) = -pairMean P₁ P₂ k g := by
  simp only [pairMean_def, Pi.neg_apply, integral_neg]
  ring

lemma pairMean_eq_integral_prod (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢) {g : 𝒳 → ℝ}
    (hg : g ∈ 𝒢) (k : Fin K) :
    pairMean P₁ P₂ k g = ∫ p : 𝒳 × 𝒳, (g p.1 - g p.2) ∂((P₁ k).prod (P₂ k)) := by
  have _ : IsProbabilityMeasure (P₁ k) := hP₁ k
  have _ : IsProbabilityMeasure (P₂ k) := hP₂ k
  have hm := h𝒢.measurable_of_mem hg
  have hb := h𝒢.abs_le_half hg
  have hi₁ : Integrable g (P₁ k) := integrable_of_bounded (P₁ k) hm hb
  have hi₂ : Integrable g (P₂ k) := integrable_of_bounded (P₂ k) hm hb
  have hp : Integrable (fun p : 𝒳 × 𝒳 ↦ g p.1 - g p.2) ((P₁ k).prod (P₂ k)) :=
    (hi₁.comp_fst _).sub (hi₂.comp_snd _)
  rw [integral_prod _ hp]
  have hinner (x : 𝒳) : ∫ y : 𝒳, g x - g y ∂P₂ k = g x - ∫ y : 𝒳, g y ∂P₂ k := by
    rw [integral_sub (integrable_const (g x)) hi₂, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  calc pairMean P₁ P₂ k g = ∫ x : 𝒳, (g x - ∫ y : 𝒳, g y ∂P₂ k) ∂P₁ k := by
        rw [integral_sub hi₁ (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
          one_mul, pairMean_def]
    _ = ∫ x : 𝒳, ∫ y : 𝒳, g (x, y).1 - g (x, y).2 ∂P₂ k ∂P₁ k :=
        integral_congr_ae (.of_forall fun x ↦ (hinner x).symm)

lemma abs_pairMean_le_one (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢) {g : 𝒳 → ℝ}
    (hg : g ∈ 𝒢) (k : Fin K) :
    |pairMean P₁ P₂ k g| ≤ 1 := by
  have _ : IsProbabilityMeasure (P₁ k) := hP₁ k
  have _ : IsProbabilityMeasure (P₂ k) := hP₂ k
  rw [pairMean_eq_integral_prod hP₁ hP₂ h𝒢 hg k]
  calc |∫ p : 𝒳 × 𝒳, (g p.1 - g p.2) ∂((P₁ k).prod (P₂ k))|
      ≤ ∫ p : 𝒳 × 𝒳, |g p.1 - g p.2| ∂((P₁ k).prod (P₂ k)) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _p : 𝒳 × 𝒳, (1 : ℝ) ∂((P₁ k).prod (P₂ k)) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (integrable_const _) (ae_of_all _ fun p ↦ h𝒢.abs_sub_le_one hg p.1 p.2)
    _ = 1 := by simp

lemma bddAbove_pairMean (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢) (k : Fin K) :
    BddAbove ((fun g ↦ pairMean P₁ P₂ k g) '' 𝒢) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact (le_abs_self _).trans (abs_pairMean_le_one hP₁ hP₂ h𝒢 hg k)

lemma pairMean_le_discrepancy (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢) {g : 𝒳 → ℝ}
    (hg : g ∈ 𝒢) (k : Fin K) :
    pairMean P₁ P₂ k g ≤ discrepancy P₁ P₂ 𝒢 k :=
  le_csSup (bddAbove_pairMean hP₁ hP₂ h𝒢 k) ⟨g, hg, rfl⟩

lemma discrepancy_le_one (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢) (k : Fin K) :
    discrepancy P₁ P₂ 𝒢 k ≤ 1 := by
  obtain ⟨g₀, hg₀⟩ := h𝒢.nonempty
  refine csSup_le ⟨pairMean P₁ P₂ k g₀, g₀, hg₀, rfl⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  exact (le_abs_self _).trans (abs_pairMean_le_one hP₁ hP₂ h𝒢 hg k)

lemma discrepancy_nonneg_of_symmetric (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢)
    (hSym : IsSymmetricTestClass 𝒢) (k : Fin K) :
    0 ≤ discrepancy P₁ P₂ 𝒢 k := by
  obtain ⟨g₀, hg₀⟩ := h𝒢.nonempty
  have h1 := pairMean_le_discrepancy hP₁ hP₂ h𝒢 hg₀ k
  have h2 := pairMean_le_discrepancy hP₁ hP₂ h𝒢 (hSym g₀ hg₀) k
  rw [pairMean_neg] at h2
  linarith

lemma abs_pairMean_le_discrepancy_of_symmetric (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢)
    (hSym : IsSymmetricTestClass 𝒢) {g : 𝒳 → ℝ} (hg : g ∈ 𝒢) (k : Fin K) :
    |pairMean P₁ P₂ k g| ≤ discrepancy P₁ P₂ 𝒢 k := by
  refine abs_le.mpr ⟨?_, pairMean_le_discrepancy hP₁ hP₂ h𝒢 hg k⟩
  have h2 := pairMean_le_discrepancy hP₁ hP₂ h𝒢 (hSym g hg) k
  rw [pairMean_neg] at h2
  linarith

lemma discrepancy_eq_zero_of_eq (h𝒢 : IsBoundedTestClass 𝒢) {k : Fin K} (heq : P₁ k = P₂ k) :
    discrepancy P₁ P₂ 𝒢 k = 0 := by
  obtain ⟨g₀, hg₀⟩ := h𝒢.nonempty
  have hset : ((fun g ↦ pairMean P₁ P₂ k g) '' 𝒢) = {0} := by
    ext y
    simp only [mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨g, _, rfl⟩
      simp [pairMean_def, heq]
    · rintro rfl
      exact ⟨g₀, hg₀, by simp [pairMean_def, heq]⟩
  rw [discrepancy_def, hset, csSup_singleton]

lemma globalAlt_of_discrepancy_pos (h𝒢 : IsBoundedTestClass 𝒢)
    (hpos : ∃ k, 0 < discrepancy P₁ P₂ 𝒢 k) : GlobalAlt P₁ P₂ := by
  obtain ⟨k, hk⟩ := hpos
  refine ⟨k, fun heq ↦ ?_⟩
  rw [discrepancy_eq_zero_of_eq h𝒢 heq] at hk
  exact hk.false

private lemma univ_erase_nonempty (hK : 2 ≤ K) (aStar : Fin K) :
    (Finset.univ.erase aStar : Finset (Fin K)).Nonempty := by
  obtain ⟨b, hb⟩ : ∃ b : Fin K, b ≠ aStar := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (Fin K)) ⊆ {aStar} := fun x _ ↦ by simp [h x]
    have hcard := Finset.card_le_card hsub
    simp at hcard
    omega
  exact ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩

lemma suboptGap_eq_sub_sup' (hK : 2 ≤ K) (aStar : Fin K) :
    suboptGap P₁ P₂ 𝒢 aStar =
      discrepancy P₁ P₂ 𝒢 aStar -
        (Finset.univ.erase aStar).sup' (by
          obtain ⟨b, hb⟩ : ∃ b : Fin K, b ≠ aStar := by
            by_contra h
            push Not at h
            have hsub : (Finset.univ : Finset (Fin K)) ⊆ {aStar} := fun x _ ↦ by simp [h x]
            have hcard := Finset.card_le_card hsub
            simp at hcard
            omega
          exact ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩) (discrepancy P₁ P₂ 𝒢) := by
  rw [suboptGap_def]
  congr 1
  have hne : (Finset.univ.erase aStar : Finset (Fin K)).Nonempty := univ_erase_nonempty hK aStar
  have himg : discrepancy P₁ P₂ 𝒢 '' {k : Fin K | k ≠ aStar} =
      ↑((Finset.univ.erase aStar).image (discrepancy P₁ P₂ 𝒢)) := by
    ext y; simp
  rw [himg]
  refine le_antisymm ?_ ?_
  · refine csSup_le ?_ ?_
    · obtain ⟨k₀, hk₀⟩ := hne
      exact ⟨discrepancy P₁ P₂ 𝒢 k₀, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk₀)⟩
    · rintro y hy
      rw [Finset.mem_coe, Finset.mem_image] at hy
      obtain ⟨k, hk, rfl⟩ := hy
      exact Finset.le_sup' (discrepancy P₁ P₂ 𝒢) hk
  · refine Finset.sup'_le hne _ fun k hk ↦ ?_
    refine le_csSup (Finset.bddAbove _) ?_
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk)

lemma suboptGap_le_discrepancy (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢)
    (hSym : IsSymmetricTestClass 𝒢) (hK : 2 ≤ K) (aStar : Fin K) :
    suboptGap P₁ P₂ 𝒢 aStar ≤ discrepancy P₁ P₂ 𝒢 aStar := by
  rw [suboptGap_eq_sub_sup' hK]
  have hne : (Finset.univ.erase aStar : Finset (Fin K)).Nonempty := univ_erase_nonempty hK aStar
  obtain ⟨k₀, hk₀⟩ := hne
  have h0 : 0 ≤ (Finset.univ.erase aStar).sup' _ (discrepancy P₁ P₂ 𝒢) :=
    (discrepancy_nonneg_of_symmetric hP₁ hP₂ h𝒢 hSym k₀).trans (Finset.le_sup' _ hk₀)
  linarith

lemma suboptGap_le_one (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢)
    (hSym : IsSymmetricTestClass 𝒢) (hK : 2 ≤ K) (aStar : Fin K) :
    suboptGap P₁ P₂ 𝒢 aStar ≤ 1 :=
  (suboptGap_le_discrepancy hP₁ hP₂ h𝒢 hSym hK aStar).trans
    (discrepancy_le_one hP₁ hP₂ h𝒢 aStar)

lemma pairVar_eq_pairSecondMoment_sub_sq (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢) {g : 𝒳 → ℝ}
    (hg : g ∈ 𝒢) (k : Fin K) :
    pairVar P₁ P₂ k g = pairSecondMoment P₁ P₂ k g - (pairMean P₁ P₂ k g) ^ 2 := by
  have _ : IsProbabilityMeasure (P₁ k) := hP₁ k
  have _ : IsProbabilityMeasure (P₂ k) := hP₂ k
  have hm : Measurable (fun p : 𝒳 × 𝒳 ↦ g p.1 - g p.2) :=
    ((h𝒢.measurable_of_mem hg).comp measurable_fst).sub
      ((h𝒢.measurable_of_mem hg).comp measurable_snd)
  have hint₂ : Integrable (fun p : 𝒳 × 𝒳 ↦ (g p.1 - g p.2) ^ 2) ((P₁ k).prod (P₂ k)) :=
    Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h𝒢.abs_sub_le_one hg p.1 p.2) 2)
  have hint₁ : Integrable (fun p : 𝒳 × 𝒳 ↦ g p.1 - g p.2) ((P₁ k).prod (P₂ k)) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      simpa only [Real.norm_eq_abs] using h𝒢.abs_sub_le_one hg p.1 p.2)
  set μ : ℝ := pairMean P₁ P₂ k g
  have hmean : ∫ p : 𝒳 × 𝒳, (g p.1 - g p.2) ∂((P₁ k).prod (P₂ k)) = μ :=
    (pairMean_eq_integral_prod hP₁ hP₂ h𝒢 hg k).symm
  have hint_mul : Integrable (fun p : 𝒳 × 𝒳 ↦ (2 * μ) * (g p.1 - g p.2)) ((P₁ k).prod (P₂ k)) :=
    hint₁.const_mul (2 * μ)
  have hint_sub : Integrable (fun p : 𝒳 × 𝒳 ↦ (g p.1 - g p.2) ^ 2 - (2 * μ) * (g p.1 - g p.2))
      ((P₁ k).prod (P₂ k)) :=
    hint₂.sub hint_mul
  have hexp : (fun p : 𝒳 × 𝒳 ↦ ((g p.1 - g p.2) - pairMean P₁ P₂ k g) ^ 2) =
      fun p ↦ ((g p.1 - g p.2) ^ 2 - (2 * μ) * (g p.1 - g p.2)) + μ ^ 2 := by
    ext p; change ((g p.1 - g p.2) - μ) ^ 2 = _; ring
  rw [pairVar_def, pairSecondMoment_def, hexp,
    integral_add hint_sub (integrable_const (μ ^ 2)),
    integral_sub hint₂ hint_mul, integral_const_mul, hmean,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

lemma pairSecondMoment_nonneg (k : Fin K) (g : 𝒳 → ℝ) : 0 ≤ pairSecondMoment P₁ P₂ k g :=
  integral_nonneg fun _ ↦ sq_nonneg _

lemma pairSecondMoment_le_one (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢) {g : 𝒳 → ℝ}
    (hg : g ∈ 𝒢) (k : Fin K) :
    pairSecondMoment P₁ P₂ k g ≤ 1 := by
  have _ : IsProbabilityMeasure (P₁ k) := hP₁ k
  have _ : IsProbabilityMeasure (P₂ k) := hP₂ k
  have hm : Measurable (fun p : 𝒳 × 𝒳 ↦ (g p.1 - g p.2) ^ 2) :=
    (((h𝒢.measurable_of_mem hg).comp measurable_fst).sub
      ((h𝒢.measurable_of_mem hg).comp measurable_snd)).pow_const 2
  have hint : Integrable (fun p : 𝒳 × 𝒳 ↦ (g p.1 - g p.2) ^ 2) ((P₁ k).prod (P₂ k)) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h𝒢.abs_sub_le_one hg p.1 p.2) 2)
  exact (integral_mono hint (integrable_const 1) fun p ↦ by
    rw [← sq_abs]
    simpa only [one_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (h𝒢.abs_sub_le_one hg p.1 p.2) 2).trans_eq (by simp)

lemma pairVar_nonneg (k : Fin K) (g : 𝒳 → ℝ) : 0 ≤ pairVar P₁ P₂ k g :=
  integral_nonneg fun _ ↦ sq_nonneg _

lemma pairVar_le_pairSecondMoment (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢) {g : 𝒳 → ℝ}
    (hg : g ∈ 𝒢) (k : Fin K) :
    pairVar P₁ P₂ k g ≤ pairSecondMoment P₁ P₂ k g := by
  rw [pairVar_eq_pairSecondMoment_sub_sq hP₁ hP₂ h𝒢 hg k]
  linarith [sq_nonneg (pairMean P₁ P₂ k g)]

lemma pairVar_le_one (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢) {g : 𝒳 → ℝ}
    (hg : g ∈ 𝒢) (k : Fin K) :
    pairVar P₁ P₂ k g ≤ 1 :=
  (pairVar_le_pairSecondMoment hP₁ hP₂ h𝒢 hg k).trans (pairSecondMoment_le_one hP₁ hP₂ h𝒢 hg k)

lemma pairSqVar_le_pairSecondMoment (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢) {g : 𝒳 → ℝ}
    (hg : g ∈ 𝒢) (k : Fin K) :
    pairSqVar P₁ P₂ k g ≤ pairSecondMoment P₁ P₂ k g := by
  have _ : IsProbabilityMeasure (P₁ k) := hP₁ k
  have _ : IsProbabilityMeasure (P₂ k) := hP₂ k
  have hm : Measurable (fun p : 𝒳 × 𝒳 ↦ (g p.1 - g p.2) ^ 2) :=
    (((h𝒢.measurable_of_mem hg).comp measurable_fst).sub
      ((h𝒢.measurable_of_mem hg).comp measurable_snd)).pow_const 2
  have hint₂ : Integrable (fun p : 𝒳 × 𝒳 ↦ (g p.1 - g p.2) ^ 2) ((P₁ k).prod (P₂ k)) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h𝒢.abs_sub_le_one hg p.1 p.2) 2)
  have hint₄ : Integrable (fun p : 𝒳 × 𝒳 ↦ ((g p.1 - g p.2) ^ 2) ^ 2) ((P₁ k).prod (P₂ k)) :=
    Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : (g p.1 - g p.2) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h𝒢.abs_sub_le_one hg p.1 p.2) 2
      nlinarith [sq_nonneg (g p.1 - g p.2)])
  set m₂ : ℝ := pairSecondMoment P₁ P₂ k g
  have hint₂_mul : Integrable (fun p : 𝒳 × 𝒳 ↦ (2 * m₂) * (g p.1 - g p.2) ^ 2)
      ((P₁ k).prod (P₂ k)) :=
    hint₂.const_mul (2 * m₂)
  have hint_sub : Integrable (fun p : 𝒳 × 𝒳 ↦
      ((g p.1 - g p.2) ^ 2) ^ 2 - (2 * m₂) * (g p.1 - g p.2) ^ 2) ((P₁ k).prod (P₂ k)) :=
    hint₄.sub hint₂_mul
  have hexp : (fun p : 𝒳 × 𝒳 ↦ ((g p.1 - g p.2) ^ 2 - pairSecondMoment P₁ P₂ k g) ^ 2) =
      fun p ↦ (((g p.1 - g p.2) ^ 2) ^ 2 - (2 * m₂) * (g p.1 - g p.2) ^ 2) + m₂ ^ 2 := by
    ext p; change ((g p.1 - g p.2) ^ 2 - m₂) ^ 2 = _; ring
  have hvar_eq : pairSqVar P₁ P₂ k g =
      (∫ p : 𝒳 × 𝒳, ((g p.1 - g p.2) ^ 2) ^ 2 ∂((P₁ k).prod (P₂ k))) - m₂ ^ 2 := by
    rw [pairSqVar_def, hexp,
      integral_add hint_sub (integrable_const (m₂ ^ 2)),
      integral_sub hint₄ hint₂_mul, integral_const_mul, ← pairSecondMoment_def,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    change _ - 2 * m₂ * m₂ + m₂ ^ 2 = _
    ring
  have h4le2 : ∫ p : 𝒳 × 𝒳, ((g p.1 - g p.2) ^ 2) ^ 2 ∂((P₁ k).prod (P₂ k)) ≤ m₂ := by
    refine integral_mono hint₄ hint₂ fun p ↦ ?_
    have h1 : (g p.1 - g p.2) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h𝒢.abs_sub_le_one hg p.1 p.2) 2
    nlinarith [sq_nonneg (g p.1 - g p.2)]
  rw [hvar_eq]
  linarith [sq_nonneg m₂]

lemma supSecMomStd_nonneg (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ)) (k : Fin K) :
    0 ≤ supSecMomStd P₁ P₂ 𝒢 k :=
  Real.sqrt_nonneg _

lemma supStd_nonneg (P₁ P₂ : Fin K → Measure 𝒳) (𝒢 : Set (𝒳 → ℝ)) (k : Fin K) :
    0 ≤ supStd P₁ P₂ 𝒢 k :=
  Real.sqrt_nonneg _

lemma supSqVar_nonneg (h𝒢 : IsBoundedTestClass 𝒢) (k : Fin K) :
    0 ≤ supSqVar P₁ P₂ 𝒢 k := by
  obtain ⟨g₀, hg₀⟩ := h𝒢.nonempty
  by_cases hbdd : BddAbove ((fun g ↦ pairSqVar P₁ P₂ k g) '' 𝒢)
  · exact (integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ pairSqVar P₁ P₂ k g₀).trans
      (le_csSup hbdd ⟨g₀, hg₀, rfl⟩)
  · rw [supSqVar_def, Real.sSup_of_not_bddAbove hbdd]

lemma supSqVar_le_supSecMomStd_sq (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢) (k : Fin K) :
    supSqVar P₁ P₂ 𝒢 k ≤ supSecMomStd P₁ P₂ 𝒢 k ^ 2 := by
  have hbdd₂ : BddAbove ((fun g ↦ pairSecondMoment P₁ P₂ k g) '' 𝒢) :=
    ⟨1, by rintro _ ⟨g, hg, rfl⟩; exact pairSecondMoment_le_one hP₁ hP₂ h𝒢 hg k⟩
  obtain ⟨g₀, hg₀⟩ := h𝒢.nonempty
  have hsSup_nn : 0 ≤ sSup ((fun g ↦ pairSecondMoment P₁ P₂ k g) '' 𝒢) :=
    (pairSecondMoment_nonneg k g₀).trans (le_csSup hbdd₂ ⟨g₀, hg₀, rfl⟩)
  rw [supSecMomStd_def, Real.sq_sqrt hsSup_nn, supSqVar_def]
  refine csSup_le ⟨pairSqVar P₁ P₂ k g₀, g₀, hg₀, rfl⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  exact (pairSqVar_le_pairSecondMoment hP₁ hP₂ h𝒢 hg k).trans (le_csSup hbdd₂ ⟨g, hg, rfl⟩)

lemma sqrt_supSqVar_le_supSecMomStd (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢) (k : Fin K) :
    Real.sqrt (supSqVar P₁ P₂ 𝒢 k) ≤ supSecMomStd P₁ P₂ 𝒢 k := by
  calc Real.sqrt (supSqVar P₁ P₂ 𝒢 k)
      ≤ Real.sqrt (supSecMomStd P₁ P₂ 𝒢 k ^ 2) :=
        Real.sqrt_le_sqrt (supSqVar_le_supSecMomStd_sq hP₁ hP₂ h𝒢 k)
    _ = supSecMomStd P₁ P₂ 𝒢 k := Real.sqrt_sq (supSecMomStd_nonneg P₁ P₂ 𝒢 k)

lemma bddAbove_pairVar (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢) (k : Fin K) :
    BddAbove ((fun g ↦ pairVar P₁ P₂ k g) '' 𝒢) :=
  ⟨1, by rintro _ ⟨g, hg, rfl⟩; exact pairVar_le_one hP₁ hP₂ h𝒢 hg k⟩

lemma bddAbove_pairSecondMoment (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢) (k : Fin K) :
    BddAbove ((fun g ↦ pairSecondMoment P₁ P₂ k g) '' 𝒢) :=
  ⟨1, by rintro _ ⟨g, hg, rfl⟩; exact pairSecondMoment_le_one hP₁ hP₂ h𝒢 hg k⟩

lemma supSecMomStd_sq_eq (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢) (k : Fin K) :
    supSecMomStd P₁ P₂ 𝒢 k ^ 2 = sSup ((fun g ↦ pairSecondMoment P₁ P₂ k g) '' 𝒢) := by
  obtain ⟨g₀, hg₀⟩ := h𝒢.nonempty
  have hnn : 0 ≤ sSup ((fun g ↦ pairSecondMoment P₁ P₂ k g) '' 𝒢) :=
    (pairSecondMoment_nonneg k g₀).trans (le_csSup (bddAbove_pairSecondMoment hP₁ hP₂ h𝒢 k)
      ⟨g₀, hg₀, rfl⟩)
  rw [supSecMomStd_def, Real.sq_sqrt hnn]

lemma supStd_sq_eq (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢) (k : Fin K) :
    supStd P₁ P₂ 𝒢 k ^ 2 = sSup ((fun g ↦ pairVar P₁ P₂ k g) '' 𝒢) := by
  obtain ⟨g₀, hg₀⟩ := h𝒢.nonempty
  have hnn : 0 ≤ sSup ((fun g ↦ pairVar P₁ P₂ k g) '' 𝒢) :=
    (pairVar_nonneg k g₀).trans (le_csSup (bddAbove_pairVar hP₁ hP₂ h𝒢 k) ⟨g₀, hg₀, rfl⟩)
  rw [supStd_def, Real.sq_sqrt hnn]

/-- Second-moment upper bound: `tildeσ_k^2 ≤ σ_k^2 + (D^{(k)}_𝒢)^2` for a symmetric bounded
test class `𝒢`. -/
theorem supSecMomStd_sq_le (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢)
    (hSym : IsSymmetricTestClass 𝒢) (k : Fin K) :
    supSecMomStd P₁ P₂ 𝒢 k ^ 2 ≤ supStd P₁ P₂ 𝒢 k ^ 2 + discrepancy P₁ P₂ 𝒢 k ^ 2 := by
  rw [supSecMomStd_sq_eq hP₁ hP₂ h𝒢 k, supStd_sq_eq hP₁ hP₂ h𝒢 k]
  obtain ⟨g₀, hg₀⟩ := h𝒢.nonempty
  refine csSup_le ⟨pairSecondMoment P₁ P₂ k g₀, g₀, hg₀, rfl⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  have heq := pairVar_eq_pairSecondMoment_sub_sq hP₁ hP₂ h𝒢 hg k
  have hvar : pairVar P₁ P₂ k g ≤ sSup ((fun h ↦ pairVar P₁ P₂ k h) '' 𝒢) :=
    le_csSup (bddAbove_pairVar hP₁ hP₂ h𝒢 k) ⟨g, hg, rfl⟩
  have hmean : pairMean P₁ P₂ k g ^ 2 ≤ discrepancy P₁ P₂ 𝒢 k ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_pairMean_le_discrepancy_of_symmetric hP₁ hP₂ h𝒢 hSym hg k) 2
  linarith

/-- Root second-moment subadditivity bound: `tildeσ_k ≤ σ_k + D^{(k)}_𝒢` for a symmetric bounded
test class `𝒢`. -/
theorem supSecMomStd_le_add (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢)
    (hSym : IsSymmetricTestClass 𝒢) (k : Fin K) :
    supSecMomStd P₁ P₂ 𝒢 k ≤ supStd P₁ P₂ 𝒢 k + discrepancy P₁ P₂ 𝒢 k := by
  have hσ := supStd_nonneg P₁ P₂ 𝒢 k
  have hD := discrepancy_nonneg_of_symmetric hP₁ hP₂ h𝒢 hSym k
  have hsq : supSecMomStd P₁ P₂ 𝒢 k ^ 2 ≤ (supStd P₁ P₂ 𝒢 k + discrepancy P₁ P₂ 𝒢 k) ^ 2 := by
    nlinarith [supSecMomStd_sq_le hP₁ hP₂ h𝒢 hSym k]
  calc supSecMomStd P₁ P₂ 𝒢 k
      = Real.sqrt (supSecMomStd P₁ P₂ 𝒢 k ^ 2) :=
        (Real.sqrt_sq (supSecMomStd_nonneg P₁ P₂ 𝒢 k)).symm
    _ ≤ Real.sqrt ((supStd P₁ P₂ 𝒢 k + discrepancy P₁ P₂ 𝒢 k) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = supStd P₁ P₂ 𝒢 k + discrepancy P₁ P₂ 𝒢 k := Real.sqrt_sq (add_nonneg hσ hD)

/-- Square-root bound on root second moment: `√tildeσ_k ≤ √σ_k + √D^{(k)}_𝒢` for a symmetric
bounded test class `𝒢`. -/
theorem sqrt_supSecMomStd_le (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (h𝒢 : IsBoundedTestClass 𝒢)
    (hSym : IsSymmetricTestClass 𝒢) (k : Fin K) :
    Real.sqrt (supSecMomStd P₁ P₂ 𝒢 k) ≤
      Real.sqrt (supStd P₁ P₂ 𝒢 k) + Real.sqrt (discrepancy P₁ P₂ 𝒢 k) := by
  have hle : supSecMomStd P₁ P₂ 𝒢 k ≤
      (Real.sqrt (supStd P₁ P₂ 𝒢 k) + Real.sqrt (discrepancy P₁ P₂ 𝒢 k)) ^ 2 := by
    have h1 := supSecMomStd_le_add hP₁ hP₂ h𝒢 hSym k
    rw [← Real.sq_sqrt (supStd_nonneg P₁ P₂ 𝒢 k),
      ← Real.sq_sqrt (discrepancy_nonneg_of_symmetric hP₁ hP₂ h𝒢 hSym k)] at h1
    nlinarith [Real.sqrt_nonneg (supStd P₁ P₂ 𝒢 k), Real.sqrt_nonneg (discrepancy P₁ P₂ 𝒢 k)]
  calc Real.sqrt (supSecMomStd P₁ P₂ 𝒢 k)
      ≤ Real.sqrt ((Real.sqrt (supStd P₁ P₂ 𝒢 k) + Real.sqrt (discrepancy P₁ P₂ 𝒢 k)) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt (supStd P₁ P₂ 𝒢 k) + Real.sqrt (discrepancy P₁ P₂ 𝒢 k) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end MetricBounds

end HypothesesAndMetrics

/-! ### Conditional Paired Sampling, Predictable Strategies, and Disintegration -/

section ConditionalPairedSampling

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [m𝒳 : MeasurableSpace 𝒳] {K : ℕ}

/-- Sequential conditional paired sampling law: at each round `s`, `δ s` and `(X₁ s k, X₂ s k)`
are `ℱ (s + 1)`-measurable, and conditionally on `ℱ s` and `δ s = k`, the paired sample
`(X₁ s k, X₂ s k)` is independent of `ℱ s` with distribution `(P₁ k).prod (P₂ k)`. -/
def IsConditionalPairedSource (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (P₁ P₂ : Fin K → Measure 𝒳) (δ : ℕ → Ω → Fin K)
    (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) : Prop :=
  (∀ s, Measurable[ℱ (s + 1)] (δ s)) ∧
  (∀ s k, Measurable[ℱ (s + 1)] (X₁ s k)) ∧
  (∀ s k, Measurable[ℱ (s + 1)] (X₂ s k)) ∧
  ∀ s k A S, MeasurableSet[ℱ s] A → MeasurableSet S →
    P (A ∩ {ω | δ s ω = k} ∩ {ω | (X₁ s k ω, X₂ s k ω) ∈ S}) =
      P (A ∩ {ω | δ s ω = k}) * ((P₁ k).prod (P₂ k)) S

lemma isConditionalPairedSource_def (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (P₁ P₂ : Fin K → Measure 𝒳) (δ : ℕ → Ω → Fin K) (X₁ X₂ : ℕ → Fin K → Ω → 𝒳) :
    IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂ =
      ((∀ s, Measurable[ℱ (s + 1)] (δ s)) ∧
       (∀ s k, Measurable[ℱ (s + 1)] (X₁ s k)) ∧
       (∀ s k, Measurable[ℱ (s + 1)] (X₂ s k)) ∧
       ∀ s k A S, MeasurableSet[ℱ s] A → MeasurableSet S →
         P (A ∩ {ω | δ s ω = k} ∩ {ω | (X₁ s k ω, X₂ s k ω) ∈ S}) =
           P (A ∩ {ω | δ s ω = k}) * ((P₁ k).prod (P₂ k)) S) :=
  rfl

/-- Adaptive prediction strategy `(s, k, ω) ↦ g_{k, s+1}(ω) ∈ 𝒢`, `ℱ s`-predictably measurable
jointly on `(Ω × 𝒳, (ℱ s).prod m𝒳)`. -/
def IsPredStrategy (ℱ : Filtration ℕ mΩ) (𝒢 : Set (𝒳 → ℝ))
    (pred : ℕ → Fin K → Ω → 𝒳 → ℝ) : Prop :=
  ∀ s k, (∀ ω, pred s k ω ∈ 𝒢) ∧
    Measurable[(ℱ s).prod m𝒳] (fun p : Ω × 𝒳 ↦ pred s k p.1 p.2)

lemma isPredStrategy_def (ℱ : Filtration ℕ mΩ) (𝒢 : Set (𝒳 → ℝ))
    (pred : ℕ → Fin K → Ω → 𝒳 → ℝ) :
    IsPredStrategy ℱ 𝒢 pred =
      ∀ s k, (∀ ω, pred s k ω ∈ 𝒢) ∧
        Measurable[(ℱ s).prod m𝒳] (fun p : Ω × 𝒳 ↦ pred s k p.1 p.2) :=
  rfl

/-- Adaptive betting strategy `bet s : Ω → [-1, 1]` that is strongly `ℱ s`-measurable. -/
def IsBetStrategy (ℱ : Filtration ℕ mΩ) (bet : ℕ → Ω → ℝ) : Prop :=
  ∀ s, StronglyMeasurable[ℱ s] (bet s) ∧ ∀ ω, bet s ω ∈ Set.Icc (-1 : ℝ) 1

lemma isBetStrategy_def (ℱ : Filtration ℕ mΩ) (bet : ℕ → Ω → ℝ) :
    IsBetStrategy ℱ bet =
      ∀ s, StronglyMeasurable[ℱ s] (bet s) ∧ ∀ ω, bet s ω ∈ Set.Icc (-1 : ℝ) 1 :=
  rfl

section Disintegration

variable {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {P₁ P₂ : Fin K → Measure 𝒳} {δ : ℕ → Ω → Fin K} {X₁ X₂ : ℕ → Fin K → Ω → 𝒳}

lemma IsConditionalPairedSource.measurable_selection
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) (s : ℕ) :
    Measurable[ℱ (s + 1)] (δ s) :=
  hSrc.1 s

lemma IsConditionalPairedSource.measurable_sample₁
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) (s : ℕ) (k : Fin K) :
    Measurable[ℱ (s + 1)] (X₁ s k) :=
  hSrc.2.1 s k

lemma IsConditionalPairedSource.measurable_sample₂
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) (s : ℕ) (k : Fin K) :
    Measurable[ℱ (s + 1)] (X₂ s k) :=
  hSrc.2.2.1 s k

lemma IsConditionalPairedSource.measurableSet_selection
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) (s : ℕ) (k : Fin K) :
    MeasurableSet[ℱ (s + 1)] {ω | δ s ω = k} :=
  (hSrc.measurable_selection s) (MeasurableSet.singleton k)

lemma IsConditionalPairedSource.measurable_pair
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂) (s : ℕ) (k : Fin K) :
    Measurable[ℱ (s + 1)] (fun ω ↦ (X₁ s k ω, X₂ s k ω)) :=
  (hSrc.measurable_sample₁ s k).prodMk (hSrc.measurable_sample₂ s k)

variable [IsProbabilityMeasure P]

private lemma integral_prod_trim {Ω' α : Type*} [m1 : MeasurableSpace Ω'] [MeasurableSpace α]
    (ν : Measure Ω') (Q : Measure α) [IsFiniteMeasure ν] [IsProbabilityMeasure Q]
    (G : Ω' × α → ℝ) (hG : Integrable G (ν.prod Q)) :
    ∫ q, G q ∂(ν.prod Q) = ∫ ω, ∫ p, G (ω, p) ∂Q ∂ν :=
  integral_prod G hG

private lemma map_restrict_selection_eq_trim_prod
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    (s : ℕ) (k : Fin K) :
    @Measure.map Ω (Ω × (𝒳 × 𝒳)) mΩ ((ℱ s).prod (m𝒳.prod m𝒳))
        (fun ω ↦ (ω, (X₁ s k ω, X₂ s k ω))) (P.restrict {ω | δ s ω = k}) =
      @Measure.prod Ω (𝒳 × 𝒳) (ℱ s) (m𝒳.prod m𝒳)
        ((P.restrict {ω | δ s ω = k}).trim (ℱ.le s)) ((P₁ k).prod (P₂ k)) := by
  have _ : IsProbabilityMeasure (P₁ k) := hP₁ k
  have _ : IsProbabilityMeasure (P₂ k) := hP₂ k
  let μ : Measure Ω := P.restrict {ω | δ s ω = k}
  let ν : @Measure Ω (ℱ s) := μ.trim (ℱ.le s)
  let Q : Measure (𝒳 × 𝒳) := (P₁ k).prod (P₂ k)
  let Φ : Ω → Ω × (𝒳 × 𝒳) := fun ω ↦ (ω, (X₁ s k ω, X₂ s k ω))
  have hΦ_m : @Measurable Ω (Ω × (𝒳 × 𝒳)) mΩ ((ℱ s).prod (m𝒳.prod m𝒳)) Φ := by
    refine @Measurable.prodMk Ω mΩ Ω (𝒳 × 𝒳) (ℱ s) (m𝒳.prod m𝒳) id
      (fun ω ↦ (X₁ s k ω, X₂ s k ω)) ?_ ?_
    · exact fun t ht ↦ ℱ.le s t ht
    · exact (hSrc.measurable_pair s k).mono (ℱ.le (s + 1)) le_rfl
  have _ : @IsFiniteMeasure Ω (ℱ s) ν := by
    refine ⟨?_⟩
    change μ.trim (ℱ.le s) Set.univ < ⊤
    rw [trim_measurableSet_eq (ℱ.le s) MeasurableSet.univ]
    exact measure_lt_top μ Set.univ
  have _ : IsProbabilityMeasure Q := by dsimp only [Q]; infer_instance
  refine (@Measure.prod_eq Ω (𝒳 × 𝒳) (ℱ s) (m𝒳.prod m𝒳) ν _ Q _ _ ?_).symm
  intro A S hA hS
  rw [@Measure.map_apply Ω (Ω × (𝒳 × 𝒳)) mΩ ((ℱ s).prod (m𝒳.prod m𝒳)) μ Φ
    (hΦ_m) (A ×ˢ S) (hA.prod hS)]
  have hpre : Φ ⁻¹' (A ×ˢ S) = A ∩ {ω | (X₁ s k ω, X₂ s k ω) ∈ S} := by
    ext ω; simp [Φ]
  have hsel : MeasurableSet {ω | δ s ω = k} :=
    ℱ.le (s + 1) _ (hSrc.measurableSet_selection s k)
  have htrim : ν A = P (A ∩ {ω | δ s ω = k}) := by
    change μ.trim (ℱ.le s) A = P (A ∩ {ω | δ s ω = k})
    rw [trim_measurableSet_eq (ℱ.le s) hA]
    exact Measure.restrict_apply' hsel
  rw [hpre, Measure.restrict_apply' hsel, show A ∩ {ω | (X₁ s k ω, X₂ s k ω) ∈ S} ∩
      {ω | δ s ω = k} = A ∩ {ω | δ s ω = k} ∩ {ω | (X₁ s k ω, X₂ s k ω) ∈ S} by
    ext ω; simp [and_assoc, and_comm],
    hSrc.2.2.2 s k A S hA hS, htrim]

/-- **Conditional product disintegration**: for any `((ℱ s).prod (m𝒳.prod m𝒳))`-measurable bounded
`F : Ω → 𝒳 × 𝒳 → ℝ`, the `ℱ s`-conditional expectation of
`1_{δ s = k} · F ω (X₁ s k ω, X₂ s k ω)` factors as
`P[1_{δ s = k} | ℱ s] · ∫ p, F ω p ∂((P₁ k).prod (P₂ k))` almost everywhere. -/
theorem IsConditionalPairedSource.condExp_indicator_prod_ae_eq
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    (s : ℕ) (k : Fin K) {F : Ω → 𝒳 × 𝒳 → ℝ}
    (hF_m : @Measurable (Ω × (𝒳 × 𝒳)) ℝ ((ℱ s).prod (m𝒳.prod m𝒳)) _ F.uncurry)
    {B : ℝ} (hF_bdd : ∀ ω p, |F ω p| ≤ B) :
    P[{ω | δ s ω = k}.indicator (fun ω ↦ F ω (X₁ s k ω, X₂ s k ω)) | ℱ s] =ᵐ[P]
      fun ω ↦ P[{ω' | δ s ω' = k}.indicator (fun _ ↦ (1 : ℝ)) | ℱ s] ω *
        ∫ p : 𝒳 × 𝒳, F ω p ∂((P₁ k).prod (P₂ k)) := by
  have _ : IsProbabilityMeasure (P₁ k) := hP₁ k
  have _ : IsProbabilityMeasure (P₂ k) := hP₂ k
  let Q : Measure (𝒳 × 𝒳) := (P₁ k).prod (P₂ k)
  let h : Ω → ℝ := fun ω ↦ ∫ p : 𝒳 × 𝒳, F ω p ∂Q
  let sel : Set Ω := {ω | δ s ω = k}
  have hsel : MeasurableSet sel := ℱ.le (s + 1) _ (hSrc.measurableSet_selection s k)
  have hF_mΩ : Measurable (fun ω ↦ F ω (X₁ s k ω, X₂ s k ω)) :=
    hF_m.comp ((measurable_id.mono le_rfl (ℱ.le s)).prodMk
      ((hSrc.measurable_pair s k).mono (ℱ.le (s + 1)) le_rfl))
  have hLHS_int : Integrable (sel.indicator (fun ω ↦ F ω (X₁ s k ω, X₂ s k ω))) P := by
    refine Integrable.of_bound (hF_mΩ.indicator hsel).aestronglyMeasurable (max B 0)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ sel
    · rw [Set.indicator_of_mem hω]; exact (hF_bdd ω _).trans (le_max_left B 0)
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact le_max_right B 0
  have hh_sm : StronglyMeasurable[ℱ s] h :=
    @MeasureTheory.StronglyMeasurable.integral_prod_right Ω (𝒳 × 𝒳) ℝ (ℱ s) (m𝒳.prod m𝒳) Q
      _ _ _ F (@Measurable.stronglyMeasurable (Ω × (𝒳 × 𝒳)) ℝ F.uncurry
        ((ℱ s).prod (m𝒳.prod m𝒳)) _ _ _ _ _ hF_m)
  have hh_bdd : ∀ ω, |h ω| ≤ max B 0 := fun ω ↦ by
    calc |h ω| ≤ ∫ p : 𝒳 × 𝒳, |F ω p| ∂Q := abs_integral_le_integral_abs
      _ ≤ ∫ _p : 𝒳 × 𝒳, max B 0 ∂Q :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
            (ae_of_all _ fun p ↦ (hF_bdd ω p).trans (le_max_left B 0))
      _ = max B 0 := by simp [Q]
  have hp_sm : StronglyMeasurable[ℱ s] (P[sel.indicator (fun _ ↦ (1 : ℝ)) | ℱ s]) :=
    stronglyMeasurable_condExp
  have hp_int : Integrable (P[sel.indicator (fun _ ↦ (1 : ℝ)) | ℱ s]) P := integrable_condExp
  have hrhs_int : Integrable (fun ω ↦ P[sel.indicator (fun _ ↦ (1 : ℝ)) | ℱ s] ω * h ω) P := by
    refine Integrable.mono' (hp_int.norm.const_mul (max B 0))
      (((hp_sm.mono (ℱ.le s)).mul (hh_sm.mono (ℱ.le s))).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hh_bdd ω) (abs_nonneg _)
  have h1_int : Integrable (sel.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hsel
  have hmul_int : Integrable (fun ω ↦ sel.indicator (fun _ ↦ (1 : ℝ)) ω * h ω) P :=
    Integrable.mono' (integrable_const (max B 0))
      (((h1_int.aestronglyMeasurable).mul (hh_sm.mono (ℱ.le s)).aestronglyMeasurable))
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hω : ω ∈ sel
        · simp [hω, hh_bdd ω]
        · simp [hω, le_max_right B 0])
  have hpull : P[fun ω ↦ sel.indicator (fun _ ↦ (1 : ℝ)) ω * h ω | ℱ s] =ᵐ[P]
      fun ω ↦ P[sel.indicator (fun _ ↦ (1 : ℝ)) | ℱ s] ω * h ω := by
    refine (condExp_mul_of_stronglyMeasurable_right hh_sm hmul_int h1_int).trans (.of_forall ?_)
    intro ω; rfl
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hLHS_int
    (fun A hA _ ↦ hrhs_int.integrableOn) ?_ (hp_sm.mul hh_sm).aestronglyMeasurable).symm
  intro A hA _
  have hA_mΩ : MeasurableSet A := ℱ.le s A hA
  have hrhs_A : ∫ ω in A, P[sel.indicator (fun _ ↦ (1 : ℝ)) | ℱ s] ω * h ω ∂P =
      ∫ ω in A, sel.indicator (fun _ ↦ (1 : ℝ)) ω * h ω ∂P := by
    rw [← setIntegral_congr_ae hA_mΩ (hpull.mono fun ω hω _ ↦ hω),
      setIntegral_condExp (ℱ.le s) hmul_int hA]
  rw [hrhs_A]
  let Φ : Ω → Ω × (𝒳 × 𝒳) := fun ω ↦ (ω, (X₁ s k ω, X₂ s k ω))
  have hΦ_m : @Measurable Ω (Ω × (𝒳 × 𝒳)) mΩ ((ℱ s).prod (m𝒳.prod m𝒳)) Φ := by
    refine @Measurable.prodMk Ω mΩ Ω (𝒳 × 𝒳) (ℱ s) (m𝒳.prod m𝒳) id
      (fun ω ↦ (X₁ s k ω, X₂ s k ω)) ?_ ?_
    · exact fun t ht ↦ ℱ.le s t ht
    · exact (hSrc.measurable_pair s k).mono (ℱ.le (s + 1)) le_rfl
  let μ : Measure Ω := P.restrict sel
  let ν : @Measure Ω (ℱ s) := μ.trim (ℱ.le s)
  have _ : @IsFiniteMeasure Ω (ℱ s) ν := ⟨by
    change μ.trim (ℱ.le s) Set.univ < ⊤
    rw [trim_measurableSet_eq (ℱ.le s) MeasurableSet.univ]
    exact measure_lt_top μ Set.univ⟩
  let G : Ω × (𝒳 × 𝒳) → ℝ := (A ×ˢ Set.univ).indicator F.uncurry
  have hAU : @MeasurableSet (Ω × (𝒳 × 𝒳)) ((ℱ s).prod (m𝒳.prod m𝒳)) (A ×ˢ Set.univ) :=
    @MeasurableSet.prod Ω (𝒳 × 𝒳) (ℱ s) (m𝒳.prod m𝒳) A Set.univ hA MeasurableSet.univ
  have hG_m' : @Measurable (Ω × (𝒳 × 𝒳)) ℝ ((ℱ s).prod (m𝒳.prod m𝒳)) _ G :=
    @Measurable.indicator (Ω × (𝒳 × 𝒳)) ℝ (A ×ˢ Set.univ) F.uncurry
      ((ℱ s).prod (m𝒳.prod m𝒳)) _ _ hF_m hAU
  let mProd : MeasurableSpace (Ω × (𝒳 × 𝒳)) := (ℱ s).prod (m𝒳.prod m𝒳)
  have hG_sm : StronglyMeasurable[mProd] G := hG_m'.stronglyMeasurable
  have hG_int_prod : Integrable[mProd] G (@Measure.prod Ω (𝒳 × 𝒳) (ℱ s) (m𝒳.prod m𝒳) ν Q) := by
    refine @Integrable.of_bound (Ω × (𝒳 × 𝒳)) ℝ mProd _
      (@Measure.prod Ω (𝒳 × 𝒳) (ℱ s) (m𝒳.prod m𝒳) ν Q) _ G
      hG_sm.aestronglyMeasurable (max B 0) (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [G]
    by_cases hq : q ∈ A ×ˢ Set.univ
    · rw [Set.indicator_of_mem hq]; exact (hF_bdd q.1 q.2).trans (le_max_left B 0)
    · rw [Set.indicator_of_notMem hq, abs_zero]; exact le_max_right B 0
  have hmap := map_restrict_selection_eq_trim_prod hSrc hP₁ hP₂ s k
  have hG_int_map : Integrable[mProd] G (μ.map Φ) :=
    hmap.symm ▸ hG_int_prod
  have hL : ∫ ω in A, sel.indicator (fun ω ↦ F ω (X₁ s k ω, X₂ s k ω)) ω ∂P =
      ∫ q, G q ∂(μ.map Φ) := by
    rw [← integral_indicator hA_mΩ,
      show A.indicator (sel.indicator fun ω ↦ F ω (X₁ s k ω, X₂ s k ω)) =
        sel.indicator (fun ω ↦ G (Φ ω)) by
        ext ω
        by_cases h1 : ω ∈ sel <;> by_cases h2 : ω ∈ A <;> simp [G, Φ, h1, h2],
      integral_indicator hsel,
      @integral_map Ω ℝ _ _ mΩ μ (Ω × (𝒳 × 𝒳)) mProd Φ
        hΦ_m.aemeasurable G hG_int_map.1]
  have hR : ∫ ω in A, sel.indicator (fun _ ↦ (1 : ℝ)) ω * h ω ∂P =
      ∫ q, G q ∂(@Measure.prod Ω (𝒳 × 𝒳) (ℱ s) (m𝒳.prod m𝒳) ν Q) := by
    rw [@integral_prod_trim Ω (𝒳 × 𝒳) (ℱ s) (m𝒳.prod m𝒳) ν Q _ _ G hG_int_prod]
    have hpt : (fun ω ↦ ∫ p : 𝒳 × 𝒳, G (ω, p) ∂Q) = A.indicator h := by
      ext ω
      by_cases hω : ω ∈ A
      · simp [G, hω, h]
      · simp [G, hω]
    rw [hpt]
    have hAh_sm : StronglyMeasurable[ℱ s] (A.indicator h) := hh_sm.indicator hA
    change _ = ∫ ω, A.indicator h ω ∂(μ.trim (ℱ.le s))
    rw [← integral_trim (ℱ.le s) hAh_sm, ← integral_indicator hsel, ← integral_indicator hA_mΩ]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases h1 : ω ∈ sel <;> by_cases h2 : ω ∈ A <;> simp [h1, h2]
  rw [hL, hR, hmap]

/-- **Exponential Hoeffding supermartingale along source `k`**: if `F s ω (x₁, x₂)` is bounded,
`(ℱ s).prod (m𝒳.prod m𝒳)`-measurable, has oscillation `≤ w` on `𝒳 × 𝒳`, and has conditional mean
`≤ 0` under `(P₁ k).prod (P₂ k)`, then for any `θ ≥ 0`,
`exp (θ * ∑_{s<n} 1_{δ_s=k} F_s - (θ^2 * w^2 / 8) * ∑_{s<n} 1_{δ_s=k})` is a nonnegative
`ℱ`-supermartingale with unit initial value and expectation `≤ 1`. -/
theorem IsConditionalPairedSource.supermartingale_indicator_exp_hoeffding
    (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    (k : Fin K) {F : ℕ → Ω → 𝒳 × 𝒳 → ℝ}
    (hF_m : ∀ s, @Measurable (Ω × (𝒳 × 𝒳)) ℝ ((ℱ s).prod (m𝒳.prod m𝒳)) _ (F s).uncurry)
    {B w : ℝ} (hF_bdd : ∀ s ω p, |F s ω p| ≤ B)
    (hF_osc : ∀ s ω p₁ p₂, |F s ω p₁ - F s ω p₂| ≤ w)
    (hF_mean : ∀ s ω, ∫ p : 𝒳 × 𝒳, F s ω p ∂((P₁ k).prod (P₂ k)) ≤ 0)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    let E : ℕ → Ω → ℝ := fun n ω ↦ Real.exp
      (θ * (∑ s ∈ Finset.range n, if δ s ω = k then F s ω (X₁ s k ω, X₂ s k ω) else 0) -
        (θ ^ 2 * w ^ 2 / 8) * (∑ s ∈ Finset.range n, if δ s ω = k then (1 : ℝ) else 0))
    Supermartingale E ℱ P ∧ (∀ n, ∫ ω, E n ω ∂P ≤ 1) := by
  intro E
  have _ : IsProbabilityMeasure (P₁ k) := hP₁ k
  have _ : IsProbabilityMeasure (P₂ k) := hP₂ k
  let Q : Measure (𝒳 × 𝒳) := (P₁ k).prod (P₂ k)
  let sel : ℕ → Set Ω := fun s ↦ {ω | δ s ω = k}
  have hsel_sm : ∀ s, MeasurableSet[ℱ (s + 1)] (sel s) := fun s ↦ hSrc.measurableSet_selection s k
  have hF_eval_sm : ∀ s, StronglyMeasurable[ℱ (s + 1)]
      (fun ω ↦ F s ω (X₁ s k ω, X₂ s k ω)) := fun s ↦ by
    refine @Measurable.stronglyMeasurable Ω ℝ (fun ω ↦ F s ω (X₁ s k ω, X₂ s k ω))
      (ℱ (s + 1)) _ _ _ _ _ ?_
    exact (hF_m s).comp (@Measurable.prodMk Ω (ℱ (s + 1)) Ω (𝒳 × 𝒳) (ℱ s) (m𝒳.prod m𝒳)
      id (fun ω ↦ (X₁ s k ω, X₂ s k ω)) (fun t ht ↦ ℱ.mono (Nat.le_succ s) t ht)
      (hSrc.measurable_pair s k))
  have hadp : StronglyAdapted ℱ E := fun n ↦ by
    have hsum₁ : StronglyMeasurable[ℱ n]
        (fun ω ↦ ∑ s ∈ Finset.range n, if δ s ω = k then F s ω (X₁ s k ω, X₂ s k ω) else 0) := by
      have heq : (fun ω ↦ ∑ s ∈ Finset.range n,
          if δ s ω = k then F s ω (X₁ s k ω, X₂ s k ω) else 0) =
          ∑ s ∈ Finset.range n, (sel s).indicator (fun ω ↦ F s ω (X₁ s k ω, X₂ s k ω)) := by
        ext ω; simp [Finset.sum_apply, sel, Set.indicator_apply]
      rw [heq]
      exact Finset.stronglyMeasurable_sum _ fun s hs ↦
        ((hF_eval_sm s).indicator (hsel_sm s)).mono
          (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hs)))
    have hsum₂ : StronglyMeasurable[ℱ n]
        (fun ω ↦ ∑ s ∈ Finset.range n, if δ s ω = k then (1 : ℝ) else 0) := by
      have heq : (fun ω ↦ ∑ s ∈ Finset.range n, if δ s ω = k then (1 : ℝ) else 0) =
          ∑ s ∈ Finset.range n, (sel s).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp [Finset.sum_apply, sel, Set.indicator_apply]
      rw [heq]
      exact Finset.stronglyMeasurable_sum _ fun s hs ↦
        ((stronglyMeasurable_const : StronglyMeasurable[ℱ (s + 1)] (fun _ ↦ (1 : ℝ))).indicator
          (hsel_sm s)).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hs)))
    exact Real.continuous_exp.comp_stronglyMeasurable
      ((hsum₁.const_mul θ).sub (hsum₂.const_mul (θ ^ 2 * w ^ 2 / 8)))
  have hint : ∀ n, Integrable (E n) P := fun n ↦ by
    refine Integrable.of_bound ((hadp n).mono (ℱ.le n)).aestronglyMeasurable
      (Real.exp (θ * ((n : ℝ) * max B 0))) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have h1 : (∑ s ∈ Finset.range n, if δ s ω = k then F s ω (X₁ s k ω, X₂ s k ω) else 0) ≤
        (n : ℝ) * max B 0 := by
      calc (∑ s ∈ Finset.range n, if δ s ω = k then F s ω (X₁ s k ω, X₂ s k ω) else 0)
          ≤ ∑ _s ∈ Finset.range n, max B 0 := Finset.sum_le_sum fun s _ ↦ by
            split_ifs
            · exact (le_abs_self _).trans ((hF_bdd s ω _).trans (le_max_left B 0))
            · exact le_max_right B 0
        _ = (n : ℝ) * max B 0 := by simp
    have h2 : 0 ≤ (θ ^ 2 * w ^ 2 / 8) *
        (∑ s ∈ Finset.range n, if δ s ω = k then (1 : ℝ) else 0) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
    linarith [mul_le_mul_of_nonneg_left h1 hθ]
  have hsup : Supermartingale E ℱ P := by
    refine supermartingale_nat hadp hint fun s ↦ ?_
    let G : Ω → 𝒳 × 𝒳 → ℝ := fun ω p ↦ Real.exp (θ * F s ω p - θ ^ 2 * w ^ 2 / 8)
    have hG_m : @Measurable (Ω × (𝒳 × 𝒳)) ℝ ((ℱ s).prod (m𝒳.prod m𝒳)) _ G.uncurry := by
      change @Measurable (Ω × (𝒳 × 𝒳)) ℝ ((ℱ s).prod (m𝒳.prod m𝒳)) _
        (fun q ↦ Real.exp (θ * (F s).uncurry q - θ ^ 2 * w ^ 2 / 8))
      exact Real.continuous_exp.measurable.comp
        ((measurable_const.mul (hF_m s)).sub measurable_const)
    have hG_bdd : ∀ ω p, |G ω p| ≤ Real.exp (θ * max B 0) := fun ω p ↦ by
      rw [abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have h1 : F s ω p ≤ max B 0 := (le_abs_self _).trans ((hF_bdd s ω p).trans (le_max_left B 0))
      have h2 : 0 ≤ θ ^ 2 * w ^ 2 / 8 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 hθ]
    have hG_int_le : ∀ ω, ∫ p : 𝒳 × 𝒳, G ω p ∂Q ≤ 1 := fun ω ↦ by
      have hFm : Measurable (F s ω) := (hF_m s).of_uncurry_left
      have hhoef := MeasureTheory.Measure.integral_exp_mul_sub_integral_le_of_abs_sub_le Q
        hFm.aemeasurable (hF_osc s ω) θ
      have hpt : ∀ p : 𝒳 × 𝒳, G ω p ≤
          Real.exp (-(θ ^ 2 * w ^ 2 / 8)) * Real.exp (θ * (F s ω p - ∫ p', F s ω p' ∂Q)) :=
        fun p ↦ by
          rw [← Real.exp_add, Real.exp_le_exp]
          have hm := mul_le_mul_of_nonneg_left (hF_mean s ω) hθ
          linarith
      have hG_int : Integrable (G ω) Q :=
        Integrable.of_bound (Real.continuous_exp.measurable.comp
          ((measurable_const.mul hFm).sub measurable_const)).aestronglyMeasurable
          (Real.exp (θ * max B 0)) (ae_of_all _ fun p ↦ by
            simpa only [Real.norm_eq_abs] using hG_bdd ω p)
      have hR_int : Integrable (fun p : 𝒳 × 𝒳 ↦
          Real.exp (θ * (F s ω p - ∫ p', F s ω p' ∂Q))) Q :=
        Integrable.of_bound (Real.continuous_exp.measurable.comp
          (measurable_const.mul (hFm.sub measurable_const))).aestronglyMeasurable
          (Real.exp (θ * (2 * max B 0))) (ae_of_all _ fun p ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
            have h1 : F s ω p ≤ max B 0 :=
              (le_abs_self _).trans ((hF_bdd s ω p).trans (le_max_left B 0))
            have h2 : -max B 0 ≤ ∫ p', F s ω p' ∂Q := by
              have ha := abs_integral_le_integral_abs (f := F s ω) (μ := Q)
              have hb : ∫ p', |F s ω p'| ∂Q ≤ max B 0 := by
                calc ∫ p', |F s ω p'| ∂Q
                    ≤ ∫ _p' : 𝒳 × 𝒳, max B 0 ∂Q :=
                      integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                        (integrable_const _)
                        (ae_of_all _ fun p' ↦ (hF_bdd s ω p').trans (le_max_left B 0))
                  _ = max B 0 := by simp [Q]
              linarith [(abs_le.mp (ha.trans hb)).1]
            nlinarith [mul_le_mul_of_nonneg_left (show F s ω p - ∫ p', F s ω p' ∂Q ≤ 2 * max B 0
              by linarith) hθ])
      calc ∫ p : 𝒳 × 𝒳, G ω p ∂Q
          ≤ ∫ p : 𝒳 × 𝒳, Real.exp (-(θ ^ 2 * w ^ 2 / 8)) *
              Real.exp (θ * (F s ω p - ∫ p', F s ω p' ∂Q)) ∂Q :=
            integral_mono hG_int (hR_int.const_mul _) hpt
        _ = Real.exp (-(θ ^ 2 * w ^ 2 / 8)) *
              ∫ p : 𝒳 × 𝒳, Real.exp (θ * (F s ω p - ∫ p', F s ω p' ∂Q)) ∂Q :=
            integral_const_mul _ _
        _ ≤ Real.exp (-(θ ^ 2 * w ^ 2 / 8)) * Real.exp ((w / 2) ^ 2 * θ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hhoef (Real.exp_pos _).le
        _ = 1 := by
            rw [← Real.exp_add, show -(θ ^ 2 * w ^ 2 / 8) + (w / 2) ^ 2 * θ ^ 2 / 2 = 0 by ring,
              Real.exp_zero]
    let A₁ : Ω → ℝ := (sel s).indicator (fun ω ↦ G ω (X₁ s k ω, X₂ s k ω))
    let A₂ : Ω → ℝ := (sel s)ᶜ.indicator (fun _ ↦ (1 : ℝ))
    have hsel : MeasurableSet (sel s) := ℱ.le (s + 1) _ (hsel_sm s)
    have hG_eval_m : Measurable (fun ω ↦ G ω (X₁ s k ω, X₂ s k ω)) :=
      hG_m.comp ((measurable_id.mono le_rfl (ℱ.le s)).prodMk
        ((hSrc.measurable_pair s k).mono (ℱ.le (s + 1)) le_rfl))
    have hA₁_m : Measurable A₁ := hG_eval_m.indicator hsel
    have hA₂_m : Measurable A₂ := measurable_const.indicator hsel.compl
    have hA₁_int : Integrable A₁ P :=
      Integrable.of_bound hA₁_m.aestronglyMeasurable
        (Real.exp (θ * max B 0)) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp only [A₁]
        by_cases hω : ω ∈ sel s
        · rw [Set.indicator_of_mem hω]; exact hG_bdd ω _
        · rw [Set.indicator_of_notMem hω, abs_zero]; exact (Real.exp_pos _).le)
    have hA₂_int : Integrable A₂ P := (integrable_const (1 : ℝ)).indicator hsel.compl
    have hEA₁_int : Integrable (fun ω ↦ E s ω * A₁ ω) P := by
      refine Integrable.mono' ((hint s).norm.const_mul (Real.exp (θ * max B 0)))
        (((hadp s).mono (ℱ.le s)).aestronglyMeasurable.mul hA₁_m.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      dsimp only [A₁]
      by_cases hω : ω ∈ sel s
      · rw [Set.indicator_of_mem hω]; exact hG_bdd ω _
      · rw [Set.indicator_of_notMem hω, abs_zero]; exact (Real.exp_pos _).le
    have hEA₂_int : Integrable (fun ω ↦ E s ω * A₂ ω) P := by
      refine Integrable.mono' (hint s).norm
        (((hadp s).mono (ℱ.le s)).aestronglyMeasurable.mul hA₂_m.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]; dsimp only [A₂]
      by_cases hω : ω ∈ sel s
      · simp [hω]
      · simp [hω]
    have hsplit : E (s + 1) = (fun ω ↦ E s ω * A₁ ω) + (fun ω ↦ E s ω * A₂ ω) := by
      ext ω
      dsimp only [E, A₁, A₂, sel, G, Pi.add_apply]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      by_cases hω : δ s ω = k
      · have hω' : ω ∈ {ω' | δ s ω' = k} := hω
        rw [Set.indicator_of_mem hω', Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω')]
        simp only [hω, ↓reduceIte, mul_zero, add_zero, ← Real.exp_add]
        congr 1; ring
      · have hω' : ω ∉ {ω' | δ s ω' = k} := hω
        rw [Set.indicator_of_notMem hω', Set.indicator_of_mem (Set.mem_compl hω')]
        simp only [hω, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one]
    have hadd_ce := condExp_add hEA₁_int hEA₂_int (ℱ s)
    have hpull₁ : P[fun ω ↦ E s ω * A₁ ω | ℱ s] =ᵐ[P] fun ω ↦ E s ω * P[A₁ | ℱ s] ω :=
      condExp_mul_of_stronglyMeasurable_left (hadp s) hEA₁_int hA₁_int
    have hpull₂ : P[fun ω ↦ E s ω * A₂ ω | ℱ s] =ᵐ[P] fun ω ↦ E s ω * P[A₂ | ℱ s] ω :=
      condExp_mul_of_stronglyMeasurable_left (hadp s) hEA₂_int hA₂_int
    have hdis := hSrc.condExp_indicator_prod_ae_eq hP₁ hP₂ s k hG_m hG_bdd
    have hA₂_eq : A₂ = (fun _ ↦ (1 : ℝ)) - (sel s).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases hω : ω ∈ sel s
      · simp [A₂, hω]
      · simp [A₂, hω]
    have hce_A₂ : P[A₂ | ℱ s] =ᵐ[P]
        fun ω ↦ 1 - P[(sel s).indicator (fun _ ↦ (1 : ℝ)) | ℱ s] ω := by
      rw [hA₂_eq]
      filter_upwards [condExp_sub (integrable_const (1 : ℝ))
        ((integrable_const (1 : ℝ)).indicator hsel) (ℱ s)] with ω hω
      simpa only [Pi.sub_apply, condExp_const (ℱ.le s) (1 : ℝ)] using hω
    have hp_nn : 0 ≤ᵐ[P] P[(sel s).indicator (fun _ ↦ (1 : ℝ)) | ℱ s] :=
      condExp_nonneg (ae_of_all _ fun ω ↦ Set.indicator_apply_nonneg fun _ ↦ zero_le_one)
    rw [hsplit]
    filter_upwards [hadd_ce, hpull₁, hpull₂, hdis, hce_A₂, hp_nn] with ω ha h1 h2 hd hc2 hp0
    simp only [Pi.zero_apply, Pi.add_apply] at ha h1 h2 hd hc2 hp0 ⊢
    rw [ha, h1, h2, hd, hc2]
    have hcomb : P[(sel s).indicator (fun _ ↦ (1 : ℝ)) | ℱ s] ω *
        (∫ p : 𝒳 × 𝒳, G ω p ∂Q) +
        (1 - P[(sel s).indicator (fun _ ↦ (1 : ℝ)) | ℱ s] ω) ≤ 1 := by
      nlinarith [hG_int_le ω]
    have hE_nn : 0 ≤ E s ω := (Real.exp_pos _).le
    calc E s ω * (P[(sel s).indicator (fun _ ↦ (1 : ℝ)) | ℱ s] ω * ∫ p : 𝒳 × 𝒳, G ω p ∂Q) +
          E s ω * (1 - P[(sel s).indicator (fun _ ↦ (1 : ℝ)) | ℱ s] ω)
        = E s ω * (P[(sel s).indicator (fun _ ↦ (1 : ℝ)) | ℱ s] ω * ∫ p : 𝒳 × 𝒳, G ω p ∂Q +
            (1 - P[(sel s).indicator (fun _ ↦ (1 : ℝ)) | ℱ s] ω)) := by ring
      _ ≤ E s ω * 1 := mul_le_mul_of_nonneg_left hcomb hE_nn
      _ = E s ω := mul_one _
  exact ⟨hsup, fun n ↦ by
    have hle := hsup.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
    simpa [E, Measure.restrict_univ, probReal_univ] using hle⟩

end Disintegration

end ConditionalPairedSampling

end Papers.arxiv_2512_22403
