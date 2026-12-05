module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananya Omanwar, Fady Alajaji, Tamás Linder,
   "Bounds on the Excess Minimum Risk via Generalized Information Divergence Measures",
   arXiv:2505.24117 (v1), https://arxiv.org/abs/2505.24117v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.AlphaJensenShannon
public import PaperLib.InformationTheory.Renyi.MutualInformation
public import PaperLib.InformationTheory.Renyi.SibsonTilting
public import PaperLib.InformationTheory.Renyi.Variational
public import Mathlib.Probability.Decision.Risk.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.Probability.Quantile

/-!
# Problem Setup, Generalized Divergence Mixtures, and Sub-Gaussian API

Preliminary setup, canonical Bayes-risk and data-processing bridges, divergence mixture carriers,
and centered and conditional sub-Gaussian API for *"Bounds on the Excess Minimum Risk via
Generalized Information Divergence Measures"* (`arXiv:2505.24117v1`) by Ananya Omanwar, Fady
Alajaji, and Tamás Linder. All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_24117.expectedRisk`, `Papers.arxiv_2505_24117.minExpectedRisk`,
  `Papers.arxiv_2505_24117.minExpectedRiskReal`, `Papers.arxiv_2505_24117.excessMinRisk`,
  `Papers.arxiv_2505_24117.IsOptimalEstimator`,
  `Papers.arxiv_2505_24117.minExpectedRisk_eq_bayesRisk`,
  `Papers.arxiv_2505_24117.minExpectedRisk_le_lintegral_condIndep`,
  `Papers.arxiv_2505_24117.minExpectedRisk_le_of_condIndepFun`.
* `Papers.arxiv_2505_24117.alphaJointMixture`, `Papers.arxiv_2505_24117.alphaCondMixture`,
  `Papers.arxiv_2505_24117.sibsonJointInfo`, `Papers.arxiv_2505_24117.logMgfUnit`.
* `Papers.arxiv_2505_24117.IsCenteredSubgaussian`,
  `Papers.arxiv_2505_24117.IsCondCenteredSubgaussian`,
  `Papers.arxiv_2505_24117.abs_le_sqrt_of_forall_quad_nonneg`.

## Source correspondence

Corresponds to `paper.tex` Sections 2.1–2.2, 3.2, and 3.3
(`\label{subsec:problem_setup}`, `\eqref{TI1}`,
`\eqref{TI1JS}`, `\eqref{TI1AS}`, `paper.tex:784`).
-/

public section

namespace Papers.arxiv_2505_24117

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Problem Setup, Minimum Expected Risk, Bayes Risk Bridge, and Data Processing -/

section ProblemSetup

variable {Ω 𝒴 𝒳 𝓩 : Type*} [MeasurableSpace Ω]
  {l : 𝒴 → 𝒴 → ℝ} {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩} {μ : Measure Ω}

/-- Expected risk $\mathbb{E}[l(Y, f(X))]$ in `ℝ≥0∞` of predictor $f$ under loss $l$ and $\mu$. -/
noncomputable def expectedRisk (l : 𝒴 → 𝒴 → ℝ) (Y : Ω → 𝒴) (X : Ω → 𝒳) (f : 𝒳 → 𝒴)
    (μ : Measure Ω) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (l (Y ω) (f (X ω))) ∂μ

/-- Definitional unfolding of `expectedRisk`. -/
theorem expectedRisk_def (l : 𝒴 → 𝒴 → ℝ) (Y : Ω → 𝒴) (X : Ω → 𝒳) (f : 𝒳 → 𝒴) (μ : Measure Ω) :
    expectedRisk l Y X f μ = ∫⁻ ω, ENNReal.ofReal (l (Y ω) (f (X ω))) ∂μ := (rfl)

/-- When the realized loss is integrable, its `ℝ≥0∞`-valued expected risk is finite. -/
theorem expectedRisk_lt_top {f : 𝒳 → 𝒴} (hint : Integrable (fun ω ↦ l (Y ω) (f (X ω))) μ) :
    expectedRisk l Y X f μ < ⊤ :=
  expectedRisk_def l Y X f μ ▸
    lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm _) hint.hasFiniteIntegral

/-- When the realized loss is integrable, `expectedRisk` is not `⊤`. -/
theorem expectedRisk_ne_top {f : 𝒳 → 𝒴} (hint : Integrable (fun ω ↦ l (Y ω) (f (X ω))) μ) :
    expectedRisk l Y X f μ ≠ ⊤ := (expectedRisk_lt_top hint).ne

/-- Representation of `expectedRisk` via the Bochner integral for non-negative integrable loss. -/
theorem expectedRisk_eq_ofReal_integral {f : 𝒳 → 𝒴} (hl₀ : ∀ y y', 0 ≤ l y y')
    (hint : Integrable (fun ω ↦ l (Y ω) (f (X ω))) μ) :
    expectedRisk l Y X f μ = ENNReal.ofReal (∫ ω, l (Y ω) (f (X ω)) ∂μ) := by
  rw [expectedRisk_def,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ hl₀ _ _)]

/-- Real coercion of `expectedRisk` equals the Bochner expectation for non-negative integrable
loss. -/
@[simp]
theorem toReal_expectedRisk_eq_integral {f : 𝒳 → 𝒴} (hl₀ : ∀ y y', 0 ≤ l y y')
    (hint : Integrable (fun ω ↦ l (Y ω) (f (X ω))) μ) :
    (expectedRisk l Y X f μ).toReal = ∫ ω, l (Y ω) (f (X ω)) ∂μ := by
  rw [expectedRisk_eq_ofReal_integral hl₀ hint,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ hl₀ _ _)]

variable [MeasurableSpace 𝒴] [MeasurableSpace 𝒳] [MeasurableSpace 𝓩]

/-- Minimum expected risk $L_l^*(Y \mid X)$ in `ℝ≥0∞` over all measurable predictors $f$. -/
noncomputable def minExpectedRisk (l : 𝒴 → 𝒴 → ℝ) (Y : Ω → 𝒴) (X : Ω → 𝒳)
    (μ : Measure Ω) : ℝ≥0∞ :=
  ⨅ (f : 𝒳 → 𝒴) (_ : Measurable f), expectedRisk l Y X f μ

/-- Definitional unfolding of `minExpectedRisk`. -/
theorem minExpectedRisk_def (l : 𝒴 → 𝒴 → ℝ) (Y : Ω → 𝒴) (X : Ω → 𝒳) (μ : Measure Ω) :
    minExpectedRisk l Y X μ = ⨅ (f : 𝒳 → 𝒴) (_ : Measurable f), expectedRisk l Y X f μ := (rfl)

/-- Any measurable predictor upper-bounds `minExpectedRisk`. -/
theorem minExpectedRisk_le_of_measurable {f : 𝒳 → 𝒴} (hf : Measurable f) :
    minExpectedRisk l Y X μ ≤ expectedRisk l Y X f μ := iInf₂_le f hf

/-- Real-valued minimum expected risk $L_l^*(Y \mid X)$. -/
noncomputable def minExpectedRiskReal (l : 𝒴 → 𝒴 → ℝ) (Y : Ω → 𝒴) (X : Ω → 𝒳)
    (μ : Measure Ω) : ℝ :=
  (minExpectedRisk l Y X μ).toReal

/-- Definitional unfolding of `minExpectedRiskReal`. -/
theorem minExpectedRiskReal_def (l : 𝒴 → 𝒴 → ℝ) (Y : Ω → 𝒴) (X : Ω → 𝒳) (μ : Measure Ω) :
    minExpectedRiskReal l Y X μ = (minExpectedRisk l Y X μ).toReal := (rfl)

/-- Non-negativity of `minExpectedRiskReal`. -/
theorem minExpectedRiskReal_nonneg (l : 𝒴 → 𝒴 → ℝ) (Y : Ω → 𝒴) (X : Ω → 𝒳) (μ : Measure Ω) :
    0 ≤ minExpectedRiskReal l Y X μ := ENNReal.toReal_nonneg

/-- Excess minimum risk $L_l^*(Y \mid Z) - L_l^*(Y \mid X)$ predicting $Y$ from $Z$ vs $X$. -/
noncomputable def excessMinRisk (l : 𝒴 → 𝒴 → ℝ) (Y : Ω → 𝒴) (X : Ω → 𝒳) (Z : Ω → 𝓩)
    (μ : Measure Ω) : ℝ :=
  minExpectedRiskReal l Y Z μ - minExpectedRiskReal l Y X μ

/-- Definitional unfolding of `excessMinRisk`. -/
theorem excessMinRisk_def (l : 𝒴 → 𝒴 → ℝ) (Y : Ω → 𝒴) (X : Ω → 𝒳) (Z : Ω → 𝓩) (μ : Measure Ω) :
    excessMinRisk l Y X Z μ = minExpectedRiskReal l Y Z μ - minExpectedRiskReal l Y X μ := (rfl)

/-- Predicate stating that $f$ is a measurable predictor attaining `minExpectedRisk l Y X μ`. -/
def IsOptimalEstimator (l : 𝒴 → 𝒴 → ℝ) (Y : Ω → 𝒴) (X : Ω → 𝒳) (μ : Measure Ω)
    (f : 𝒳 → 𝒴) : Prop :=
  Measurable f ∧ expectedRisk l Y X f μ = minExpectedRisk l Y X μ

/-- Characterization of `IsOptimalEstimator`. -/
@[simp, grind =]
theorem isOptimalEstimator_iff {f : 𝒳 → 𝒴} :
    IsOptimalEstimator l Y X μ f ↔
      Measurable f ∧ expectedRisk l Y X f μ = minExpectedRisk l Y X μ := (Iff.rfl)

/-- Measurability of an optimal estimator. -/
theorem IsOptimalEstimator.measurable {f : 𝒳 → 𝒴} (hf : IsOptimalEstimator l Y X μ f) :
    Measurable f := hf.1

/-- Attainment of `minExpectedRisk` by an optimal estimator. -/
theorem IsOptimalEstimator.expectedRisk_eq {f : 𝒳 → 𝒴} (hf : IsOptimalEstimator l Y X μ f) :
    expectedRisk l Y X f μ = minExpectedRisk l Y X μ := hf.2

/-- If an optimal estimator has integrable realized loss, `minExpectedRisk` is finite. -/
theorem IsOptimalEstimator.minExpectedRisk_ne_top {f : 𝒳 → 𝒴} (hf : IsOptimalEstimator l Y X μ f)
    (hint : Integrable (fun ω ↦ l (Y ω) (f (X ω))) μ) :
    minExpectedRisk l Y X μ ≠ ⊤ := hf.expectedRisk_eq ▸ expectedRisk_ne_top hint

/-- For non-negative loss, an optimal estimator with integrable realized loss evaluates
`minExpectedRiskReal` as its Bochner expected loss. -/
theorem IsOptimalEstimator.minExpectedRiskReal_eq_integral {f : 𝒳 → 𝒴}
    (hf : IsOptimalEstimator l Y X μ f) (hl₀ : ∀ y y', 0 ≤ l y y')
    (hint : Integrable (fun ω ↦ l (Y ω) (f (X ω))) μ) :
    minExpectedRiskReal l Y X μ = ∫ ω, l (Y ω) (f (X ω)) ∂μ := by
  rw [minExpectedRiskReal_def, ← hf.expectedRisk_eq, toReal_expectedRisk_eq_integral hl₀ hint]

private lemma exists_measurable_quantile_outsourcing [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (η : Kernel 𝒳 𝒴) [IsMarkovKernel η] :
    ∃ (ν : Measure (Set.Ioo (0 : ℝ) 1)), IsProbabilityMeasure ν ∧
      ∃ φ : 𝒳 × Set.Ioo (0 : ℝ) 1 → 𝒴, Measurable φ ∧
        ∀ x : 𝒳, ν.map (fun u ↦ φ (x, u)) = η x := by
  let ν : Measure (Set.Ioo (0 : ℝ) 1) := Measure.comap Subtype.val volume
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [comap_subtype_coe_apply measurableSet_Ioo, Subtype.coe_image_univ, Real.volume_Ioo]; simp⟩
  have hν_map : ν.map ((↑) : Set.Ioo (0 : ℝ) 1 → ℝ) = volume.restrict (Set.Ioo (0 : ℝ) 1) :=
    map_comap_subtype_coe measurableSet_Ioo volume
  let e := MeasureTheory.embeddingReal 𝒴
  have he := MeasureTheory.measurableEmbedding_embeddingReal 𝒴
  let κ : Kernel 𝒳 ℝ := η.map e
  have hκ : IsMarkovKernel κ := Kernel.IsMarkovKernel.map η he.measurable
  let φ : 𝒳 × Set.Ioo (0 : ℝ) 1 → 𝒴 := fun q ↦ he.invFun ((κ q.1).quantile q.2)
  have hφ_meas : Measurable φ := he.measurable_invFun.comp
    (Measure.measurable_quantile_cdf_family κ (Kernel.measurable κ) fun _ ↦ inferInstance)
  refine ⟨ν, hν_prob, φ, hφ_meas, fun x ↦ ?_⟩
  have hq_meas : Measurable ((κ x).quantile) := Measure.measurable_quantile _
  have hfun : (fun u : Set.Ioo (0 : ℝ) 1 ↦ φ (x, u)) =
      he.invFun ∘ (κ x).quantile ∘ ((↑) : Set.Ioo (0 : ℝ) 1 → ℝ) := rfl
  have hinv : he.invFun ∘ e = id := funext he.leftInverse_invFun
  rw [hfun, ← Measure.map_map he.measurable_invFun (hq_meas.comp measurable_subtype_coe),
    ← Measure.map_map hq_meas measurable_subtype_coe, hν_map,
    Measure.map_quantile_volume_Ioo (κ x), Kernel.map_apply _ he.measurable,
    Measure.map_map he.measurable_invFun he.measurable, hinv, Measure.map_id]

private lemma expectedRisk_eq_lintegral_condDistrib_right [IsFiniteMeasure μ]
    [StandardBorelSpace 𝒳] [Nonempty 𝒳] {f : 𝒳 → 𝒴} (hY : Measurable Y) (hX : Measurable X)
    (hl : Measurable (Function.uncurry l)) (hf : Measurable f) :
    expectedRisk l Y X f μ =
      ∫⁻ y, ∫⁻ x, ENNReal.ofReal (l y (f x)) ∂(condDistrib X Y μ y) ∂(μ.map Y) := by
  have hg : Measurable (fun yx : 𝒴 × 𝒳 ↦ ENNReal.ofReal (l yx.1 (f yx.2))) :=
    (hl.comp (measurable_fst.prodMk (hf.comp measurable_snd))).ennreal_ofReal
  rw [expectedRisk_def, ← lintegral_map hg (hY.prodMk hX),
    ← compProd_map_condDistrib hY.aemeasurable hX.aemeasurable, Measure.lintegral_compProd hg]

/-- Equivalence between `minExpectedRisk` over deterministic measurable predictors and the
canonical `ProbabilityTheory.bayesRisk` over Markov decision kernels on standard Borel spaces. -/
theorem minExpectedRisk_eq_bayesRisk [IsFiniteMeasure μ]
    [StandardBorelSpace 𝒳] [Nonempty 𝒳] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (hY : Measurable Y) (hX : Measurable X) (hl : Measurable (Function.uncurry l)) :
    minExpectedRisk l Y X μ =
      ProbabilityTheory.bayesRisk (fun y y' ↦ ENNReal.ofReal (l y y'))
        (condDistrib X Y μ) (μ.map Y) := by
  let ℓ : 𝒴 → 𝒴 → ℝ≥0∞ := fun y y' ↦ ENNReal.ofReal (l y y')
  have hℓ : Measurable (Function.uncurry ℓ) := hl.ennreal_ofReal
  refine le_antisymm (le_iInf₂ fun κ hκ ↦ ?_) (le_iInf₂ fun f hf ↦ ?_)
  · obtain ⟨ν, hν, φ, hφ, hmap⟩ := exists_measurable_quantile_outsourcing κ
    have h1 : ∀ y : 𝒴, ∫⁻ y', ℓ y y' ∂((κ ∘ₖ condDistrib X Y μ) y) =
        ∫⁻ u, ∫⁻ x, ℓ y (φ (x, u)) ∂(condDistrib X Y μ y) ∂ν := fun y ↦ by
      have hℓy : Measurable (ℓ y) := hℓ.comp (measurable_const.prodMk measurable_id)
      rw [Kernel.lintegral_comp _ _ _ hℓy]
      have h_in : ∀ x : 𝒳, ∫⁻ y', ℓ y y' ∂(κ x) = ∫⁻ u, ℓ y (φ (x, u)) ∂ν := fun x ↦ by
        have hφx : Measurable (fun u ↦ φ (x, u)) :=
          hφ.comp (measurable_const.prodMk measurable_id)
        rw [← hmap x, lintegral_map hℓy hφx]
      simp_rw [h_in]
      exact lintegral_lintegral_swap
        (hℓy.comp (hφ.comp (measurable_fst.prodMk measurable_snd))).aemeasurable
    have h_joint : Measurable (fun yu : 𝒴 × Set.Ioo (0 : ℝ) 1 ↦
        ∫⁻ x, ℓ yu.1 (φ (x, yu.2)) ∂(condDistrib X Y μ yu.1)) :=
      (hℓ.comp ((measurable_fst.comp measurable_fst).prodMk
        (hφ.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
        ).lintegral_kernel_prod_right' (κ := (condDistrib X Y μ).comap Prod.fst measurable_fst)
    change minExpectedRisk l Y X μ ≤
      ∫⁻ y, ∫⁻ y', ℓ y y' ∂((κ ∘ₖ condDistrib X Y μ) y) ∂(μ.map Y)
    simp_rw [h1]; rw [lintegral_lintegral_swap h_joint.aemeasurable]
    calc minExpectedRisk l Y X μ = ∫⁻ _u, minExpectedRisk l Y X μ ∂ν := by simp
      _ ≤ ∫⁻ u, ∫⁻ y, ∫⁻ x, ℓ y (φ (x, u)) ∂(condDistrib X Y μ y) ∂(μ.map Y) ∂ν :=
          lintegral_mono fun u ↦ by
            have hfu : Measurable (fun x ↦ φ (x, u)) :=
              hφ.comp (measurable_id.prodMk measurable_const)
            exact (minExpectedRisk_le_of_measurable hfu).trans_eq
              (expectedRisk_eq_lintegral_condDistrib_right hY hX hl hfu)
  · refine (ProbabilityTheory.bayesRisk_le_avgRisk ℓ (condDistrib X Y μ)
      (Kernel.deterministic f hf) (μ.map Y)).trans_eq ?_
    rw [expectedRisk_eq_lintegral_condDistrib_right hY hX hl hf]
    refine lintegral_congr fun y ↦ ?_
    have hℓy : Measurable (ℓ y) := hℓ.comp (measurable_const.prodMk measurable_id)
    rw [Kernel.lintegral_comp _ _ _ hℓy]
    exact lintegral_congr fun x ↦ by simp [Kernel.deterministic_apply, lintegral_dirac' _ hℓy, ℓ]

/-- Conditionally independent coupling lower bound: for any measurable predictor $f$, the expected
loss under $(P_{Y \mid Z} \times P_{X \mid Z}) \otimes P_Z$ upper-bounds $L_l^*(Y \mid Z)$. -/
theorem minExpectedRisk_le_lintegral_condIndep [IsProbabilityMeasure μ]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    (hY : Measurable Y) (hZ : Measurable Z) (hl : Measurable (Function.uncurry l))
    {f : 𝒳 → 𝒴} (hf : Measurable f) :
    minExpectedRisk l Y Z μ ≤
      ∫⁻ z, ∫⁻ yx, ENNReal.ofReal (l yx.1 (f yx.2))
        ∂((condDistrib Y Z μ z).prod (condDistrib X Z μ z)) ∂(μ.map Z) := by
  let ℓ : 𝒴 → 𝒴 → ℝ≥0∞ := fun y y' ↦ ENNReal.ofReal (l y y')
  have hℓ : Measurable (Function.uncurry ℓ) := hl.ennreal_ofReal
  let η : Kernel 𝓩 𝒴 := (condDistrib X Z μ).map f
  have hη : IsMarkovKernel η := Kernel.IsMarkovKernel.map _ hf
  obtain ⟨ν, hν, φ, hφ, hmap⟩ := exists_measurable_quantile_outsourcing η
  have h_z : ∀ z : 𝓩,
      ∫⁻ yx, ℓ yx.1 (f yx.2) ∂((condDistrib Y Z μ z).prod (condDistrib X Z μ z)) =
        ∫⁻ u, ∫⁻ y, ℓ y (φ (z, u)) ∂(condDistrib Y Z μ z) ∂ν := fun z ↦ by
    have h_prod : Measurable (fun yx : 𝒴 × 𝒳 ↦ ℓ yx.1 (f yx.2)) :=
      hℓ.comp (measurable_fst.prodMk (hf.comp measurable_snd))
    rw [lintegral_prod _ h_prod.aemeasurable]
    have h_y : ∀ y : 𝒴,
        ∫⁻ x, ℓ y (f x) ∂(condDistrib X Z μ z) = ∫⁻ u, ℓ y (φ (z, u)) ∂ν := fun y ↦ by
      have hℓy : Measurable (ℓ y) := hℓ.comp (measurable_const.prodMk measurable_id)
      have hφz : Measurable (fun u ↦ φ (z, u)) := hφ.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_map hℓy hf, ← Kernel.map_apply _ hf, ← hmap z, lintegral_map hℓy hφz]
    simp_rw [h_y]
    exact lintegral_lintegral_swap
      (hℓ.comp (measurable_fst.prodMk
        (hφ.comp (measurable_const.prodMk measurable_snd)))).aemeasurable
  have h_zu : Measurable (fun zu : 𝓩 × Set.Ioo (0 : ℝ) 1 ↦
      ∫⁻ y, ℓ y (φ zu) ∂(condDistrib Y Z μ zu.1)) :=
    (hℓ.comp (measurable_snd.prodMk (hφ.comp measurable_fst))).lintegral_kernel_prod_right'
      (κ := (condDistrib Y Z μ).comap Prod.fst measurable_fst)
  change minExpectedRisk l Y Z μ ≤
    ∫⁻ z, ∫⁻ yx, ℓ yx.1 (f yx.2) ∂((condDistrib Y Z μ z).prod (condDistrib X Z μ z)) ∂(μ.map Z)
  simp_rw [h_z]; rw [lintegral_lintegral_swap h_zu.aemeasurable]
  calc minExpectedRisk l Y Z μ = ∫⁻ _u, minExpectedRisk l Y Z μ ∂ν := by simp
    _ ≤ ∫⁻ u, ∫⁻ z, ∫⁻ y, ℓ y (φ (z, u)) ∂(condDistrib Y Z μ z) ∂(μ.map Z) ∂ν :=
        lintegral_mono fun u ↦ by
          have hgu : Measurable (fun z ↦ φ (z, u)) :=
            hφ.comp (measurable_id.prodMk measurable_const)
          have hg_zy : Measurable (fun zy : 𝓩 × 𝒴 ↦ ℓ zy.2 (φ (zy.1, u))) :=
            hℓ.comp (measurable_snd.prodMk (hgu.comp measurable_fst))
          refine (minExpectedRisk_le_of_measurable hgu).trans_eq ?_
          rw [expectedRisk_def, ← lintegral_map hg_zy (hZ.prodMk hY),
            ← compProd_map_condDistrib hZ.aemeasurable hY.aemeasurable,
            Measure.lintegral_compProd hg_zy]

/-- Finiteness of `minExpectedRisk l Y Z μ` whenever the loss of a measurable predictor $f$ is
integrable under the conditionally independent coupling given $Z$. -/
theorem minExpectedRisk_ne_top_of_integrable_condIndep [IsProbabilityMeasure μ]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    (hY : Measurable Y) (hZ : Measurable Z) (hl : Measurable (Function.uncurry l))
    {f : 𝒳 → 𝒴} (hf : Measurable f)
    (hint : Integrable (fun zyx : 𝓩 × 𝒴 × 𝒳 ↦ l zyx.2.1 (f zyx.2.2))
      ((μ.map Z) ⊗ₘ (condDistrib Y Z μ ×ₖ condDistrib X Z μ))) :
    minExpectedRisk l Y Z μ ≠ ⊤ := by
  have hg : Measurable (fun zyx : 𝓩 × 𝒴 × 𝒳 ↦ ENNReal.ofReal (l zyx.2.1 (f zyx.2.2))) :=
    (hl.comp ((measurable_fst.comp measurable_snd).prodMk
      (hf.comp (measurable_snd.comp measurable_snd)))).ennreal_ofReal
  refine ne_of_lt ?_
  calc minExpectedRisk l Y Z μ
      ≤ ∫⁻ z, ∫⁻ yx, ENNReal.ofReal (l yx.1 (f yx.2))
          ∂((condDistrib Y Z μ z).prod (condDistrib X Z μ z)) ∂(μ.map Z) :=
        minExpectedRisk_le_lintegral_condIndep (μ := μ) (X := X) hY hZ hl hf
    _ = ∫⁻ zyx, ENNReal.ofReal (l zyx.2.1 (f zyx.2.2))
          ∂((μ.map Z) ⊗ₘ (condDistrib Y Z μ ×ₖ condDistrib X Z μ)) := by
        rw [Measure.lintegral_compProd hg]
        exact lintegral_congr fun z ↦ by rw [Kernel.prod_apply]
    _ < ⊤ := lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm _) hint.hasFiniteIntegral

/-- Real-valued conditionally independent coupling lower bound for non-negative integrable
loss. -/
theorem minExpectedRiskReal_le_integral_condIndep [IsProbabilityMeasure μ]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    (hY : Measurable Y) (hZ : Measurable Z) (hl : Measurable (Function.uncurry l))
    (hl₀ : ∀ y y', 0 ≤ l y y') {f : 𝒳 → 𝒴} (hf : Measurable f)
    (hint : Integrable (fun zyx : 𝓩 × 𝒴 × 𝒳 ↦ l zyx.2.1 (f zyx.2.2))
      ((μ.map Z) ⊗ₘ (condDistrib Y Z μ ×ₖ condDistrib X Z μ))) :
    minExpectedRiskReal l Y Z μ ≤
      ∫ zyx, l zyx.2.1 (f zyx.2.2) ∂((μ.map Z) ⊗ₘ (condDistrib Y Z μ ×ₖ condDistrib X Z μ)) := by
  have hg : Measurable (fun zyx : 𝓩 × 𝒴 × 𝒳 ↦ ENNReal.ofReal (l zyx.2.1 (f zyx.2.2))) :=
    (hl.comp ((measurable_fst.comp measurable_snd).prodMk
      (hf.comp (measurable_snd.comp measurable_snd)))).ennreal_ofReal
  have hle := minExpectedRisk_le_lintegral_condIndep (μ := μ) (X := X) hY hZ hl hf
  have h_eq : (∫⁻ z, ∫⁻ yx, ENNReal.ofReal (l yx.1 (f yx.2))
      ∂((condDistrib Y Z μ z).prod (condDistrib X Z μ z)) ∂(μ.map Z)) =
      ENNReal.ofReal (∫ zyx, l zyx.2.1 (f zyx.2.2)
        ∂((μ.map Z) ⊗ₘ (condDistrib Y Z μ ×ₖ condDistrib X Z μ))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ hl₀ _ _),
      Measure.lintegral_compProd hg]
    exact lintegral_congr fun z ↦ by rw [Kernel.prod_apply]
  rw [h_eq] at hle
  exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ ↦ hl₀ _ _) hle

/-- Data processing inequality for minimum expected risk under $Y \perp\!\!\!\perp Z \mid X$. -/
theorem minExpectedRisk_le_of_condIndepFun [StandardBorelSpace Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hmarkov : Y ⟂ᵢ[X, hX; μ] Z) :
    minExpectedRisk l Y X μ ≤ minExpectedRisk l Y Z μ := by
  refine le_iInf₂ fun g hg ↦ ?_
  have hjoint : μ.map (fun ω ↦ (X ω, Y ω, Z ω)) =
      (μ.map X) ⊗ₘ (condDistrib Y X μ ×ₖ condDistrib Z X μ) := by
    rw [Measure.compProd_eq_comp_prod]
    exact (condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hY hZ hX).mp hmarkov
  have hmeas : Measurable (fun xyz : 𝒳 × 𝒴 × 𝓩 ↦ ENNReal.ofReal (l xyz.2.1 (g xyz.2.2))) :=
    (hl.comp ((measurable_fst.comp measurable_snd).prodMk
      (hg.comp (measurable_snd.comp measurable_snd)))).ennreal_ofReal
  have hexp : expectedRisk l Y Z g μ =
      ∫⁻ x, ∫⁻ yz, ENNReal.ofReal (l yz.1 (g yz.2))
        ∂((condDistrib Y X μ x).prod (condDistrib Z X μ x)) ∂(μ.map X) := by
    rw [expectedRisk_def, ← lintegral_map hmeas (hX.prodMk (hY.prodMk hZ)),
      hjoint, Measure.lintegral_compProd hmeas]
    exact lintegral_congr fun x ↦ by rw [Kernel.prod_apply]
  rw [hexp]; exact minExpectedRisk_le_lintegral_condIndep hY hX hl hg

/-- Under $Y \to X \to Z$ and finite degraded minimum risk, excess minimum risk is
non-negative. -/
theorem excessMinRisk_nonneg [StandardBorelSpace Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hmarkov : Y ⟂ᵢ[X, hX; μ] Z)
    (hZ_fin : minExpectedRisk l Y Z μ ≠ ⊤) : 0 ≤ excessMinRisk l Y X Z μ := by
  rw [excessMinRisk_def, minExpectedRiskReal_def, minExpectedRiskReal_def, sub_nonneg]
  exact ENNReal.toReal_mono hZ_fin (minExpectedRisk_le_of_condIndepFun hY hX hZ hl hmarkov)

end ProblemSetup

/-! ### 2. Generalized Divergence Mixtures, Sibson Joint Information, and Conditioning Helpers -/

section DivergencesAndConditioning

variable {𝒰 𝒱 : Type*} [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]

/-- The $\alpha$-convex mixture $P_{U,V}^{(\alpha)} = \alpha P_{U,V} + (1 - \alpha) P_U P_V$. -/
noncomputable def alphaJointMixture (α : ℝ) (P : Measure (𝒰 × 𝒱)) : Measure (𝒰 × 𝒱) :=
  ENNReal.ofReal α • P + ENNReal.ofReal (1 - α) • (P.fst.prod P.snd)

/-- Definitional unfolding of `alphaJointMixture`. -/
theorem alphaJointMixture_def (α : ℝ) (P : Measure (𝒰 × 𝒱)) :
    alphaJointMixture α P =
      ENNReal.ofReal α • P + ENNReal.ofReal (1 - α) • (P.fst.prod P.snd) := (rfl)

/-- Evaluation of `alphaJointMixture` on a set. -/
@[simp, grind =]
theorem alphaJointMixture_apply (α : ℝ) (P : Measure (𝒰 × 𝒱)) (s : Set (𝒰 × 𝒱)) :
    alphaJointMixture α P s =
      ENNReal.ofReal α * P s + ENNReal.ofReal (1 - α) * (P.fst.prod P.snd) s := by
  simp [alphaJointMixture_def]

instance instIsFiniteMeasureAlphaJointMixture (α : ℝ) (P : Measure (𝒰 × 𝒱))
    [IsFiniteMeasure P] : IsFiniteMeasure (alphaJointMixture α P) :=
  ⟨alphaJointMixture_apply α P Set.univ ▸ ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩⟩

/-- For $\alpha \in [0, 1]$ and probability measure $P$, `alphaJointMixture α P` is a probability
measure. -/
theorem isProbabilityMeasure_alphaJointMixture (P : Measure (𝒰 × 𝒱)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) : IsProbabilityMeasure (alphaJointMixture α P) := ⟨by
  rw [alphaJointMixture_apply, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add hα₀ (sub_nonneg.2 hα₁), add_sub_cancel, ENNReal.ofReal_one]⟩

/-- Representation of $\alpha$-Jensen–Shannon mutual divergence via `alphaJointMixture`. -/
theorem alphaJensenShannonDiv_prod_eq_klDiv_alphaJointMixture (α : ℝ) (P : Measure (𝒰 × 𝒱)) :
    InformationTheory.alphaJensenShannonDiv α P (P.fst.prod P.snd) =
      ENNReal.ofReal α * InformationTheory.klDiv P (alphaJointMixture α P) +
        ENNReal.ofReal (1 - α) *
          InformationTheory.klDiv (P.fst.prod P.snd) (alphaJointMixture α P) := by
  rw [InformationTheory.alphaJensenShannonDiv_def, alphaJointMixture_def]

/-- The $\alpha$-conditional convex combination kernel $\alpha \kappa(u) + (1 - \alpha) P_V$. -/
noncomputable def alphaCondMixture (α : ℝ) (κ : Kernel 𝒰 𝒱) (P_V : Measure 𝒱) : Kernel 𝒰 𝒱 where
  toFun u := ENNReal.ofReal α • κ u + ENNReal.ofReal (1 - α) • P_V
  measurable' := Measure.measurable_of_measurable_coe _ fun _ ht ↦ by
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact ((Kernel.measurable_coe κ ht).const_mul _).add measurable_const

/-- Evaluation of `alphaCondMixture` at a conditioning point $u \in \mathcal{U}$. -/
@[simp, grind =]
theorem alphaCondMixture_apply (α : ℝ) (κ : Kernel 𝒰 𝒱) (P_V : Measure 𝒱) (u : 𝒰) :
    alphaCondMixture α κ P_V u = ENNReal.ofReal α • κ u + ENNReal.ofReal (1 - α) • P_V := (rfl)

/-- Unapplied function representation of `alphaCondMixture`. -/
theorem alphaCondMixture_def (α : ℝ) (κ : Kernel 𝒰 𝒱) (P_V : Measure 𝒱) :
    (alphaCondMixture α κ P_V : 𝒰 → Measure 𝒱) =
      fun u ↦ ENNReal.ofReal α • κ u + ENNReal.ofReal (1 - α) • P_V := (rfl)

instance instIsFiniteKernelAlphaCondMixture (α : ℝ) (κ : Kernel 𝒰 𝒱) [IsFiniteKernel κ]
    (P_V : Measure 𝒱) [IsFiniteMeasure P_V] : IsFiniteKernel (alphaCondMixture α κ P_V) := by
  refine ⟨⟨ENNReal.ofReal α * κ.bound + ENNReal.ofReal (1 - α) * P_V Set.univ,
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top κ.bound_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P_V Set.univ)⟩, fun u ↦ ?_⟩⟩
  simp only [alphaCondMixture_apply, add_apply, smul_apply, smul_eq_mul]
  gcongr; exact Kernel.measure_le_bound κ u Set.univ

/-- For $\alpha \in [0, 1]$, Markov kernel $\kappa$, and probability measure $P_V$,
`alphaCondMixture α κ P_V` is a Markov kernel. -/
theorem isMarkovKernel_alphaCondMixture {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (κ : Kernel 𝒰 𝒱) [IsMarkovKernel κ] (P_V : Measure 𝒱) [IsProbabilityMeasure P_V] :
    IsMarkovKernel (alphaCondMixture α κ P_V) := ⟨fun u ↦ ⟨by
  rw [alphaCondMixture_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add hα₀ (sub_nonneg.2 hα₁), add_sub_cancel, ENNReal.ofReal_one]⟩⟩

/-- Composition-product identity for `alphaCondMixture`. -/
theorem compProd_alphaCondMixture (α : ℝ) (P_U : Measure 𝒰) [SFinite P_U]
    (κ : Kernel 𝒰 𝒱) [IsFiniteKernel κ] (P_V : Measure 𝒱) [IsFiniteMeasure P_V] :
    P_U ⊗ₘ alphaCondMixture α κ P_V =
      ENNReal.ofReal α • (P_U ⊗ₘ κ) + ENNReal.ofReal (1 - α) • (P_U.prod P_V) := by
  ext s hs
  rw [Measure.compProd_apply hs, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.compProd_apply hs, Measure.prod_apply hs]
  have h_eq : (fun u ↦ alphaCondMixture α κ P_V u (Prod.mk u ⁻¹' s)) =
      fun u ↦ ENNReal.ofReal α * κ u (Prod.mk u ⁻¹' s) +
        ENNReal.ofReal (1 - α) * P_V (Prod.mk u ⁻¹' s) := by ext u; simp [alphaCondMixture_apply]
  rw [h_eq, lintegral_add_left ((Kernel.measurable_kernel_prodMk_left hs).const_mul _),
    lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hs),
    lintegral_const_mul _ (measurable_measure_prodMk_left hs)]

/-- Fiberwise $\alpha$-Jensen–Shannon divergence expressed via `alphaCondMixture`. -/
theorem alphaJensenShannonDiv_eq_klDiv_alphaCondMixture (α : ℝ) (κ : Kernel 𝒰 𝒱)
    (P_V : Measure 𝒱) (u : 𝒰) :
    InformationTheory.alphaJensenShannonDiv α (κ u) P_V =
      ENNReal.ofReal α * InformationTheory.klDiv (κ u) (alphaCondMixture α κ P_V u) +
        ENNReal.ofReal (1 - α) * InformationTheory.klDiv P_V (alphaCondMixture α κ P_V u) := by
  rw [InformationTheory.alphaJensenShannonDiv_def, alphaCondMixture_apply]

/-- Sibson mutual information $I_\alpha^S(U; V)$ over first-marginal probability references. -/
noncomputable def sibsonJointInfo (α : ℝ≥0∞) (P : Measure (𝒰 × 𝒱)) : ℝ≥0∞ :=
  sInf ((fun Q : Measure 𝒰 ↦ InformationTheory.renyiDiv α P (Q.prod P.snd)) ''
    {Q : Measure 𝒰 | IsProbabilityMeasure Q})

/-- Definitional unfolding of `sibsonJointInfo`. -/
theorem sibsonJointInfo_def (α : ℝ≥0∞) (P : Measure (𝒰 × 𝒱)) :
    sibsonJointInfo α P =
      sInf ((fun Q : Measure 𝒰 ↦ InformationTheory.renyiDiv α P (Q.prod P.snd)) ''
        {Q : Measure 𝒰 | IsProbabilityMeasure Q}) := (rfl)

/-- Any probability measure $Q$ on $\mathcal{U}$ upper-bounds `sibsonJointInfo`. -/
theorem sibsonJointInfo_le_of_isProbabilityMeasure (α : ℝ≥0∞) (P : Measure (𝒰 × 𝒱))
    (Q : Measure 𝒰) [hQ : IsProbabilityMeasure Q] :
    sibsonJointInfo α P ≤ InformationTheory.renyiDiv α P (Q.prod P.snd) := sInf_le ⟨Q, hQ, rfl⟩

/-- Closed-form attainment of `sibsonJointInfo` at `InformationTheory.sibsonTiltedFst α P` for
$\alpha \in (0, 1)$ and non-vanishing partition function. -/
theorem sibsonJointInfo_eq_renyiDiv_sibsonTiltedFst (P : Measure (𝒰 × 𝒱)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hZ0 : InformationTheory.sibsonJointPartition α P ≠ 0) :
    sibsonJointInfo (ENNReal.ofReal α) P =
      InformationTheory.renyiDiv (ENNReal.ofReal α) P
        ((InformationTheory.sibsonTiltedFst α P).prod P.snd) := by
  refine le_antisymm ?_ ?_
  · have := InformationTheory.isProbabilityMeasure_sibsonTiltedFst P hα₀ hα₁ hZ0
    exact sibsonJointInfo_le_of_isProbabilityMeasure (ENNReal.ofReal α) P _
  · rw [sibsonJointInfo_def]; refine le_sInf ?_; rintro _ ⟨Q, hQ, rfl⟩
    have : IsProbabilityMeasure Q := hQ
    exact InformationTheory.renyiDiv_prod_ge_sibsonTiltedFst P hα₀ hα₁ Q

/-- Finiteness of `sibsonJointInfo` for $\alpha \in (0, 1)$ and non-zero partition function. -/
theorem sibsonJointInfo_ne_top (P : Measure (𝒰 × 𝒱)) [IsProbabilityMeasure P]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hZ0 : InformationTheory.sibsonJointPartition α P ≠ 0) :
    sibsonJointInfo (ENNReal.ofReal α) P ≠ ⊤ := by
  rw [sibsonJointInfo_eq_renyiDiv_sibsonTiltedFst P hα₀ hα₁ hZ0,
    InformationTheory.renyiDiv_eq_of_sibsonTiltedFst P hα₀ hα₁ hZ0]
  exact ENNReal.ofReal_ne_top

/-- Log-moment-generating functional $\Phi_\mu(W) = \log \int e^{W(u)}\,d\mu(u)$. -/
noncomputable def logMgfUnit (μ : Measure 𝒰) (W : 𝒰 → ℝ) : ℝ := Real.log (∫ u, Real.exp (W u) ∂μ)

/-- Definitional unfolding of `logMgfUnit`. -/
theorem logMgfUnit_def (μ : Measure 𝒰) (W : 𝒰 → ℝ) :
    logMgfUnit μ W = Real.log (∫ u, Real.exp (W u) ∂μ) := (rfl)

/-- Evaluation of `logMgfUnit` on a constant function under a probability measure. -/
@[simp]
theorem logMgfUnit_const (μ : Measure 𝒰) [IsProbabilityMeasure μ] (c : ℝ) :
    logMgfUnit μ (fun _ ↦ c) = c := by simp [logMgfUnit_def]

/-- Jensen lower bound $\int W\,d\mu \le \Phi_\mu(W)$ when $W$ and $e^W$ are $\mu$-integrable. -/
theorem integral_le_logMgfUnit {μ : Measure 𝒰} [IsProbabilityMeasure μ] {W : 𝒰 → ℝ}
    (hW : Integrable W μ) (hexp : Integrable (fun u ↦ Real.exp (W u)) μ) :
    ∫ u, W u ∂μ ≤ logMgfUnit μ W := by
  rw [logMgfUnit_def]
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hW hexp
  exact (Real.log_exp (∫ u, W u ∂μ)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hjensen)

section CondDistribHelpers

variable {Ω 𝒴 𝒳 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝓩] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}

/-- Almost-everywhere identification of the first marginal of $P_{Y,X \mid Z}$ with
$P_{Y \mid Z}$. -/
theorem fst_condDistrib_prod_ae_eq (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z) :
    (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ).fst =ᵐ[μ.map Z] condDistrib Y Z μ := by
  rw [Kernel.fst_eq]
  exact (condDistrib_comp hZ.aemeasurable (hY.prodMk hX).aemeasurable measurable_fst).symm

/-- Almost-everywhere identification of the second marginal of $P_{Y,X \mid Z}$ with
$P_{X \mid Z}$. -/
theorem snd_condDistrib_prod_ae_eq (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z) :
    (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ).snd =ᵐ[μ.map Z] condDistrib X Z μ := by
  rw [Kernel.snd_eq]
  exact (condDistrib_comp hZ.aemeasurable (hY.prodMk hX).aemeasurable measurable_snd).symm

/-- Chain-rule disintegration $P_{Y,X \mid Z} = P_{Y \mid Z} \otimes P_{X \mid Z, Y}$ a.e. -/
theorem condDistrib_prod_ae_eq_compProd (hY : Measurable Y) (hX : Measurable X)
    (hZ : Measurable Z) :
    condDistrib (fun ω ↦ (Y ω, X ω)) Z μ =ᵐ[μ.map Z]
      condDistrib Y Z μ ⊗ₖ condDistrib X (fun ω ↦ (Z ω, Y ω)) μ := by
  refine condDistrib_ae_eq_of_measure_eq_compProd hZ.aemeasurable (hY.prodMk hX).aemeasurable ?_
  rw [← Measure.compProd_assoc', compProd_map_condDistrib hZ.aemeasurable hY.aemeasurable,
    compProd_map_condDistrib (hZ.prodMk hY).aemeasurable hX.aemeasurable,
    Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hZ.prodMk hY).prodMk hX)]; rfl

end CondDistribHelpers

end DivergencesAndConditioning

/-! ### 3. Centered Sub-Gaussian and Conditional Sub-Gaussian API and Quadratic Discriminant -/

section SubGaussian

variable {Ω 𝒱 : Type*} [MeasurableSpace Ω] [m𝒱 : MeasurableSpace 𝒱]
  {U : Ω → ℝ} {V : Ω → 𝒱} {c : ℝ≥0} {μ : Measure Ω}

/-- A real random variable $U$ is centered $c$-sub-Gaussian under $\mu$ if $U - \int U\,d\mu$
has a $c$-sub-Gaussian moment-generating function with respect to $\mu$. -/
def IsCenteredSubgaussian (U : Ω → ℝ) (c : ℝ≥0) (μ : Measure Ω) : Prop :=
  ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ U ω - ∫ ω', U ω' ∂μ) c μ

/-- Characterization of `IsCenteredSubgaussian` via `ProbabilityTheory.HasSubgaussianMGF`. -/
@[simp, grind =]
theorem isCenteredSubgaussian_iff :
    IsCenteredSubgaussian U c μ ↔
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ U ω - ∫ ω', U ω' ∂μ) c μ := (Iff.rfl)

/-- Under a finite measure, any centered sub-Gaussian random variable is integrable. -/
theorem IsCenteredSubgaussian.integrable [IsFiniteMeasure μ] (h : IsCenteredSubgaussian U c μ) :
    Integrable U μ :=
  ((ProbabilityTheory.HasSubgaussianMGF.integrable h).add
    (integrable_const (∫ ω', U ω' ∂μ))).congr
    (Filter.Eventually.of_forall fun ω ↦ sub_add_cancel (U ω) _)

/-- Exponential integrability $\int e^{t U} \, d\mu < \infty$ for all $t \in \mathbb{R}$. -/
theorem IsCenteredSubgaussian.integrable_exp_mul (h : IsCenteredSubgaussian U c μ) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * U ω)) μ := by
  refine ((ProbabilityTheory.HasSubgaussianMGF.integrable_exp_mul h t).mul_const
    (Real.exp (t * ∫ ω', U ω' ∂μ))).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [← Real.exp_add]; ring_nf

/-- Centered CGF bound $\log \int e^{t(U - \mathbb{E}[U])}\,d\mu \le c t^2 / 2$. -/
theorem IsCenteredSubgaussian.log_integral_exp_sub_le (h : IsCenteredSubgaussian U c μ) (t : ℝ) :
    Real.log (∫ ω, Real.exp (t * (U ω - ∫ ω', U ω' ∂μ)) ∂μ) ≤ c * t ^ 2 / 2 :=
  ProbabilityTheory.HasSubgaussianMGF.cgf_le h t

/-- Uncentered log-MGF bound $\log \int e^{t U}\,d\mu \le t \int U\,d\mu + c t^2 / 2$. -/
theorem IsCenteredSubgaussian.log_integral_exp_le (h : IsCenteredSubgaussian U c μ) (t : ℝ) :
    Real.log (∫ ω, Real.exp (t * U ω) ∂μ) ≤ t * ∫ ω, U ω ∂μ + c * t ^ 2 / 2 := by
  by_cases hμ : μ = 0
  · subst hμ; simp only [integral_zero_measure, Real.log_zero, mul_zero, zero_add]; positivity
  · have h_rewrite : (fun ω ↦ Real.exp (t * U ω)) =
        fun ω ↦ Real.exp (t * (U ω - ∫ ω', U ω' ∂μ)) * Real.exp (t * ∫ ω', U ω' ∂μ) := by
      ext ω; rw [← Real.exp_add]; ring_nf
    have hpos : 0 < ∫ ω, Real.exp (t * (U ω - ∫ ω', U ω' ∂μ)) ∂μ :=
      ProbabilityTheory.mgf_pos' hμ (ProbabilityTheory.HasSubgaussianMGF.integrable_exp_mul h t)
    rw [h_rewrite, integral_mul_const, Real.log_mul hpos.ne' (Real.exp_ne_zero _), Real.log_exp]
    linarith [h.log_integral_exp_sub_le t]

/-- Equivalence of `IsCenteredSubgaussian` under a probability measure with exponential
integrability and the centered log-MGF quadratic bound. -/
theorem isCenteredSubgaussian_iff_log_mgf [IsProbabilityMeasure μ] :
    IsCenteredSubgaussian U c μ ↔
      (∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * U ω)) μ) ∧
        ∀ t : ℝ, Real.log (∫ ω, Real.exp (t * (U ω - ∫ ω', U ω' ∂μ)) ∂μ) ≤ c * t ^ 2 / 2 := by
  refine ⟨fun h ↦ ⟨h.integrable_exp_mul, h.log_integral_exp_sub_le⟩, fun ⟨hint, hlog⟩ ↦ ?_⟩
  have hint_sub : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * (U ω - ∫ ω', U ω' ∂μ))) μ := fun t ↦
    ((hint t).mul_const (Real.exp (-t * ∫ ω', U ω' ∂μ))).congr
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [← Real.exp_add]; ring_nf)
  exact ⟨hint_sub, fun t ↦
    (Real.log_le_iff_le_exp (ProbabilityTheory.mgf_pos (hint_sub t))).mp (hlog t)⟩

/-- Hoeffding sub-Gaussian lemma: a random variable taking values a.e. in $[0, M]$ ($M \ge 0$)
under a probability measure is centered $(M^2 / 4)$-sub-Gaussian. -/
theorem isCenteredSubgaussian_of_mem_Icc [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M)
    (hU : AEMeasurable U μ) (hmem : ∀ᵐ ω ∂μ, U ω ∈ Set.Icc 0 M) :
    IsCenteredSubgaussian U ⟨M ^ 2 / 4, by positivity⟩ μ := by
  have hc : ((‖M - 0‖₊ / 2) ^ 2 : ℝ≥0) = ⟨M ^ 2 / 4, by positivity⟩ := by
    ext
    change (((‖M - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = M ^ 2 / 4
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, sub_zero,
      Real.norm_eq_abs, abs_of_nonneg hM]
    ring
  exact isCenteredSubgaussian_iff.mpr
    (hc ▸ ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hU hmem)

section CondSubGaussian

variable [StandardBorelSpace Ω]

/-- Conditional centered $c$-sub-Gaussianity of $U$ given a measurable random variable $V$. -/
def IsCondCenteredSubgaussian (U : Ω → ℝ) (V : Ω → 𝒱) (hV : Measurable V) (c : ℝ≥0)
    (μ : Measure Ω) [IsFiniteMeasure μ] : Prop :=
  ProbabilityTheory.HasCondSubgaussianMGF (m𝒱.comap V) hV.comap_le
    (fun ω ↦ U ω - (μ[U | m𝒱.comap V]) ω) c μ

variable [IsFiniteMeasure μ]

/-- Characterization of `IsCondCenteredSubgaussian` via `HasCondSubgaussianMGF`. -/
@[simp, grind =]
theorem isCondCenteredSubgaussian_iff {hV : Measurable V} :
    IsCondCenteredSubgaussian U V hV c μ ↔
      ProbabilityTheory.HasCondSubgaussianMGF (m𝒱.comap V) hV.comap_le
        (fun ω ↦ U ω - (μ[U | m𝒱.comap V]) ω) c μ := (Iff.rfl)

/-- Exponential integrability of $U - \mathbb{E}[U \mid V]$ for conditionally sub-Gaussian $U$. -/
theorem IsCondCenteredSubgaussian.integrable_exp_mul {hV : Measurable V}
    (h : IsCondCenteredSubgaussian U V hV c μ) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * (U ω - (μ[U | m𝒱.comap V]) ω))) μ :=
  ProbabilityTheory.HasCondSubgaussianMGF.integrable_exp_mul h t

/-- Almost-sure conditional MGF bound $\mathbb{E}[e^{t(U - \mathbb{E}[U \mid V])} \mid V] \le
e^{c t^2 / 2}$. -/
theorem IsCondCenteredSubgaussian.ae_condExp_le {hV : Measurable V}
    (h : IsCondCenteredSubgaussian U V hV c μ) (t : ℝ) :
    ∀ᵐ ω' ∂μ, (μ[fun ω ↦ Real.exp (t * (U ω - (μ[U | m𝒱.comap V]) ω)) | m𝒱.comap V]) ω' ≤
      Real.exp (c * t ^ 2 / 2) :=
  ProbabilityTheory.HasCondSubgaussianMGF.ae_condExp_le h t

/-- Almost-sure logarithmic conditional MGF bound
$\log \mathbb{E}[e^{t(U - \mathbb{E}[U \mid V])} \mid V] \le c t^2 / 2$. -/
theorem IsCondCenteredSubgaussian.ae_log_condExp_le {hV : Measurable V}
    (h : IsCondCenteredSubgaussian U V hV c μ) (t : ℝ) :
    ∀ᵐ ω' ∂μ,
      Real.log ((μ[fun ω ↦ Real.exp (t * (U ω - (μ[U | m𝒱.comap V]) ω)) | m𝒱.comap V]) ω') ≤
        c * t ^ 2 / 2 := by
  have hnonneg : ∀ᵐ ω' ∂μ,
      0 ≤ (μ[fun ω ↦ Real.exp (t * (U ω - (μ[U | m𝒱.comap V]) ω)) | m𝒱.comap V]) ω' :=
    condExp_nonneg (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  filter_upwards [hnonneg, h.ae_condExp_le t] with ω' h0 hle
  rcases h0.eq_or_lt with hzero | hpos
  · rw [← hzero, Real.log_zero]; positivity
  · exact (Real.log_le_log hpos hle).trans_eq (Real.log_exp _)

end CondSubGaussian

/-- Non-positive discriminant bound $b^2 \le 4ac$ for $a t^2 + b t + c \ge 0$ ($\forall t$) with
$a \ge 0$. -/
theorem sq_le_four_mul_of_forall_quad_nonneg {a b c : ℝ} (ha : 0 ≤ a)
    (hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + b * t + c) : b ^ 2 ≤ 4 * a * c := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb : b = 0 := by
      by_contra hb; have hspec := hquad (-(c + 1) / b)
      have : 0 * (-(c + 1) / b) ^ 2 + b * (-(c + 1) / b) + c = -1 := by field_simp [hb]; ring
      linarith
    simp [hb]
  · have hspec := hquad (-b / (2 * a))
    have : a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c = c - b ^ 2 / (4 * a) := by
      field_simp [ha_pos.ne']; ring
    rw [this, sub_nonneg, div_le_iff₀ (by positivity)] at hspec; linarith

/-- Non-positive discriminant bound $|b| \le \sqrt{4ac}$ for $a t^2 + b t + c \ge 0$ ($\forall t$)
with $a \ge 0$. -/
theorem abs_le_sqrt_of_forall_quad_nonneg {a b c : ℝ} (ha : 0 ≤ a)
    (hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + b * t + c) : |b| ≤ √(4 * a * c) :=
  Real.sqrt_sq_eq_abs b ▸ Real.sqrt_le_sqrt (sq_le_four_mul_of_forall_quad_nonneg ha hquad)

end SubGaussian

end Papers.arxiv_2505_24117
