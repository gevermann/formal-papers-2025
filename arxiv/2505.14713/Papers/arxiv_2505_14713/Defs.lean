module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionissios T. Hristopulos, Anastassia
   Baxevani, Giorgio Kaniadakis, "Stochastic Processes with Modified Lognormal Distribution
   Featuring Flexible Upper Tail", arXiv:2505.14713 (v1), https://arxiv.org/abs/2505.14713.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.KaniadakisDeformation
public import PaperLib.Statistics.GaussianProcess.Calibration
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic

/-!
# Core Definitions for the κ-Lognormal Distribution and Stochastic Processes

This module establishes the shared definitions, measures, densities, distribution functions, and
stochastic process predicates for the κ-lognormal family from `arXiv:2505.14713v1` (Sections 2–5).

## Main declarations

* `Papers.arxiv_2505_14713.IsLognormalProcess`: stationary lognormal stochastic process
  `X(s; ω) = exp (Y(s; ω))` with latent Gaussian mean `μ` and covariance `C_Y`.
* `Papers.arxiv_2505_14713.kappaLogNormalMeasure`,
  `Papers.arxiv_2505_14713.IsKappaLogNormalRV`: pushforward law `(gaussianReal μ v).map
  (Real.kappaExp κ)` and random-variable law predicate, plus `IsProbabilityMeasure`, positivity,
  `κ = 0` specialization to `TauCeti.Probability.logNormalMeasure`, and `Real.kappaLog` inversion.
* `Papers.arxiv_2505_14713.kappaLogNormalPDFReal`,
  `Papers.arxiv_2505_14713.kappaLogNormalPDF`: real- and `ℝ≥0∞`-valued marginal PDF (Eq. 22).
* `Papers.arxiv_2505_14713.kappaLogNormalMedian`,
  `Papers.arxiv_2505_14713.kappaLogNormalCDFReal`,
  `Papers.arxiv_2505_14713.kappaLogNormalQuantile`,
  `Papers.arxiv_2505_14713.kappaLogNormalHazardFormula`: marginal median (Eq. 23), CDF (Eq. 24),
  quantile function (Eq. 25), and hazard-rate formula (Eq. 39).
* `Papers.arxiv_2505_14713.kappaLogNormalMoment`: order-`ℓ` integer moment `∫ x, x ^ ℓ ∂μ`.
* `Papers.arxiv_2505_14713.IsKappaLogNormalProcess`: κ-lognormal stochastic process
  `X(s; ω) = Real.kappaExp κ (Y(s; ω))` for a latent Gaussian process `Y`.
* `Papers.arxiv_2505_14713.kappaLogNormalJointPDFReal`,
  `Papers.arxiv_2505_14713.kappaLogNormalJointPDF`: multivariate joint density (Eq. 45).
* `Papers.arxiv_2505_14713.kappaLogNormalMarginalNLL`: marginal negative log-likelihood (Eq. 51).

## Source correspondence

* `Main_and_Supplement_IEEE_arxiv.tex` (`arXiv:2505.14713v1`):
  * `\label{defi:lognormal-stochastic-process}`: `IsLognormalProcess`.
  * `\label{defi:kln-rv}`:
    `kappaLogNormalMeasure`, `IsKappaLogNormalRV`.
  * `\label{eq:klogn-pdf}`: `kappaLogNormalPDFReal`, `kappaLogNormalPDF`.
  * `\label{eq:klogn-median}`, `\label{eq:qf-kappaln}`:
    `kappaLogNormalMedian`, `kappaLogNormalCDFReal`, `kappaLogNormalQuantile`.
  * `\label{eq:moments-integral}` / `\label{eq:kpl-moment-ell}`: `kappaLogNormalMoment`.
  * `\label{eq:logkn-hazard}`: `kappaLogNormalHazardFormula`.
  * `\label{defi:kln-ssp}`, `\label{eq:klogn-pdf-joint}`: `IsKappaLogNormalProcess`,
    `kappaLogNormalJointPDFReal`, `kappaLogNormalJointPDF`.
  * `\label{eq:klogn-nll}`: `kappaLogNormalMarginalNLL`.

## Formalization notes

None for the definitions in this file.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_14713

/-! ### 1. Lognormal stochastic process (Definition 1) -/

/-- A real-valued stochastic process `X : D → Ω → ℝ` is a stationary lognormal stochastic
process with latent Gaussian mean `μ`, latent standard deviation `σ`, and covariance kernel
`C_Y : D → D → ℝ` if there is a latent mean-covariance Gaussian process `Y` with constant mean
`μ`, covariance `C_Y`, diagonal `C_Y s s = σ ^ 2`, and `X s ω = Real.exp (Y s ω)`. -/
def IsLognormalProcess {Ω D : Type*} [MeasurableSpace Ω] (X : D → Ω → ℝ) (P : Measure Ω)
    (μ σ : ℝ) (C_Y : D → D → ℝ) : Prop :=
  ∃ Y : D → Ω → ℝ,
    IsMeanCovGaussianProcess Y (fun _ ↦ μ) C_Y P ∧ (∀ s, C_Y s s = σ ^ 2) ∧
      ∀ s ω, X s ω = Real.exp (Y s ω)

/-- Definitional unfolding of `IsLognormalProcess`. -/
theorem isLognormalProcess_def {Ω D : Type*} [MeasurableSpace Ω] (X : D → Ω → ℝ)
    (P : Measure Ω) (μ σ : ℝ) (C_Y : D → D → ℝ) :
    IsLognormalProcess X P μ σ C_Y =
      (∃ Y : D → Ω → ℝ,
        IsMeanCovGaussianProcess Y (fun _ ↦ μ) C_Y P ∧ (∀ s, C_Y s s = σ ^ 2) ∧
          ∀ s ω, X s ω = Real.exp (Y s ω)) := by
  rfl

/-- Characterization of `IsLognormalProcess` in terms of `Real.log ∘ X`. -/
theorem isLognormalProcess_iff_log {Ω D : Type*} [MeasurableSpace Ω] (X : D → Ω → ℝ)
    (P : Measure Ω) (μ σ : ℝ) (C_Y : D → D → ℝ) :
    IsLognormalProcess X P μ σ C_Y ↔
      (∀ s ω, 0 < X s ω) ∧
        IsMeanCovGaussianProcess (fun s ω ↦ Real.log (X s ω)) (fun _ ↦ μ) C_Y P ∧
          (∀ s, C_Y s s = σ ^ 2) := by
  constructor
  · rintro ⟨Y, hY, hdiag, hX⟩
    have hpos : ∀ s ω, 0 < X s ω := fun s ω ↦ by rw [hX]; exact Real.exp_pos _
    have hlog : (fun s ω ↦ Real.log (X s ω)) = Y := by
      ext s ω
      rw [hX, Real.log_exp]
    exact ⟨hpos, hlog ▸ hY, hdiag⟩
  · rintro ⟨hpos, hlog, hdiag⟩
    refine ⟨fun s ω ↦ Real.log (X s ω), hlog, hdiag, fun s ω ↦ ?_⟩
    exact (Real.exp_log (hpos s ω)).symm

/-! ### 2. The κ-lognormal law and random variable (Definition 2) -/

/-- The κ-lognormal probability measure on `ℝ` with parameters `(μ, v, κ)`, defined as the
pushforward of `gaussianReal μ v` under `Real.kappaExp κ`. -/
def kappaLogNormalMeasure (μ : ℝ) (v : ℝ≥0) (κ : ℝ) : Measure ℝ :=
  (gaussianReal μ v).map (Real.kappaExp κ)

/-- Definitional unfolding of `kappaLogNormalMeasure`. -/
theorem kappaLogNormalMeasure_def (μ : ℝ) (v : ℝ≥0) (κ : ℝ) :
    kappaLogNormalMeasure μ v κ = (gaussianReal μ v).map (Real.kappaExp κ) := by
  rfl

/-- `kappaLogNormalMeasure` is a probability measure for all `(μ, v, κ)`. -/
scoped instance instIsProbabilityMeasureKappaLogNormalMeasure (μ : ℝ) (v : ℝ≥0) (κ : ℝ) :
    IsProbabilityMeasure (kappaLogNormalMeasure μ v κ) := by
  rw [kappaLogNormalMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (Real.measurable_kappaExp κ).aemeasurable).mpr
    inferInstance

/-- At `κ = 0`, `kappaLogNormalMeasure` coincides with `TauCeti.Probability.logNormalMeasure`. -/
@[simp, grind =]
theorem kappaLogNormalMeasure_zero (μ : ℝ) (v : ℝ≥0) :
    kappaLogNormalMeasure μ v 0 = TauCeti.Probability.logNormalMeasure μ v := by
  rw [kappaLogNormalMeasure_def, TauCeti.Probability.logNormalMeasure_map_exp]
  congr 1
  ext y
  exact Real.kappaExp_zero_left y

/-- At `v = 0`, `kappaLogNormalMeasure` reduces to the Dirac mass at `Real.kappaExp κ μ`. -/
@[simp, grind =]
theorem kappaLogNormalMeasure_zero_var (μ κ : ℝ) :
    kappaLogNormalMeasure μ 0 κ = Measure.dirac (Real.kappaExp κ μ) := by
  rw [kappaLogNormalMeasure_def, gaussianReal_zero_var,
    Measure.map_dirac' (Real.measurable_kappaExp κ)]

/-- `kappaLogNormalMeasure` is invariant under negation of the deformation parameter `κ`. -/
theorem kappaLogNormalMeasure_neg_param (μ : ℝ) (v : ℝ≥0) (κ : ℝ) :
    kappaLogNormalMeasure μ v (-κ) = kappaLogNormalMeasure μ v κ := by
  rw [kappaLogNormalMeasure_def, kappaLogNormalMeasure_def]
  congr 1
  ext y
  exact Real.kappaExp_neg_param κ y

/-- `kappaLogNormalMeasure` assigns zero mass to `(-∞, 0]`. -/
@[simp]
theorem kappaLogNormalMeasure_Iic_zero (μ : ℝ) (v : ℝ≥0) (κ : ℝ) :
    kappaLogNormalMeasure μ v κ (Set.Iic 0) = 0 := by
  have hpre : Real.kappaExp κ ⁻¹' Set.Iic (0 : ℝ) = ∅ := by
    ext y
    simp [(Real.kappaExp_pos κ y).not_ge]
  rw [kappaLogNormalMeasure_def,
    Measure.map_apply (Real.measurable_kappaExp κ) measurableSet_Iic, hpre, measure_empty]

/-- Under `kappaLogNormalMeasure`, a variable is almost surely strictly positive. -/
theorem ae_pos_kappaLogNormalMeasure (μ : ℝ) (v : ℝ≥0) (κ : ℝ) :
    ∀ᵐ x ∂kappaLogNormalMeasure μ v κ, 0 < x := by
  rw [ae_iff]
  simpa only [not_lt, ← Set.Iic_def] using kappaLogNormalMeasure_Iic_zero μ v κ

/-- Pushing `kappaLogNormalMeasure` forward by `Real.kappaLog κ` recovers `gaussianReal μ v`. -/
@[simp]
theorem map_kappaLog_kappaLogNormalMeasure (μ : ℝ) (v : ℝ≥0) (κ : ℝ) :
    (kappaLogNormalMeasure μ v κ).map (Real.kappaLog κ) = gaussianReal μ v := by
  rw [kappaLogNormalMeasure_def,
    Measure.map_map (Real.measurable_kappaLog κ) (Real.measurable_kappaExp κ)]
  have hcomp : Real.kappaLog κ ∘ Real.kappaExp κ = id := by
    ext y
    exact Real.kappaLog_kappaExp κ y
  rw [hcomp, Measure.map_id]

/-- A real random variable `X : Ω → ℝ` on `(Ω, P)` follows the κ-lognormal distribution
`κLN(μ, v, κ)` if it has law `kappaLogNormalMeasure μ v κ`. -/
def IsKappaLogNormalRV {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (μ : ℝ) (v : ℝ≥0) (κ : ℝ) : Prop :=
  HasLaw X (kappaLogNormalMeasure μ v κ) P

/-- Definitional unfolding of `IsKappaLogNormalRV`. -/
theorem isKappaLogNormalRV_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (μ : ℝ) (v : ℝ≥0) (κ : ℝ) :
    IsKappaLogNormalRV X P μ v κ = HasLaw X (kappaLogNormalMeasure μ v κ) P := by
  rfl

/-- Characterization of `IsKappaLogNormalRV` via `HasLaw`. -/
@[simp, grind =]
theorem isKappaLogNormalRV_iff {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (μ : ℝ) (v : ℝ≥0) (κ : ℝ) :
    IsKappaLogNormalRV X P μ v κ ↔ HasLaw X (kappaLogNormalMeasure μ v κ) P := by
  rfl

/-- If `Y ~ N(μ, v)` under `P` and `X = Real.kappaExp κ ∘ Y`, then `X ~ κLN(μ, v, κ)`. -/
theorem isKappaLogNormalRV_comp_kappaExp {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ}
    {P : Measure Ω} {μ : ℝ} {v : ℝ≥0} (hY : HasLaw Y (gaussianReal μ v) P) (κ : ℝ) :
    IsKappaLogNormalRV (fun ω ↦ Real.kappaExp κ (Y ω)) P μ v κ := by
  refine ⟨(Real.measurable_kappaExp κ).comp_aemeasurable hY.aemeasurable, ?_⟩
  change P.map (Real.kappaExp κ ∘ Y) = kappaLogNormalMeasure μ v κ
  rw [← AEMeasurable.map_map_of_aemeasurable (Real.measurable_kappaExp κ).aemeasurable
    hY.aemeasurable, hY.map_eq, kappaLogNormalMeasure_def]

/-- If `X ~ κLN(μ, v, κ)` under `P`, then `Real.kappaLog κ ∘ X ~ N(μ, v)` under `P`. -/
theorem hasLaw_kappaLog_of_isKappaLogNormalRV {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} {μ : ℝ} {v : ℝ≥0} {κ : ℝ} (hX : IsKappaLogNormalRV X P μ v κ) :
    HasLaw (fun ω ↦ Real.kappaLog κ (X ω)) (gaussianReal μ v) P := by
  refine ⟨(Real.measurable_kappaLog κ).comp_aemeasurable hX.aemeasurable, ?_⟩
  change P.map (Real.kappaLog κ ∘ X) = gaussianReal μ v
  rw [← AEMeasurable.map_map_of_aemeasurable (Real.measurable_kappaLog κ).aemeasurable
    hX.aemeasurable, hX.map_eq, map_kappaLog_kappaLogNormalMeasure]

/-- Any κ-lognormal random variable is almost surely positive. -/
theorem ae_pos_of_isKappaLogNormalRV {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} {μ : ℝ} {v : ℝ≥0} {κ : ℝ} (hX : IsKappaLogNormalRV X P μ v κ) :
    ∀ᵐ ω ∂P, 0 < X ω := by
  have h := ae_pos_kappaLogNormalMeasure μ v κ
  rw [← hX.map_eq] at h
  exact ae_of_ae_map hX.aemeasurable h

/-- Equivalence between `X ~ κLN(μ, v, κ)` and `Real.kappaLog κ ∘ X ~ N(μ, v)` plus a.s.
positivity (together with measurability of `X`). -/
theorem isKappaLogNormalRV_iff_hasLaw_kappaLog {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} (hXm : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω)
    (μ : ℝ) (v : ℝ≥0) (κ : ℝ) :
    IsKappaLogNormalRV X P μ v κ ↔
      HasLaw (fun ω ↦ Real.kappaLog κ (X ω)) (gaussianReal μ v) P := by
  constructor
  · exact hasLaw_kappaLog_of_isKappaLogNormalRV
  · intro hY
    have hcomp : (fun ω ↦ Real.kappaExp κ (Real.kappaLog κ (X ω))) =ᵐ[P] X := by
      filter_upwards [hpos] with ω hω
      exact Real.kappaExp_kappaLog κ hω
    refine ⟨hXm, ?_⟩
    rw [← Measure.map_congr hcomp]
    have hcomp' : P.map (Real.kappaExp κ ∘ fun ω ↦ Real.kappaLog κ (X ω)) =
        (P.map (fun ω ↦ Real.kappaLog κ (X ω))).map (Real.kappaExp κ) :=
      (AEMeasurable.map_map_of_aemeasurable (Real.measurable_kappaExp κ).aemeasurable
        hY.aemeasurable).symm
    change P.map (Real.kappaExp κ ∘ fun ω ↦ Real.kappaLog κ (X ω)) = kappaLogNormalMeasure μ v κ
    rw [hcomp', hY.map_eq, kappaLogNormalMeasure_def]

/-! ### 3. Marginal PDF, median, CDF, quantile function, moments, and hazard rate -/

/-- Real-valued probability density function of the κ-lognormal distribution (Eq. 22), vanishing
for `x ≤ 0`. -/
def kappaLogNormalPDFReal (μ σ κ x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else (1 / (2 * √(2 * Real.pi) * σ)) *
    Real.exp (-((Real.kappaLog κ x - μ) ^ 2) / (2 * σ ^ 2)) *
      (x ^ (κ - 1) + x ^ (-κ - 1))

/-- Definitional unfolding of `kappaLogNormalPDFReal`. -/
theorem kappaLogNormalPDFReal_def (μ σ κ x : ℝ) :
    kappaLogNormalPDFReal μ σ κ x =
      if x ≤ 0 then 0
      else (1 / (2 * √(2 * Real.pi) * σ)) *
        Real.exp (-((Real.kappaLog κ x - μ) ^ 2) / (2 * σ ^ 2)) *
          (x ^ (κ - 1) + x ^ (-κ - 1)) := by
  rfl

/-- `kappaLogNormalPDFReal` vanishes on `(-∞, 0]`. -/
@[simp, grind =]
theorem kappaLogNormalPDFReal_of_nonpos (μ σ κ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    kappaLogNormalPDFReal μ σ κ x = 0 := by
  rw [kappaLogNormalPDFReal_def, ite_eq_left_iff.mpr]
  intro hnot
  exact absurd hx hnot

/-- Formula for `kappaLogNormalPDFReal` on `(0, ∞)`. -/
theorem kappaLogNormalPDFReal_of_pos (μ σ κ : ℝ) {x : ℝ} (hx : 0 < x) :
    kappaLogNormalPDFReal μ σ κ x =
      (1 / (2 * √(2 * Real.pi) * σ)) *
        Real.exp (-((Real.kappaLog κ x - μ) ^ 2) / (2 * σ ^ 2)) *
          (x ^ (κ - 1) + x ^ (-κ - 1)) := by
  rw [kappaLogNormalPDFReal_def, ite_eq_right_iff.mpr]
  intro hle
  exact absurd hx (not_lt.mpr hle)

/-- `ℝ≥0∞`-valued probability density function of the κ-lognormal distribution. -/
def kappaLogNormalPDF (μ σ κ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (kappaLogNormalPDFReal μ σ κ x)

/-- Definitional unfolding of `kappaLogNormalPDF`. -/
theorem kappaLogNormalPDF_def (μ σ κ x : ℝ) :
    kappaLogNormalPDF μ σ κ x = ENNReal.ofReal (kappaLogNormalPDFReal μ σ κ x) := by
  rfl

/-- `kappaLogNormalPDF` vanishes on `(-∞, 0]`. -/
@[simp, grind =]
theorem kappaLogNormalPDF_of_nonpos (μ σ κ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    kappaLogNormalPDF μ σ κ x = 0 := by
  rw [kappaLogNormalPDF_def, kappaLogNormalPDFReal_of_nonpos μ σ κ hx, ENNReal.ofReal_zero]

/-- Median `μ_{0.5} = exp_κ(μ)` of the κ-lognormal distribution (Eq. 23). -/
def kappaLogNormalMedian (μ κ : ℝ) : ℝ :=
  Real.kappaExp κ μ

/-- Definitional unfolding of `kappaLogNormalMedian`. -/
theorem kappaLogNormalMedian_def (μ κ : ℝ) :
    kappaLogNormalMedian μ κ = Real.kappaExp κ μ := by
  rfl

/-- Closed-form cumulative distribution function of the κ-lognormal distribution (Eq. 24),
vanishing for `x ≤ 0`. -/
def kappaLogNormalCDFReal (μ σ κ x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else (1 + TauCeti.Real.erf ((Real.kappaLog κ x - μ) / (σ * √2))) / 2

/-- Definitional unfolding of `kappaLogNormalCDFReal`. -/
theorem kappaLogNormalCDFReal_def (μ σ κ x : ℝ) :
    kappaLogNormalCDFReal μ σ κ x =
      if x ≤ 0 then 0 else (1 + TauCeti.Real.erf ((Real.kappaLog κ x - μ) / (σ * √2))) / 2 := by
  rfl

/-- `kappaLogNormalCDFReal` vanishes on `(-∞, 0]`. -/
@[simp, grind =]
theorem kappaLogNormalCDFReal_of_nonpos (μ σ κ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    kappaLogNormalCDFReal μ σ κ x = 0 := by
  rw [kappaLogNormalCDFReal_def, ite_eq_left_iff.mpr]
  intro hnot
  exact absurd hx hnot

/-- Formula for `kappaLogNormalCDFReal` on `(0, ∞)`. -/
theorem kappaLogNormalCDFReal_of_pos (μ σ κ : ℝ) {x : ℝ} (hx : 0 < x) :
    kappaLogNormalCDFReal μ σ κ x =
      (1 + TauCeti.Real.erf ((Real.kappaLog κ x - μ) / (σ * √2))) / 2 := by
  rw [kappaLogNormalCDFReal_def, ite_eq_right_iff.mpr]
  intro hle
  exact absurd hx (not_lt.mpr hle)

/-- Quantile function of the κ-lognormal distribution (Eq. 25):
`Q_X(p) = exp_κ(μ + √(2 σ^2) erf⁻¹(2p - 1))`. -/
def kappaLogNormalQuantile (μ σ κ p : ℝ) : ℝ :=
  Real.kappaExp κ (μ + √(2 * σ ^ 2) * Real.erfInv (2 * p - 1))

/-- Definitional unfolding of `kappaLogNormalQuantile`. -/
theorem kappaLogNormalQuantile_def (μ σ κ p : ℝ) :
    kappaLogNormalQuantile μ σ κ p =
      Real.kappaExp κ (μ + √(2 * σ ^ 2) * Real.erfInv (2 * p - 1)) := by
  rfl

/-- At `p = 2⁻¹`, `kappaLogNormalQuantile` equals the median `Real.kappaExp κ μ`. -/
@[simp, grind =]
theorem kappaLogNormalQuantile_inv_two (μ σ κ : ℝ) :
    kappaLogNormalQuantile μ σ κ 2⁻¹ = kappaLogNormalMedian μ κ := by
  rw [kappaLogNormalQuantile_def, kappaLogNormalMedian_def]
  norm_num [Real.erfInv_zero]

/-- At `p = 1/2`, `kappaLogNormalQuantile` equals the median `Real.kappaExp κ μ`. -/
theorem kappaLogNormalQuantile_half (μ σ κ : ℝ) :
    kappaLogNormalQuantile μ σ κ (1 / 2) = kappaLogNormalMedian μ κ := by
  simpa only [one_div] using kappaLogNormalQuantile_inv_two μ σ κ

/-- Explicit hazard-rate formula of the κ-lognormal distribution for `x > 0` (Eq. 39). -/
def kappaLogNormalHazardFormula (μ σ κ x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else
    gaussianPDFReal 0 1 ((Real.kappaLog κ x - μ) / σ) * (x ^ (κ - 1) + x ^ (-κ - 1)) /
      (2 * σ * (1 - cdf (gaussianReal 0 1) ((Real.kappaLog κ x - μ) / σ)))

/-- Definitional unfolding of `kappaLogNormalHazardFormula`. -/
theorem kappaLogNormalHazardFormula_def (μ σ κ x : ℝ) :
    kappaLogNormalHazardFormula μ σ κ x =
      if x ≤ 0 then 0
      else
        gaussianPDFReal 0 1 ((Real.kappaLog κ x - μ) / σ) * (x ^ (κ - 1) + x ^ (-κ - 1)) /
          (2 * σ * (1 - cdf (gaussianReal 0 1) ((Real.kappaLog κ x - μ) / σ))) := by
  rfl

/-- `kappaLogNormalHazardFormula` vanishes on `(-∞, 0]`. -/
@[simp, grind =]
theorem kappaLogNormalHazardFormula_of_nonpos (μ σ κ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    kappaLogNormalHazardFormula μ σ κ x = 0 := by
  rw [kappaLogNormalHazardFormula_def, ite_eq_left_iff.mpr]
  intro hnot
  exact absurd hx hnot

/-- Formula for `kappaLogNormalHazardFormula` on `(0, ∞)`. -/
theorem kappaLogNormalHazardFormula_of_pos (μ σ κ : ℝ) {x : ℝ} (hx : 0 < x) :
    kappaLogNormalHazardFormula μ σ κ x =
      gaussianPDFReal 0 1 ((Real.kappaLog κ x - μ) / σ) * (x ^ (κ - 1) + x ^ (-κ - 1)) /
        (2 * σ * (1 - cdf (gaussianReal 0 1) ((Real.kappaLog κ x - μ) / σ))) := by
  rw [kappaLogNormalHazardFormula_def, ite_eq_right_iff.mpr]
  intro hle
  exact absurd hx (not_lt.mpr hle)

/-- Statistical moment of integer order `ℓ` of the κ-lognormal distribution:
`m_{X; ℓ}(κ; μ, σ) = E[X^ℓ]`. -/
def kappaLogNormalMoment (ℓ : ℕ) (κ μ σ : ℝ) : ℝ :=
  ∫ x, x ^ ℓ ∂kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ

/-- Definitional unfolding of `kappaLogNormalMoment`. -/
theorem kappaLogNormalMoment_def (ℓ : ℕ) (κ μ σ : ℝ) :
    kappaLogNormalMoment ℓ κ μ σ =
      ∫ x, x ^ ℓ ∂kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ := by
  rfl

/-! ### 4. κ-Lognormal stochastic processes and joint density (Section 4) -/

/-- A stochastic process `X : D → Ω → ℝ` is a κ-lognormal stochastic process with latent mean
`m : D → ℝ`, latent covariance kernel `C_Y : D → D → ℝ`, and deformation parameter `κ` if there
exists a latent mean-covariance Gaussian process `Y` such that `X s ω = Real.kappaExp κ (Y s ω)`
(Definition 3). -/
def IsKappaLogNormalProcess {Ω D : Type*} [MeasurableSpace Ω] (X : D → Ω → ℝ) (P : Measure Ω)
    (m : D → ℝ) (C_Y : D → D → ℝ) (κ : ℝ) : Prop :=
  ∃ Y : D → Ω → ℝ, IsMeanCovGaussianProcess Y m C_Y P ∧ ∀ s ω, X s ω = Real.kappaExp κ (Y s ω)

/-- Definitional unfolding of `IsKappaLogNormalProcess`. -/
theorem isKappaLogNormalProcess_def {Ω D : Type*} [MeasurableSpace Ω] (X : D → Ω → ℝ)
    (P : Measure Ω) (m : D → ℝ) (C_Y : D → D → ℝ) (κ : ℝ) :
    IsKappaLogNormalProcess X P m C_Y κ =
      (∃ Y : D → Ω → ℝ,
        IsMeanCovGaussianProcess Y m C_Y P ∧ ∀ s ω, X s ω = Real.kappaExp κ (Y s ω)) := by
  rfl

/-- Characterization of `IsKappaLogNormalProcess` in terms of `Real.kappaLog κ ∘ X`. -/
theorem isKappaLogNormalProcess_iff_kappaLog {Ω D : Type*} [MeasurableSpace Ω]
    (X : D → Ω → ℝ) (P : Measure Ω) (m : D → ℝ) (C_Y : D → D → ℝ) (κ : ℝ) :
    IsKappaLogNormalProcess X P m C_Y κ ↔
      (∀ s ω, 0 < X s ω) ∧
        IsMeanCovGaussianProcess (fun s ω ↦ Real.kappaLog κ (X s ω)) m C_Y P := by
  constructor
  · rintro ⟨Y, hY, hX⟩
    have hpos : ∀ s ω, 0 < X s ω := fun s ω ↦ by rw [hX]; exact Real.kappaExp_pos κ _
    have hlog : (fun s ω ↦ Real.kappaLog κ (X s ω)) = Y := by
      ext s ω
      rw [hX, Real.kappaLog_kappaExp]
    exact ⟨hpos, hlog ▸ hY⟩
  · rintro ⟨hpos, hlog⟩
    refine ⟨fun s ω ↦ Real.kappaLog κ (X s ω), hlog, fun s ω ↦ ?_⟩
    exact (Real.kappaExp_kappaLog κ (hpos s ω)).symm

/-- Real-valued multivariate joint density of a finite-dimensional κ-lognormal vector on
`EuclideanSpace ℝ ι` with latent mean vector `m`, latent covariance matrix `C_Y`, and parameter
`κ` (Eq. 45), vanishing unless every coordinate `x i > 0`. -/
def kappaLogNormalJointPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (C_Y : Matrix ι ι ℝ) (κ : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  if ∀ i, 0 < x i then
    (2 : ℝ) ^ (-(Fintype.card ι : ℝ)) *
      TauCeti.Probability.multivariateGaussianPDFReal m C_Y
        (WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i)) *
        ∏ i, (x i ^ (κ - 1) + x i ^ (-κ - 1))
  else 0

/-- Definitional unfolding of `kappaLogNormalJointPDFReal`. -/
theorem kappaLogNormalJointPDFReal_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (C_Y : Matrix ι ι ℝ) (κ : ℝ) (x : EuclideanSpace ℝ ι) :
    kappaLogNormalJointPDFReal m C_Y κ x =
      if ∀ i, 0 < x i then
        (2 : ℝ) ^ (-(Fintype.card ι : ℝ)) *
          TauCeti.Probability.multivariateGaussianPDFReal m C_Y
            (WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i)) *
            ∏ i, (x i ^ (κ - 1) + x i ^ (-κ - 1))
      else 0 := by
  rfl

/-- `kappaLogNormalJointPDFReal` on the positive orthant `{x | ∀ i, 0 < x i}`. -/
theorem kappaLogNormalJointPDFReal_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (C_Y : Matrix ι ι ℝ) (κ : ℝ) {x : EuclideanSpace ℝ ι}
    (hx : ∀ i, 0 < x i) :
    kappaLogNormalJointPDFReal m C_Y κ x =
      (2 : ℝ) ^ (-(Fintype.card ι : ℝ)) *
        TauCeti.Probability.multivariateGaussianPDFReal m C_Y
          (WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i)) *
          ∏ i, (x i ^ (κ - 1) + x i ^ (-κ - 1)) := by
  rw [kappaLogNormalJointPDFReal_def, ite_eq_left_iff.mpr]
  intro hnot
  exact absurd hx hnot

/-- `kappaLogNormalJointPDFReal` vanishes outside the positive orthant. -/
theorem kappaLogNormalJointPDFReal_of_not_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (C_Y : Matrix ι ι ℝ) (κ : ℝ) {x : EuclideanSpace ℝ ι}
    (hx : ¬ ∀ i, 0 < x i) :
    kappaLogNormalJointPDFReal m C_Y κ x = 0 := by
  rw [kappaLogNormalJointPDFReal_def, ite_eq_right_iff.mpr]
  intro hpos
  exact absurd hpos hx

/-- `ℝ≥0∞`-valued multivariate joint density of a finite-dimensional κ-lognormal vector. -/
def kappaLogNormalJointPDF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (C_Y : Matrix ι ι ℝ) (κ : ℝ) (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ENNReal.ofReal (kappaLogNormalJointPDFReal m C_Y κ x)

/-- Definitional unfolding of `kappaLogNormalJointPDF`. -/
theorem kappaLogNormalJointPDF_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (C_Y : Matrix ι ι ℝ) (κ : ℝ) (x : EuclideanSpace ℝ ι) :
    kappaLogNormalJointPDF m C_Y κ x = ENNReal.ofReal (kappaLogNormalJointPDFReal m C_Y κ x) := by
  rfl

/-! ### 5. Normalized marginal negative log-likelihood (Section 5.1) -/

/-- Normalized marginal negative log-likelihood for positive observations `x : Fin N → ℝ` (Eq. 51).
-/
def kappaLogNormalMarginalNLL {N : ℕ} (x : Fin N → ℝ) (μ σ κ : ℝ) : ℝ :=
  Real.log (2 * √(2 * Real.pi) * σ) +
    (1 / (2 * (N : ℝ) * σ ^ 2)) * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ) ^ 2 -
    (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (x i ^ (κ - 1) + x i ^ (-κ - 1))

/-- Definitional unfolding of `kappaLogNormalMarginalNLL`. -/
theorem kappaLogNormalMarginalNLL_def {N : ℕ} (x : Fin N → ℝ) (μ σ κ : ℝ) :
    kappaLogNormalMarginalNLL x μ σ κ =
      Real.log (2 * √(2 * Real.pi) * σ) +
        (1 / (2 * (N : ℝ) * σ ^ 2)) * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ) ^ 2 -
        (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (x i ^ (κ - 1) + x i ^ (-κ - 1)) := by
  rfl

end Papers.arxiv_2505_14713
