module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Nixon Raj, "Stress-Aware Learning
   under KL Drift via Trust-Decayed Mirror Descent", arXiv:2510.15222 (v1),
   https://arxiv.org/abs/2510.15222v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Optimization.OnlineConvex.ProjectedDynamicRegret

import PaperLib.InformationTheory.KullbackLeibler.ExponentialWeights
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.InformationTheory.KullbackLeibler.RefinedPinsker
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Moments.SubGaussian

/-!
# Problem Setup, KL Drift, Fragility, and Belief Bandwidth

Formalizes Sections 2–3 and Appendix A of `arXiv:2510.15222v1`:
- Expected loss `expectedLoss`, canonical dynamic regret `Optimization.dynamicRegret`, convexity
  and Lipschitz regularity `IsConvexLipschitzLoss`, per-round KL drift `klDrift`, and KL drift
  path-length `klDriftPathLength`.
- Pinsker expectation shift bounds (`abs_integral_sub_le_half_mul_tvDist`,
  `abs_expectedLoss_sub_le_sqrt_klDiv`) and the Gaussian location-family KL drift formula
  `gaussian_klDrift_eq`.
- Belief-space fragility `fragility` and extended-real belief bandwidth
  `beliefBandwidth`.
- Donsker–Varadhan variational representation (`donsker_varadhan_variational`,
  `donsker_varadhan_variational_eq`), cumulant generating function bound
  (`cgf_bounded_loss_le`), deterministic and empirical high-probability
  sensitivity bounds (`deterministic_sensitivity_le`, `empirical_sensitivity_high_prob`), and
  fragility control under approximate trust-decayed
  mirror-descent updates (`fragility_control_via_trust_decay`).

## Main declarations

- `Papers.arxiv_2510_15222.expectedLoss`: expected loss `∫ z, ℓ x z ∂D`.
- `Papers.arxiv_2510_15222.IsConvexLipschitzLoss`: convexity and `G`-Lipschitzness on `X`.
- `Papers.arxiv_2510_15222.klDrift`, `Papers.arxiv_2510_15222.klDriftPathLength`: per-round
  KL divergence and cumulative `∑_{t=1}^{T-1} √(ε_{t+1} / 2)` path-length.
- `Papers.arxiv_2510_15222.abs_expectedLoss_sub_le_sqrt_klDiv`: Pinsker loss-variation bound.
- `Papers.arxiv_2510_15222.gaussian_klDrift_eq`: exact KL drift for fixed-covariance Gaussians.
- `Papers.arxiv_2510_15222.fragility`, `Papers.arxiv_2510_15222.beliefBandwidth`: worst-case
  excess risk over KL balls and threshold perturbation radius in `ℝ≥0∞`.
- `Papers.arxiv_2510_15222.donsker_varadhan_variational`,
  `Papers.arxiv_2510_15222.donsker_varadhan_variational_eq`: Donsker–Varadhan inequality and
  exact variational equality for bounded measurable functions.
- `Papers.arxiv_2510_15222.deterministic_sensitivity_le`,
  `Papers.arxiv_2510_15222.empirical_sensitivity_high_prob`: Donsker–Varadhan + Hoeffding
  sensitivity bounds.
- `Papers.arxiv_2510_15222.fragility_control_via_trust_decay`: fragility bound for approximate
  trust-decayed proximal steps on `Convexity.StdSimplex ℝ (Fin d)`.

## Source correspondence

- `\label{sec:setup}`, `\label{ex:gaussian-drift}`: Section 2.
- `\label{def:fragility}`,
  `\label{thm:fragility-control}`: Section 3.
- `\label{app:fragility-control}`, `\label{lem:cgf}`:
  Appendix A.

## Formalization Notes

- In `\label{lem:sensitivity}` (`main.tex:154-166`), the literal statement omits the empirical
  sample average and writes the upper bound `√(2 ε log(1/α) / T)`, which vanishes as `T → ∞` at
  fixed `ε > 0` and at `ε = 0`. Here `deterministic_sensitivity_le` establishes the exact
  Donsker–Varadhan + Hoeffding CGF bound `√(ε / 2)` on a KL ball, and
  `empirical_sensitivity_high_prob` combines it with Hoeffding's empirical concentration bound
  `√(log(2/α) / (2 T))` for `T` i.i.d. draws; see `ErrataWitnesses.lean` and `README.md`.
- In `\label{thm:fragility-control}` (`main.tex:185`, repeated at `main.tex:753`), the main
  theorem statement absorbs the proximal Bregman divergence term into `Δ_opt`, whereas the
  Appendix A derivation (`main.tex:816-845`) keeps the Bregman term `(1 / η_t) Δ D_ψ` explicit
  (written as `O((log d) / η_t)` at `main.tex:845`). `fragility_control_via_trust_decay` retains
  `discreteKLDiv xStar.weights x_t.weights / η_t` explicitly rather than absorbing it into the
  proximal optimization tolerance `Δ_opt` (or bounding it by `(log d) / η_t`, which requires an
  additional assumption on `x_t` such as uniform initialization).
-/

public section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2510_15222

/-! ### Section 2: Problem setup, dynamic regret, and KL drift -/

/-- Expected loss `f(x; D) = 𝔼_{z ~ D}[ℓ(x; z)]` of decision `x` under distribution `D`. -/
@[expose] noncomputable def expectedLoss {𝓧 𝓩 : Type*} [MeasurableSpace 𝓩]
    (ell : 𝓧 → 𝓩 → ℝ) (D : Measure 𝓩) (x : 𝓧) : ℝ :=
  ∫ z, ell x z ∂D

/-- Definitional unfolding of `expectedLoss`. -/
theorem expectedLoss_def {𝓧 𝓩 : Type*} [MeasurableSpace 𝓩]
    (ell : 𝓧 → 𝓩 → ℝ) (D : Measure 𝓩) (x : 𝓧) :
    expectedLoss ell D x = ∫ z, ell x z ∂D := rfl

/-- Assumption 1: each `f_t` is convex on `X` and `G`-Lipschitz with
respect to the ambient norm on `E`. -/
@[expose] def IsConvexLipschitzLoss {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) (G : ℝ) (f : ℕ → E → ℝ) : Prop :=
  0 ≤ G ∧ ∀ t : ℕ, ConvexOn ℝ X (f t) ∧ ∀ x ∈ X, ∀ y ∈ X, |f t x - f t y| ≤ G * ‖x - y‖

/-- Per-round KL drift `ε_t = (klDiv D_t D_{t-1}).toReal` for `t ≥ 1` (0-indexed rounds). -/
@[expose] noncomputable def klDrift {𝓩 : Type*} [MeasurableSpace 𝓩]
    (D : ℕ → Measure 𝓩) (t : ℕ) : ℝ :=
  (klDiv (D (t + 1)) (D t)).toReal

/-- Definitional unfolding of `klDrift`. -/
theorem klDrift_def {𝓩 : Type*} [MeasurableSpace 𝓩] (D : ℕ → Measure 𝓩) (t : ℕ) :
    klDrift D t = (klDiv (D (t + 1)) (D t)).toReal := rfl

theorem klDrift_nonneg {𝓩 : Type*} [MeasurableSpace 𝓩] (D : ℕ → Measure 𝓩) (t : ℕ) :
    0 ≤ klDrift D t :=
  ENNReal.toReal_nonneg

/-- KL-based path-length `S_T = ∑_{t=0}^{T-2} √(ε_{t+1} / 2)`. -/
@[expose] noncomputable def klDriftPathLength {𝓩 : Type*} [MeasurableSpace 𝓩]
    (D : ℕ → Measure 𝓩) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t / 2)

/-- Definitional unfolding of `klDriftPathLength`. -/
theorem klDriftPathLength_def {𝓩 : Type*} [MeasurableSpace 𝓩] (D : ℕ → Measure 𝓩) (T : ℕ) :
    klDriftPathLength D T = ∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t / 2) := rfl

theorem klDriftPathLength_nonneg {𝓩 : Type*} [MeasurableSpace 𝓩]
    (D : ℕ → Measure 𝓩) (T : ℕ) :
    0 ≤ klDriftPathLength D T :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-! ### Pinsker expectation-shift and Gaussian KL drift bounds -/

/-- Pinsker's inequality in real-valued form: `(tvDist μ ν)^2 / 2 ≤ (klDiv μ ν).toReal` for
probability measures with finite KL divergence. -/
theorem half_sq_tvDist_le_toReal_klDiv {𝓩 : Type*} [MeasurableSpace 𝓩]
    {μ ν : Measure 𝓩} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : klDiv μ ν ≠ ∞) :
    (1 / 2 : ℝ) * tvDist μ ν ^ 2 ≤ (klDiv μ ν).toReal := by
  have h := fedotovPinsker_tvDist_le_toReal_klDiv hfin
  have hnonneg :
      0 ≤ 1 / 36 * tvDist μ ν ^ 4 + 1 / 270 * tvDist μ ν ^ 6 + 221 / 340200 * tvDist μ ν ^ 8 := by
    positivity
  linarith

/-- Pinsker total-variation upper bound: `tvDist μ ν ≤ √(2 * (klDiv μ ν).toReal)`. -/
theorem tvDist_le_sqrt_two_mul_toReal_klDiv {𝓩 : Type*} [MeasurableSpace 𝓩]
    {μ ν : Measure 𝓩} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : klDiv μ ν ≠ ∞) :
    tvDist μ ν ≤ Real.sqrt (2 * (klDiv μ ν).toReal) := by
  have h1 := half_sq_tvDist_le_toReal_klDiv hfin
  have hsq : tvDist μ ν ^ 2 ≤ 2 * (klDiv μ ν).toReal := by linarith
  calc
    tvDist μ ν = Real.sqrt (tvDist μ ν ^ 2) := (Real.sqrt_sq tvDist_nonneg).symm
    _ ≤ Real.sqrt (2 * (klDiv μ ν).toReal) := Real.sqrt_le_sqrt hsq

/-- Total-variation expectation difference bound for bounded measurable losses `g(z) ∈ [0, G]`
under `μ ≪ ν` (note Mathlib's `tvDist μ ν = ∫ |1 - dμ/dν| dν` equals twice classical TV). -/
theorem abs_integral_sub_le_half_mul_tvDist {𝓩 : Type*} [MeasurableSpace 𝓩]
    {μ ν : Measure 𝓩} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hac : μ ≪ ν) {g : 𝓩 → ℝ} (hg_meas : Measurable g)
    {G : ℝ} (hg_mem : ∀ z, g z ∈ Icc 0 G) :
    |∫ z, g z ∂μ - ∫ z, g z ∂ν| ≤ (G / 2) * tvDist μ ν := by
  have hg_int_μ : Integrable g μ :=
    Integrable.of_mem_Icc 0 G hg_meas.aemeasurable (ae_of_all _ hg_mem)
  have hg_int_ν : Integrable g ν :=
    Integrable.of_mem_Icc 0 G hg_meas.aemeasurable (ae_of_all _ hg_mem)
  have hg_shift_μ : Integrable (fun z ↦ g z - G / 2) μ := hg_int_μ.sub (integrable_const _)
  have hg_shift_ν : Integrable (fun z ↦ g z - G / 2) ν := hg_int_ν.sub (integrable_const _)
  have hshift_μ : ∫ z, (g z - G / 2) ∂μ = (∫ z, g z ∂μ) - G / 2 := by
    rw [integral_sub hg_int_μ (integrable_const _)]
    simp
  have hshift_ν : ∫ z, (g z - G / 2) ∂ν = (∫ z, g z ∂ν) - G / 2 := by
    rw [integral_sub hg_int_ν (integrable_const _)]
    simp
  have hdiff : ∫ z, g z ∂μ - ∫ z, g z ∂ν = ∫ z, (g z - G / 2) ∂μ - ∫ z, (g z - G / 2) ∂ν := by
    linarith
  have hrn : ∫ z, (g z - G / 2) ∂μ = ∫ z, (μ.rnDeriv ν z).toReal * (g z - G / 2) ∂ν := by
    have h1 := integral_rnDeriv_smul hac (f := fun z ↦ g z - G / 2)
    simpa [smul_eq_mul] using h1.symm
  have hint_prod : Integrable (fun z ↦ (μ.rnDeriv ν z).toReal * (g z - G / 2)) ν := by
    have h_eq : (fun z ↦ (μ.rnDeriv ν z).toReal * (g z - G / 2)) =
        fun z ↦ (μ.rnDeriv ν z).toReal • (g z - G / 2) := by
      ext z; simp [smul_eq_mul]
    rw [h_eq]
    exact (integrable_rnDeriv_smul_iff hac).mpr hg_shift_μ
  have hint_sub : Integrable (fun z ↦ (μ.rnDeriv ν z).toReal - 1) ν :=
    Measure.integrable_toReal_rnDeriv.sub (integrable_const _)
  have hint_abs : Integrable (fun z ↦ |1 - (μ.rnDeriv ν z).toReal|) ν := by
    simpa [abs_sub_comm] using hint_sub.abs
  rw [hdiff, hrn, ← integral_sub hint_prod hg_shift_ν]
  have h_rewrite :
      (fun z ↦ (μ.rnDeriv ν z).toReal * (g z - G / 2) - (g z - G / 2)) =
        fun z ↦ ((μ.rnDeriv ν z).toReal - 1) * (g z - G / 2) := by
    ext z; ring
  rw [h_rewrite, tvDist_eq_integral_abs_rnDeriv_of_ac hac, ← integral_const_mul]
  calc
    |∫ z, ((μ.rnDeriv ν z).toReal - 1) * (g z - G / 2) ∂ν|
      ≤ ∫ z, |((μ.rnDeriv ν z).toReal - 1) * (g z - G / 2)| ∂ν :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z, (G / 2) * |1 - (μ.rnDeriv ν z).toReal| ∂ν := by
        refine integral_mono
          ((hint_prod.sub hg_shift_ν).congr (ae_of_all _ (congr_fun h_rewrite))).abs
          (hint_abs.const_mul (G / 2)) fun z ↦ ?_
        have hgz : |g z - G / 2| ≤ G / 2 := by
          rw [abs_le]
          have := hg_mem z
          constructor <;> linarith [this.1, this.2]
        rw [abs_mul, abs_sub_comm]
        calc
          |1 - (μ.rnDeriv ν z).toReal| * |g z - G / 2|
            ≤ |1 - (μ.rnDeriv ν z).toReal| * (G / 2) :=
              mul_le_mul_of_nonneg_left hgz (abs_nonneg _)
          _ = (G / 2) * |1 - (μ.rnDeriv ν z).toReal| := mul_comm _ _

/-- Equation: for `[0, G]`-bounded losses, expected loss shift is controlled
by `G * √(klDiv / 2)`. -/
theorem abs_expectedLoss_sub_le_sqrt_klDiv {𝓧 𝓩 : Type*} [MeasurableSpace 𝓩]
    {ell : 𝓧 → 𝓩 → ℝ} {D₁ D₂ : Measure 𝓩} [IsProbabilityMeasure D₁] [IsProbabilityMeasure D₂]
    (hfin : klDiv D₁ D₂ ≠ ∞) {G : ℝ} (hG : 0 ≤ G)
    (hell_meas : ∀ x, Measurable (ell x)) (hell_mem : ∀ x z, ell x z ∈ Icc 0 G) (x : 𝓧) :
    |expectedLoss ell D₁ x - expectedLoss ell D₂ x| ≤ G * Real.sqrt ((klDiv D₁ D₂).toReal / 2) := by
  have hac : D₁ ≪ D₂ := (klDiv_ne_top_iff.mp hfin).1
  have htv := abs_integral_sub_le_half_mul_tvDist hac (hell_meas x) (hell_mem x)
  have hpinsker := tvDist_le_sqrt_two_mul_toReal_klDiv hfin
  calc
    |expectedLoss ell D₁ x - expectedLoss ell D₂ x|
      ≤ (G / 2) * tvDist D₁ D₂ := htv
    _ ≤ (G / 2) * Real.sqrt (2 * (klDiv D₁ D₂).toReal) :=
        mul_le_mul_of_nonneg_left hpinsker (by positivity)
    _ = G * Real.sqrt ((klDiv D₁ D₂).toReal / 2) := by
        have hsqrt4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hsqrt : Real.sqrt (2 * (klDiv D₁ D₂).toReal) =
            2 * Real.sqrt ((klDiv D₁ D₂).toReal / 2) := by
          have : 2 * (klDiv D₁ D₂).toReal = 4 * ((klDiv D₁ D₂).toReal / 2) := by ring
          rw [this, Real.sqrt_mul (by norm_num), hsqrt4]
        rw [hsqrt]
        ring

/-- Example 1: for multivariate Gaussians `D_t = 𝒩(μ_t, Σ)` with
fixed positive-definite covariance `Σ`,
`ε_t = (1/2) * inner ℝ (μ t - μ (t + 1)) (Σ⁻¹.toEuclideanLin (μ t - μ (t + 1)))`. -/
theorem gaussian_klDrift_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ℕ → EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (t : ℕ) :
    klDrift (fun s ↦ multivariateGaussian (μ s) S) t =
      (1 / 2 : ℝ) * inner ℝ (μ t - μ (t + 1)) (S⁻¹.toEuclideanLin (μ t - μ (t + 1))) := by
  rw [klDrift_def, toReal_klDiv_multivariateGaussian_same_cov (μ (t + 1)) (μ t) hS]
  ring

/-! ### Section 3: Fragility and belief bandwidth -/

/-- Excess risk of `x` over `X` under distribution `D'`: `f(x; D') - inf_{u ∈ X} f(u; D')`. -/
@[expose] noncomputable def excessRisk {𝓧 𝓩 : Type*} [MeasurableSpace 𝓩]
    (ell : 𝓧 → 𝓩 → ℝ) (X : Set 𝓧) (D' : Measure 𝓩) (x : 𝓧) : ℝ :=
  expectedLoss ell D' x - sInf (expectedLoss ell D' '' X)

/-- Definition 1: worst-case excess risk of `x` across all probability
distributions `D'` within KL radius `ε` of `D`. -/
@[expose] noncomputable def fragility {𝓧 𝓩 : Type*} [MeasurableSpace 𝓩]
    (ell : 𝓧 → 𝓩 → ℝ) (X : Set 𝓧) (ε : ℝ) (x : 𝓧) (D : Measure 𝓩) : ℝ :=
  sSup { r : ℝ | ∃ (D' : Measure 𝓩) (_ : IsProbabilityMeasure D'),
    klDiv D' D ≤ ENNReal.ofReal ε ∧ r = excessRisk ell X D' x }

/-- Definition 2: extended-real belief bandwidth
`BW_δ(x, D) = inf { ε : ℝ≥0∞ | Frag_ε(x, D) > δ }` (taking value `⊤` when `Frag_ε(x, D) ≤ δ`
for every `ε`). -/
@[expose] noncomputable def beliefBandwidth {𝓧 𝓩 : Type*} [MeasurableSpace 𝓩]
    (ell : 𝓧 → 𝓩 → ℝ) (X : Set 𝓧) (δ : ℝ) (x : 𝓧) (D : Measure 𝓩) : ℝ≥0∞ :=
  sInf { ε : ℝ≥0∞ | ε ≠ ∞ ∧ δ < fragility ell X ε.toReal x D }

/-- If `Frag_ε(x, D) ≤ δ` for every `ε ≤ ε₀` (with `0 ≤ ε₀`),
then `ENNReal.ofReal ε₀ ≤ BW_δ(x, D)`. -/
theorem ofReal_le_beliefBandwidth {𝓧 𝓩 : Type*} [MeasurableSpace 𝓩]
    {ell : 𝓧 → 𝓩 → ℝ} {X : Set 𝓧} {δ ε₀ : ℝ} {x : 𝓧} {D : Measure 𝓩}
    (hfrag : ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → fragility ell X ε x D ≤ δ) :
    ENNReal.ofReal ε₀ ≤ beliefBandwidth ell X δ x D := by
  refine le_sInf fun ε hε ↦ ?_
  by_contra! hlt
  have hε_le : ε.toReal ≤ ε₀ := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt.le
    by_cases hε₀ : 0 ≤ ε₀
    · rwa [ENNReal.toReal_ofReal hε₀] at h1
    · push Not at hε₀
      rw [ENNReal.ofReal_of_nonpos hε₀.le] at hlt
      exact absurd hlt (not_lt_of_ge (zero_le (a := ε)))
  exact not_lt_of_ge (hfrag ε.toReal ENNReal.toReal_nonneg hε_le) hε.2

/-! ### Appendix A & Lemma 1: Donsker–Varadhan, CGF control, and sensitivity -/

/-- Lemma A: Donsker–Varadhan variational inequality for bounded measurable
functions `h` and probability measures `Q, P` with finite KL divergence. -/
theorem donsker_varadhan_variational {𝓩 : Type*} [MeasurableSpace 𝓩]
    {Q P : Measure 𝓩} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {h : 𝓩 → ℝ} (hh : Measurable h) {M : ℝ} (hM : ∀ z, |h z| ≤ M) (hkl : klDiv Q P ≠ ∞) :
    ∫ z, h z ∂Q ≤ (klDiv Q P).toReal + Real.log (∫ z, Real.exp (h z) ∂P) := by
  have hdv := neg_log_integral_exp_le_mirror_descent_obj (P := P) (R := Q)
    hh.aemeasurable (ae_of_all _ hM) hkl (-1)
  have heq : (fun z ↦ Real.exp (-(-1 : ℝ) * h z)) = fun z ↦ Real.exp (h z) := by
    ext z; ring_nf
  rw [heq] at hdv
  linarith

/-- Lemma A: Donsker–Varadhan variational representation
`log 𝔼_P[e^h] = sup_Q { 𝔼_Q[h] - KL(Q ‖ P) }` for bounded measurable functions `h` and a
probability measure `P`. -/
theorem donsker_varadhan_variational_eq {𝓩 : Type*} [MeasurableSpace 𝓩]
    {P : Measure 𝓩} [IsProbabilityMeasure P]
    {h : 𝓩 → ℝ} (hh : Measurable h) {M : ℝ} (hM : ∀ z, |h z| ≤ M) :
    sSup { r : ℝ | ∃ (Q : Measure 𝓩) (_ : IsProbabilityMeasure Q),
      klDiv Q P ≠ ∞ ∧ r = ∫ z, h z ∂Q - (klDiv Q P).toReal } =
      Real.log (∫ z, Real.exp (h z) ∂P) := by
  let S : Set ℝ := { r : ℝ | ∃ (Q : Measure 𝓩) (_ : IsProbabilityMeasure Q),
    klDiv Q P ≠ ∞ ∧ r = ∫ z, h z ∂Q - (klDiv Q P).toReal }
  have hS_ne : S.Nonempty := by
    refine ⟨∫ z, h z ∂P - (klDiv P P).toReal, P, inferInstance, ?_, rfl⟩
    rw [klDiv_self]
    exact ENNReal.zero_ne_top
  have hS_ub : ∀ r ∈ S, r ≤ Real.log (∫ z, Real.exp (h z) ∂P) := by
    rintro r ⟨Q, hQ, hkl, rfl⟩
    have hdv := donsker_varadhan_variational hh hM hkl
    linarith
  have hS_bdd : BddAbove S := ⟨Real.log (∫ z, Real.exp (h z) ∂P), hS_ub⟩
  let Qstar : Measure 𝓩 := expWeightsUpdate P (-1) h
  have hQstar_prob : IsProbabilityMeasure Qstar :=
    isProbabilityMeasure_expWeightsUpdate_of_ae_abs_le hh.aemeasurable (ae_of_all _ hM) (-1)
  have hQstar_kl : klDiv Qstar P ≠ ∞ :=
    klDiv_expWeightsUpdate_self_ne_top hh.aemeasurable (ae_of_all _ hM) (-1)
  have hQstar_obj :=
    mirror_descent_obj_expWeightsUpdate (P := P) hh.aemeasurable (ae_of_all _ hM) (-1)
  have heq : (fun z ↦ Real.exp (-(-1 : ℝ) * h z)) = fun z ↦ Real.exp (h z) := by
    ext z; ring_nf
  rw [heq] at hQstar_obj
  have hQstar_val : Real.log (∫ z, Real.exp (h z) ∂P) =
      ∫ z, h z ∂Qstar - (klDiv Qstar P).toReal := by
    dsimp only [Qstar]
    linarith
  have hS_mem : Real.log (∫ z, Real.exp (h z) ∂P) ∈ S :=
    ⟨Qstar, hQstar_prob, hQstar_kl, hQstar_val⟩
  exact le_antisymm (csSup_le hS_ne hS_ub) (le_csSup hS_bdd hS_mem)

/-- Lemma A: Cumulant generating function control for `[0, 1]`-valued losses
`log 𝔼_P[exp(η (ℓ(x; z) - 𝔼_P[ℓ(x; z)]))] ≤ η^2 / 8`. -/
theorem cgf_bounded_loss_le {𝓧 𝓩 : Type*} [MeasurableSpace 𝓩]
    {ell : 𝓧 → 𝓩 → ℝ} (hell_meas : ∀ x, Measurable (ell x))
    (hell_mem : ∀ x z, ell x z ∈ Icc (0 : ℝ) 1)
    {P : Measure 𝓩} [IsProbabilityMeasure P] (x : 𝓧) (η : ℝ) :
    Real.log (∫ z, Real.exp (η * (ell x z - expectedLoss ell P x)) ∂P) ≤ η ^ 2 / 8 := by
  have h_eq : (fun z ↦ Real.exp (η * (ell x z - expectedLoss ell P x))) =
      fun z ↦ Real.exp (η * ell x z) * Real.exp (-(η * expectedLoss ell P x)) := by
    ext z; rw [← Real.exp_add]; congr 1; ring
  have hint : Integrable (fun z ↦ Real.exp (η * ell x z)) P := by
    refine Integrable.of_mem_Icc 0 (Real.exp |η|)
      ((Real.measurable_exp.comp (measurable_const.mul (hell_meas x))).aemeasurable)
      (ae_of_all _ fun z ↦ ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩)
    obtain ⟨h0, h1⟩ := hell_mem x z
    calc
      η * ell x z ≤ |η| * |ell x z| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |η| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, h1⟩) (abs_nonneg η)
      _ = |η| := mul_one _
  have hpos : 0 < ∫ z, Real.exp (η * ell x z) ∂P := integral_exp_pos hint
  rw [h_eq, integral_mul_const, Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hcgf := log_integral_exp_mul_le_of_mem_Icc (P := P) (hell_meas x).aemeasurable
    (ae_of_all _ (hell_mem x)) η
  rw [← expectedLoss_def] at hcgf
  linarith

/-- Deterministic sensitivity bound (`\eqref{eq:shift-bound}`): for `[0, 1]`-bounded losses and any
`D'` with `klDiv D' D ≤ ENNReal.ofReal ε` (`0 ≤ ε`), `|f(x; D') - f(x; D)| ≤ √(ε / 2)`. -/
theorem deterministic_sensitivity_le {𝓧 𝓩 : Type*} [MeasurableSpace 𝓩]
    {ell : 𝓧 → 𝓩 → ℝ} (hell_meas : ∀ x, Measurable (ell x))
    (hell_mem : ∀ x z, ell x z ∈ Icc (0 : ℝ) 1)
    {D D' : Measure 𝓩} [IsProbabilityMeasure D] [IsProbabilityMeasure D']
    {ε : ℝ} (hε : 0 ≤ ε) (hkl : klDiv D' D ≤ ENNReal.ofReal ε) (x : 𝓧) :
    |expectedLoss ell D' x - expectedLoss ell D x| ≤ Real.sqrt (ε / 2) := by
  have hfin : klDiv D' D ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have hkl_le : (klDiv D' D).toReal ≤ ε := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
    rwa [ENNReal.toReal_ofReal hε] at h1
  have h1 := abs_expectedLoss_sub_le_sqrt_klDiv hfin zero_le_one hell_meas hell_mem x
  rw [one_mul] at h1
  exact h1.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hkl_le (by norm_num)))

/-- Repaired high-probability sensitivity bound: for `T ≥ 1` i.i.d.
samples `z_0, ..., z_{T-1} ~ D` and `[0, 1]`-valued loss `ℓ`, with probability at least `1 - α`,
simultaneously for every `D'` with `KL(D' ‖ D) ≤ ε`,
`|f(x; D') - (1/T) ∑_{t < T} ℓ(x; z_t)| ≤ √(ε / 2) + √(log(2 / α) / (2 T))`. -/
theorem empirical_sensitivity_high_prob {𝓧 𝓩 : Type*} [MeasurableSpace 𝓩]
    {ell : 𝓧 → 𝓩 → ℝ} (hell_meas : ∀ x, Measurable (ell x))
    (hell_mem : ∀ x z, ell x z ∈ Icc (0 : ℝ) 1)
    {D : Measure 𝓩} [IsProbabilityMeasure D]
    {T : ℕ} (hT : 1 ≤ T) {ε α : ℝ} (hε : 0 ≤ ε) (hα0 : 0 < α) (hα1 : α ≤ 1) (x : 𝓧) :
    Measure.pi (fun _ : Fin T ↦ D) { ω : Fin T → 𝓩 |
      ∀ (D' : Measure 𝓩) [IsProbabilityMeasure D'], klDiv D' D ≤ ENNReal.ofReal ε →
        |expectedLoss ell D' x - (∑ t : Fin T, ell x (ω t)) / (T : ℝ)| ≤
          Real.sqrt (ε / 2) + Real.sqrt (Real.log (2 / α) / (2 * (T : ℝ))) } ≥
      ENNReal.ofReal (1 - α) := by
  let P : Measure (Fin T → 𝓩) := Measure.pi (fun _ : Fin T ↦ D)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let μ₀ : ℝ := expectedLoss ell D x
  let Y : Fin T → (Fin T → 𝓩) → ℝ := fun t ω ↦ ell x (ω t) - μ₀
  have hY_meas : ∀ t, Measurable (Y t) := fun t ↦
    ((hell_meas x).comp (measurable_pi_apply t)).sub measurable_const
  have hY_mem : ∀ t ω, Y t ω ∈ Icc (-μ₀) (1 - μ₀) := fun t ω ↦ by
    obtain ⟨h0, h1⟩ := hell_mem x (ω t)
    exact ⟨by dsimp [Y]; linarith, by dsimp [Y]; linarith⟩
  have hY_indep : iIndepFun Y P := by
    have h_eval : iIndepFun (fun (t : Fin T) (ω : Fin T → 𝓩) ↦ ω t) P :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    exact h_eval.comp (fun _ z ↦ ell x z - μ₀) fun _ ↦ (hell_meas x).sub measurable_const
  have hY_mean : ∀ t, ∫ ω, Y t ω ∂P = 0 := fun t ↦ by
    have hmp : MeasurePreserving (fun ω : Fin T → 𝓩 ↦ ω t) P D :=
      measurePreserving_eval (fun _ : Fin T ↦ D) t
    dsimp [Y]
    have h_eq : ∫ ω, (ell x (ω t) - μ₀) ∂P = ∫ z, (ell x z - μ₀) ∂D := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply t).aemeasurable
        ((hell_meas x).sub measurable_const).aestronglyMeasurable]
    rw [h_eq, integral_sub
      (Integrable.of_mem_Icc 0 1 (hell_meas x).aemeasurable (ae_of_all _ (hell_mem x)))
      (integrable_const _)]
    simp [μ₀, expectedLoss_def]
  have hY_subG : ∀ t, HasSubgaussianMGF (Y t) (4⁻¹ : ℝ≥0) P := fun t ↦ by
    have hsub := hasSubgaussianMGF_of_mem_Icc (μ := P) (hY_meas t).aemeasurable
      (ae_of_all _ (hY_mem t))
    simp only [hY_mean t, sub_zero] at hsub
    have hc : (‖(1 - μ₀) - (-μ₀)‖₊ / 2) ^ 2 = (4⁻¹ : ℝ≥0) := by
      ext
      simp only [sub_neg_eq_add, sub_add_cancel, nnNorm_one, NNReal.coe_pow, NNReal.coe_div,
        NNReal.coe_one, NNReal.coe_ofNat]
      norm_num
    rwa [hc] at hsub
  have hsum_subG :
      HasSubgaussianMGF (fun ω ↦ ∑ t ∈ Finset.univ, Y t ω) (∑ _t ∈ Finset.univ, (4⁻¹ : ℝ≥0)) P :=
    HasSubgaussianMGF.sum_of_iIndepFun hY_indep (s := Finset.univ) (fun t _ ↦ hY_subG t)
  have hcard : ∑ _t : Fin T, (4⁻¹ : ℝ≥0) = (T : ℝ≥0) * 4⁻¹ := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hcard] at hsum_subG
  let δ := Real.sqrt (Real.log (2 / α) / (2 * (T : ℝ)))
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nonneg : 0 ≤ Real.log (2 / α) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hα0]
    linarith
  have hδ_nonneg : 0 ≤ δ := Real.sqrt_nonneg _
  have h_tail_pos : P { ω | (T : ℝ) * δ ≤ ∑ t : Fin T, Y t ω } ≤
      ENNReal.ofReal (Real.exp (-((T : ℝ) * δ) ^ 2 / (2 * ((T : ℝ) * (4⁻¹ : ℝ))))) := by
    have h1 := hsum_subG.measure_ge_le (mul_nonneg hT_pos.le hδ_nonneg)
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal h1
  have h_tail_neg : P { ω | (T : ℝ) * δ ≤ -(∑ t : Fin T, Y t ω) } ≤
      ENNReal.ofReal (Real.exp (-((T : ℝ) * δ) ^ 2 / (2 * ((T : ℝ) * (4⁻¹ : ℝ))))) := by
    have h1 := hsum_subG.neg.measure_ge_le (mul_nonneg hT_pos.le hδ_nonneg)
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [Measure.real, Finset.sum_neg_distrib] using h1
  have hexp_val :
      Real.exp (-((T : ℝ) * δ) ^ 2 / (2 * ((T : ℝ) * (4⁻¹ : ℝ)))) = α / 2 := by
    have hδ_sq : δ ^ 2 = Real.log (2 / α) / (2 * (T : ℝ)) := Real.sq_sqrt (by positivity)
    have h_arg : -((T : ℝ) * δ) ^ 2 / (2 * ((T : ℝ) * (4⁻¹ : ℝ))) = -Real.log (2 / α) := by
      calc
        -((T : ℝ) * δ) ^ 2 / (2 * ((T : ℝ) * (4⁻¹ : ℝ)))
          = -(T : ℝ) ^ 2 * δ ^ 2 / ((T : ℝ) / 2) := by ring
        _ = -(T : ℝ) ^ 2 * (Real.log (2 / α) / (2 * (T : ℝ))) / ((T : ℝ) / 2) := by rw [hδ_sq]
        _ = -Real.log (2 / α) := by field_simp [hT_pos.ne']
    rw [h_arg, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  let bad := { ω : Fin T → 𝓩 | δ < |∑ t : Fin T, Y t ω| / (T : ℝ) }
  have hbad_sub : bad ⊆
      { ω | (T : ℝ) * δ ≤ ∑ t : Fin T, Y t ω } ∪ { ω | (T : ℝ) * δ ≤ -(∑ t : Fin T, Y t ω) } := by
    intro ω hω
    simp only [bad, mem_ofPred_eq, lt_div_iff₀ hT_pos, mul_comm _ (T : ℝ)] at hω
    rcases lt_abs.mp hω with hpos | hneg
    · exact Or.inl hpos.le
    · exact Or.inr hneg.le
  have hbad_le : P bad ≤ ENNReal.ofReal α := by
    calc
      P bad ≤ P ({ ω | (T : ℝ) * δ ≤ ∑ t : Fin T, Y t ω } ∪
          { ω | (T : ℝ) * δ ≤ -(∑ t : Fin T, Y t ω) }) := measure_mono hbad_sub
      _ ≤ P { ω | (T : ℝ) * δ ≤ ∑ t : Fin T, Y t ω } +
          P { ω | (T : ℝ) * δ ≤ -(∑ t : Fin T, Y t ω) } := measure_union_le _ _
      _ ≤ ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) := by
          rw [hexp_val] at h_tail_pos h_tail_neg
          exact add_le_add h_tail_pos h_tail_neg
      _ = ENNReal.ofReal α := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  let good := { ω : Fin T → 𝓩 |
    ∀ (D' : Measure 𝓩) [IsProbabilityMeasure D'], klDiv D' D ≤ ENNReal.ofReal ε →
      |expectedLoss ell D' x - (∑ t : Fin T, ell x (ω t)) / (T : ℝ)| ≤
        Real.sqrt (ε / 2) + δ }
  have hcompl_sub : goodᶜ ⊆ bad := by
    intro ω hω
    simp only [good, mem_compl_iff, mem_ofPred_eq, not_forall] at hω
    obtain ⟨D', hD'_prob, hkl, hgt⟩ := hω
    simp only [bad, mem_ofPred_eq]
    by_contra! hle
    have hdv := deterministic_sensitivity_le hell_meas hell_mem hε hkl x
    have hemp : |(∑ t : Fin T, ell x (ω t)) / (T : ℝ) - μ₀| ≤ δ := by
      have hsum_eq : (∑ t : Fin T, Y t ω) / (T : ℝ) =
          (∑ t : Fin T, ell x (ω t)) / (T : ℝ) - μ₀ := by
        simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hT_pos.ne']
      rwa [← hsum_eq, abs_div, abs_of_pos hT_pos]
    have htri : |expectedLoss ell D' x - (∑ t : Fin T, ell x (ω t)) / (T : ℝ)| ≤
        Real.sqrt (ε / 2) + δ := by
      calc
        |expectedLoss ell D' x - (∑ t : Fin T, ell x (ω t)) / (T : ℝ)|
          = |(expectedLoss ell D' x - μ₀) - ((∑ t : Fin T, ell x (ω t)) / (T : ℝ) - μ₀)| := by
              ring_nf
        _ ≤ |expectedLoss ell D' x - μ₀| + |(∑ t : Fin T, ell x (ω t)) / (T : ℝ) - μ₀| :=
              abs_sub _ _
        _ ≤ Real.sqrt (ε / 2) + δ := add_le_add hdv hemp
    exact hgt htri
  have hbad_meas : MeasurableSet bad :=
    measurableSet_lt measurable_const
      ((continuous_abs.measurable.comp
        (Finset.measurable_sum Finset.univ fun t _ ↦ hY_meas t)).div_const _)
  have hcompl_sub' : badᶜ ⊆ good := compl_subset_comm.mp hcompl_sub
  have hprob_compl : P badᶜ = 1 - P bad := prob_compl_eq_one_sub hbad_meas
  have h_one_sub : ENNReal.ofReal (1 - α) ≤ 1 - P bad := by
    rw [ENNReal.ofReal_sub 1 hα0.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hbad_le 1
  exact h_one_sub.trans (hprob_compl ▸ measure_mono hcompl_sub')

/-- Step 1 of Appendix A (`\eqref{eq:shift-bound}`): for `[0, 1]`-bounded losses and any
`D'` with `klDiv D' D ≤ ENNReal.ofReal ε` (`0 ≤ ε`), excess risk increases by at most `√(2 * ε)`. -/
theorem excessRisk_le_add_sqrt_two_mul {𝓧 𝓩 : Type*} [MeasurableSpace 𝓩]
    {ell : 𝓧 → 𝓩 → ℝ} (hell_meas : ∀ x, Measurable (ell x))
    (hell_mem : ∀ x z, ell x z ∈ Icc (0 : ℝ) 1)
    {X : Set 𝓧} (hX : X.Nonempty)
    {D D' : Measure 𝓩} [IsProbabilityMeasure D] [IsProbabilityMeasure D']
    {ε : ℝ} (hε : 0 ≤ ε) (hkl : klDiv D' D ≤ ENNReal.ofReal ε) (x : 𝓧) :
    excessRisk ell X D' x ≤ excessRisk ell X D x + Real.sqrt (2 : ℝ) * Real.sqrt ε := by
  have h_shift : ∀ u : 𝓧, |expectedLoss ell D' u - expectedLoss ell D u| ≤ Real.sqrt (ε / 2) :=
    fun u ↦ deterministic_sensitivity_le hell_meas hell_mem hε hkl u
  have h_bdd_D : BddBelow (expectedLoss ell D '' X) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    exact integral_nonneg fun z ↦ (hell_mem u z).1
  have h_inf_le :
      sInf (expectedLoss ell D '' X) ≤ sInf (expectedLoss ell D' '' X) + Real.sqrt (ε / 2) := by
    have h_sub : sInf (expectedLoss ell D '' X) - Real.sqrt (ε / 2) ≤
        sInf (expectedLoss ell D' '' X) := by
      refine le_csInf (hX.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hu_ge : sInf (expectedLoss ell D '' X) ≤ expectedLoss ell D u :=
        csInf_le h_bdd_D ⟨u, hu, rfl⟩
      have hdiff := (abs_le.mp (h_shift u)).1
      linarith
    linarith
  have hx_le : expectedLoss ell D' x ≤ expectedLoss ell D x + Real.sqrt (ε / 2) := by
    have hdiff := (abs_le.mp (h_shift x)).2
    linarith
  have hsqrt2 : 2 * Real.sqrt (ε / 2) = Real.sqrt (2 : ℝ) * Real.sqrt ε := by
    have h1 : Real.sqrt (2 : ℝ) * Real.sqrt (ε / 2) = Real.sqrt (2 * (ε / 2)) :=
      (Real.sqrt_mul (by norm_num) _).symm
    have h2 : 2 * (ε / 2) = ε := by ring
    rw [h2] at h1
    calc
      2 * Real.sqrt (ε / 2) = Real.sqrt (2 : ℝ) * (Real.sqrt (2 : ℝ) * Real.sqrt (ε / 2)) := by
          rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
      _ = Real.sqrt (2 : ℝ) * Real.sqrt ε := by rw [h1]
  unfold excessRisk
  linarith

/-- Theorem 1 (`\label{thm:fragility-control}`, Appendix A `\label{app:fragility-control}`):
for `[0, 1]`-bounded losses on `Convexity.StdSimplex ℝ (Fin d)`, any `Δ_opt`-approximate minimizer
`x_{t+1}` of the tilted KL-regularized objective `⟨g_t + λ_t σ_t, q⟩ + (1 / η_t) KL(q ‖ x_t)`
(with `∀ i, 0 < x_t(i)`, `η_t > 0`), stress penalty `‖σ_t‖_∞ ≤ B`, and stress calibration
`2 * λ_t * B ≤ C₂ * √ε̃` satisfies
`Frag_ε(x_{t+1}, D) ≤ √2 * √ε + C₂ * √ε̃ + KL(x⋆_D ‖ x_t) / η_t + Δ_opt`. -/
theorem fragility_control_via_trust_decay {d : ℕ} {𝓩 : Type*} [MeasurableSpace 𝓩]
    {ell : StdSimplex ℝ (Fin d) → 𝓩 → ℝ} (hell_meas : ∀ x, Measurable (ell x))
    (hell_mem : ∀ x z, ell x z ∈ Icc (0 : ℝ) 1)
    {D : Measure 𝓩} [IsProbabilityMeasure D]
    {x_t x_next xStar : StdSimplex ℝ (Fin d)}
    (hx_t_pos : ∀ i : Fin d, 0 < x_t.weights i)
    (hmin : IsMinOn (expectedLoss ell D) Set.univ xStar)
    {g_t σ_t : Fin d → ℝ}
    (hsubgrad : expectedLoss ell D x_next - expectedLoss ell D xStar ≤
      ∑ i : Fin d, g_t i * (x_next.weights i - xStar.weights i))
    {B η_t lam_t Δ_opt C₂ epsTilde : ℝ}
    (hη_t : 0 < η_t) (hlam_t : 0 ≤ lam_t) (hB : 0 ≤ B)
    (hσ : ∀ i : Fin d, |σ_t i| ≤ B)
    (hopt :
      (∑ i : Fin d, (g_t i + lam_t * σ_t i) * x_next.weights i) +
        (1 / η_t) * discreteKLDiv x_next.weights x_t.weights ≤
      (∑ i : Fin d, (g_t i + lam_t * σ_t i) * xStar.weights i) +
        (1 / η_t) * discreteKLDiv xStar.weights x_t.weights + Δ_opt)
    (hcalib : 2 * lam_t * B ≤ C₂ * Real.sqrt epsTilde)
    {ε : ℝ} (hε : 0 ≤ ε) :
    fragility ell Set.univ ε x_next D ≤
      Real.sqrt (2 : ℝ) * Real.sqrt ε + C₂ * Real.sqrt epsTilde +
        (discreteKLDiv xStar.weights x_t.weights / η_t + Δ_opt) := by
  have hX_ne : (Set.univ : Set (StdSimplex ℝ (Fin d))).Nonempty := ⟨xStar, trivial⟩
  have hkl_next_nonneg : 0 ≤ discreteKLDiv x_next.weights x_t.weights := by
    refine discreteKLDiv_nonneg x_next.weights_nonneg (fun i ↦ x_t.weights_nonneg i)
      x_next.total_of_fintype x_t.total_of_fintype ?_
    intro i hi
    exact absurd hi (hx_t_pos i).ne'
  have hprox : ∑ i : Fin d, (g_t i + lam_t * σ_t i) * (x_next.weights i - xStar.weights i) ≤
      discreteKLDiv xStar.weights x_t.weights / η_t + Δ_opt := by
    have hsum_sub :
        ∑ i : Fin d, (g_t i + lam_t * σ_t i) * (x_next.weights i - xStar.weights i) =
          (∑ i : Fin d, (g_t i + lam_t * σ_t i) * x_next.weights i) -
            (∑ i : Fin d, (g_t i + lam_t * σ_t i) * xStar.weights i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hdiv_next : 0 ≤ (1 / η_t) * discreteKLDiv x_next.weights x_t.weights :=
      mul_nonneg (one_div_nonneg.mpr hη_t.le) hkl_next_nonneg
    have hdiv_star :
        (1 / η_t) * discreteKLDiv xStar.weights x_t.weights =
          discreteKLDiv xStar.weights x_t.weights / η_t := by ring
    linarith
  have h_l1_le : ∑ i : Fin d, |xStar.weights i - x_next.weights i| ≤ 2 := by
    calc
      ∑ i : Fin d, |xStar.weights i - x_next.weights i|
        ≤ ∑ i : Fin d, (xStar.weights i + x_next.weights i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_le]
          constructor <;> linarith [xStar.weights_nonneg i, x_next.weights_nonneg i]
      _ = (∑ i : Fin d, xStar.weights i) + (∑ i : Fin d, x_next.weights i) :=
          Finset.sum_add_distrib
      _ = 1 + 1 := by rw [xStar.total_of_fintype, x_next.total_of_fintype]
      _ = 2 := by norm_num
  have h_stress_inner :
      lam_t * ∑ i : Fin d, σ_t i * (xStar.weights i - x_next.weights i) ≤ 2 * lam_t * B := by
    have hsum_le : ∑ i : Fin d, σ_t i * (xStar.weights i - x_next.weights i) ≤ 2 * B := by
      calc
        ∑ i : Fin d, σ_t i * (xStar.weights i - x_next.weights i)
          ≤ ∑ i : Fin d, |σ_t i * (xStar.weights i - x_next.weights i)| :=
            Finset.sum_le_sum fun i _ ↦ le_abs_self _
        _ ≤ ∑ i : Fin d, B * |xStar.weights i - x_next.weights i| := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hσ i) (abs_nonneg _)
        _ = B * ∑ i : Fin d, |xStar.weights i - x_next.weights i| := (Finset.mul_sum _ _ _).symm
        _ ≤ B * 2 := mul_le_mul_of_nonneg_left h_l1_le hB
        _ = 2 * B := mul_comm _ _
    calc
      lam_t * ∑ i : Fin d, σ_t i * (xStar.weights i - x_next.weights i)
        ≤ lam_t * (2 * B) := mul_le_mul_of_nonneg_left hsum_le hlam_t
      _ = 2 * lam_t * B := by ring
  have h_excess_D : excessRisk ell Set.univ D x_next ≤
      C₂ * Real.sqrt epsTilde +
        (discreteKLDiv xStar.weights x_t.weights / η_t + Δ_opt) := by
    have h_inf_eq :
        sInf (expectedLoss ell D '' Set.univ) = expectedLoss ell D xStar := by
      refine le_antisymm
        (csInf_le ⟨0, by rintro _ ⟨u, _, rfl⟩; exact integral_nonneg fun z ↦ (hell_mem u z).1⟩
          ⟨xStar, trivial, rfl⟩) ?_
      refine le_csInf (hX_ne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hmin hu
    have h_rearr : ∑ i : Fin d, g_t i * (x_next.weights i - xStar.weights i) =
        (∑ i : Fin d, (g_t i + lam_t * σ_t i) * (x_next.weights i - xStar.weights i)) +
          lam_t * ∑ i : Fin d, σ_t i * (xStar.weights i - x_next.weights i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    unfold excessRisk
    rw [h_inf_eq]
    linarith
  have h_set_ne : { r : ℝ | ∃ (D' : Measure 𝓩) (_ : IsProbabilityMeasure D'),
      klDiv D' D ≤ ENNReal.ofReal ε ∧ r = excessRisk ell Set.univ D' x_next }.Nonempty :=
    ⟨excessRisk ell Set.univ D x_next, D, inferInstance, by simp, rfl⟩
  refine csSup_le h_set_ne ?_
  rintro r ⟨D', hD'_prob, hkl, rfl⟩
  have h1 := excessRisk_le_add_sqrt_two_mul hell_meas hell_mem hX_ne hε hkl x_next
  linarith

end Papers.arxiv_2510_15222
