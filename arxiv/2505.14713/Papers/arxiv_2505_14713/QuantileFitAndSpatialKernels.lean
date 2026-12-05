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

public import PaperLib.Analysis.Fourier.MaternKernel
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import Papers.arxiv_2505_14713.MarginalFunctions

import PaperLib.Analysis.PositiveDefinite.StrictPosDef
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Quantile Fitting, MVN Simulation, and Anisotropic Spatial Kernels

Formalization of Sections 6.1, 6.3, 6.4, and Supplement S4 of `arXiv:2505.14713v1` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Section 6.1**: synthetic sampling `x = exp_κ(μ + σ y)`, initializers `μ₀`, `σ₀` (Eq. 55),
   95%-quantile profile `σ̂(κ)`, and cost `u(κ)` (Eq. 56).
2. **Section 6.3**: MVN simulation via `CFC.sqrt C_Y` and `IsKappaLogNormalProcess` realizations.
3. **Section 6.4 & S4**: metric `M⁻¹(ρ, φ)` (Eq. 58b), anisotropic exponential kernel (Eq. 58a)
   with nugget noise, and anisotropic Matérn kernel (Eq. 98) with strict PD and `ν = 1/2, 3/2`.

## Formalization Notes
None; Eq. (55) requires `p_m ≠ 1 / 2` (`erf⁻¹(0) = 0`), and Section 6.3 `x = exp_κ(μ + σ y)` yields
covariance `C_Y` when `σ² = 1` or `A * Aᵀ = ρ_Y`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2505_14713

/-! ### 1. Synthetic data generation and quantile fitting (Section 6.1) -/

private lemma sqrt_two_mul_sq_of_nonneg {σ : ℝ} (hσ : 0 ≤ σ) : √(2 * σ ^ 2) = σ * √2 := by
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hσ, mul_comm]

/-- Pushforward of `gaussianReal 0 1` under `y ↦ exp_κ(μ + σ * y)` is `κLN(μ, σ², κ)`. -/
theorem map_kappaExp_add_mul_gaussianReal (μ σ κ : ℝ) :
    (gaussianReal 0 1).map (fun y ↦ Real.kappaExp κ (μ + σ * y)) =
      kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; change _ = kappaLogNormalMeasure μ v κ
  have haff : (gaussianReal 0 1).map (fun y ↦ μ + σ * y) = gaussianReal μ v := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, show μ + σ * 0 = μ by ring,
      show NNReal.mk (σ ^ 2) (sq_nonneg σ) * 1 = v from Subtype.ext (mul_one _)]
  rw [show (fun y ↦ Real.kappaExp κ (μ + σ * y)) = Real.kappaExp κ ∘ (fun y ↦ μ + σ * y)
      from rfl, ← Measure.map_map (Real.measurable_kappaExp κ) (by fun_prop), haff,
    kappaLogNormalMeasure_def]

/-- A synthetic variate `exp_κ(μ + σ * Y ω)` from `Y ~ N(0, 1)` follows `κLN(μ, σ², κ)`. -/
theorem isKappaLogNormalRV_kappaExp_add_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P) (μ σ κ : ℝ) :
    IsKappaLogNormalRV (fun ω ↦ Real.kappaExp κ (μ + σ * Y ω)) P μ ⟨σ ^ 2, sq_nonneg σ⟩ κ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change IsKappaLogNormalRV (fun ω ↦ Real.kappaExp κ (μ + σ * Y ω)) P μ v κ
  rw [isKappaLogNormalRV_iff]
  have hm : Measurable (fun y ↦ Real.kappaExp κ (μ + σ * y)) :=
    (Real.measurable_kappaExp κ).comp (by fun_prop)
  refine ⟨hm.comp_aemeasurable hY.aemeasurable, ?_⟩
  change P.map ((fun y ↦ Real.kappaExp κ (μ + σ * y)) ∘ Y) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hY.aemeasurable, hY.map_eq]
  exact map_kappaExp_add_mul_gaussianReal μ σ κ

/-- Vector `x = exp_κ(μ + σ * y)` maps i.i.d. `N(0, 1)` to i.i.d. `κLN(μ, σ², κ)` variates. -/
theorem iIndepFun_kappaExp_add_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {Y : Fin N → Ω → ℝ} (hInd : iIndepFun Y P) (hY : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P)
    (μ σ κ : ℝ) :
    (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).map
        (fun y i ↦ Real.kappaExp κ (μ + σ * y i)) =
      (Measure.pi fun _ : Fin N ↦ kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ) ∧
      iIndepFun (fun i ω ↦ Real.kappaExp κ (μ + σ * Y i ω)) P ∧
      ∀ i, IsKappaLogNormalRV (fun ω ↦ Real.kappaExp κ (μ + σ * Y i ω)) P
        μ ⟨σ ^ 2, sq_nonneg σ⟩ κ :=
  ⟨by simpa only [map_kappaExp_add_mul_gaussianReal] using Measure.pi_map_pi
        (μ := fun _ : Fin N ↦ gaussianReal 0 1) (f := fun _ y ↦ Real.kappaExp κ (μ + σ * y))
        (fun _ ↦ by fun_prop),
    hInd.comp (fun _ y ↦ Real.kappaExp κ (μ + σ * y)) (fun _ ↦ by fun_prop),
    fun i ↦ isKappaLogNormalRV_kappaExp_add_mul (hY i) μ σ κ⟩

/-- Median-based location estimator `μ̂(κ) = ln_κ(μ̂_{0.5})` (Section 6.1). -/
def kappaLogNormalMuEstimate (m05 κ : ℝ) : ℝ := Real.kappaLog κ m05

/-- Definitional unfolding of `kappaLogNormalMuEstimate`. -/
theorem kappaLogNormalMuEstimate_def (m05 κ : ℝ) :
    kappaLogNormalMuEstimate m05 κ = Real.kappaLog κ m05 := by rfl

/-- Evaluating `kappaLogNormalMuEstimate` at `kappaLogNormalMedian μ κ` recovers `μ`. -/
@[simp] theorem kappaLogNormalMuEstimate_median (μ κ : ℝ) :
    kappaLogNormalMuEstimate (kappaLogNormalMedian μ κ) κ = μ := by
  rw [kappaLogNormalMuEstimate_def, kappaLogNormalMedian_def, Real.kappaLog_kappaExp]

/-- Average quantile-based scale estimator `σ₀` (Eq. 55). -/
def kappaLogNormalSigmaInit {M : ℕ} (qHat p : Fin M → ℝ) (κ₀ μ₀ : ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, (Real.kappaLog κ₀ (qHat m) - μ₀) / (√2 * Real.erfInv (2 * p m - 1))

/-- Definitional unfolding of `kappaLogNormalSigmaInit`. -/
theorem kappaLogNormalSigmaInit_def {M : ℕ} (qHat p : Fin M → ℝ) (κ₀ μ₀ : ℝ) :
    kappaLogNormalSigmaInit qHat p κ₀ μ₀ = (1 / (M : ℝ)) * ∑ m : Fin M,
      (Real.kappaLog κ₀ (qHat m) - μ₀) / (√2 * Real.erfInv (2 * p m - 1)) := by rfl

/-- At `p = 1 / 2`, the denominator factor `Real.erfInv (2 * p - 1)` in Eq. (55) vanishes. -/
theorem erfInv_two_mul_half_sub_one : Real.erfInv (2 * (1 / 2 : ℝ) - 1) = 0 := by
  norm_num [Real.erfInv_zero]

/-- Exact quantile inversion `(ln_κ(Q_X(p)) - μ) / (√2 * erf⁻¹(2p - 1)) = σ` for `0 ≤ σ`,
`p ∈ (0, 1) \ {1 / 2}`. -/
theorem kappaLog_quantile_sub_div_erfInv (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (κ : ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hp_half : p ≠ 1 / 2) :
    (Real.kappaLog κ (kappaLogNormalQuantile μ σ κ p) - μ) /
      (√2 * Real.erfInv (2 * p - 1)) = σ := by
  have hy : 2 * p - 1 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have herf : Real.erfInv (2 * p - 1) ≠ 0 := fun h0 ↦ by
    rw [Real.erfInv_eq_iff hy, TauCeti.Real.erf_zero] at h0; exact hp_half (by linarith)
  have hsqrt : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  rw [kappaLogNormalQuantile_def, Real.kappaLog_kappaExp, sqrt_two_mul_sq_of_nonneg hσ]
  field_simp [herf, hsqrt]; ring

/-- On exact `κLN(μ, σ², κ₀)` quantiles at `M > 0` levels in `(0, 1) \ {1 / 2}` and median
initializer `μ₀`, `kappaLogNormalSigmaInit` (Eq. 55) recovers `σ`. -/
theorem kappaLogNormalSigmaInit_exact {M : ℕ} (hM : 0 < M) {p : Fin M → ℝ}
    (hp : ∀ m, p m ∈ Set.Ioo 0 1) (hp_half : ∀ m, p m ≠ 1 / 2) (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (κ₀ : ℝ) :
    kappaLogNormalSigmaInit (fun m ↦ kappaLogNormalQuantile μ σ κ₀ (p m)) p κ₀
        (kappaLogNormalMuEstimate (kappaLogNormalMedian μ κ₀) κ₀) = σ := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [kappaLogNormalSigmaInit_def, kappaLogNormalMuEstimate_median]
  simp_rw [kappaLog_quantile_sub_div_erfInv μ hσ κ₀ (hp _) (hp_half _)]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hM_ne]

/-- Profile scale estimator `σ̂(κ)` from median `m05` and 95% quantile `q95` (L1424). -/
def kappaLogNormalSigma95 (m05 q95 κ : ℝ) : ℝ :=
  (Real.kappaLog κ q95 - kappaLogNormalMuEstimate m05 κ) / (√2 * Real.erfInv (9 / 10 : ℝ))

/-- Definitional unfolding of `kappaLogNormalSigma95`. -/
theorem kappaLogNormalSigma95_def (m05 q95 κ : ℝ) :
    kappaLogNormalSigma95 m05 q95 κ = (Real.kappaLog κ q95 - kappaLogNormalMuEstimate m05 κ) /
      (√2 * Real.erfInv (9 / 10 : ℝ)) := by rfl

/-- On exact `κLN(μ, σ², κ)` median and 95% quantile, `kappaLogNormalSigma95` recovers `σ`. -/
@[simp] theorem kappaLogNormalSigma95_exact (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (κ : ℝ) :
    kappaLogNormalSigma95 (kappaLogNormalMedian μ κ) (kappaLogNormalQuantile μ σ κ (19 / 20)) κ =
      σ := by
  rw [kappaLogNormalSigma95_def, kappaLogNormalMuEstimate_median]
  have hq := kappaLog_quantile_sub_div_erfInv μ hσ κ
    (p := (19 / 20 : ℝ)) ⟨by norm_num, by norm_num⟩ (by norm_num)
  norm_num at hq; exact hq

/-- Univariate quantile-fitting cost function `u(κ)` (Eq. 56). -/
def kappaLogNormalQuantileCost {M : ℕ} (qHat p : Fin M → ℝ) (m05 q95 κ : ℝ) : ℝ :=
  √(∑ m : Fin M, (qHat m - kappaLogNormalQuantile (kappaLogNormalMuEstimate m05 κ)
    (kappaLogNormalSigma95 m05 q95 κ) κ (p m)) ^ 2)

/-- Definitional unfolding of `kappaLogNormalQuantileCost`. -/
theorem kappaLogNormalQuantileCost_def {M : ℕ} (qHat p : Fin M → ℝ) (m05 q95 κ : ℝ) :
    kappaLogNormalQuantileCost qHat p m05 q95 κ = √(∑ m : Fin M, (qHat m -
      kappaLogNormalQuantile (kappaLogNormalMuEstimate m05 κ)
        (kappaLogNormalSigma95 m05 q95 κ) κ (p m)) ^ 2) := by rfl

/-- `kappaLogNormalQuantileCost` vanishes at `κ` iff every `qHat m` matches the fitted quantile. -/
theorem kappaLogNormalQuantileCost_eq_zero_iff {M : ℕ} (qHat p : Fin M → ℝ) (m05 q95 κ : ℝ) :
    kappaLogNormalQuantileCost qHat p m05 q95 κ = 0 ↔
      ∀ m : Fin M, qHat m = kappaLogNormalQuantile (kappaLogNormalMuEstimate m05 κ)
        (kappaLogNormalSigma95 m05 q95 κ) κ (p m) := by
  rw [kappaLogNormalQuantileCost_def,
    Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]; simp [sub_eq_zero]

/-- On exact `κLN(μ, σ², κ)` quantiles (`0 ≤ σ`), `u(κ) = 0` and minimizes `u` on `[0, κMax]`. -/
theorem isMinOn_kappaLogNormalQuantileCost {M : ℕ} (p : Fin M → ℝ) (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (κ κMax : ℝ) :
    kappaLogNormalQuantileCost (fun m ↦ kappaLogNormalQuantile μ σ κ (p m)) p
        (kappaLogNormalMedian μ κ) (kappaLogNormalQuantile μ σ κ (19 / 20)) κ = 0 ∧
      IsMinOn (kappaLogNormalQuantileCost (fun m ↦ kappaLogNormalQuantile μ σ κ (p m)) p
        (kappaLogNormalMedian μ κ) (kappaLogNormalQuantile μ σ κ (19 / 20)))
        (Set.Icc 0 κMax) κ :=
  have hzero : kappaLogNormalQuantileCost (fun m ↦ kappaLogNormalQuantile μ σ κ (p m)) p
      (kappaLogNormalMedian μ κ) (kappaLogNormalQuantile μ σ κ (19 / 20)) κ = 0 :=
    (kappaLogNormalQuantileCost_eq_zero_iff _ _ _ _ _).mpr fun m ↦ by
      rw [kappaLogNormalMuEstimate_median, kappaLogNormalSigma95_exact μ hσ κ]
  ⟨hzero, fun κ' _ ↦ hzero ▸ Real.sqrt_nonneg _⟩

/-- End-to-end quantile-fitting recovery via `kappaLogNormalQuantile_cdf`: positive `m05`,
`q95`, `qHat` inverting the `κLN(μ, σ², κ)` CDF at `1/2`, `19/20`, and `p m ∈ (0, 1) \ {1/2}`
make `u(κ) = 0`, minimize `u` on `[0, κMax]`, and recover `(μ, σ)`. -/
theorem quantileFit_recovery_of_cdf_eq {M : ℕ} (hM : 0 < M) {p qHat : Fin M → ℝ}
    (hp : ∀ m, p m ∈ Set.Ioo 0 1) (hp_half : ∀ m, p m ≠ 1 / 2)
    {μ σ : ℝ} (hσ : 0 < σ) (κ κMax : ℝ) {m05 q95 : ℝ}
    (hm05_pos : 0 < m05) (hq95_pos : 0 < q95) (hq_pos : ∀ m, 0 < qHat m)
    (hm05_cdf : cdf (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ) m05 = 1 / 2)
    (hq95_cdf : cdf (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ) q95 = 19 / 20)
    (hq_cdf : ∀ m, cdf (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ) (qHat m) = p m) :
    kappaLogNormalMuEstimate m05 κ = μ ∧ kappaLogNormalSigma95 m05 q95 κ = σ ∧
      kappaLogNormalSigmaInit qHat p κ (kappaLogNormalMuEstimate m05 κ) = σ ∧
      kappaLogNormalQuantileCost qHat p m05 q95 κ = 0 ∧
      IsMinOn (kappaLogNormalQuantileCost qHat p m05 q95) (Set.Icc 0 κMax) κ := by
  have hm05_eq : m05 = kappaLogNormalMedian μ κ := by
    simpa [hm05_cdf, kappaLogNormalQuantile_half] using
      (kappaLogNormalQuantile_cdf μ hσ κ hm05_pos).symm
  have hq95_eq : q95 = kappaLogNormalQuantile μ σ κ (19 / 20) := by
    simpa [hq95_cdf] using (kappaLogNormalQuantile_cdf μ hσ κ hq95_pos).symm
  have hq_eq : qHat = fun m ↦ kappaLogNormalQuantile μ σ κ (p m) := funext fun m ↦ by
    simpa [hq_cdf m] using (kappaLogNormalQuantile_cdf μ hσ κ (hq_pos m)).symm
  subst hm05_eq hq95_eq hq_eq
  obtain ⟨hzero, hmin⟩ := isMinOn_kappaLogNormalQuantileCost p μ hσ.le κ κMax
  exact ⟨kappaLogNormalMuEstimate_median μ κ, kappaLogNormalSigma95_exact μ hσ.le κ,
    kappaLogNormalSigmaInit_exact hM hp hp_half μ hσ.le κ, hzero, hmin⟩

/-! ### 2. MVN simulation via principal matrix square root (Section 6.3) -/

/-- Principal square-root factorization of `C_Y`: PSD, symmetric, and `A * Aᵀ = C_Y` for
`C_Y.PosSemidef`, plus `PosDef` and `IsUnit` for `C_Y.PosDef`. -/
theorem sqrt_factorization {ι : Type*} [Fintype ι] [DecidableEq ι] (C_Y : Matrix ι ι ℝ) :
    (C_Y.PosSemidef → (CFC.sqrt C_Y).PosSemidef ∧ (CFC.sqrt C_Y)ᵀ = CFC.sqrt C_Y ∧
        CFC.sqrt C_Y * (CFC.sqrt C_Y)ᵀ = C_Y) ∧
      (C_Y.PosDef → (CFC.sqrt C_Y).PosDef ∧ IsUnit (CFC.sqrt C_Y)) := by
  refine ⟨fun hC ↦ ?_, fun hC ↦ ?_⟩
  · have hpsd : (CFC.sqrt C_Y).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C_Y)
    exact ⟨hpsd, by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hpsd.isHermitian.eq],
      hC.sqrt_mul_transpose_sqrt⟩
  · have hsq : CFC.sqrt C_Y * CFC.sqrt C_Y = C_Y := CFC.sqrt_mul_sqrt_self C_Y hC.posSemidef.nonneg
    have hdet_ne : (CFC.sqrt C_Y).det ≠ 0 := fun h0 ↦ by
      have hpos := hC.det_pos
      rw [← hsq, Matrix.det_mul, h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
    have hunit : IsUnit (CFC.sqrt C_Y) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet_ne.isUnit
    exact ⟨Matrix.posDef_iff_posSemidef_and_mulVec_injective.mpr
      ⟨Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C_Y),
        Matrix.mulVec_injective_iff_isUnit.mpr hunit⟩, hunit⟩

/-- Pushforward of `stdGaussian` along `A` (`A * Aᵀ = C_Y`), and of i.i.d. `N(0, 1)` along
`CFC.sqrt C_Y`. -/
theorem map_toEuclideanCLM_mvn_laws {ι : Type*} [Fintype ι] [DecidableEq ι] (C_Y : Matrix ι ι ℝ) :
    (∀ A : Matrix ι ι ℝ, A * Aᵀ = C_Y →
      (stdGaussian (EuclideanSpace ℝ ι)).map (Matrix.toEuclideanCLM (𝕜 := ℝ) A) =
        multivariateGaussian 0 C_Y) ∧
    ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
        (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C_Y) (WithLp.toLp 2 z)) =
      multivariateGaussian 0 C_Y) := by
  refine ⟨fun A hfac ↦ ?_, ?_⟩
  · have haff := TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (Matrix.PosSemidef.one (n := ι) (R := ℝ)) A 0
    have hfun : (fun x : EuclideanSpace ℝ ι ↦ A.toEuclideanLin x + 0) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) A := by ext x i; simp [Matrix.toEuclideanCLM_apply]
    rwa [multivariateGaussian_zero_one, hfun, map_zero, zero_add, Matrix.mul_one, hfac] at haff
  · rw [show (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C_Y) (WithLp.toLp 2 z)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C_Y) ∘ WithLp.toLp 2 from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian,
      ← TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt C_Y]

private theorem isMeanCovGaussianProcess_of_hasLaw_multivariateGaussian
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {Y : ι → Ω → ℝ} {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hY : HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ Y i ω) (multivariateGaussian m S) P) :
    IsMeanCovGaussianProcess Y (fun i ↦ m i) (fun i j ↦ S i j) P := by
  rw [isMeanCovGaussianProcess_iff]; refine ⟨⟨fun I ↦ ?_⟩, fun i ↦ ?_, fun i j ↦ ?_⟩
  · let L : EuclideanSpace ℝ ι →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun i : I ↦ EuclideanSpace.proj i.1
    rw [show (fun ω ↦ I.restrict (Y · ω)) = L ∘ fun ω ↦ WithLp.toLp 2 fun i ↦ Y i ω from rfl]
    exact hY.hasGaussianLaw.map L
  · have hm : AEStronglyMeasurable (fun z : EuclideanSpace ℝ ι ↦ z i)
        (P.map fun ω ↦ WithLp.toLp 2 fun k ↦ Y k ω) := by fun_prop
    rw [show (∫ ω, Y i ω ∂P) =
        ∫ ω, (fun z : EuclideanSpace ℝ ι ↦ z i) (WithLp.toLp 2 fun k ↦ Y k ω) ∂P from rfl,
      ← integral_map hY.aemeasurable hm, hY.map_eq]
    exact TauCeti.Probability.integral_eval_multivariateGaussian m S i
  · have hi : Y i = (fun z : EuclideanSpace ℝ ι ↦ z i) ∘ fun ω ↦ WithLp.toLp 2 fun k ↦ Y k ω := rfl
    have hj : Y j = (fun z : EuclideanSpace ℝ ι ↦ z j) ∘ fun ω ↦ WithLp.toLp 2 fun k ↦ Y k ω := rfl
    rw [hi, hj, ← covariance_map (by fun_prop) (by fun_prop) hY.aemeasurable, hY.map_eq]
    have hij := congrArg (fun M : Matrix ι ι ℝ ↦ M i j)
      (TauCeti.Probability.covMatrix_multivariateGaussian m hS)
    rwa [TauCeti.covMatrix_apply] at hij

/-- Given `A * Aᵀ = C_Y` (`C_Y.PosSemidef`), `x = exp_κ(μ + A *ᵥ z)` realizes a `κ`-lognormal
process with latent Gaussian law `multivariateGaussian (toLp 2 fun _ ↦ μ) C_Y`. -/
theorem mvnSimulation_isKappaLogNormalProcess {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A C_Y : Matrix ι ι ℝ} (hC : C_Y.PosSemidef) (hfac : A * Aᵀ = C_Y) (μ κ : ℝ) :
    let P := stdGaussian (EuclideanSpace ℝ ι)
    let Y : ι → EuclideanSpace ℝ ι → ℝ := fun i z ↦ μ + Matrix.toEuclideanCLM (𝕜 := ℝ) A z i
    let X : ι → EuclideanSpace ℝ ι → ℝ := fun i z ↦ Real.kappaExp κ (Y i z)
    HasLaw (fun z ↦ WithLp.toLp 2 fun i ↦ Y i z)
        (multivariateGaussian (WithLp.toLp 2 fun _ ↦ μ) C_Y) P ∧
      IsMeanCovGaussianProcess Y (fun _ ↦ μ) C_Y P ∧
      IsKappaLogNormalProcess X P (fun _ ↦ μ) C_Y κ ∧
      HasLaw (fun z ↦ WithLp.toLp 2 fun i ↦ Real.kappaLog κ (X i z))
        (multivariateGaussian (WithLp.toLp 2 fun _ ↦ μ) C_Y) P := by
  intro P Y X; let mVec : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ μ
  have hMapY : P.map (fun z ↦ WithLp.toLp 2 fun i ↦ Y i z) = multivariateGaussian mVec C_Y := by
    have hcomp : (fun z ↦ WithLp.toLp 2 fun i ↦ Y i z) =
        (fun w : EuclideanSpace ℝ ι ↦ mVec + w) ∘ Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
      ext z i; simp [Y, mVec]
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      (map_toEuclideanCLM_mvn_laws C_Y).1 A hfac]; simp
  have hLawY : HasLaw (fun z ↦ WithLp.toLp 2 fun i ↦ Y i z) (multivariateGaussian mVec C_Y) P :=
    ⟨by fun_prop, hMapY⟩
  have hMC := isMeanCovGaussianProcess_of_hasLaw_multivariateGaussian hC hLawY
  have hinv : (fun z ↦ WithLp.toLp 2 fun i ↦ Real.kappaLog κ (X i z)) =
      fun z ↦ WithLp.toLp 2 fun i ↦ Y i z := by ext z i; simp [X, Real.kappaLog_kappaExp]
  have hKLP : IsKappaLogNormalProcess X P (fun _ ↦ μ) C_Y κ := by
    change IsKappaLogNormalProcess X P (fun _ ↦ μ) (fun i j ↦ C_Y i j) κ
    rw [isKappaLogNormalProcess_def]; exact ⟨Y, hMC, fun _ _ ↦ rfl⟩
  exact ⟨hLawY, hMC, hKLP, hinv ▸ hLawY⟩

/-- MVN simulation with `A = CFC.sqrt C_Y`, plus correlation-factorized (`C_Y = σ² • ρ_Y`) and
scaled (`σ • A`) realizations (L1563–1572). -/
theorem mvnSimulation_sqrt_and_corr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (μ σ κ : ℝ) :
    let P := stdGaussian (EuclideanSpace ℝ ι)
    let X₁ : ι → EuclideanSpace ℝ ι → ℝ :=
      fun i z ↦ Real.kappaExp κ (μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z i)
    let X₂ : ι → EuclideanSpace ℝ ι → ℝ :=
      fun i z ↦ Real.kappaExp κ (μ + σ * Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z i)
    IsKappaLogNormalProcess X₁ P (fun _ ↦ μ) S κ ∧
      HasLaw (fun z ↦ WithLp.toLp 2 fun i ↦ Real.kappaLog κ (X₁ i z))
        (multivariateGaussian (WithLp.toLp 2 fun _ ↦ μ) S) P ∧
      IsKappaLogNormalProcess X₂ P (fun _ ↦ μ) (σ ^ 2 • S) κ ∧
      HasLaw (fun z ↦ WithLp.toLp 2 fun i ↦ Real.kappaLog κ (X₂ i z))
        (multivariateGaussian (WithLp.toLp 2 fun _ ↦ μ) (σ ^ 2 • S)) P := by
  intro P X₁ X₂
  have h₁ := mvnSimulation_isKappaLogNormalProcess hS hS.sqrt_mul_transpose_sqrt μ κ
  have hfac : (σ • CFC.sqrt S) * (σ • CFC.sqrt S)ᵀ = σ ^ 2 • S := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
      hS.sqrt_mul_transpose_sqrt]
  have h₂ := mvnSimulation_isKappaLogNormalProcess (hS.smul (sq_nonneg σ)) hfac μ κ
  have hX₂ : X₂ = fun i z ↦ Real.kappaExp κ (μ + Matrix.toEuclideanCLM (𝕜 := ℝ)
      (σ • CFC.sqrt S) z i) := by ext i z; simp [X₂, map_smul]
  rw [hX₂]; exact ⟨h₁.2.2.1, h₁.2.2.2, h₂.2.2.1, h₂.2.2.2⟩

/-! ### 3. Anisotropic exponential kernel on `ℝ²` (Section 6.4) -/

/-- Combined rotation-and-rescaling metric matrix `M⁻¹(ρ, φ)` (Eq. 58b). -/
def anisoMetricMatrix (ρ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos φ ^ 2 + (1 / ρ ^ 2) * Real.sin φ ^ 2
    | 0, 1 => Real.cos φ * Real.sin φ * (1 - 1 / ρ ^ 2)
    | 1, 0 => Real.cos φ * Real.sin φ * (1 - 1 / ρ ^ 2)
    | 1, 1 => Real.sin φ ^ 2 + (1 / ρ ^ 2) * Real.cos φ ^ 2

/-- Definitional unfolding of `anisoMetricMatrix`. -/
theorem anisoMetricMatrix_def (ρ φ : ℝ) :
    anisoMetricMatrix ρ φ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Real.cos φ ^ 2 + (1 / ρ ^ 2) * Real.sin φ ^ 2
      | 0, 1 => Real.cos φ * Real.sin φ * (1 - 1 / ρ ^ 2)
      | 1, 0 => Real.cos φ * Real.sin φ * (1 - 1 / ρ ^ 2)
      | 1, 1 => Real.sin φ ^ 2 + (1 / ρ ^ 2) * Real.cos φ ^ 2 := by rfl

private def anisoTransformMatrix (ρ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos φ | 0, 1 => Real.sin φ
    | 1, 0 => -(Real.sin φ / ρ) | 1, 1 => Real.cos φ / ρ

/-- Whitening linear map `L(ρ, φ)` rotating by `φ` and scaling the second axis by `ρ⁻¹`. -/
def anisoTransform (ρ φ : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (anisoTransformMatrix ρ φ).toEuclideanLin

/-- Definitional unfolding of `anisoTransform`. -/
theorem anisoTransform_def (ρ φ : ℝ) :
    anisoTransform ρ φ = (Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Real.cos φ | 0, 1 => Real.sin φ
      | 1, 0 => -(Real.sin φ / ρ) | 1, 1 => Real.cos φ / ρ).toEuclideanLin := by rfl

private lemma anisoMetricMatrix_eq_transpose_mul (ρ φ : ℝ) :
    (anisoTransformMatrix ρ φ)ᵀ * anisoTransformMatrix ρ φ = anisoMetricMatrix ρ φ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, anisoTransformMatrix, anisoMetricMatrix_def] <;> ring

/-- At `ρ = 1` (isotropic limit), `anisoMetricMatrix 1 φ = 1`. -/
@[simp] theorem anisoMetricMatrix_one (φ : ℝ) : anisoMetricMatrix 1 φ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [anisoMetricMatrix_def, Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq]

/-- Quadratic-form `rᵀ M⁻¹(ρ, φ) r = ‖anisoTransform ρ φ r‖²` and elliptical distance. -/
theorem dotProduct_anisoMetricMatrix_mulVec (ρ φ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    r.ofLp ⬝ᵥ (anisoMetricMatrix ρ φ) *ᵥ r.ofLp = ‖anisoTransform ρ φ r‖ ^ 2 ∧
      √(r.ofLp ⬝ᵥ (anisoMetricMatrix ρ φ) *ᵥ r.ofLp) = ‖anisoTransform ρ φ r‖ := by
  have hq : r.ofLp ⬝ᵥ (anisoMetricMatrix ρ φ) *ᵥ r.ofLp = ‖anisoTransform ρ φ r‖ ^ 2 := by
    rw [← anisoMetricMatrix_eq_transpose_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, EuclideanSpace.norm_sq_eq]
    simp [anisoTransform, anisoTransformMatrix, dotProduct, Fin.sum_univ_two, sq,
      Matrix.toLpLin_apply]
  exact ⟨hq, by rw [hq, Real.sqrt_sq (norm_nonneg _)]⟩

/-- When `ρ ≠ 0`, `anisoTransform ρ φ` is injective. -/
theorem anisoTransform_injective {ρ : ℝ} (hρ : ρ ≠ 0) (φ : ℝ) :
    Function.Injective (anisoTransform ρ φ) := by
  let invM : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos φ | 0, 1 => -(ρ * Real.sin φ)
    | 1, 0 => Real.sin φ | 1, 1 => ρ * Real.cos φ
  have hmul : invM * anisoTransformMatrix ρ φ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [invM, anisoTransformMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hρ]; exact Real.cos_sq_add_sin_sq φ
    · field_simp [hρ]; ring
    · field_simp [hρ]; ring
    · field_simp [hρ]; exact Real.sin_sq_add_cos_sq φ
  intro x y hxy
  have hlin : (anisoTransform ρ φ x).ofLp = (anisoTransform ρ φ y).ofLp := congrArg WithLp.ofLp hxy
  simp only [anisoTransform, Matrix.toLpLin_apply] at hlin
  have hmulv := congrArg (invM *ᵥ ·) hlin
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec,
    Matrix.one_mulVec] at hmulv
  exact WithLp.ofLp_injective 2 hmulv

/-- Symmetry, determinant `1 / ρ ^ 2`, `PosSemidef`, and `PosDef` (`ρ ≠ 0`) of
`anisoMetricMatrix ρ φ`. -/
theorem anisoMetricMatrix_properties (ρ φ : ℝ) :
    (anisoMetricMatrix ρ φ).IsSymm ∧ (anisoMetricMatrix ρ φ).det = 1 / ρ ^ 2 ∧
      (anisoMetricMatrix ρ φ).PosSemidef ∧ (ρ ≠ 0 → (anisoMetricMatrix ρ φ).PosDef) := by
  have hsym : (anisoMetricMatrix ρ φ).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [anisoMetricMatrix_def]
  have hdet : (anisoMetricMatrix ρ φ).det = 1 / ρ ^ 2 := by
    rw [Matrix.det_fin_two, anisoMetricMatrix_def]; simp only [Matrix.of_apply]
    calc (Real.cos φ ^ 2 + (1 / ρ ^ 2) * Real.sin φ ^ 2) *
            (Real.sin φ ^ 2 + (1 / ρ ^ 2) * Real.cos φ ^ 2) -
          (Real.cos φ * Real.sin φ * (1 - 1 / ρ ^ 2)) *
            (Real.cos φ * Real.sin φ * (1 - 1 / ρ ^ 2))
        = (Real.cos φ ^ 2 + Real.sin φ ^ 2) ^ 2 / ρ ^ 2 := by ring
      _ = 1 / ρ ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_pow]
  have hpsd : (anisoMetricMatrix ρ φ).PosSemidef := by
    rw [← anisoMetricMatrix_eq_transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  refine ⟨hsym, hdet, hpsd, fun hρ ↦ Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.conjTranspose_eq_transpose_of_trivial _).trans hsym) fun x hx ↦ ?_⟩
  have hne : anisoTransform ρ φ (WithLp.toLp 2 x) ≠ 0 := fun h0 ↦ hx <| congrArg WithLp.ofLp <|
    (anisoTransform_injective hρ φ) (h0.trans (map_zero _).symm)
  have hq : star x ⬝ᵥ (anisoMetricMatrix ρ φ) *ᵥ x =
      ‖anisoTransform ρ φ (WithLp.toLp 2 x)‖ ^ 2 := by
    simpa using (dotProduct_anisoMetricMatrix_mulVec ρ φ (WithLp.toLp 2 x)).1
  rw [hq]; exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- Anisotropic exponential correlation `ρ_Y(r) = exp(-√(rᵀ M⁻¹(ρ, φ) r) / ξ)` (Eq. 58a). -/
def anisoExpCorr (ρ φ ξ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-√(r.ofLp ⬝ᵥ (anisoMetricMatrix ρ φ) *ᵥ r.ofLp) / ξ)

/-- Definitional unfolding of `anisoExpCorr`. -/
theorem anisoExpCorr_def (ρ φ ξ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    anisoExpCorr ρ φ ξ r =
      Real.exp (-√(r.ofLp ⬝ᵥ (anisoMetricMatrix ρ φ) *ᵥ r.ofLp) / ξ) := by rfl

/-- Anisotropic exponential covariance kernel `C_Y(s, s') = σ² ρ_Y(s - s')`. -/
def anisoExpCovKernel (σ ρ φ ξ : ℝ) (s s' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  σ ^ 2 * anisoExpCorr ρ φ ξ (s - s')

/-- Definitional unfolding of `anisoExpCovKernel`. -/
theorem anisoExpCovKernel_def (σ ρ φ ξ : ℝ) (s s' : EuclideanSpace ℝ (Fin 2)) :
    anisoExpCovKernel σ ρ φ ξ s s' = σ ^ 2 * anisoExpCorr ρ φ ξ (s - s') := by rfl

/-- Reduction of `(s, s') ↦ anisoExpCorr ρ φ ξ (s - s')` to `RadialBasis.maternC0Kernel (1 / ξ)`. -/
theorem anisoExpCorr_eq_maternC0Kernel (ρ φ ξ : ℝ) (s s' : EuclideanSpace ℝ (Fin 2)) :
    anisoExpCorr ρ φ ξ (s - s') =
      RadialBasis.maternC0Kernel (1 / ξ) (anisoTransform ρ φ s) (anisoTransform ρ φ s') := by
  rw [anisoExpCorr_def, RadialBasis.maternC0Kernel_def, RadialBasis.maternC0Profile_def,
    (dotProduct_anisoMetricMatrix_mulVec ρ φ (s - s')).2, ← map_sub]; congr 1; ring

/-- Value of `anisoExpCorr` at zero lag. -/
@[simp] theorem anisoExpCorr_zero (ρ φ ξ : ℝ) :
    anisoExpCorr ρ φ ξ 0 = 1 := by simp [anisoExpCorr_def]

/-- Evenness of `anisoExpCorr`. -/
@[simp] theorem anisoExpCorr_neg (ρ φ ξ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    anisoExpCorr ρ φ ξ (-r) = anisoExpCorr ρ φ ξ r := by
  simp_rw [anisoExpCorr_def, (dotProduct_anisoMetricMatrix_mulVec ρ φ _).2, map_neg, norm_neg]

/-- Isotropic limit at `ρ = 1`: `anisoExpCorr 1 φ ξ r = Real.exp (-‖r‖ / ξ)`. -/
@[simp] theorem anisoExpCorr_one_left (φ ξ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    anisoExpCorr 1 φ ξ r = Real.exp (-‖r‖ / ξ) := by
  rw [anisoExpCorr_def, anisoMetricMatrix_one, Matrix.one_mulVec,
    show r.ofLp ⬝ᵥ r.ofLp = ‖r‖ ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Fin.sum_univ_two, sq],
    Real.sqrt_sq (norm_nonneg r)]

/-- Diagonal variance, symmetry, continuity, positivity, and unit bound (`0 ≤ ξ`) for the
anisotropic exponential kernel. -/
theorem anisoExp_regularity (σ ρ φ : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (s s' : EuclideanSpace ℝ (Fin 2)) :
    anisoExpCovKernel σ ρ φ ξ s s = σ ^ 2 ∧
      anisoExpCovKernel σ ρ φ ξ s s' = anisoExpCovKernel σ ρ φ ξ s' s ∧
      Continuous (anisoExpCorr ρ φ ξ) ∧
      ∀ r, 0 < anisoExpCorr ρ φ ξ r ∧ anisoExpCorr ρ φ ξ r ≤ 1 := by
  refine ⟨by simp [anisoExpCovKernel_def], ?_, ?_, fun r ↦ ⟨Real.exp_pos _, ?_⟩⟩
  · rw [anisoExpCovKernel_def, anisoExpCovKernel_def, ← neg_sub, anisoExpCorr_neg]
  · rw [show anisoExpCorr ρ φ ξ =
        fun r ↦ RadialBasis.maternC0Kernel (1 / ξ) (anisoTransform ρ φ r) 0 from funext fun r ↦ by
      simpa [sub_zero, map_zero] using anisoExpCorr_eq_maternC0Kernel ρ φ ξ r 0]
    exact (RadialBasis.continuous_maternC0Kernel (E := EuclideanSpace ℝ (Fin 2)) (1 / ξ)).comp
      ((anisoTransform ρ φ).continuous_of_finiteDimensional.prodMk continuous_const)
  · rw [anisoExpCorr_def, Real.exp_le_one_iff, neg_div]
    exact neg_nonpos.mpr (div_nonneg (Real.sqrt_nonneg _) hξ)

private lemma isStrictlyPosDefKernel_sq_mul {Ω : Type*} {K : Ω → Ω → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K) {σ : ℝ} (hσ : σ ≠ 0) :
    Matrix.IsStrictlyPosDefKernel (fun s s' ↦ σ ^ 2 * K s s') := by
  have hK' := Matrix.isStrictlyPosDefKernel_iff.mp hK
  refine Matrix.isStrictlyPosDefKernel_iff.mpr ⟨fun s s' ↦ by rw [hK'.1 s s'], fun N x hx c hc ↦ ?_⟩
  rw [show (∑ j, ∑ k, c j * c k * (σ ^ 2 * K (x j) (x k))) =
      σ ^ 2 * ∑ j, ∑ k, c j * c k * K (x j) (x k) by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact mul_pos (sq_pos_of_ne_zero hσ) (hK'.2 N x hx c hc)

/-- Positive semidefiniteness of `anisoExpCorr` and `anisoExpCovKernel` for `0 ≤ ξ`. -/
theorem posSemidef_anisoExpKernel (σ ρ φ : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Matrix.PosSemidef (fun s s' : EuclideanSpace ℝ (Fin 2) ↦ anisoExpCorr ρ φ ξ (s - s')) ∧
      Matrix.PosSemidef (anisoExpCovKernel σ ρ φ ξ) := by
  have hcorr : Matrix.PosSemidef
      (fun s s' : EuclideanSpace ℝ (Fin 2) ↦ anisoExpCorr ρ φ ξ (s - s')) := by
    simp_rw [anisoExpCorr_eq_maternC0Kernel]
    exact (RadialBasis.posSemidef_maternC0Kernel (V := EuclideanSpace ℝ (Fin 2))
      (one_div_nonneg.mpr hξ)).submatrix (anisoTransform ρ φ)
  exact ⟨hcorr, hcorr.smul (sq_nonneg σ)⟩

/-- Strict positive definiteness of `anisoExpCorr` and `anisoExpCovKernel` (`σ, ρ ≠ 0`, `ξ > 0`),
and `PosDef` Gram matrices (including nugget `σ_ε^2 • 1` for `P(s) = X(s) + ε(s)`). -/
theorem isStrictlyPosDef_anisoExpKernel {σ ρ : ℝ} (hσ : σ ≠ 0) (hρ : ρ ≠ 0) (φ : ℝ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    Matrix.IsStrictlyPosDefKernel
        (fun s s' : EuclideanSpace ℝ (Fin 2) ↦ anisoExpCorr ρ φ ξ (s - s')) ∧
      Matrix.IsStrictlyPosDefKernel (anisoExpCovKernel σ ρ φ ξ) ∧
      ∀ {ι : Type*} [DecidableEq ι] {sites : ι → EuclideanSpace ℝ (Fin 2)},
        Function.Injective sites → ∀ σ_ε : ℝ,
        (Matrix.of fun i j ↦ anisoExpCovKernel σ ρ φ ξ (sites i) (sites j)).PosDef ∧
        ((Matrix.of fun i j ↦ anisoExpCovKernel σ ρ φ ξ (sites i) (sites j)) +
          σ_ε ^ 2 • (1 : Matrix ι ι ℝ)).PosDef := by
  have hcorr : Matrix.IsStrictlyPosDefKernel
      (fun s s' : EuclideanSpace ℝ (Fin 2) ↦ anisoExpCorr ρ φ ξ (s - s')) := by
    simp_rw [anisoExpCorr_eq_maternC0Kernel]
    exact (RadialBasis.isStrictlyPosDefKernel_maternC0Kernel (V := EuclideanSpace ℝ (Fin 2))
      (one_div_pos.mpr hξ)).comp_injective (anisoTransform_injective hρ φ)
  have hcov := isStrictlyPosDefKernel_sq_mul hcorr hσ
  refine ⟨hcorr, hcov, fun hsites σ_ε ↦ ?_⟩
  have hpd := hcov.posDef_of_injective hsites
  exact ⟨hpd, hpd.add_posSemidef (Matrix.PosSemidef.one.smul (sq_nonneg σ_ε))⟩

/-! ### 4. Anisotropic Matérn kernel and `ν = 1 / 2` equivalence (Section 6.4 & Supplement S4) -/

/-- Anisotropic Matérn correlation `M_ν(√(2 ν) √(rᵀ M⁻¹(ρ, φ) r) / ξ)`
(Eq. 98). -/
def anisoMaternCorr (ν ρ φ ξ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.maternCorrelation ν (√(2 * ν) / ξ) (anisoTransform ρ φ r)

/-- Definitional unfolding of `anisoMaternCorr`. -/
theorem anisoMaternCorr_def (ν ρ φ ξ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    anisoMaternCorr ν ρ φ ξ r =
      Real.maternCorrelation ν (√(2 * ν) / ξ) (anisoTransform ρ φ r) := by rfl

/-- Anisotropic Matérn covariance kernel `C_Y(s, s') = σ² ρ_Mat(s - s')`
(Eq. 98). -/
def anisoMaternCovKernel (σ ν ρ φ ξ : ℝ) (s s' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  σ ^ 2 * anisoMaternCorr ν ρ φ ξ (s - s')

/-- Definitional unfolding of `anisoMaternCovKernel`. -/
theorem anisoMaternCovKernel_def (σ ν ρ φ ξ : ℝ) (s s' : EuclideanSpace ℝ (Fin 2)) :
    anisoMaternCovKernel σ ν ρ φ ξ s s' = σ ^ 2 * anisoMaternCorr ν ρ φ ξ (s - s') := by rfl

/-- Explicit Bessel formula of Supplement S4 Eq. (98) for `h ≠ 0`. -/
theorem anisoMaternCovKernel_eq_bessel (σ ν ρ φ ξ : ℝ) {s s' : EuclideanSpace ℝ (Fin 2)}
    (hh : √((s - s').ofLp ⬝ᵥ (anisoMetricMatrix ρ φ) *ᵥ (s - s').ofLp) ≠ 0) :
    let h := √((s - s').ofLp ⬝ᵥ (anisoMetricMatrix ρ φ) *ᵥ (s - s').ofLp)
    anisoMaternCovKernel σ ν ρ φ ξ s s' =
      σ ^ 2 * ((2 ^ (1 - ν) / Real.Gamma ν) * (√(2 * ν) * h / ξ) ^ ν *
        Real.besselK ν (√(2 * ν) * h / ξ)) := by
  intro h
  have hne : anisoTransform ρ φ (s - s') ≠ 0 := fun h0 ↦ hh <| by
    rw [(dotProduct_anisoMetricMatrix_mulVec ρ φ (s - s')).2, h0, norm_zero]
  rw [anisoMaternCovKernel_def, anisoMaternCorr_def,
    Real.maternCorrelation_of_ne_zero ν (√(2 * ν) / ξ) hne,
    ← (dotProduct_anisoMetricMatrix_mulVec ρ φ (s - s')).2,
    show √(2 * ν) / ξ * h = √(2 * ν) * h / ξ from div_mul_eq_mul_div _ _ _]

/-- At zero lag, `anisoMaternCorr ν ρ φ ξ 0 = 1`. -/
@[simp] theorem anisoMaternCorr_zero (ν ρ φ ξ : ℝ) : anisoMaternCorr ν ρ φ ξ 0 = 1 := by
  simp [anisoMaternCorr_def]

/-- Evenness of `anisoMaternCorr`. -/
@[simp] theorem anisoMaternCorr_neg (ν ρ φ ξ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    anisoMaternCorr ν ρ φ ξ (-r) = anisoMaternCorr ν ρ φ ξ r := by simp [anisoMaternCorr_def]

/-- Diagonal variance, symmetry, strict positivity, and continuity of the anisotropic Matérn
kernel (`0 < ν, 0 < ξ`). -/
theorem anisoMatern_regularity (σ : ℝ) {ν : ℝ} (hν : 0 < ν) (ρ φ : ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (s s' : EuclideanSpace ℝ (Fin 2)) :
    anisoMaternCovKernel σ ν ρ φ ξ s s = σ ^ 2 ∧
      anisoMaternCovKernel σ ν ρ φ ξ s s' = anisoMaternCovKernel σ ν ρ φ ξ s' s ∧
      (∀ r, 0 < anisoMaternCorr ν ρ φ ξ r) ∧ Continuous (anisoMaternCorr ν ρ φ ξ) :=
  ⟨by simp [anisoMaternCovKernel_def],
    by rw [anisoMaternCovKernel_def, anisoMaternCovKernel_def, ← neg_sub, anisoMaternCorr_neg],
    fun r ↦ Real.maternCorrelation_pos hν (by positivity) _,
    (Real.continuous_maternCorrelation (E := EuclideanSpace ℝ (Fin 2)) hν (by positivity)).comp
      (anisoTransform ρ φ).continuous_of_finiteDimensional⟩

/-- **Section 6.4 Matérn `ν = 1 / 2` equivalence**: `anisoMaternCorr (1 / 2)` equals
`anisoExpCorr` for `0 < ξ` (L1750–1751). -/
theorem anisoMaternCorr_one_half (ρ φ : ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    anisoMaternCorr (1 / 2) ρ φ ξ r = anisoExpCorr ρ φ ξ r := by
  rw [anisoMaternCorr_def, show √(2 * (1 / 2 : ℝ)) / ξ = 1 / ξ by norm_num,
    Real.maternCorrelation_one_half (one_div_pos.mpr hξ), anisoExpCorr_def,
    (dotProduct_anisoMetricMatrix_mulVec ρ φ r).2]; congr 1; ring

/-- **Section 6.4 & Supplement S4 `ν = 1 / 2` equivalence**: `anisoMaternCovKernel` at `ν = 1 / 2`
coincides with `anisoExpCovKernel` for `0 < ξ`. -/
theorem anisoMaternCovKernel_one_half (σ ρ φ : ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (s s' : EuclideanSpace ℝ (Fin 2)) :
    anisoMaternCovKernel σ (1 / 2) ρ φ ξ s s' = anisoExpCovKernel σ ρ φ ξ s s' := by
  rw [anisoMaternCovKernel_def, anisoExpCovKernel_def, anisoMaternCorr_one_half ρ φ hξ]

/-- Closed-form `anisoMaternCorr` at initial smoothness `ν = 3 / 2` (Supplement S4, L2922). -/
theorem anisoMaternCorr_three_halves (ρ φ : ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    let h := √(r.ofLp ⬝ᵥ (anisoMetricMatrix ρ φ) *ᵥ r.ofLp)
    anisoMaternCorr (3 / 2) ρ φ ξ r = (1 + √3 * h / ξ) * Real.exp (-(√3 * h / ξ)) := by
  rw [anisoMaternCorr_def, show 2 * (3 / 2 : ℝ) = 3 by norm_num,
    Real.maternCorrelation_three_halves (by positivity),
    ← (dotProduct_anisoMetricMatrix_mulVec ρ φ r).2]; simp [div_mul_eq_mul_div]

private lemma isStrictlyPosDef_isoMatern {ν : ℝ} (hν : 0 < ν) {ξ : ℝ} (hξ : 0 < ξ) :
    Matrix.IsStrictlyPosDef (fun x y : EuclideanSpace ℝ (Fin 2) ↦
      Real.maternCorrelation ν (√(2 * ν) / ξ) (x - y)) := by
  have ha : 0 < √(2 * ν) / ξ := by positivity
  have hstrict :=
    (Real.isPositiveDefiniteSub_maternCorrelation (E := EuclideanSpace ℝ (Fin 2)) hν ha)
      |>.isStrictlyPositiveDefiniteSub_of_integrable
        (Complex.continuous_ofReal.comp (Real.continuous_maternCorrelation hν ha))
        ((Real.integrable_maternCorrelation hν ha).ofReal)
        ⟨0, by simp [Real.maternCorrelation_zero]⟩
  exact (Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)).mp
    (TauCeti.isStrictlyPositiveDefiniteSub_iff.mp hstrict)

/-- Positive semidefiniteness of `anisoMaternCorr` and `anisoMaternCovKernel` for `ν, ξ > 0`. -/
theorem posSemidef_anisoMaternKernel (σ : ℝ) {ν : ℝ} (hν : 0 < ν) (ρ φ : ℝ) {ξ : ℝ}
    (hξ : 0 < ξ) :
    Matrix.PosSemidef (fun s s' : EuclideanSpace ℝ (Fin 2) ↦ anisoMaternCorr ν ρ φ ξ (s - s')) ∧
      Matrix.PosSemidef (anisoMaternCovKernel σ ν ρ φ ξ) := by
  have heq : (fun s s' : EuclideanSpace ℝ (Fin 2) ↦ anisoMaternCorr ν ρ φ ξ (s - s')) =
      Matrix.submatrix (fun x y : EuclideanSpace ℝ (Fin 2) ↦
        Real.maternCorrelation ν (√(2 * ν) / ξ) (x - y))
          (anisoTransform ρ φ) (anisoTransform ρ φ) := by
    ext s s'; rw [anisoMaternCorr_def, map_sub]; rfl
  have hcorr : Matrix.PosSemidef
      (fun s s' : EuclideanSpace ℝ (Fin 2) ↦ anisoMaternCorr ν ρ φ ξ (s - s')) :=
    heq ▸ (isStrictlyPosDef_isoMatern hν hξ).posSemidef.submatrix (anisoTransform ρ φ)
  exact ⟨hcorr, hcorr.smul (sq_nonneg σ)⟩

/-- Strict positive definiteness of `anisoMaternCorr` and `anisoMaternCovKernel` (`σ, ρ ≠ 0`,
`ν, ξ > 0`) via Wendland's `L¹` criterion, and `PosDef` Gram matrices (including nugget
`σ_ε^2 • 1`). -/
theorem isStrictlyPosDef_anisoMaternKernel {σ ν ρ : ℝ} (hσ : σ ≠ 0) (hν : 0 < ν)
    (hρ : ρ ≠ 0) (φ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Matrix.IsStrictlyPosDefKernel
        (fun s s' : EuclideanSpace ℝ (Fin 2) ↦ anisoMaternCorr ν ρ φ ξ (s - s')) ∧
      Matrix.IsStrictlyPosDefKernel (anisoMaternCovKernel σ ν ρ φ ξ) ∧
      ∀ {ι : Type*} [DecidableEq ι] {sites : ι → EuclideanSpace ℝ (Fin 2)},
        Function.Injective sites → ∀ σ_ε : ℝ,
        (Matrix.of fun i j ↦ anisoMaternCovKernel σ ν ρ φ ξ (sites i) (sites j)).PosDef ∧
        ((Matrix.of fun i j ↦ anisoMaternCovKernel σ ν ρ φ ξ (sites i) (sites j)) +
          σ_ε ^ 2 • (1 : Matrix ι ι ℝ)).PosDef := by
  have hker : Matrix.IsStrictlyPosDefKernel (fun x y : EuclideanSpace ℝ (Fin 2) ↦
      Real.maternCorrelation ν (√(2 * ν) / ξ) (x - y)) :=
    Matrix.isStrictlyPosDefKernel_iff_forall_posDef.mpr
      (Matrix.isStrictlyPosDef_iff.mp (isStrictlyPosDef_isoMatern hν hξ)).2
  have heq : (fun s s' : EuclideanSpace ℝ (Fin 2) ↦ anisoMaternCorr ν ρ φ ξ (s - s')) =
      fun s s' ↦ Real.maternCorrelation ν (√(2 * ν) / ξ)
        (anisoTransform ρ φ s - anisoTransform ρ φ s') := by
    ext s s'; simp [anisoMaternCorr_def, map_sub]
  have hcorr : Matrix.IsStrictlyPosDefKernel
      (fun s s' : EuclideanSpace ℝ (Fin 2) ↦ anisoMaternCorr ν ρ φ ξ (s - s')) :=
    heq ▸ hker.comp_injective (anisoTransform_injective hρ φ)
  have hcov := isStrictlyPosDefKernel_sq_mul hcorr hσ
  refine ⟨hcorr, hcov, fun hsites σ_ε ↦ ?_⟩
  have hpd := hcov.posDef_of_injective hsites
  exact ⟨hpd, hpd.add_posSemidef (Matrix.PosSemidef.one.smul (sq_nonneg σ_ε))⟩

/-! ### 5. Intended-domain non-vacuity witness -/

/-- Non-vacuity witness connecting the anisotropic Matérn/exponential spatial kernel (`ν = 1/2`) on
two distinct sites in `ℝ²` with `CFC.sqrt` MVN simulation of a bimodal (`κ = 3`) `κ`-lognormal
process. -/
theorem spatialMaternKappaLogNormal_witness :
    let s₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let s₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let sites : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![s₀, s₁]
    let C_Y : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ anisoMaternCovKernel 2 (1 / 2) 2 (Real.pi / 4) 3 (sites i) (sites j)
    C_Y.PosDef ∧
      C_Y = Matrix.of (fun i j ↦ anisoExpCovKernel 2 2 (Real.pi / 4) 3 (sites i) (sites j)) ∧
      IsKappaLogNormalProcess
        (fun i z ↦ Real.kappaExp 3 (1 + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C_Y) z i))
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ 1) C_Y 3 := by
  intro s₀ s₁ sites C_Y
  have hinj : Function.Injective sites := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try rfl
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij; simp [sites, s₀, s₁] at h0
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij; simp [sites, s₀, s₁] at h0
  have hpd := ((isStrictlyPosDef_anisoMaternKernel (σ := 2) (ν := 1 / 2) (ρ := 2)
    (by norm_num) (by norm_num) (by norm_num) (Real.pi / 4) (ξ := 3) (by norm_num)).2.2 hinj 0).1
  have heq : C_Y = Matrix.of
      (fun i j ↦ anisoExpCovKernel 2 2 (Real.pi / 4) 3 (sites i) (sites j)) := by
    ext i j; exact anisoMaternCovKernel_one_half 2 2 (Real.pi / 4) (by norm_num) (sites i) (sites j)
  exact ⟨hpd, heq, (mvnSimulation_sqrt_and_corr hpd.posSemidef 1 1 3).1⟩

end Papers.arxiv_2505_14713
