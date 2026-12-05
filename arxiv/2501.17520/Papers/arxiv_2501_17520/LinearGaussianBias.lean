module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Reyero-Lobo, Pierre Neuvial, Bertrand
   Thirion, "Conditional Feature Importance revisited: Double Robustness, Efficiency and
   Inference", arXiv:2501.17520, https://arxiv.org/abs/2501.17520v5. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17520.LinearGaussianModel

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration

/-!
# Conditional and Unconditional Bias Decompositions for LOCO and CPI (`arXiv:2501.17520`)

Exact squared-loss bias decompositions for Leave-One-Covariate-Out (LOCO) and Conditional
Permutation Importance (CPI) in centered Gaussian linear models for deterministic and independent
`L²` random linear predictors, with concrete bivariate Gaussian witnesses (`arXiv:2501.17520`).

## Main declarations

- **LOCO**: `integral_locoLossDiff_gaussianLinearModel`,
  `integral_locoLossDiff_eq_totalSobolIndex_add`, `integral_locoEstimator_gaussianLinearModel`,
  `integral_locoEstimator_of_indepFun`.
- **CPI null**: `cpiCrossTerm_eq_zero_of_slope_eq_zero`, `cpiCrossTerm_eq_zero_of_coord_eq_zero`,
  `half_integral_cpiLossDiff_eq_add_crossTerm_of_null`,
  `half_integral_cpiLossDiff_gaussianLinearModel_of_null`,
  `half_integral_cpiEstimator_gaussianLinearModel_of_null`,
  `integral_cpiEstimator_of_indepFun_of_null`.
- **Witnesses**: `bivariateGaussian_witness_locoBias`,
  `bivariateGaussian_witness_cpiBias_nonzero_crossTerm`.

## Source correspondence & errata

- `aistat_sobol-CPI.tex`: Appendix D.5.1
  (`\label{prop:LM-LOCO-bias}`, lines 1045–1065) and Appendix D.5.2 (`\label{prop:LM-CPI-bias}`,
  lines 1127–1170).
- Line 1129 writes `\approx`, omitting `βHat j * ∑ i, Δβ i * ∑ l, S i l.1 * Δγ l` (lines 1149–1157):
  `half_integral_cpiLossDiff_gaussianLinearModel_of_null` proves the exact conditional identity,
  `bivariateGaussian_witness_cpiBias_nonzero_crossTerm` gives deterministic cross term `1 / 4 ≠ 0`,
  and `integral_cpiEstimator_of_indepFun_of_null` shows it vanishes in expectation when
  `bHat ⟂ gHat` and `gHat` is unbiased. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2501_17520

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Topology

/-! ### 1. Conditional and unconditional bias decompositions for LOCO and CPI -/

section LinearBiasDecompositions

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

private lemma sub_sq_comm (a b : ℝ) : (a - b) ^ 2 = (b - a) ^ 2 := by ring
private lemma mul_mul_sub_comm (a b c d : ℝ) : a * (b * (c - d)) = b * (a * c - a * d) := by ring
private lemma indepFun_const_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : α) (f : Ω → β) : IndepFun (fun _ ↦ c) f P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _; by_cases hc : c ∈ s <;> simp [hc]
private lemma integrable_add_fun {P : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) : Integrable (fun ω ↦ f ω + g ω) P := hf.add hg
private lemma integrable_mul_of_memLp {P : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) : Integrable (fun ω ↦ f ω * g ω) P :=
  (hf.integrable_mul hg).congr (.of_forall fun ω ↦ Pi.mul_apply f g ω)
private lemma integrable_mul_of_indepFun {P : Measure Ω} {f g : Ω → ℝ} (h : IndepFun f g P)
    (hf : Integrable f P) (hg : Integrable g P) : Integrable (fun ω ↦ f ω * g ω) P :=
  (h.integrable_mul hf hg).congr (.of_forall fun ω ↦ Pi.mul_apply f g ω)

private lemma inner_eq_dropCoord_add_residual (j : ι) (S : Matrix ι ι ℝ)
    (β x : EuclideanSpace ℝ ι) :
    let β' : EuclideanSpace ℝ {l : ι // l ≠ j} :=
      WithLp.toLp 2 fun l ↦ β l.1 + β j * gaussianCoordRegSlope j S l
    ⟪x, β⟫ = ⟪dropCoord j x, β'⟫ +
      β j * (x j - gaussianCoordRegMean j 0 S (dropCoord j x)) := by
  intro β'; rw [PiLp.inner_apply, PiLp.inner_apply, gaussianCoordRegMean_zero_eq_dotProduct]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, dotProduct, dropCoord_apply, β']
  rw [← sum_compl_add_self j fun i ↦ β i * x i]
  change (∑ l : {l : ι // l ≠ j}, β.ofLp l.1 * x.ofLp l.1) + β.ofLp j * x.ofLp j =
    (∑ l : {l : ι // l ≠ j}, (β.ofLp l.1 + β.ofLp j * gaussianCoordRegSlope j S l) * x.ofLp l.1) +
      β.ofLp j * (x.ofLp j - ∑ l : {l : ι // l ≠ j}, x.ofLp l.1 * gaussianCoordRegSlope j S l)
  simp only [add_mul, mul_sub, Finset.sum_add_distrib, Finset.mul_sum]
  linarith [show ∑ l : {l : ι // l ≠ j}, β.ofLp j * gaussianCoordRegSlope j S l * x.ofLp l.1 =
    ∑ l : {l : ι // l ≠ j}, β.ofLp j * (x.ofLp l.1 * gaussianCoordRegSlope j S l) from
    Finset.sum_congr rfl fun _ _ ↦ by ring]

private lemma integrable_locoLoss_single {P : Measure Ω} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (j : ι) (β : EuclideanSpace ℝ ι) {bHat : Ω → EuclideanSpace ℝ ι}
    {b'Hat : Ω → EuclideanSpace ℝ {l : ι // l ≠ j}}
    (hbL2 : ∀ i, MemLp (fun ω ↦ bHat ω i) 2 P) (hb'L2 : ∀ l, MemLp (fun ω ↦ b'Hat ω l) 2 P)
    {X : Ω → EuclideanSpace ℝ ι} {ε : Ω → ℝ} (hX : HasLaw X (multivariateGaussian 0 S) P)
    (hεL2 : MemLp ε 2 P) (hPair : IndepFun (fun ω ↦ (bHat ω, b'Hat ω)) (fun ω ↦ (X ω, ε ω)) P) :
    Integrable (fun ω ↦ (⟪dropCoord j (X ω), b'Hat ω⟫ - (⟪X ω, β⟫ + ε ω)) ^ 2 -
      (⟪X ω, bHat ω⟫ - (⟪X ω, β⟫ + ε ω)) ^ 2) P := by
  have hXL2 := hX.memLp (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S))
  have hZL2 := (hasLaw_dropCoord_multivariateGaussian j hX hS).memLp
    (IsGaussian.memLp_two_id (μ := multivariateGaussian (dropCoord j 0) _))
  have hYL2 := (hXL2.inner_const β).add hεL2
  have hFull := memLp_two_inner_of_indepFun (hPair.comp measurable_fst measurable_fst) hbL2 hXL2
  have hRed := memLp_two_inner_of_indepFun
    (hPair.comp measurable_snd ((measurable_dropCoord j).comp measurable_fst)) hb'L2 hZL2
  exact ((hRed.sub hYL2).integrable_sq.congr (.of_forall fun _ ↦ rfl)).sub
    ((hFull.sub hYL2).integrable_sq.congr (.of_forall fun _ ↦ rfl))

/-- Exact LOCO squared-loss expectation decomposition in a centered Gaussian linear model with
deterministic linear predictors `mHat x = ⟪x, βHat⟫` and `mMinusHat xMinus = ⟪xMinus, β'Hat⟫`. -/
theorem integral_locoLossDiff_gaussianLinearModel {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hX : HasLaw X (multivariateGaussian 0 S) P) (j : ι)
    (β βHat : EuclideanSpace ℝ ι) (β'Hat : EuclideanSpace ℝ {l : ι // l ≠ j}) {ε : Ω → ℝ}
    (hIndep : IndepFun ε X P) (hεMean : ∫ ω, ε ω ∂P = 0) (hεL2 : MemLp ε 2 P) :
    let β' : EuclideanSpace ℝ {l : ι // l ≠ j} :=
      WithLp.toLp 2 fun l ↦ β l.1 + β j * gaussianCoordRegSlope j S l
    let Y : Ω → ℝ := fun ω ↦ ⟪X ω, β⟫ + ε ω; let mHat : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⟪x, βHat⟫
    let mMinusHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ := fun xMinus ↦ ⟪xMinus, β'Hat⟫
    ∫ ω, ((mMinusHat (dropCoord j (X ω)) - Y ω) ^ 2 - (mHat (X ω) - Y ω) ^ 2) ∂P =
      (β j) ^ 2 * gaussianCoordCondVar j S +
        covMatrixQuadForm (S.submatrix Subtype.val Subtype.val) (β'.ofLp - β'Hat.ofLp) -
        covMatrixQuadForm S (β.ofLp - βHat.ofLp) := by
  intro β' Y mHat mMinusHat; let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hNoise : HasAdditiveNoise P X Y (fun x ↦ ⟪x, β⟫) :=
    ⟨measurable_inner_euclideanSpace β,
      hIndep.congr (.of_forall fun ω ↦ by simp [Y]) .rfl, by simp [Y, hεMean]⟩
  have hEpsL2 : MemLp (fun ω ↦ Y ω - ⟪X ω, β⟫) 2 P := by simpa [Y] using hεL2
  have hXL2 := hX.memLp (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S))
  have hZLaw : HasLaw (fun ω ↦ dropCoord j (X ω))
      (multivariateGaussian 0 (S.submatrix Subtype.val Subtype.val)) P := by
    simpa using hasLaw_dropCoord_multivariateGaussian j hX hS
  have hZL2 := hZLaw.memLp (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 _))
  have hYL2 := (hXL2.inner_const β).add hεL2
  have hFull := hNoise.integral_sub_sq_eq_add (g := mHat) (measurable_inner_euclideanSpace βHat)
    hEpsL2 ((hXL2.inner_const β).sub (hXL2.inner_const βHat))
  have hRed := hNoise.integral_sub_sq_eq_add (g := fun x ↦ mMinusHat (dropCoord j x))
    ((measurable_inner_euclideanSpace β'Hat).comp (measurable_dropCoord j)) hEpsL2
    (((hXL2.inner_const β).sub (hZL2.inner_const β'Hat)).ae_eq (.of_forall fun _ ↦ rfl))
  have hFullMah : ∫ ω, (⟪X ω, β⟫ - mHat (X ω)) ^ 2 ∂P =
      covMatrixQuadForm S (β.ofLp - βHat.ofLp) := by
    rw [show (fun ω ↦ (⟪X ω, β⟫ - mHat (X ω)) ^ 2) = fun ω ↦
          ⟪X ω, WithLp.toLp 2 (β.ofLp - βHat.ofLp)⟫ ^ 2 by
        ext ω; dsimp [mHat]; rw [← inner_sub_right],
      covMatrixQuadForm_eq_integral_inner_sq hS hX]
  let r : Ω → ℝ := fun ω ↦ X ω j - gaussianCoordRegMean j 0 S (dropCoord j (X ω))
  let A : Ω → ℝ := fun ω ↦ ⟪dropCoord j (X ω), WithLp.toLp 2 (β'.ofLp - β'Hat.ofLp)⟫
  have hInn := hasAdditiveInnovation_of_hasLaw_multivariateGaussian j hX hS
  have hrL2 : MemLp r 2 P := (hasLaw_gaussianResidual j hX hS).memLp (memLp_id_gaussianReal 2)
  have hAL2 : MemLp A 2 P := hZL2.inner_const (WithLp.toLp 2 (β'.ofLp - β'Hat.ofLp))
  have hAr_indep : IndepFun r A P := hInn.2.1.comp measurable_id
    (measurable_inner_euclideanSpace (WithLp.toLp 2 (β'.ofLp - β'Hat.ofLp)))
  have hAr_zero : ∫ ω, A ω * (β j * r ω) ∂P = 0 := by
    rw [show (fun ω ↦ A ω * (β j * r ω)) = fun ω ↦ β j * (r ω * A ω) by ext ω; ring,
      integral_const_mul, hAr_indep.integral_fun_mul_eq_mul_integral
        hrL2.aestronglyMeasurable hAL2.aestronglyMeasurable, hInn.2.2, zero_mul, mul_zero]
  have hRedMah : ∫ ω, (⟪X ω, β⟫ - mMinusHat (dropCoord j (X ω))) ^ 2 ∂P =
      (β j) ^ 2 * gaussianCoordCondVar j S +
        covMatrixQuadForm (S.submatrix Subtype.val Subtype.val) (β'.ofLp - β'Hat.ofLp) := by
    have hsplit : (fun ω ↦ (⟪X ω, β⟫ - mMinusHat (dropCoord j (X ω))) ^ 2) =
        fun ω ↦ ((A ω) ^ 2 + 2 * (A ω * (β j * r ω))) + (β j * r ω) ^ 2 := by
      ext ω; have hx := inner_eq_dropCoord_add_residual j S β (X ω)
      have hsub : ⟪dropCoord j (X ω), β'⟫ - mMinusHat (dropCoord j (X ω)) = A ω := by
        dsimp [mMinusHat, A]; rw [← inner_sub_right]
      dsimp at hx
      rw [hx, show ⟪dropCoord j (X ω), β'⟫ + β j * r ω - mMinusHat (dropCoord j (X ω)) =
        (⟪dropCoord j (X ω), β'⟫ - mMinusHat (dropCoord j (X ω))) + β j * r ω by ring, hsub]; ring
    have hAB_int := (integrable_mul_of_memLp hAL2 (hrL2.const_mul (β j))).const_mul 2
    rw [hsplit, integral_add (integrable_add_fun hAL2.integrable_sq hAB_int)
        ((hrL2.const_mul (β j)).integrable_sq),
      integral_add hAL2.integrable_sq hAB_int, integral_const_mul, hAr_zero, mul_zero, add_zero,
      covMatrixQuadForm_eq_integral_inner_sq (hS.submatrix _) hZLaw]
    simp_rw [mul_pow, integral_const_mul]; rw [integral_gaussianResidual_sq j hX hS]; ring
  have hIntRed : Integrable (fun ω ↦ (mMinusHat (dropCoord j (X ω)) - Y ω) ^ 2) P :=
    (((hZL2.inner_const β'Hat).sub hYL2).integrable_sq).congr (.of_forall fun _ ↦ rfl)
  have hIntFull : Integrable (fun ω ↦ (mHat (X ω) - Y ω) ^ 2) P :=
    (((hXL2.inner_const βHat).sub hYL2).integrable_sq).congr (.of_forall fun _ ↦ rfl)
  rw [integral_sub hIntRed hIntFull,
    integral_congr_ae (.of_forall fun ω ↦ sub_sq_comm (mMinusHat (dropCoord j (X ω))) (Y ω)),
    integral_congr_ae (.of_forall fun ω ↦ sub_sq_comm (mHat (X ω)) (Y ω)),
    hRed, hFull, hRedMah, hFullMah]; ring

/-- Expression of the LOCO squared-loss expectation decomposition via `totalSobolIndex`. -/
theorem integral_locoLossDiff_eq_totalSobolIndex_add {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hX : HasLaw X (multivariateGaussian 0 S) P)
    (hXMeas : Measurable X) (j : ι) (β βHat : EuclideanSpace ℝ ι)
    (β'Hat : EuclideanSpace ℝ {l : ι // l ≠ j}) {ε : Ω → ℝ} (hεMeas : Measurable ε)
    (hIndep : IndepFun ε X P) (hεMean : ∫ ω, ε ω ∂P = 0) (hεL2 : MemLp ε 2 P) :
    let β' : EuclideanSpace ℝ {l : ι // l ≠ j} :=
      WithLp.toLp 2 fun l ↦ β l.1 + β j * gaussianCoordRegSlope j S l
    let Y : Ω → ℝ := fun ω ↦ ⟪X ω, β⟫ + ε ω
    ∫ ω, (((⟪dropCoord j (X ω), β'Hat⟫ - Y ω) ^ 2) - ((⟪X ω, βHat⟫ - Y ω) ^ 2)) ∂P =
      totalSobolIndex P X Y j (fun a b ↦ (a - b) ^ 2)
          (fun x ↦ ⟪x, β⟫) (fun xMinus ↦ ⟪xMinus, β'⟫) +
        covMatrixQuadForm (S.submatrix Subtype.val Subtype.val) (β'.ofLp - β'Hat.ofLp) -
        covMatrixQuadForm S (β.ofLp - βHat.ofLp) := by
  intro β' Y
  rw [integral_locoLossDiff_gaussianLinearModel hS hX j β βHat β'Hat hIndep hεMean hεL2,
    totalSobolIndex_sq_gaussianLinearModel_zero hS hX hXMeas j β hεMeas hIndep hεMean hεL2]

/-- Finite-test-sample expectation of `locoEstimator` with deterministic linear predictors. -/
theorem integral_locoEstimator_gaussianLinearModel {P : Measure Ω} {nTest : ℕ}
    (hnTest : 0 < nTest) {XTest : Fin nTest → Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hX : ∀ i, HasLaw (XTest i) (multivariateGaussian 0 S) P) (j : ι)
    (β βHat : EuclideanSpace ℝ ι) (β'Hat : EuclideanSpace ℝ {l : ι // l ≠ j})
    {εTest : Fin nTest → Ω → ℝ} (hIndep : ∀ i, IndepFun (εTest i) (XTest i) P)
    (hεMean : ∀ i, ∫ ω, εTest i ω ∂P = 0) (hεL2 : ∀ i, MemLp (εTest i) 2 P) :
    let β' : EuclideanSpace ℝ {l : ι // l ≠ j} :=
      WithLp.toLp 2 fun l ↦ β l.1 + β j * gaussianCoordRegSlope j S l
    ∫ ω, locoEstimator j (fun a b ↦ (a - b) ^ 2) (fun x ↦ ⟪x, βHat⟫)
        (fun xMinus ↦ ⟪xMinus, β'Hat⟫) (fun i ↦ XTest i ω)
        (fun i ↦ ⟪XTest i ω, β⟫ + εTest i ω) ∂P =
      (β j) ^ 2 * gaussianCoordCondVar j S +
        covMatrixQuadForm (S.submatrix Subtype.val Subtype.val) (β'.ofLp - β'Hat.ofLp) -
        covMatrixQuadForm S (β.ofLp - βHat.ofLp) := by
  intro β'; let _ : IsProbabilityMeasure P := (hX ⟨0, hnTest⟩).isProbabilityMeasure
  simp_rw [locoEstimator_def]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    integrable_locoLoss_single hS j β (fun a ↦ memLp_const (βHat a))
      (fun l ↦ memLp_const (β'Hat l)) (hX i) (hεL2 i) (indepFun_const_left (βHat, β'Hat) _)]
  simp_rw [fun i ↦ integral_locoLossDiff_gaussianLinearModel hS (hX i) j β βHat β'Hat
    (hIndep i) (hεMean i) (hεL2 i), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hnTest.ne']; rfl

/-- Unconditional expectation of `locoEstimator` under quadratic loss for `L²` random linear
predictors `(bHat, b'Hat)` independent of each test observation `(XTest k, εTest k)`. -/
theorem integral_locoEstimator_of_indepFun {P : Measure Ω} {nTest : ℕ} (hnTest : 0 < nTest)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (j : ι) (β : EuclideanSpace ℝ ι)
    {bHat : Ω → EuclideanSpace ℝ ι} {b'Hat : Ω → EuclideanSpace ℝ {l : ι // l ≠ j}}
    (hbMeas : Measurable bHat) (hb'Meas : Measurable b'Hat)
    (hbL2 : ∀ i, MemLp (fun ω ↦ bHat ω i) 2 P) (hb'L2 : ∀ l, MemLp (fun ω ↦ b'Hat ω l) 2 P)
    {XTest : Fin nTest → Ω → EuclideanSpace ℝ ι} {εTest : Fin nTest → Ω → ℝ}
    (hXTeMeas : ∀ k, Measurable (XTest k)) (hεTeMeas : ∀ k, Measurable (εTest k))
    (hXTe : ∀ k, HasLaw (XTest k) (multivariateGaussian 0 S) P)
    (hIndepεX : ∀ k, IndepFun (εTest k) (XTest k) P)
    (hεMean : ∀ k, ∫ ω, εTest k ω ∂P = 0) (hεL2 : ∀ k, MemLp (εTest k) 2 P)
    (hPairTe : ∀ k, IndepFun (fun ω ↦ (bHat ω, b'Hat ω)) (fun ω ↦ (XTest k ω, εTest k ω)) P) :
    let β' : EuclideanSpace ℝ {l : ι // l ≠ j} :=
      WithLp.toLp 2 fun l ↦ β l.1 + β j * gaussianCoordRegSlope j S l
    ∫ ω, locoEstimator j (fun a b ↦ (a - b) ^ 2) (fun x ↦ ⟪x, bHat ω⟫)
        (fun xMinus ↦ ⟪xMinus, b'Hat ω⟫) (fun k ↦ XTest k ω)
        (fun k ↦ ⟪XTest k ω, β⟫ + εTest k ω) ∂P =
      (β j) ^ 2 * gaussianCoordCondVar j S +
        (∫ ω, covMatrixQuadForm (S.submatrix Subtype.val Subtype.val)
          (β'.ofLp - (b'Hat ω).ofLp) ∂P) -
        ∫ ω, covMatrixQuadForm S (β.ofLp - (bHat ω).ofLp) ∂P := by
  intro β'; let _ : IsProbabilityMeasure P := (hXTe ⟨0, hnTest⟩).isProbabilityMeasure
  let fLoco1 : (EuclideanSpace ℝ ι × EuclideanSpace ℝ {l : ι // l ≠ j}) ×
      (EuclideanSpace ℝ ι × ℝ) → ℝ := fun q ↦
    (⟪dropCoord j q.2.1, q.1.2⟫ - (⟪q.2.1, β⟫ + q.2.2)) ^ 2 -
      (⟪q.2.1, q.1.1⟫ - (⟪q.2.1, β⟫ + q.2.2)) ^ 2
  have hfMeas : Measurable fLoco1 :=
    (((measurable_inner_pair_euclideanSpace ((measurable_dropCoord j).comp measurable_snd.fst)
      measurable_fst.snd).sub (((measurable_inner_euclideanSpace β).comp measurable_snd.fst).add
      measurable_snd.snd)).pow_const 2).sub
    (((measurable_inner_pair_euclideanSpace measurable_snd.fst measurable_fst.fst).sub
      (((measurable_inner_euclideanSpace β).comp measurable_snd.fst).add
      measurable_snd.snd)).pow_const 2)
  have hB'Int :=
    integrable_covMatrixQuadForm_sub_of_memLp (S.submatrix Subtype.val Subtype.val) β'.ofLp hb'L2
  have hBInt := integrable_covMatrixQuadForm_sub_of_memLp S β.ofLp hbL2
  simp_rw [locoEstimator_def]
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
    integrable_locoLoss_single hS j β hbL2 hb'L2 (hXTe k) (hεL2 k) (hPairTe k)]
  have hTerm : ∀ k : Fin nTest, ∫ ω, fLoco1 ((bHat ω, b'Hat ω), (XTest k ω, εTest k ω)) ∂P =
      ∫ ω, ((β j) ^ 2 * gaussianCoordCondVar j S +
        covMatrixQuadForm (S.submatrix Subtype.val Subtype.val) (β'.ofLp - (b'Hat ω).ofLp) -
        covMatrixQuadForm S (β.ofLp - (bHat ω).ofLp)) ∂P := fun k ↦ by
    rw [integral_comp_of_indepFun (hbMeas.prodMk hb'Meas) ((hXTeMeas k).prodMk (hεTeMeas k))
      (hPairTe k) hfMeas (integrable_locoLoss_single hS j β hbL2 hb'L2 (hXTe k) (hεL2 k)
        (hPairTe k))]
    exact integral_congr_ae (.of_forall fun ω₁ ↦ integral_locoLossDiff_gaussianLinearModel hS
      (hXTe k) j β (bHat ω₁) (b'Hat ω₁) (hIndepεX k) (hεMean k) (hεL2 k))
  change (1 / (nTest : ℝ)) * ∑ k : Fin nTest,
    ∫ ω, fLoco1 ((bHat ω, b'Hat ω), (XTest k ω, εTest k ω)) ∂P = _
  simp_rw [hTerm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [one_div, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hnTest.ne'),
    integral_sub (integrable_add_fun (integrable_const _) hB'Int) hBInt,
    integral_add (integrable_const _) hB'Int, integral_const, probReal_univ, one_smul]

/-- The CPI bilinear cross term vanishes whenever `Δγ = 0`. -/
theorem cpiCrossTerm_eq_zero_of_slope_eq_zero (j : ι) (S : Matrix ι ι ℝ)
    (βHat Δβ : EuclideanSpace ℝ ι) :
    βHat j * ∑ i : ι, Δβ i * ∑ l : {l : ι // l ≠ j},
      S i l.1 * (0 : EuclideanSpace ℝ {l : ι // l ≠ j}) l = 0 := by simp

/-- The CPI bilinear cross term vanishes whenever `βHat j = 0`. -/
theorem cpiCrossTerm_eq_zero_of_coord_eq_zero (j : ι) (S : Matrix ι ι ℝ)
    {βHat : EuclideanSpace ℝ ι} (hβHat : βHat j = 0) (Δβ : EuclideanSpace ℝ ι)
    (Δγ : EuclideanSpace ℝ {l : ι // l ≠ j}) :
    βHat j * ∑ i : ι, Δβ i * ∑ l : {l : ι // l ≠ j}, S i l.1 * Δγ l = 0 := by simp [hβHat]

private lemma integrable_cpiLoss_single {P : Measure Ω} {S : Matrix ι ι ℝ} (j : ι)
    (β : EuclideanSpace ℝ ι) {bHat : Ω → EuclideanSpace ℝ ι}
    {gHat : Ω → EuclideanSpace ℝ {l : ι // l ≠ j}} (hIndβγ : IndepFun bHat gHat P)
    (hbL2 : ∀ i, MemLp (fun ω ↦ bHat ω i) 2 P) (hgL2 : ∀ l, MemLp (fun ω ↦ gHat ω l) 2 P)
    {X X' : Ω → EuclideanSpace ℝ ι} {ε : Ω → ℝ} (hX : HasLaw X (multivariateGaussian 0 S) P)
    (hX' : HasLaw X' (multivariateGaussian 0 S) P) (hεL2 : MemLp ε 2 P)
    (hPair : IndepFun (fun ω ↦ (bHat ω, gHat ω)) (fun ω ↦ ((X ω, ε ω), X' ω)) P) :
    Integrable (fun ω ↦ (⟪cpiSample j (fun z ↦ ⟪z, gHat ω⟫) (X ω) (X' ω), bHat ω⟫ -
      (⟪X ω, β⟫ + ε ω)) ^ 2 - (⟪X ω, bHat ω⟫ - (⟪X ω, β⟫ + ε ω)) ^ 2) P := by
  have hXL2 := hX.memLp (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S))
  have hX'L2 := hX'.memLp (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S))
  have hYL2 := (hXL2.inner_const β).add hεL2
  have hOrig := memLp_two_inner_of_indepFun
    (hPair.comp measurable_fst measurable_fst.fst) hbL2 hXL2
  have hProdβγ : ∀ l, MemLp (fun ω ↦ bHat ω j * gHat ω l) 2 P := fun l ↦
    memLp_two_mul_of_indepFun (hIndβγ.comp (measurable_eval_euclideanSpace j)
      (measurable_eval_euclideanSpace l)) (hbL2 j) (hgL2 l)
  have hmBG : ∀ l, Measurable fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ {l : ι // l ≠ j} ↦
      p.1 j * p.2 l := fun l ↦ ((measurable_eval_euclideanSpace j).comp measurable_fst).mul
    ((measurable_eval_euclideanSpace l).comp measurable_snd)
  have hSumVec : ∀ {W : Ω → EuclideanSpace ℝ ι}, MemLp W 2 P →
      (∀ i, IndepFun (fun ω ↦ (bHat ω, gHat ω)) (fun ω ↦ W ω i) P) →
      MemLp (fun ω ↦ ∑ l : {l : ι // l ≠ j}, (bHat ω j * gHat ω l) * W ω l.1) 2 P ∧
        MemLp (fun ω ↦ bHat ω j * W ω j) 2 P := fun {W} hWL2 hWInd ↦
    have hWC : ∀ i, MemLp (fun ω ↦ W ω i) 2 P := fun i ↦ by
      simpa [PiLp.inner_apply, PiLp.single_apply] using
        hWL2.inner_const (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ))
    ⟨memLp_finsetSum Finset.univ fun l _ ↦ memLp_two_mul_of_indepFun
        ((hWInd l.1).comp (hmBG l) measurable_id) (hProdβγ l) (hWC l.1),
      memLp_two_mul_of_indepFun ((hWInd j).comp ((measurable_eval_euclideanSpace j).comp
        measurable_fst) measurable_id) (hbL2 j) (hWC j)⟩
  obtain ⟨hTermZ, hTermXj⟩ := hSumVec hXL2 fun i ↦
    hPair.comp measurable_id ((measurable_eval_euclideanSpace i).comp measurable_fst.fst)
  obtain ⟨hTermZ', hTermX'j⟩ := hSumVec hX'L2 fun i ↦
    hPair.comp measurable_id ((measurable_eval_euclideanSpace i).comp measurable_snd)
  have hCpiL2 : MemLp (fun ω ↦ ⟪cpiSample j (fun z ↦ ⟪z, gHat ω⟫) (X ω) (X' ω), bHat ω⟫) 2 P := by
    refine (hOrig.add ((hTermZ.add (hTermX'j.sub hTermZ')).sub hTermXj)).ae_eq
      (.of_forall fun ω ↦ ?_)
    have hs : ⟪EuclideanSpace.single j (1 : ℝ), bHat ω⟫ = bHat ω j := by
      simp [PiLp.inner_apply, PiLp.single_apply]
    dsimp; rw [cpiSample_def, updateCoord_eq_add_smul_single, inner_add_left,
      real_inner_smul_left, hs, mul_comm _ (bHat ω j)]
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      dropCoord_apply, mul_sub, mul_add, Finset.mul_sum, mul_assoc]
  exact ((hCpiL2.sub hYL2).integrable_sq.congr (.of_forall fun _ ↦ rfl)).sub
    ((hOrig.sub hYL2).integrable_sq.congr (.of_forall fun _ ↦ rfl))

private lemma integral_inner_mul_dropCoord {P : Measure Ω} {W : Ω → EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hW : HasLaw W (multivariateGaussian 0 S) P) (j : ι)
    (u : EuclideanSpace ℝ ι) (δ : EuclideanSpace ℝ {l : ι // l ≠ j}) :
    ∫ ω, ⟪W ω, u⟫ * ⟪dropCoord j (W ω), δ⟫ ∂P =
      ∑ i : ι, u i * ∑ l : {l : ι // l ≠ j}, S i l.1 * δ l := by
  let δExt : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ if h : i = j then 0 else δ ⟨i, h⟩
  have hExt : ∀ x : EuclideanSpace ℝ ι, ⟪dropCoord j x, δ⟫ = ⟪x, δExt⟫ := fun x ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, dropCoord_apply]
    rw [← sum_compl_add_self j fun i ↦ δExt i * x i]
    simp only [δExt, dite_true, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [l.2]
  simp_rw [hExt]
  rw [integral_inner_mul_inner_of_hasLaw_multivariateGaussian hS hW u δExt]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (u.ofLp i * ·) ?_
  rw [← sum_compl_add_self j fun k ↦ S i k * δExt k]
  simp only [δExt, dite_true, mul_zero, add_zero]
  exact Finset.sum_congr rfl fun l _ ↦ by simp [l.2]

/-- Under the conditional null hypothesis `β j = 0`, half the expected CPI squared-loss difference
in a centered Gaussian linear model equals `(βHat j)^2 * covMatrixQuadForm S_{-j} Δγ` plus the
explicit bilinear cross term `βHat j * ∑ i, Δβ i * ∑ l, S i l.1 * Δγ l`. -/
theorem half_integral_cpiLossDiff_eq_add_crossTerm_of_null {P : Measure Ω}
    {X X' : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hX' : HasLaw X' (multivariateGaussian 0 S) P)
    (hXMeas : Measurable X) (hX'Meas : Measurable X') (j : ι) {β : EuclideanSpace ℝ ι}
    (hNull : β j = 0) (βHat : EuclideanSpace ℝ ι) (γHat : EuclideanSpace ℝ {l : ι // l ≠ j})
    {ε : Ω → ℝ} (hεMeas : Measurable ε) (hIndepεX : IndepFun ε X P)
    (hIndepX' : IndepFun (fun ω ↦ (X ω, ε ω)) X' P) (hεMean : ∫ ω, ε ω ∂P = 0)
    (hεL2 : MemLp ε 2 P) :
    let γ : EuclideanSpace ℝ {l : ι // l ≠ j} := WithLp.toLp 2 (gaussianCoordRegSlope j S)
    let Δβ : EuclideanSpace ℝ ι := β - βHat; let Δγ : EuclideanSpace ℝ {l : ι // l ≠ j} := γ - γHat
    let Y : Ω → ℝ := fun ω ↦ ⟪X ω, β⟫ + ε ω; let mHat : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⟪x, βHat⟫
    let νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ := fun xMinus ↦ ⟪xMinus, γHat⟫
    (1 / 2 : ℝ) *
        ∫ ω, ((mHat (cpiSample j νHat (X ω) (X' ω)) - Y ω) ^ 2 - (mHat (X ω) - Y ω) ^ 2) ∂P =
      (βHat j) ^ 2 * covMatrixQuadForm (S.submatrix Subtype.val Subtype.val) Δγ.ofLp +
        βHat j * ∑ i : ι, Δβ i * ∑ l : {l : ι // l ≠ j}, S i l.1 * Δγ l := by
  intro γ Δβ Δγ Y mHat νHat; let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let ν := gaussianCoordRegMean j 0 S
  let Xtilde : Ω → EuclideanSpace ℝ ι := fun ω ↦ cpiSample j ν (X ω) (X' ω)
  let XtildeHat : Ω → EuclideanSpace ℝ ι := fun ω ↦ cpiSample j νHat (X ω) (X' ω)
  let Z : Ω → EuclideanSpace ℝ {l : ι // l ≠ j} := fun ω ↦ dropCoord j (X ω)
  let Z' : Ω → EuclideanSpace ℝ {l : ι // l ≠ j} := fun ω ↦ dropCoord j (X' ω)
  have hXX'Indep : IndepFun X X' P := hIndepX'.comp measurable_fst measurable_id
  have hIdXX' : IdentDistrib X X' P P :=
    ⟨hXMeas.aemeasurable, hX'Meas.aemeasurable, hX.map_eq.trans hX'.map_eq.symm⟩
  have hInn := hasAdditiveInnovation_of_hasLaw_multivariateGaussian j hX hS
  have hXtildeId := hasLaw_cpiSample_of_hasAdditiveInnovation hInn hIdXX' hXX'Indep hXMeas hX'Meas
  have hXtildeLaw : HasLaw Xtilde (multivariateGaussian 0 S) P :=
    ⟨(measurable_cpiSample j hInn.1 |>.comp (hXMeas.prodMk hX'Meas)).aemeasurable,
      hXtildeId.map_eq.trans hX.map_eq⟩
  have hNoise : HasAdditiveNoise P X Y (fun x ↦ ⟪x, β⟫) :=
    ⟨measurable_inner_euclideanSpace β,
      hIndepεX.congr (.of_forall fun ω ↦ by simp [Y]) .rfl, by simp [Y, hεMean]⟩
  have hEpsXX' : IndepFun ε (fun ω ↦ (X ω, X' ω)) P :=
    (indepFun_pair_left_of_indepFun hXMeas hX'Meas hεMeas hIndepεX.symm
      (hIndepX'.comp (measurable_fst.prodMk measurable_snd) measurable_id)).symm
  have hEpsL2 : MemLp (fun ω ↦ Y ω - ⟪X ω, β⟫) 2 P := by simpa [Y] using hεL2
  have hXL2 := hX.memLp (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S))
  have hXtildeL2 := hXtildeLaw.memLp (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S))
  have hZLaw : HasLaw Z (multivariateGaussian 0 (S.submatrix Subtype.val Subtype.val)) P := by
    simpa [Z] using hasLaw_dropCoord_multivariateGaussian j hX hS
  have hZ'Law : HasLaw Z' (multivariateGaussian 0 (S.submatrix Subtype.val Subtype.val)) P := by
    simpa [Z'] using hasLaw_dropCoord_multivariateGaussian j hX' hS
  have hZΔγL2 : MemLp (fun ω ↦ ⟪Z ω, Δγ⟫) 2 P :=
    (hZLaw.memLp (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 _))).inner_const Δγ
  have hZ'ΔγL2 : MemLp (fun ω ↦ ⟪Z' ω, Δγ⟫) 2 P :=
    (hZ'Law.memLp (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 _))).inner_const Δγ
  let D : Ω → ℝ := fun ω ↦ βHat j * (⟪Z ω, Δγ⟫ - ⟪Z' ω, Δγ⟫)
  let E₀ : Ω → ℝ := fun ω ↦ ⟪Xtilde ω, Δβ⟫
  have hDL2 : MemLp D 2 P := (hZΔγL2.sub hZ'ΔγL2).const_mul (βHat j)
  have hE₀L2 : MemLp E₀ 2 P := hXtildeL2.inner_const Δβ
  have hmX_eq_mXtilde : ∀ ω, ⟪X ω, β⟫ = ⟪Xtilde ω, β⟫ := fun ω ↦ by
    dsimp [Xtilde]; rw [cpiSample_def, updateCoord_eq_add_smul_single, inner_add_left,
      real_inner_smul_left]; simp [PiLp.inner_apply, PiLp.single_apply, hNull]
  have hD_eq : ∀ ω, mHat (Xtilde ω) - mHat (XtildeHat ω) = D ω := fun ω ↦ by
    have hlin : ∀ g : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ,
        mHat (cpiSample j g (X ω) (X' ω)) =
          ⟪X ω, βHat⟫ + βHat j * ((cpiSample j g (X ω) (X' ω)) j - X ω j) := fun g ↦ by
      dsimp [mHat]; rw [cpiSample_def, updateCoord_eq_add_smul_single, inner_add_left,
        real_inner_smul_left]; simp [PiLp.inner_apply, PiLp.single_apply]; ring
    have hνZ : ∀ z, ν z - νHat z = ⟪z, Δγ⟫ := fun z ↦ by
      dsimp [ν, νHat, Δγ, γ]; rw [gaussianCoordRegMean_zero_eq_dotProduct, PiLp.inner_apply,
        PiLp.inner_apply]
      simp only [dotProduct, RCLike.inner_apply, starRingEnd_apply, star_trivial, PiLp.sub_apply]
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp [Xtilde, XtildeHat, D, Z, Z']; rw [hlin ν, hlin νHat, cpiSample_apply_eq,
      cpiSample_apply_eq]
    linear_combination βHat j * (hνZ (dropCoord j (X ω)) - hνZ (dropCoord j (X' ω)))
  have hCpiDiff_eq : ∀ ω, ⟪X ω, β⟫ - mHat (XtildeHat ω) = E₀ ω + D ω := fun ω ↦ by
    have h3 : ⟪Xtilde ω, β⟫ - mHat (Xtilde ω) = E₀ ω := by
      dsimp [mHat, E₀, Δβ]; rw [← inner_sub_right]
    linarith [hmX_eq_mXtilde ω, hD_eq ω]
  have hEpsIndCpi : IndepFun (fun ω ↦ Y ω - ⟪X ω, β⟫)
      (fun ω ↦ ⟪X ω, β⟫ - mHat (XtildeHat ω)) P :=
    (hEpsXX'.comp measurable_id (((measurable_inner_euclideanSpace β).comp measurable_fst).sub
      ((measurable_inner_euclideanSpace βHat).comp
        (measurable_cpiSample j (measurable_inner_euclideanSpace γHat))))).congr
      (.of_forall fun ω ↦ by simp [Y]) .rfl
  have hCpiSq := hNoise.integral_sub_sq_eq_add_of_indepFun hEpsIndCpi hEpsL2
    ((hE₀L2.add hDL2).ae_eq (.of_forall fun ω ↦ (hCpiDiff_eq ω).symm))
  have hOrigSq := hNoise.integral_sub_sq_eq_add (g := mHat) (measurable_inner_euclideanSpace βHat)
    hEpsL2 (((hXL2.inner_const β).sub (hXL2.inner_const βHat)).ae_eq (.of_forall fun _ ↦ rfl))
  have hOrigXtilde : ∫ ω, (⟪X ω, β⟫ - mHat (X ω)) ^ 2 ∂P = ∫ ω, (E₀ ω) ^ 2 ∂P := by
    rw [show (fun ω ↦ (⟪X ω, β⟫ - mHat (X ω)) ^ 2) = fun ω ↦ (⟪X ω, Δβ⟫) ^ 2 by
      ext ω; dsimp [mHat, Δβ]; rw [← inner_sub_right]]
    exact (hXtildeId.symm.comp ((measurable_inner_euclideanSpace Δβ).pow_const 2)).integral_eq
  have hYL2 := (hXL2.inner_const β).add hεL2
  have hIntCpi : Integrable (fun ω ↦ (mHat (XtildeHat ω) - Y ω) ^ 2) P :=
    ((hEpsL2.add (hE₀L2.add hDL2)).integrable_sq).congr (.of_forall fun ω ↦ by
      change ((Y ω - ⟪X ω, β⟫) + (E₀ ω + D ω)) ^ 2 = (mHat (XtildeHat ω) - Y ω) ^ 2
      rw [← hCpiDiff_eq ω]; ring)
  have hIntOrig : Integrable (fun ω ↦ (mHat (X ω) - Y ω) ^ 2) P :=
    (((hXL2.inner_const βHat).sub hYL2).integrable_sq).congr (.of_forall fun _ ↦ rfl)
  have hED : ∫ ω, (⟪X ω, β⟫ - mHat (XtildeHat ω)) ^ 2 ∂P =
      (∫ ω, (E₀ ω) ^ 2 ∂P) + (∫ ω, (D ω) ^ 2 ∂P) + 2 * ∫ ω, E₀ ω * D ω ∂P := by
    rw [show (fun ω ↦ (⟪X ω, β⟫ - mHat (XtildeHat ω)) ^ 2) =
        fun ω ↦ ((E₀ ω) ^ 2 + (D ω) ^ 2) + 2 * (E₀ ω * D ω) by ext ω; rw [hCpiDiff_eq ω]; ring,
      integral_add (integrable_add_fun hE₀L2.integrable_sq hDL2.integrable_sq)
        ((integrable_mul_of_memLp hE₀L2 hDL2).const_mul 2),
      integral_add hE₀L2.integrable_sq hDL2.integrable_sq, integral_const_mul]
  have hDSq : ∫ ω, (D ω) ^ 2 ∂P = 2 * ((βHat j) ^ 2 *
      covMatrixQuadForm (S.submatrix Subtype.val Subtype.val) Δγ.ofLp) := by
    have hmZ : Measurable (fun x : EuclideanSpace ℝ ι ↦ ⟪dropCoord j x, Δγ⟫) :=
      (measurable_inner_euclideanSpace Δγ).comp (measurable_dropCoord j)
    have hZInd : IndepFun (fun ω ↦ ⟪Z ω, Δγ⟫) (fun ω ↦ ⟪Z' ω, Δγ⟫) P := hXX'Indep.comp hmZ hmZ
    have hZZ'0 : ∫ ω, ⟪Z ω, Δγ⟫ * ⟪Z' ω, Δγ⟫ ∂P = 0 := by
      rw [hZInd.integral_fun_mul_eq_mul_integral hZΔγL2.aestronglyMeasurable
        hZ'ΔγL2.aestronglyMeasurable,
        integral_inner_eq_zero_of_hasLaw_multivariateGaussian hZLaw Δγ, zero_mul]
    rw [show (fun ω ↦ (D ω) ^ 2) = fun ω ↦ (βHat j) ^ 2 *
        ((⟪Z ω, Δγ⟫ ^ 2 + ⟪Z' ω, Δγ⟫ ^ 2) - 2 * (⟪Z ω, Δγ⟫ * ⟪Z' ω, Δγ⟫)) by ext ω; dsimp [D]; ring,
      integral_const_mul, integral_sub (integrable_add_fun hZΔγL2.integrable_sq
          hZ'ΔγL2.integrable_sq) ((integrable_mul_of_memLp hZΔγL2 hZ'ΔγL2).const_mul 2),
      integral_add hZΔγL2.integrable_sq hZ'ΔγL2.integrable_sq, integral_const_mul, hZZ'0,
      mul_zero, sub_zero, covMatrixQuadForm_eq_integral_inner_sq (hS.submatrix _) hZLaw Δγ.ofLp,
      covMatrixQuadForm_eq_integral_inner_sq (hS.submatrix _) hZ'Law Δγ.ofLp]; ring
  have hCrossEq : ∫ ω, E₀ ω * D ω ∂P =
      βHat j * ∑ i : ι, Δβ i * ∑ l : {l : ι // l ≠ j}, S i l.1 * Δγ l := by
    let r' : Ω → ℝ := fun ω ↦ X' ω j - gaussianCoordRegMean j 0 S (Z' ω)
    have hInn' := hasAdditiveInnovation_of_hasLaw_multivariateGaussian j hX' hS
    have hr'Meas : Measurable r' := ((measurable_eval_euclideanSpace j).comp hX'Meas).sub
      ((measurable_gaussianCoordRegMean j 0 S).comp ((measurable_dropCoord j).comp hX'Meas))
    have hPairZ' := indepFun_pair_left_of_indepFun hr'Meas ((measurable_dropCoord j).comp hXMeas)
      ((measurable_dropCoord j).comp hX'Meas) hInn'.2.1
      (hXX'Indep.symm.comp (((measurable_eval_euclideanSpace j).sub
        ((measurable_gaussianCoordRegMean j 0 S).comp (measurable_dropCoord j))).prodMk
        (measurable_dropCoord j)) (measurable_dropCoord j))
    have hXtildeZ' : IndepFun Xtilde Z' P := by
      let F : ℝ × EuclideanSpace ℝ {l : ι // l ≠ j} → EuclideanSpace ℝ ι :=
        fun p ↦ reassembleCoord j p.2 (ν p.2 + p.1)
      have hEq : Xtilde = F ∘ fun ω ↦ (r' ω, Z ω) := by
        ext ω i; simp [Xtilde, F, cpiSample_def, Z, Z', r', ν, reassembleCoord_dropCoord]
      exact hEq ▸ hPairZ'.comp ((measurable_reassembleCoord j).comp
        (measurable_snd.prodMk ((hInn'.1.comp measurable_snd).add measurable_fst))) measurable_id
    have hIndE₀Z' : IndepFun E₀ (fun ω ↦ ⟪Z' ω, Δγ⟫) P :=
      hXtildeZ'.comp (measurable_inner_euclideanSpace Δβ) (measurable_inner_euclideanSpace Δγ)
    have hE₀Z'Zero : ∫ ω, E₀ ω * ⟪Z' ω, Δγ⟫ ∂P = 0 := by
      rw [hIndE₀Z'.integral_fun_mul_eq_mul_integral hE₀L2.aestronglyMeasurable
        hZ'ΔγL2.aestronglyMeasurable,
        integral_inner_eq_zero_of_hasLaw_multivariateGaussian hZ'Law Δγ, mul_zero]
    have hE₀Z_eq : ∫ ω, E₀ ω * ⟪Z ω, Δγ⟫ ∂P =
        ∑ i : ι, Δβ i * ∑ l : {l : ι // l ≠ j}, S i l.1 * Δγ l := by
      rw [show (fun ω ↦ E₀ ω * ⟪Z ω, Δγ⟫) = fun ω ↦ ⟪Xtilde ω, Δβ⟫ * ⟪dropCoord j (Xtilde ω), Δγ⟫ by
        ext ω; dsimp [E₀, Z, Xtilde]; rw [dropCoord_cpiSample]]
      exact integral_inner_mul_dropCoord hS hXtildeLaw j Δβ Δγ
    have hSplitD : (fun ω ↦ E₀ ω * D ω) = fun ω ↦ βHat j * (E₀ ω * ⟪Z ω, Δγ⟫ - E₀ ω * ⟪Z' ω, Δγ⟫) :=
      funext fun ω ↦ mul_mul_sub_comm (E₀ ω) (βHat j) ⟪Z ω, Δγ⟫ ⟪Z' ω, Δγ⟫
    rw [hSplitD, integral_const_mul,
      integral_sub (integrable_mul_of_memLp hE₀L2 hZΔγL2) (integrable_mul_of_memLp hE₀L2 hZ'ΔγL2),
      hE₀Z_eq, hE₀Z'Zero, sub_zero]
  rw [integral_sub hIntCpi hIntOrig,
    integral_congr_ae (.of_forall fun ω ↦ sub_sq_comm (mHat (XtildeHat ω)) (Y ω)),
    integral_congr_ae (.of_forall fun ω ↦ sub_sq_comm (mHat (X ω)) (Y ω)),
    hCpiSq, hOrigSq, hED, hOrigXtilde, hDSq, hCrossEq]; ring

/-- Expression of half the expected CPI squared-loss difference under `β j = 0` in terms of
`totalSobolIndex`, `(βHat j)^2 * covMatrixQuadForm S_{-j} Δγ`, and the cross term. -/
theorem half_integral_cpiLossDiff_gaussianLinearModel_of_null {P : Measure Ω}
    {X X' : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hX' : HasLaw X' (multivariateGaussian 0 S) P)
    (hXMeas : Measurable X) (hX'Meas : Measurable X') (j : ι) {β : EuclideanSpace ℝ ι}
    (hNull : β j = 0) (βHat : EuclideanSpace ℝ ι) (γHat : EuclideanSpace ℝ {l : ι // l ≠ j})
    {ε : Ω → ℝ} (hεMeas : Measurable ε) (hIndepεX : IndepFun ε X P)
    (hIndepX' : IndepFun (fun ω ↦ (X ω, ε ω)) X' P) (hεMean : ∫ ω, ε ω ∂P = 0)
    (hεL2 : MemLp ε 2 P) :
    let γ : EuclideanSpace ℝ {l : ι // l ≠ j} := WithLp.toLp 2 (gaussianCoordRegSlope j S)
    let Δβ : EuclideanSpace ℝ ι := β - βHat; let Δγ : EuclideanSpace ℝ {l : ι // l ≠ j} := γ - γHat
    let Y : Ω → ℝ := fun ω ↦ ⟪X ω, β⟫ + ε ω; let mHat : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⟪x, βHat⟫
    let νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ := fun xMinus ↦ ⟪xMinus, γHat⟫
    (1 / 2 : ℝ) *
        ∫ ω, ((mHat (cpiSample j νHat (X ω) (X' ω)) - Y ω) ^ 2 - (mHat (X ω) - Y ω) ^ 2) ∂P =
      totalSobolIndex P X Y j (fun a b ↦ (a - b) ^ 2) (fun x ↦ ⟪x, β⟫)
          (fun xMinus ↦ ⟪xMinus, WithLp.toLp 2 fun l ↦
            β l.1 + β j * gaussianCoordRegSlope j S l⟫) +
        (βHat j) ^ 2 * covMatrixQuadForm (S.submatrix Subtype.val Subtype.val) Δγ.ofLp +
        βHat j * ∑ i : ι, Δβ i * ∑ l : {l : ι // l ≠ j}, S i l.1 * Δγ l := by
  intro γ Δβ Δγ Y mHat νHat
  rw [half_integral_cpiLossDiff_eq_add_crossTerm_of_null hS hX hX' hXMeas hX'Meas j hNull
    βHat γHat hεMeas hIndepεX hIndepX' hεMean hεL2,
    totalSobolIndex_sq_gaussianLinearModel_zero hS hX hXMeas j β hεMeas hIndepεX hεMean hεL2,
    hNull]; ring

/-- Finite-test-sample expectation of `(1 / 2) * cpiEstimator` under `β j = 0` with deterministic
linear predictors `βHat` and `γHat`. -/
theorem half_integral_cpiEstimator_gaussianLinearModel_of_null {P : Measure Ω} {nTest : ℕ}
    (hnTest : 0 < nTest) {XTest X'Test : Fin nTest → Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hX : ∀ k, HasLaw (XTest k) (multivariateGaussian 0 S) P)
    (hX' : ∀ k, HasLaw (X'Test k) (multivariateGaussian 0 S) P)
    (hXMeas : ∀ k, Measurable (XTest k)) (hX'Meas : ∀ k, Measurable (X'Test k)) (j : ι)
    {β : EuclideanSpace ℝ ι} (hNull : β j = 0) (βHat : EuclideanSpace ℝ ι)
    (γHat : EuclideanSpace ℝ {l : ι // l ≠ j}) {εTest : Fin nTest → Ω → ℝ}
    (hεMeas : ∀ k, Measurable (εTest k)) (hIndepεX : ∀ k, IndepFun (εTest k) (XTest k) P)
    (hIndepX' : ∀ k, IndepFun (fun ω ↦ (XTest k ω, εTest k ω)) (X'Test k) P)
    (hεMean : ∀ k, ∫ ω, εTest k ω ∂P = 0) (hεL2 : ∀ k, MemLp (εTest k) 2 P) :
    let γ : EuclideanSpace ℝ {l : ι // l ≠ j} := WithLp.toLp 2 (gaussianCoordRegSlope j S)
    let Δβ : EuclideanSpace ℝ ι := β - βHat; let Δγ : EuclideanSpace ℝ {l : ι // l ≠ j} := γ - γHat
    (1 / 2 : ℝ) * ∫ ω, cpiEstimator j (fun a b ↦ (a - b) ^ 2) (fun x ↦ ⟪x, βHat⟫)
          (fun xMinus ↦ ⟪xMinus, γHat⟫) (fun k ↦ XTest k ω) (fun k ↦ X'Test k ω)
          (fun k ↦ ⟪XTest k ω, β⟫ + εTest k ω) ∂P =
      (βHat j) ^ 2 * covMatrixQuadForm (S.submatrix Subtype.val Subtype.val) Δγ.ofLp +
        βHat j * ∑ i : ι, Δβ i * ∑ l : {l : ι // l ≠ j}, S i l.1 * Δγ l := by
  intro γ Δβ Δγ; let _ : IsProbabilityMeasure P := (hX ⟨0, hnTest⟩).isProbabilityMeasure
  simp_rw [cpiEstimator_def]
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
    integrable_cpiLoss_single j β (indepFun_const_left βHat _) (fun i ↦ memLp_const (βHat i))
      (fun l ↦ memLp_const (γHat l)) (hX k) (hX' k) (hεL2 k) (indepFun_const_left (βHat, γHat) _)]
  have hterm : ∀ k : Fin nTest,
      ∫ ω, (((⟪cpiSample j (fun xMinus ↦ ⟪xMinus, γHat⟫) (XTest k ω) (X'Test k ω), βHat⟫ -
          (⟪XTest k ω, β⟫ + εTest k ω)) ^ 2) -
        ((⟪XTest k ω, βHat⟫ - (⟪XTest k ω, β⟫ + εTest k ω)) ^ 2)) ∂P =
      2 * ((βHat j) ^ 2 * covMatrixQuadForm (S.submatrix Subtype.val Subtype.val) Δγ.ofLp +
        βHat j * ∑ i : ι, Δβ i * ∑ l : {l : ι // l ≠ j}, S i l.1 * Δγ l) := fun k ↦ by
    linear_combination 2 * half_integral_cpiLossDiff_eq_add_crossTerm_of_null hS (hX k) (hX' k)
      (hXMeas k) (hX'Meas k) j hNull βHat γHat (hεMeas k) (hIndepεX k) (hIndepX' k)
      (hεMean k) (hεL2 k)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hnTest.ne']

/-- Unconditional expectation of `cpiEstimator` under the conditional null `β j = 0` for
independent `L²` random linear predictors `bHat ⟂ gHat` with unbiased `gHat` (`E[gHat - γ] = 0`)
independent of the test observations: the cross term vanishes and the expectation factors as
`2 * E[(bHat j)^2] * E[covMatrixQuadForm S_{-j} (γ - gHat)]`. -/
theorem integral_cpiEstimator_of_indepFun_of_null {P : Measure Ω} {nTest : ℕ} (hnTest : 0 < nTest)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (j : ι) {β : EuclideanSpace ℝ ι} (hNull : β j = 0)
    {bHat : Ω → EuclideanSpace ℝ ι} {gHat : Ω → EuclideanSpace ℝ {l : ι // l ≠ j}}
    (hbMeas : Measurable bHat) (hgMeas : Measurable gHat) (hIndβγ : IndepFun bHat gHat P)
    (hbL2 : ∀ i, MemLp (fun ω ↦ bHat ω i) 2 P) (hgL2 : ∀ l, MemLp (fun ω ↦ gHat ω l) 2 P)
    (hgUnbiased : ∀ l, ∫ ω, (gHat ω l - gaussianCoordRegSlope j S l) ∂P = 0)
    {XTest X'Test : Fin nTest → Ω → EuclideanSpace ℝ ι} {εTest : Fin nTest → Ω → ℝ}
    (hXTeMeas : ∀ k, Measurable (XTest k)) (hX'TeMeas : ∀ k, Measurable (X'Test k))
    (hεTeMeas : ∀ k, Measurable (εTest k))
    (hXTe : ∀ k, HasLaw (XTest k) (multivariateGaussian 0 S) P)
    (hX'Te : ∀ k, HasLaw (X'Test k) (multivariateGaussian 0 S) P)
    (hIndepεX : ∀ k, IndepFun (εTest k) (XTest k) P)
    (hIndepX' : ∀ k, IndepFun (fun ω ↦ (XTest k ω, εTest k ω)) (X'Test k) P)
    (hεMean : ∀ k, ∫ ω, εTest k ω ∂P = 0) (hεL2 : ∀ k, MemLp (εTest k) 2 P)
    (hPairTe : ∀ k, IndepFun (fun ω ↦ (bHat ω, gHat ω))
      (fun ω ↦ ((XTest k ω, εTest k ω), X'Test k ω)) P) :
    let γ : EuclideanSpace ℝ {l : ι // l ≠ j} := WithLp.toLp 2 (gaussianCoordRegSlope j S)
    ∫ ω, cpiEstimator j (fun a b ↦ (a - b) ^ 2) (fun x ↦ ⟪x, bHat ω⟫)
        (fun xMinus ↦ ⟪xMinus, gHat ω⟫) (fun k ↦ XTest k ω) (fun k ↦ X'Test k ω)
        (fun k ↦ ⟪XTest k ω, β⟫ + εTest k ω) ∂P =
      2 * ((∫ ω, (bHat ω j) ^ 2 ∂P) *
        ∫ ω, covMatrixQuadForm (S.submatrix Subtype.val Subtype.val)
          (γ.ofLp - (gHat ω).ofLp) ∂P) := by
  intro γ; let _ : IsProbabilityMeasure P := (hXTe ⟨0, hnTest⟩).isProbabilityMeasure
  let Dom := (EuclideanSpace ℝ ι × EuclideanSpace ℝ {l : ι // l ≠ j}) ×
    ((EuclideanSpace ℝ ι × ℝ) × EuclideanSpace ℝ ι)
  let fCpi1 : Dom → ℝ := fun q ↦
    (⟪cpiSample j (fun z ↦ ⟪z, q.1.2⟫) q.2.1.1 q.2.2, q.1.1⟫ - (⟪q.2.1.1, β⟫ + q.2.1.2)) ^ 2 -
      (⟪q.2.1.1, q.1.1⟫ - (⟪q.2.1.1, β⟫ + q.2.1.2)) ^ 2
  have hfMeas : Measurable fCpi1 := by
    have hCpiM : Measurable fun q : Dom ↦ cpiSample j (fun z ↦ ⟪z, q.1.2⟫) q.2.1.1 q.2.2 :=
      (measurable_updateCoord j).comp (measurable_snd.fst.fst.prodMk
        (((measurable_inner_pair_euclideanSpace ((measurable_dropCoord j).comp
          measurable_snd.fst.fst) measurable_fst.snd).add
          (((measurable_eval_euclideanSpace j).comp measurable_snd.snd).sub
            (measurable_inner_pair_euclideanSpace ((measurable_dropCoord j).comp measurable_snd.snd)
              measurable_fst.snd)))))
    have hyM : Measurable fun q : Dom ↦ ⟪q.2.1.1, β⟫ + q.2.1.2 :=
      ((measurable_inner_euclideanSpace β).comp measurable_snd.fst.fst).add measurable_snd.fst.snd
    exact (((measurable_inner_pair_euclideanSpace hCpiM measurable_fst.fst).sub hyM).pow_const
      2).sub (((measurable_inner_pair_euclideanSpace measurable_snd.fst.fst
      measurable_fst.fst).sub hyM).pow_const 2)
  simp_rw [cpiEstimator_def]
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
    integrable_cpiLoss_single j β hIndβγ hbL2 hgL2 (hXTe k) (hX'Te k) (hεL2 k) (hPairTe k)]
  have hTerm : ∀ k : Fin nTest,
      ∫ ω, fCpi1 ((bHat ω, gHat ω), ((XTest k ω, εTest k ω), X'Test k ω)) ∂P =
        2 * ∫ ω, ((bHat ω j) ^ 2 *
            covMatrixQuadForm (S.submatrix Subtype.val Subtype.val) (γ.ofLp - (gHat ω).ofLp) +
          ∑ i : ι, ∑ l : {l : ι // l ≠ j},
            S i l.1 * ((bHat ω j * (β i - bHat ω i)) * (γ l - gHat ω l))) ∂P := fun k ↦ by
    rw [integral_comp_of_indepFun (hbMeas.prodMk hgMeas)
      (((hXTeMeas k).prodMk (hεTeMeas k)).prodMk (hX'TeMeas k)) (hPairTe k) hfMeas
      (integrable_cpiLoss_single j β hIndβγ hbL2 hgL2 (hXTe k) (hX'Te k) (hεL2 k) (hPairTe k)),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω₁ ↦ ?_)
    have hh := half_integral_cpiLossDiff_eq_add_crossTerm_of_null hS (hXTe k) (hX'Te k)
      (hXTeMeas k) (hX'TeMeas k) j hNull (bHat ω₁) (gHat ω₁) (hεTeMeas k) (hIndepεX k)
      (hIndepX' k) (hεMean k) (hεL2 k)
    have hCrossExpand : bHat ω₁ j * ∑ i : ι, (β.ofLp i - (bHat ω₁).ofLp i) *
        ∑ l : {l : ι // l ≠ j}, S i l.1 * (gaussianCoordRegSlope j S l - (gHat ω₁).ofLp l) =
        ∑ i : ι, ∑ l : {l : ι // l ≠ j},
          S i l.1 * ((bHat ω₁ j * (β i - bHat ω₁ i)) * (γ l - gHat ω₁ l)) := by
      simp only [Finset.mul_sum, γ]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp [fCpi1] at hh ⊢; rw [hCrossExpand] at hh; linear_combination 2 * hh
  change (1 / (nTest : ℝ)) * ∑ k : Fin nTest,
    ∫ ω, fCpi1 ((bHat ω, gHat ω), ((XTest k ω, εTest k ω), X'Test k ω)) ∂P = _
  simp_rw [hTerm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [one_div, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hnTest.ne')]
  have hQuadMeas₂ : Measurable fun g : EuclideanSpace ℝ {l : ι // l ≠ j} ↦
      covMatrixQuadForm (S.submatrix Subtype.val Subtype.val) (γ.ofLp - g.ofLp) := by
    simp only [covMatrixQuadForm_apply, Pi.sub_apply]
    exact Finset.measurable_sum _ fun l₁ _ ↦ Finset.measurable_sum _ fun l₂ _ ↦
      (measurable_const.mul (measurable_const.sub (measurable_eval_euclideanSpace l₁))).mul
        (measurable_const.sub (measurable_eval_euclideanSpace l₂))
  have hQuadIndep : IndepFun (fun ω ↦ (bHat ω j) ^ 2) (fun ω ↦
      covMatrixQuadForm (S.submatrix Subtype.val Subtype.val) (γ.ofLp - (gHat ω).ofLp)) P :=
    hIndβγ.comp ((measurable_eval_euclideanSpace j).pow_const 2) hQuadMeas₂
  have hQ₂Int :=
    integrable_covMatrixQuadForm_sub_of_memLp (S.submatrix Subtype.val Subtype.val) γ.ofLp hgL2
  have hIndIL : ∀ (i : ι) (l : {l : ι // l ≠ j}),
      IndepFun (fun ω ↦ bHat ω j * (β i - bHat ω i)) (fun ω ↦ γ l - gHat ω l) P := fun i l ↦
    (hIndβγ.comp ((measurable_eval_euclideanSpace j).mul
      (measurable_const.sub (measurable_eval_euclideanSpace i)))
      (measurable_const.sub (measurable_eval_euclideanSpace l))).congr
      (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl)
  have hβSubL2 : ∀ i, MemLp (fun ω ↦ β i - bHat ω i) 2 P := fun i ↦ (memLp_const (β i)).sub (hbL2 i)
  have hγSubL2 : ∀ l, MemLp (fun ω ↦ γ l - gHat ω l) 2 P := fun l ↦ (memLp_const (γ l)).sub (hgL2 l)
  have hCrossTermInt : ∀ (i : ι) (l : {l : ι // l ≠ j}),
      Integrable (fun ω ↦ S i l.1 * ((bHat ω j * (β i - bHat ω i)) * (γ l - gHat ω l))) P :=
    fun i l ↦ (integrable_mul_of_indepFun (hIndIL i l)
      (integrable_mul_of_memLp (hbL2 j) (hβSubL2 i))
      ((hγSubL2 l).integrable one_le_two)).const_mul (S i l.1)
  have hCrossZero : ∫ ω, (∑ i : ι, ∑ l : {l : ι // l ≠ j},
      S i l.1 * ((bHat ω j * (β i - bHat ω i)) * (γ l - gHat ω l))) ∂P = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦ hCrossTermInt i l]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hCrossTermInt i l]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hγMean0 : ∫ ω, (γ l - gHat ω l) ∂P = 0 := by
      rw [show (fun ω ↦ γ l - gHat ω l) = fun ω ↦ -(gHat ω l - gaussianCoordRegSlope j S l) by
        ext ω; dsimp [γ]; ring, integral_neg, hgUnbiased l, neg_zero]
    rw [integral_const_mul, (hIndIL i l).integral_fun_mul_eq_mul_integral
      ((hbL2 j).aestronglyMeasurable.mul (hβSubL2 i).aestronglyMeasurable)
      (hγSubL2 l).aestronglyMeasurable, hγMean0, mul_zero, mul_zero]
  rw [integral_add (integrable_mul_of_indepFun hQuadIndep (hbL2 j).integrable_sq hQ₂Int)
      (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦ hCrossTermInt i l),
    hCrossZero, add_zero, hQuadIndep.integral_fun_mul_eq_mul_integral
      (hbL2 j).integrable_sq.aestronglyMeasurable hQ₂Int.aestronglyMeasurable]

end LinearBiasDecompositions

/-! ### 2. Concrete bivariate Gaussian witnesses on `Fin 2` -/

section BivariateWitness

private lemma univ_fin2_compl0 :
    (Finset.univ : Finset {l : Fin 2 // l ≠ 0}) = {⟨1, by decide⟩} := by ext a; fin_cases a; simp

/-- Concrete witness: on `bivariateGaussianMeasure` with `β = ![2, 1]`, `βHat = ![1, 1]`, and
`β'Hat = 0`, the expected LOCO squared-loss difference at coordinate `0` equals `6`. -/
theorem bivariateGaussian_witness_locoBias :
    let β : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let βHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let β'Hat : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} := 0
    ∫ p : EuclideanSpace ℝ (Fin 2) × ℝ,
        ((⟪dropCoord 0 p.1, β'Hat⟫ - (⟪p.1, β⟫ + p.2)) ^ 2 -
          (⟪p.1, βHat⟫ - (⟪p.1, β⟫ + p.2)) ^ 2) ∂bivariateGaussianMeasure = 6 := by
  intro β βHat β'Hat
  obtain ⟨hεMean, hεL2, _⟩ := gaussianReal_zero_moments hasLaw_snd_bivariateGaussianMeasure
  rw [integral_locoLossDiff_gaussianLinearModel bivariateGaussianCov_posDef.posSemidef
    hasLaw_fst_bivariateGaussianMeasure 0 β βHat β'Hat
    indepFun_fst_snd_bivariateGaussianMeasure.symm hεMean hεL2,
    gaussianCoordCondVar_bivariateGaussianCov]
  simp only [covMatrixQuadForm_apply, Fin.sum_univ_two, univ_fin2_compl0,
    Finset.sum_singleton, Matrix.submatrix_apply, β, βHat, β'Hat, Pi.sub_apply, PiLp.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, gaussianCoordRegSlope_bivariateGaussianCov]
  simp; norm_num

/-- Concrete witness under the conditional null `β = ![0, 1]` on `bivariateGaussianCov`: for
deterministic predictors `βHat = ![1, 0]` and `γHat = 0`, half the expected CPI loss difference
equals `1 / 2`, whereas the leading quadratic term is `1 / 4` and the cross term is `1 / 4 ≠ 0`. -/
theorem bivariateGaussian_witness_cpiBias_nonzero_crossTerm :
    let P₀ := bivariateGaussianMeasure.prod (multivariateGaussian 0 bivariateGaussianCov)
    let β : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let βHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let γ : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} :=
      WithLp.toLp 2 (gaussianCoordRegSlope 0 bivariateGaussianCov)
    let γHat : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} := 0
    let Δβ : EuclideanSpace ℝ (Fin 2) := β - βHat
    let Δγ : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} := γ - γHat
    (βHat 0 * ∑ i : Fin 2, Δβ i * ∑ l : {l : Fin 2 // l ≠ 0},
        bivariateGaussianCov i l.1 * Δγ l = 1 / 4) ∧
      ((βHat 0) ^ 2 * covMatrixQuadForm
        (bivariateGaussianCov.submatrix Subtype.val Subtype.val) Δγ.ofLp = 1 / 4) ∧
      ((1 / 2 : ℝ) * ∫ q, ((⟪cpiSample 0 (fun xMinus ↦ ⟪xMinus, γHat⟫) q.1.1 q.2, βHat⟫ -
            (⟪q.1.1, β⟫ + q.1.2)) ^ 2 -
          (⟪q.1.1, βHat⟫ - (⟪q.1.1, β⟫ + q.1.2)) ^ 2) ∂P₀ = 1 / 2) := by
  intro P₀ β βHat γ γHat Δβ Δγ
  let _ : IsProbabilityMeasure bivariateGaussianMeasure :=
    hasLaw_fst_bivariateGaussianMeasure.isProbabilityMeasure
  let _ : IsProbabilityMeasure (multivariateGaussian 0 bivariateGaussianCov) := inferInstance
  have hCross : βHat 0 * ∑ i : Fin 2, Δβ i * ∑ l : {l : Fin 2 // l ≠ 0},
      bivariateGaussianCov i l.1 * Δγ l = 1 / 4 := by
    simp only [Fin.sum_univ_two, univ_fin2_compl0, Finset.sum_singleton, Δβ, Δγ, γ, γHat, β, βHat,
      PiLp.sub_apply, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      gaussianCoordRegSlope_bivariateGaussianCov]; simp; norm_num
  have hQuad : (βHat 0) ^ 2 * covMatrixQuadForm
      (bivariateGaussianCov.submatrix Subtype.val Subtype.val) Δγ.ofLp = 1 / 4 := by
    simp only [covMatrixQuadForm_apply, univ_fin2_compl0,
      Finset.sum_singleton, Matrix.submatrix_apply, Δγ, γ, γHat, βHat, PiLp.sub_apply,
      PiLp.zero_apply, Matrix.cons_val_zero, gaussianCoordRegSlope_bivariateGaussianCov]
    simp; norm_num
  refine ⟨hCross, hQuad, ?_⟩
  let Ω₀ := (EuclideanSpace ℝ (Fin 2) × ℝ) × EuclideanSpace ℝ (Fin 2)
  have hFst : HasLaw (Prod.fst : Ω₀ → _) bivariateGaussianMeasure P₀ :=
    ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hX' : HasLaw (Prod.snd : Ω₀ → _) (multivariateGaussian 0 bivariateGaussianCov) P₀ :=
    ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  obtain ⟨hεMean, hεL2, _⟩ :=
    gaussianReal_zero_moments (hasLaw_snd_bivariateGaussianMeasure.comp hFst)
  have hIndepεX : IndepFun (fun q : Ω₀ ↦ q.1.2) (fun q ↦ q.1.1) P₀ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.snd.aemeasurable
      measurable_fst.fst.aemeasurable,
      show P₀.map (fun q ↦ (q.1.2, q.1.1)) = bivariateGaussianMeasure.map (fun p ↦ (p.2, p.1)) by
        rw [← hFst.map_eq, Measure.map_map (measurable_snd.prodMk measurable_fst) measurable_fst]
        rfl,
      show P₀.map (fun q ↦ q.1.2) = bivariateGaussianMeasure.map Prod.snd by
        rw [← hFst.map_eq, Measure.map_map measurable_snd measurable_fst]; rfl,
      show P₀.map (fun q ↦ q.1.1) = bivariateGaussianMeasure.map Prod.fst by
        rw [← hFst.map_eq, Measure.map_map measurable_fst measurable_fst]; rfl]
    exact (indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable
      measurable_fst.aemeasurable).mp indepFun_fst_snd_bivariateGaussianMeasure.symm
  exact (half_integral_cpiLossDiff_eq_add_crossTerm_of_null
    bivariateGaussianCov_posDef.posSemidef (hasLaw_fst_bivariateGaussianMeasure.comp hFst) hX'
    measurable_fst.fst measurable_snd 0 (show β 0 = 0 from rfl) βHat γHat measurable_fst.snd
    hIndepεX (indepFun_prod measurable_id measurable_id) hεMean hεL2).trans
    (by change (βHat 0) ^ 2 * _ + βHat 0 * _ = 1 / 2; rw [hQuad, hCross]; norm_num)

end BivariateWitness

end Papers.arxiv_2501_17520

end
