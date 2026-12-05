module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyao Cui, Qunsong Zeng, Minze Chen,
   Zhanwei Wang, Tianqi Mao, Dezhi Zheng, Kaibin Huang, "Rydberg Atomic Receivers for Multi-Band
   Communications and Sensing", arXiv:2505.24168 (v3), https://arxiv.org/abs/2505.24168. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_24168/README.md.
-/

public import PaperLib.InformationTheory.Entropy.ComplexGaussian
public import PaperLib.Optimization.NonlinearProgramming.SimplexResource
public import PaperLib.Statistics.Estimation.CramerRao.FisherMatrixBound
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2505_24168.SensitivityMax
public import Papers.arxiv_2505_24168.SteadyStateUniqueness
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Band Wireless Displacement Sensing, NCRLB Minimization, and Cesium Benchmark

Multi-band target-displacement sensing, ML phase estimation, CRLB/NCRLB analysis, closed-form
simplex Rabi-attention optimization, and the Cesium dual-band benchmark from Sections V-B and
VI-B/C (Table I) of Mingyao Cui, Qunsong Zeng, Minze Chen, Zhanwei Wang, Tianqi Mao, Dezhi Zheng,
and Kaibin Huang, *Rydberg Atomic Receivers for Multi-Band Communications and Sensing*
(`arXiv:2505.24168v3`, `manuscript_arxiv.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_24168.sensingReceivedSignal`,
  `digitalBasebandSignal_eq_sensingReceivedSignal`, `mlDisplacementEstimator`,
  `mlDisplacementEstimator_mem_Ico`, `mlDisplacementEstimator_mem_Icc`,
  `mlDisplacementEstimator_noiseless_exact`, `sensingGaussianLikelihood`,
  `sensingGaussianLikelihood_eq_properComplexGaussianPDFReal`,
  `isMaxOn_sensingGaussianLikelihood_mlDisplacementEstimator`,
  `mlDisplacementEstimator_unique_on_Ico`.
- `uniformSymmetricSecondMoment`, `uniformSymmetricSecondMoment_eq_variance`,
  `uniformSymmetricSecondMoment_eq`, `uniformDisplacementSecondMoment`,
  `uniformDisplacementSecondMoment_eq`, `sensingLogLikelihood`, `sensingLogLikelihood_eq`,
  `hasDerivAt_sensingLogLikelihood`, `hasDerivAt_sensingLogLikelihood_score`, `sensingFisherInfo`,
  `scalarScore_sensing_eq`, `memLp_scalarScore_sensing`, `scalarFisherInfo_sensing_eq`,
  `neg_integral_secondDeriv_sensingLogLikelihood_eq`, `displacementCRLB`,
  `displacementCRLB_le_variance_of_scoreCov`, `displacementCRLB_le_variance_of_locallyUnbiased`,
  `exists_locallyUnbiased_attains_displacementCRLB`.
- `displacementNCRLB`, `displacementNCRLB_eq_inv_snr`, `sensingConstTerm`, `sensingXi`,
  `displacementNCRLB_decoupled_eq`, `sum_displacementNCRLB_eq_const_add_sum_div`,
  `optimalSensingRabiAttention`, `optimalSensingRabiAttention_lt_iff`,
  `strictConvexOn_sum_displacementNCRLB`, `optimalSensingRabiAttention_isMinOn_posSimplex`,
  `optimalSensingRabiAttention_isMinOn_sum_displacementNCRLB`,
  `optimalSensingRabiAttention_isMinOn_ennreal_simplex`, `optimalSensingRefRabiFreq`,
  `optimalSensingRefRabiFreq_properties`, `cesiumDualBand_sensing_benchmark`.

## Source correspondence

- Section V-B, Eqs.,,
  (`manuscript_arxiv.tex:825-864`): `sensingReceivedSignal` ..
  `mlDisplacementEstimator_unique_on_Ico`, `uniformSymmetricSecondMoment` ..
  `exists_locallyUnbiased_attains_displacementCRLB`, `displacementNCRLB` ..
  `optimalSensingRefRabiFreq_properties`.
- Section VI-B/C, Table I (`manuscript_arxiv.tex:963-984, 1079-1084`):
  `cesiumDualBand_sensing_benchmark`.
-/

public section

namespace Papers.arxiv_2505_24168

open Complex MeasureTheory Set
open scoped BigOperators ENNReal Matrix ComplexOrder

/-! ### Received Sensing Signal and Maximum-Likelihood Displacement Estimator -/

/-- Noisy received digital baseband sensing signal in band `n`. -/
noncomputable def sensingReceivedSignal (ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ) (z : ℂ) : ℂ :=
  ((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * sensingDataSignal h ω c d + z
/-- Definitional unfolding of `sensingReceivedSignal`. -/
theorem sensingReceivedSignal_def (ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ) (z : ℂ) :
    sensingReceivedSignal ρg αn μn h ω c d z =
      ((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * sensingDataSignal h ω c d + z := by rfl

/-- Specialization of `digitalBasebandSignal` to `sensingReceivedSignal` when
`rabiSumSquare Ωr = optimalRabiSumSquare χ₀ Γ > 0`. -/
theorem digitalBasebandSignal_eq_sensingReceivedSignal {N : ℕ} (Iin χ₀ Γ ħ : ℝ)
    (μ : Fin N → ℝ) {Ωr : Fin N → ℝ} (hΩr : ∀ m, 0 ≤ Ωr m)
    (hA : rabiSumSquare Ωr = optimalRabiSumSquare χ₀ Γ) (hA_pos : 0 < optimalRabiSumSquare χ₀ Γ)
    (h : Fin N → ℂ) (ω : Fin N → ℝ) (c : ℝ) (d : Fin N → ℝ) (z : Fin N → ℂ) (n : Fin N) :
    digitalBasebandSignal (bandGain Iin χ₀ Γ ħ μ Ωr n)
        (sensingDataSignal (h n) (ω n) c (d n)) (z n) =
      sensingReceivedSignal (optimalGlobalGain Iin χ₀ Γ ħ) (rabiAttention Ωr n) (μ n)
        (h n) (ω n) c (d n) (z n) := by
  rw [digitalBasebandSignal_def, bandGain_eq_decoupled Iin χ₀ Γ ħ μ hΩr (hA ▸ hA_pos.ne') n, hA,
    ← optimalGlobalGain_def, sensingReceivedSignal_def]

/-- Maximum-likelihood target-displacement estimator `-(c / ω) * arg (y / (ρg √αn μn h))`. -/
noncomputable def mlDisplacementEstimator (c ω ρg αn μn : ℝ) (h y : ℂ) : ℝ :=
  -(c / ω) * Complex.arg (y / (((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h))
/-- Definitional unfolding of `mlDisplacementEstimator`. -/
theorem mlDisplacementEstimator_def (c ω ρg αn μn : ℝ) (h y : ℂ) :
    mlDisplacementEstimator c ω ρg αn μn h y =
      -(c / ω) * Complex.arg (y / (((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h)) := by rfl

/-- For `0 < c` and `0 < ω`, `mlDisplacementEstimator` lies in `[-(π * c / ω), π * c / ω)`. -/
theorem mlDisplacementEstimator_mem_Ico {c ω : ℝ} (hc : 0 < c) (hω : 0 < ω)
    (ρg αn μn : ℝ) (h y : ℂ) :
    mlDisplacementEstimator c ω ρg αn μn h y ∈
      Set.Ico (-(Real.pi * c / ω)) (Real.pi * c / ω) := by
  rw [mlDisplacementEstimator_def]
  have hcω : 0 < c / ω := div_pos hc hω
  exact ⟨by nlinarith [Complex.arg_le_pi (y / (((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h)),
      show Real.pi * c / ω = (c / ω) * Real.pi by ring],
    by nlinarith [Complex.neg_pi_lt_arg (y / (((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h)),
      show Real.pi * c / ω = (c / ω) * Real.pi by ring]⟩

/-- Closed-interval range bound `mlDisplacementEstimator ∈ [-(π * c / ω), π * c / ω]`. -/
theorem mlDisplacementEstimator_mem_Icc {c ω : ℝ} (hc : 0 < c) (hω : 0 < ω)
    (ρg αn μn : ℝ) (h y : ℂ) :
    mlDisplacementEstimator c ω ρg αn μn h y ∈ Set.Icc (-(Real.pi * c / ω)) (Real.pi * c / ω) :=
  Set.Ico_subset_Icc_self (mlDisplacementEstimator_mem_Ico hc hω ρg αn μn h y)

private lemma arg_exp_I_mul_ofReal {θ : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg (Complex.exp (Complex.I * (θ : ℂ))) = θ := by
  rw [show Complex.exp (Complex.I * (θ : ℂ)) =
    ((1 : ℝ) : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) by
    rw [Complex.ofReal_one, one_mul, mul_comm, Complex.exp_mul_I]]
  exact Complex.arg_mul_cos_add_sin_mul_I one_pos hθ

private lemma arg_exp_neg_I_mul_ofReal {θ : ℝ} (hθ : θ ∈ Set.Ico (-Real.pi) Real.pi) :
    Complex.arg (Complex.exp (-Complex.I * (θ : ℂ))) = -θ := by
  rw [show -Complex.I * (θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) by push_cast; ring]
  exact arg_exp_I_mul_ofReal ⟨by linarith [hθ.2], by linarith [hθ.1]⟩

private lemma sensingEffectiveGain_ne_zero {ρg αn μn : ℝ} {h : ℂ}
    (hρg : ρg ≠ 0) (hαn : 0 < αn) (hμn : μn ≠ 0) (hh : h ≠ 0) :
    (((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h) ≠ 0 := by
  have h1 := (Real.sqrt_pos.mpr hαn).ne'; positivity

private lemma noiseless_sensingReceivedSignal_eq (ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ) :
    sensingReceivedSignal ρg αn μn h ω c d 0 =
      (((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h) *
        Complex.exp (-Complex.I * (((ω / c) * d : ℝ) : ℂ)) := by
  rw [sensingReceivedSignal_def, sensingDataSignal_def, add_zero]; ring

private lemma phase_mem_Ico_of_mem_Ico {c ω d : ℝ} (hc : 0 < c) (hω : 0 < ω)
    (hd : d ∈ Set.Ico (-(Real.pi * c / ω)) (Real.pi * c / ω)) :
    (ω / c) * d ∈ Set.Ico (-Real.pi) Real.pi :=
  have hωc : 0 < ω / c := div_pos hω hc
  ⟨(show -Real.pi = (ω / c) * (-(Real.pi * c / ω)) by field_simp [hc.ne', hω.ne']) ▸
      mul_le_mul_of_nonneg_left hd.1 hωc.le,
    (show Real.pi = (ω / c) * (Real.pi * c / ω) by field_simp [hc.ne', hω.ne']) ▸
      mul_lt_mul_of_pos_left hd.2 hωc⟩

/-- Exact noiseless displacement recovery on `[-(π * c / ω), π * c / ω)`. -/
theorem mlDisplacementEstimator_noiseless_exact {c ω ρg αn μn : ℝ} {h : ℂ} {d : ℝ}
    (hc : 0 < c) (hω : 0 < ω) (hρg : ρg ≠ 0) (hαn : 0 < αn) (hμn : μn ≠ 0)
    (hh : h ≠ 0) (hd : d ∈ Set.Ico (-(Real.pi * c / ω)) (Real.pi * c / ω)) :
    mlDisplacementEstimator c ω ρg αn μn h
      (sensingReceivedSignal ρg αn μn h ω c d 0) = d := by
  set g : ℂ := ((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h
  rw [mlDisplacementEstimator_def, noiseless_sensingReceivedSignal_eq]
  change -(c / ω) * Complex.arg (g * Complex.exp (-Complex.I * (((ω / c) * d : ℝ) : ℂ)) / g) = d
  rw [mul_div_cancel_left₀ _ (sensingEffectiveGain_ne_zero hρg hαn hμn hh),
    arg_exp_neg_I_mul_ofReal (phase_mem_Ico_of_mem_Ico hc hω hd)]; field_simp [hc.ne', hω.ne']

/-- Circularly symmetric complex Gaussian likelihood density for displacement `d`. -/
noncomputable def sensingGaussianLikelihood (σSq ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ)
    (y : ℂ) : ℝ :=
  InformationTheory.complexGaussianPDF σSq (y - sensingReceivedSignal ρg αn μn h ω c d 0)
/-- Definitional unfolding of `sensingGaussianLikelihood`. -/
theorem sensingGaussianLikelihood_def (σSq ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ) (y : ℂ) :
    sensingGaussianLikelihood σSq ρg αn μn h ω c d y = (1 / (Real.pi * σSq)) *
      Real.exp (-‖y - sensingReceivedSignal ρg αn μn h ω c d 0‖ ^ 2 / σSq) := by
  rw [sensingGaussianLikelihood, InformationTheory.complexGaussianPDF_def,
    Complex.normSq_eq_norm_sq, one_div, neg_div]
/-- Identification of `sensingGaussianLikelihood` with `properComplexGaussianPDFReal` for
`0 < σSq`. -/
theorem sensingGaussianLikelihood_eq_properComplexGaussianPDFReal {σSq : ℝ} (hσ : 0 < σSq)
    (ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ) (y : ℂ) :
    sensingGaussianLikelihood σSq ρg αn μn h ω c d y =
      TauCeti.Probability.properComplexGaussianPDFReal
        (fun _ : Unit ↦ sensingReceivedSignal ρg αn μn h ω c d 0)
        (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ)) (fun _ ↦ y) := by
  let s : ℂ := sensingReceivedSignal ρg αn μn h ω c d 0
  have hC : (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ)).PosDef :=
    Matrix.PosDef.diagonal fun _ ↦ Complex.zero_lt_real.mpr hσ
  rw [sensingGaussianLikelihood,
    InformationTheory.complexGaussianPDF_eq_properComplexGaussianPDFReal hσ (y - s),
    TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ hC,
    TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ hC,
    show (fun _ : Unit ↦ y) - (fun _ : Unit ↦ s) = fun _ : Unit ↦ y - s from rfl,
    show (fun _ : Unit ↦ y - s) - (0 : Unit → ℂ) = fun _ : Unit ↦ y - s from by ext; simp]

private lemma norm_sensingReceivedSignal_noiseless (ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ) :
    ‖sensingReceivedSignal ρg αn μn h ω c d 0‖ =
      ‖(((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h)‖ := by
  rw [noiseless_sensingReceivedSignal_eq, norm_mul,
    show -Complex.I * (((ω / c) * d : ℝ) : ℂ) = (((-((ω / c) * d) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_sub_mlEstimator {c ω ρg αn μn : ℝ} {h y : ℂ}
    (hc : 0 < c) (hω : 0 < ω) (hρg : ρg ≠ 0) (hαn : 0 < αn) (hμn : μn ≠ 0)
    (hh : h ≠ 0) (hy : y ≠ 0) :
    ‖y - sensingReceivedSignal ρg αn μn h ω c (mlDisplacementEstimator c ω ρg αn μn h y) 0‖ =
      |‖y‖ - ‖(((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h)‖| := by
  set g : ℂ := ((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h
  have hg : g ≠ 0 := sensingEffectiveGain_ne_zero hρg hαn hμn hh
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hy_c : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
  have hg_c : (‖g‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hg).ne'
  have hphase : -((ω / c) * mlDisplacementEstimator c ω ρg αn μn h y) = Complex.arg (y / g) := by
    rw [mlDisplacementEstimator_def]; change -((ω / c) * (-(c / ω) * Complex.arg (y / g))) = _
    field_simp [hc.ne', hω.ne']
  have hexp_eq : Complex.exp (-Complex.I * (((ω / c) *
      mlDisplacementEstimator c ω ρg αn μn h y : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((Complex.arg (y / g) : ℝ) : ℂ)) := by
    congr 1; rw [← hphase]; push_cast; ring
  have hpolar : g * Complex.exp (Complex.I * ((Complex.arg (y / g) : ℝ) : ℂ)) =
      ((‖g‖ / ‖y‖ : ℝ) : ℂ) * y := by
    rw [show g * Complex.exp (Complex.I * (Complex.arg (y / g) : ℂ)) =
        (((‖g‖ / ‖y‖ : ℝ) : ℂ) * g) * (((‖y / g‖ : ℝ) : ℂ) *
          Complex.exp ((Complex.arg (y / g) : ℂ) * Complex.I)) by
        rw [norm_div, Complex.ofReal_div, mul_comm Complex.I]; push_cast; field_simp [hy_c, hg_c],
      Complex.norm_mul_exp_arg_mul_I]; field_simp [hg]
  rw [noiseless_sensingReceivedSignal_eq, hexp_eq]
  change ‖y - g * Complex.exp (Complex.I * ((Complex.arg (y / g) : ℝ) : ℂ))‖ = |‖y‖ - ‖g‖|
  rw [hpolar, show y - ((‖g‖ / ‖y‖ : ℝ) : ℂ) * y = (((‖y‖ - ‖g‖) / ‖y‖ : ℝ) : ℂ) * y by
    push_cast; field_simp [hy_c], norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos hy_pos, div_mul_cancel₀ _ hy_pos.ne']

/-- Global maximization of `sensingGaussianLikelihood` over `[-(π * c / ω), π * c / ω]` at
`mlDisplacementEstimator c ω ρg αn μn h y`. -/
theorem isMaxOn_sensingGaussianLikelihood_mlDisplacementEstimator
    {σSq c ω ρg αn μn : ℝ} {h y : ℂ}
    (hσ : 0 < σSq) (hc : 0 < c) (hω : 0 < ω) (hρg : ρg ≠ 0) (hαn : 0 < αn) (hμn : μn ≠ 0)
    (hh : h ≠ 0) (hy : y ≠ 0) :
    IsMaxOn (fun d ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c d y)
      (Set.Icc (-(Real.pi * c / ω)) (Real.pi * c / ω))
      (mlDisplacementEstimator c ω ρg αn μn h y) := fun d _ ↦ by
  change sensingGaussianLikelihood σSq ρg αn μn h ω c d y ≤
    sensingGaussianLikelihood σSq ρg αn μn h ω c (mlDisplacementEstimator c ω ρg αn μn h y) y
  rw [sensingGaussianLikelihood_def, sensingGaussianLikelihood_def,
    norm_sub_mlEstimator hc hω hρg hαn hμn hh hy]
  have hbound : |‖y‖ - ‖(((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h)‖| ≤
      ‖y - sensingReceivedSignal ρg αn μn h ω c d 0‖ :=
    norm_sensingReceivedSignal_noiseless ρg αn μn h ω c d ▸ abs_norm_sub_norm_le y _
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (pow_le_pow_left₀ (abs_nonneg _) hbound 2)) hσ.le))
    (one_div_nonneg.mpr (mul_pos Real.pi_pos hσ).le)

/-- Uniqueness of `mlDisplacementEstimator` as the global maximizer of `sensingGaussianLikelihood`
on `[-(π * c / ω), π * c / ω)`. -/
theorem mlDisplacementEstimator_unique_on_Ico
    {σSq c ω ρg αn μn : ℝ} {h : ℂ} {d : ℝ} {y : ℂ}
    (hσ : 0 < σSq) (hc : 0 < c) (hω : 0 < ω) (hρg : ρg ≠ 0) (hαn : 0 < αn) (hμn : μn ≠ 0)
    (hh : h ≠ 0) (hy : y ≠ 0)
    (hd : d ∈ Set.Ico (-(Real.pi * c / ω)) (Real.pi * c / ω))
    (hd_max : IsMaxOn (fun d' ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c d' y)
      (Set.Ico (-(Real.pi * c / ω)) (Real.pi * c / ω)) d) :
    d = mlDisplacementEstimator c ω ρg αn μn h y := by
  set g : ℂ := ((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h
  set w : ℂ := sensingReceivedSignal ρg αn μn h ω c d 0
  have hg : g ≠ 0 := sensingEffectiveGain_ne_zero hρg hαn hμn hh
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hw_norm : ‖w‖ = ‖g‖ := norm_sensingReceivedSignal_noiseless ρg αn μn h ω c d
  have hw_pos : 0 < ‖w‖ := hw_norm ▸ norm_pos_iff.mpr hg
  have hge := hd_max (mlDisplacementEstimator_mem_Ico hc hω ρg αn μn h y)
  change sensingGaussianLikelihood σSq ρg αn μn h ω c
      (mlDisplacementEstimator c ω ρg αn μn h y) y ≤
    sensingGaussianLikelihood σSq ρg αn μn h ω c d y at hge
  rw [sensingGaussianLikelihood_def, sensingGaussianLikelihood_def,
    norm_sub_mlEstimator hc hω hρg hαn hμn hh hy] at hge
  have hsq_le : ‖y - w‖ ^ 2 ≤ (‖y‖ - ‖w‖) ^ 2 := by
    have hm := (div_le_div_iff_of_pos_right hσ).mp (Real.exp_le_exp.mp
      (le_of_mul_le_mul_left hge (one_div_pos.mpr (mul_pos Real.pi_pos hσ))))
    rw [sq_abs, ← hw_norm] at hm; linarith
  have hcol : (‖w‖ : ℂ) * y = (‖y‖ : ℂ) * w := by
    have hsq : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 - ‖z‖ ^ 2 = 0 := fun z ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hsum0 : (‖w‖ * y.re - ‖y‖ * w.re) ^ 2 + (‖w‖ * y.im - ‖y‖ * w.im) ^ 2 ≤ 0 := by
      have hid : (‖w‖ * y.re - ‖y‖ * w.re) ^ 2 + (‖w‖ * y.im - ‖y‖ * w.im) ^ 2 =
          ‖y‖ * ‖w‖ * (‖y - w‖ ^ 2 - (‖y‖ - ‖w‖) ^ 2) := by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        linear_combination (‖w‖ ^ 2 - ‖y‖ * ‖w‖) * hsq y + (‖y‖ ^ 2 - ‖y‖ * ‖w‖) * hsq w
      exact hid.symm ▸
        mul_nonpos_of_nonneg_of_nonpos (mul_pos hy_pos hw_pos).le (sub_nonpos.mpr hsq_le)
    exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
  set r : ℝ := ‖y‖ / ‖w‖
  have hw_c : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
  have hy_eq : y = (r : ℂ) * w :=
    mul_left_cancel₀ hw_c (by rw [hcol]; dsimp only [r]; push_cast; field_simp [hw_c])
  have harg := congrArg Complex.arg (show y / g =
      (r : ℂ) * Complex.exp (-Complex.I * (((ω / c) * d : ℝ) : ℂ)) by
    conv_lhs => rw [hy_eq]
    dsimp only [w]; rw [noiseless_sensingReceivedSignal_eq, mul_div_assoc,
      mul_div_cancel_left₀ _ hg])
  rw [Complex.arg_real_mul _ (div_pos hy_pos hw_pos),
    arg_exp_neg_I_mul_ofReal (phase_mem_Ico_of_mem_Ico hc hω hd)] at harg
  rw [mlDisplacementEstimator_def]; change d = -(c / ω) * Complex.arg (y / g)
  rw [harg]; field_simp [hc.ne', hω.ne']

/-! ### Uniform Displacement Second Moment, Fisher Information, CRLB, and NCRLB -/

/-- Second moment `∫ x, x ^ 2 ∂uniformMeasure (-L) L` of the uniform prior on `[-L, L]`. -/
noncomputable def uniformSymmetricSecondMoment (L : ℝ) : ℝ :=
  ∫ x, x ^ 2 ∂TauCeti.Probability.uniformMeasure (-L) L
/-- Definitional unfolding of `uniformSymmetricSecondMoment`. -/
theorem uniformSymmetricSecondMoment_def (L : ℝ) :
    uniformSymmetricSecondMoment L =
      ∫ x, x ^ 2 ∂TauCeti.Probability.uniformMeasure (-L) L := by rfl
/-- Identification of `uniformSymmetricSecondMoment L` with `variance id (uniformMeasure (-L) L)`
for `0 < L`. -/
theorem uniformSymmetricSecondMoment_eq_variance {L : ℝ} (hL : 0 < L) :
    uniformSymmetricSecondMoment L =
      ProbabilityTheory.variance id (TauCeti.Probability.uniformMeasure (-L) L) := by
  rw [ProbabilityTheory.variance_eq_integral aemeasurable_id]
  simp [TauCeti.Probability.integral_id_uniformMeasure (by linarith : -L < L),
    uniformSymmetricSecondMoment_def]
/-- Closed-form second moment `L ^ 2 / 3` of the uniform distribution on `[-L, L]` for `0 < L`. -/
theorem uniformSymmetricSecondMoment_eq {L : ℝ} (hL : 0 < L) :
    uniformSymmetricSecondMoment L = L ^ 2 / 3 := by
  rw [uniformSymmetricSecondMoment_def,
    TauCeti.Probability.integral_uniformMeasure (by linarith : -L ≤ L) (fun x : ℝ ↦ x ^ 2),
    smul_eq_mul, integral_pow]
  norm_num; field_simp [hL.ne']; ring

/-- Prior displacement second moment `uniformSymmetricSecondMoment (π * c / ω)`. -/
noncomputable def uniformDisplacementSecondMoment (c ω : ℝ) : ℝ :=
  uniformSymmetricSecondMoment (Real.pi * c / ω)
/-- Definitional unfolding of `uniformDisplacementSecondMoment`. -/
theorem uniformDisplacementSecondMoment_def (c ω : ℝ) :
    uniformDisplacementSecondMoment c ω = uniformSymmetricSecondMoment (Real.pi * c / ω) := by rfl
/-- Closed-form uniform displacement second moment `π ^ 2 * c ^ 2 / (3 * ω ^ 2)` for `0 < c`,
`0 < ω`. -/
theorem uniformDisplacementSecondMoment_eq {c ω : ℝ} (hc : 0 < c) (hω : 0 < ω) :
    uniformDisplacementSecondMoment c ω = Real.pi ^ 2 * c ^ 2 / (3 * ω ^ 2) := by
  rw [uniformDisplacementSecondMoment_def,
    uniformSymmetricSecondMoment_eq (div_pos (mul_pos Real.pi_pos hc) hω)]
  field_simp [hω.ne']

/-- Gaussian sensing log-likelihood `Real.log (sensingGaussianLikelihood σSq ρg αn μn h ω c d y)`.
-/
noncomputable def sensingLogLikelihood (σSq ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ) (y : ℂ) : ℝ :=
  Real.log (sensingGaussianLikelihood σSq ρg αn μn h ω c d y)
/-- Definitional unfolding of `sensingLogLikelihood`. -/
theorem sensingLogLikelihood_def (σSq ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ) (y : ℂ) :
    sensingLogLikelihood σSq ρg αn μn h ω c d y =
      Real.log (sensingGaussianLikelihood σSq ρg αn μn h ω c d y) := by rfl
/-- Closed-form Gaussian sensing log-likelihood `-log (π * σSq) - ‖y - s(d)‖ ^ 2 / σSq` for
`0 < σSq`. -/
theorem sensingLogLikelihood_eq {σSq : ℝ} (hσ : 0 < σSq) (ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ)
    (y : ℂ) :
    sensingLogLikelihood σSq ρg αn μn h ω c d y =
      -Real.log (Real.pi * σSq) - ‖y - sensingReceivedSignal ρg αn μn h ω c d 0‖ ^ 2 / σSq := by
  rw [sensingLogLikelihood_def, sensingGaussianLikelihood_def,
    Real.log_mul (one_div_pos.mpr (mul_pos Real.pi_pos hσ)).ne' (Real.exp_pos _).ne',
    one_div, Real.log_inv, Real.log_exp]; ring

private lemma star_mul_noiseless_re_im (y : ℂ) (ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ) :
    let g : ℂ := ((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h
    let s : ℂ := sensingReceivedSignal ρg αn μn h ω c d 0
    s.re = g.re * Real.cos ((ω / c) * d) + g.im * Real.sin ((ω / c) * d) ∧
      s.im = g.im * Real.cos ((ω / c) * d) - g.re * Real.sin ((ω / c) * d) ∧
      (star y * s).re = (y.re * g.re + y.im * g.im) * Real.cos ((ω / c) * d) +
        (y.re * g.im - y.im * g.re) * Real.sin ((ω / c) * d) ∧
      (star y * s).im = (y.re * g.im - y.im * g.re) * Real.cos ((ω / c) * d) -
        (y.re * g.re + y.im * g.im) * Real.sin ((ω / c) * d) := by
  intro g s
  have hs : s = g * (((Real.cos ((ω / c) * d) : ℝ) : ℂ) -
      ((Real.sin ((ω / c) * d) : ℝ) : ℂ) * Complex.I) := by
    dsimp only [s]; rw [noiseless_sensingReceivedSignal_eq,
      show -Complex.I * (((ω / c) * d : ℝ) : ℂ) = (((-((ω / c) * d) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    dsimp only [g]; push_cast; ring
  have hre : s.re = g.re * Real.cos ((ω / c) * d) + g.im * Real.sin ((ω / c) * d) := by
    rw [hs]; simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have him : s.im = g.im * Real.cos ((ω / c) * d) - g.re * Real.sin ((ω / c) * d) := by
    rw [hs]; simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  refine ⟨hre, him,
    by rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, hre, him]; ring,
    by rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, hre, him]; ring⟩

private lemma hasDerivAt_trig_comb (a b k d : ℝ) :
    HasDerivAt (fun d' : ℝ ↦ a * Real.cos (k * d') + b * Real.sin (k * d'))
      (k * (b * Real.cos (k * d) - a * Real.sin (k * d))) d :=
  ((((Real.hasDerivAt_cos _).comp d (by simpa using (hasDerivAt_id' d).const_mul k)).const_mul
    a).fun_add (((Real.hasDerivAt_sin _).comp d
      (by simpa using (hasDerivAt_id' d).const_mul k)).const_mul b)).congr_deriv (by ring)

/-- Exact first derivative (score) of `sensingLogLikelihood` with respect to displacement `d`. -/
theorem hasDerivAt_sensingLogLikelihood {σSq : ℝ} (hσ : 0 < σSq) (ρg αn μn : ℝ) (h : ℂ)
    (ω c d : ℝ) (y : ℂ) :
    HasDerivAt (fun d' : ℝ ↦ sensingLogLikelihood σSq ρg αn μn h ω c d' y)
      ((2 * (ω / c) * (star y * sensingReceivedSignal ρg αn μn h ω c d 0).im) / σSq) d := by
  set g : ℂ := ((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h
  have hnorm_eq : (fun d' : ℝ ↦ sensingLogLikelihood σSq ρg αn μn h ω c d' y) =
      fun d' : ℝ ↦ -Real.log (Real.pi * σSq) - ((y.re ^ 2 + y.im ^ 2 + g.re ^ 2 + g.im ^ 2) -
        2 * ((y.re * g.re + y.im * g.im) * Real.cos ((ω / c) * d') +
          (y.re * g.im - y.im * g.re) * Real.sin ((ω / c) * d'))) * (1 / σSq) := by
    ext d'; obtain ⟨hre, him, _⟩ := star_mul_noiseless_re_im y ρg αn μn h ω c d'
    rw [sensingLogLikelihood_eq hσ, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, hre, him, div_eq_mul_one_div]; congr 2
    linear_combination (g.re ^ 2 + g.im ^ 2) * Real.cos_sq_add_sin_sq ((ω / c) * d')
  rw [hnorm_eq]
  have hc := hasDerivAt_trig_comb (y.re * g.re + y.im * g.im) (y.re * g.im - y.im * g.re) (ω / c) d
  refine ((hasDerivAt_const d (-Real.log (Real.pi * σSq))).fun_sub
    (((hasDerivAt_const d (y.re ^ 2 + y.im ^ 2 + g.re ^ 2 + g.im ^ 2)).fun_sub
      (hc.const_mul 2)).mul_const (1 / σSq))).congr_deriv ?_
  rw [(star_mul_noiseless_re_im y ρg αn μn h ω c d).2.2.2]; ring

/-- Exact second derivative of `sensingLogLikelihood` (derivative of the score function) with
respect to displacement `d`. -/
theorem hasDerivAt_sensingLogLikelihood_score {σSq : ℝ} (hσ : 0 < σSq) (ρg αn μn : ℝ) (h : ℂ)
    (ω c d : ℝ) (y : ℂ) :
    HasDerivAt
      (fun d' : ℝ ↦
        (2 * (ω / c) * (star y * sensingReceivedSignal ρg αn μn h ω c d' 0).im) / σSq)
      (-(2 * (ω / c) ^ 2 * (star y * sensingReceivedSignal ρg αn μn h ω c d 0).re) / σSq) d := by
  set g : ℂ := ((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h
  have hscore_eq : (fun d' : ℝ ↦
        (2 * (ω / c) * (star y * sensingReceivedSignal ρg αn μn h ω c d' 0).im) / σSq) =
      fun d' : ℝ ↦ (2 * (ω / c) / σSq) * ((y.re * g.im - y.im * g.re) * Real.cos ((ω / c) * d') +
        (-(y.re * g.re + y.im * g.im)) * Real.sin ((ω / c) * d')) := by
    ext d'; rw [(star_mul_noiseless_re_im y ρg αn μn h ω c d').2.2.2]; ring
  rw [hscore_eq]
  have hc := hasDerivAt_trig_comb (y.re * g.im - y.im * g.re) (-(y.re * g.re + y.im * g.im))
    (ω / c) d
  refine (hc.const_mul (2 * (ω / c) / σSq)).congr_deriv ?_
  rw [(star_mul_noiseless_re_im y ρg αn μn h ω c d).2.2.1]; field_simp [hσ.ne']; ring

/-- Fisher information `2 * snr * (ω ^ 2 / c ^ 2)` for target-displacement estimation. -/
noncomputable def sensingFisherInfo (snr ω c : ℝ) : ℝ := 2 * snr * (ω ^ 2 / c ^ 2)
/-- Definitional unfolding of `sensingFisherInfo`. -/
theorem sensingFisherInfo_def (snr ω c : ℝ) :
    sensingFisherInfo snr ω c = 2 * snr * (ω ^ 2 / c ^ 2) := by rfl

/-- Exact scalar score of the complex Gaussian sensing likelihood model at displacement `d`. -/
theorem scalarScore_sensing_eq {σSq : ℝ} (hσ : 0 < σSq) (ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ)
    (z : Unit → ℂ) :
    Statistics.Estim.scalarScore
        (fun t (w : Unit → ℂ) ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c t (w ())) d z =
      (2 * (ω / c) * (star (z ()) * sensingReceivedSignal ρg αn μn h ω c d 0).im) / σSq := by
  rw [Statistics.Estim.scalarScore_def]
  exact (hasDerivAt_sensingLogLikelihood hσ ρg αn μn h ω c d (z ())).deriv

/-- Square-integrability of `Statistics.Estim.scalarScore` under `properComplexGaussianMeasure`. -/
theorem memLp_scalarScore_sensing {σSq : ℝ} (hσ : 0 < σSq) (ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ) :
    MemLp (Statistics.Estim.scalarScore
        (fun t (w : Unit → ℂ) ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c t (w ())) d) 2
      (TauCeti.Probability.properComplexGaussianMeasure
        (fun _ : Unit ↦ sensingReceivedSignal ρg αn μn h ω c d 0)
        (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ))) := by
  let s : ℂ := sensingReceivedSignal ρg αn μn h ω c d 0
  let μ := TauCeti.Probability.properComplexGaussianMeasure (fun _ : Unit ↦ s)
    (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ))
  have hz : MemLp (fun z : Unit → ℂ ↦ z ()) 2 μ :=
    TauCeti.Probability.memLp_apply_properComplexGaussianMeasure _ _ () 2 (by norm_num)
  have him_prod : MemLp (fun z : Unit → ℂ ↦ (star (z ()) * s).im) 2 μ := by
    have heq : (fun z : Unit → ℂ ↦ (star (z ()) * s).im) =
        fun z ↦ s.im * (z ()).re - s.re * (z ()).im := by
      ext z; simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    rw [heq]; exact ((Complex.reCLM.comp_memLp' hz).const_mul s.im).sub
      ((Complex.imCLM.comp_memLp' hz).const_mul s.re)
  refine ((him_prod.const_mul (2 * (ω / c) / σSq)).ae_eq (Filter.Eventually.of_forall fun z ↦ ?_))
  rw [scalarScore_sensing_eq hσ]; ring

private lemma properComplexGaussian_diag_posDef {σSq : ℝ} (hσ : 0 < σSq) :
    (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ)).PosDef :=
  Matrix.PosDef.diagonal fun _ ↦ Complex.zero_lt_real.mpr hσ

private lemma star_eval_mul_im_eq (w s : ℂ) : (star w * s).im = -(star s * (w - s)).im := by
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]; ring

private lemma properComplexGaussian_eval_integral (s : ℂ) (C : Matrix Unit Unit ℂ) :
    ∫ z : Unit → ℂ, z () ∂TauCeti.Probability.properComplexGaussianMeasure
      (fun _ : Unit ↦ s) C = s := by
  rw [← MeasureTheory.eval_integral (fun i : Unit ↦
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure _ _ i 1
        ENNReal.one_ne_top).integrable le_rfl) (),
    TauCeti.Probability.integral_id_properComplexGaussianMeasure]

private lemma integral_star_mul_eval_im (a b : ℂ) (C : Matrix Unit Unit ℂ) :
    ∫ z : Unit → ℂ, (star a * z ()).im
      ∂TauCeti.Probability.properComplexGaussianMeasure (fun _ : Unit ↦ b) C = (star a * b).im := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure (fun _ : Unit ↦ b) C
  have him := congrArg Complex.im (show ∫ z : Unit → ℂ, star a * z () ∂μ = star a * b by
    rw [integral_const_mul, properComplexGaussian_eval_integral b C])
  rw [← integral_re_add_im (((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure _ C () 1
    ENNReal.one_ne_top).integrable le_rfl).const_mul (star a))] at him
  simpa using him

/-- Exact Fisher information `scalarFisherInfo = sensingFisherInfo (‖s‖ ^ 2 / σSq) ω c` of the
complex Gaussian displacement-sensing model. -/
theorem scalarFisherInfo_sensing_eq {σSq : ℝ} (hσ : 0 < σSq) (ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ) :
    let s : ℂ := sensingReceivedSignal ρg αn μn h ω c d 0
    Statistics.Estim.scalarFisherInfo
        (TauCeti.Probability.properComplexGaussianMeasure (fun _ : Unit ↦ s)
          (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ)))
        (fun t (z : Unit → ℂ) ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c t (z ())) d =
      sensingFisherInfo (‖s‖ ^ 2 / σSq) ω c := by
  intro s
  let C : Matrix Unit Unit ℂ := Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ)
  let μ := TauCeti.Probability.properComplexGaussianMeasure (fun _ : Unit ↦ s) C
  have hC_psd : C.PosSemidef := (properComplexGaussian_diag_posDef hσ).posSemidef
  have hfun : (fun z : Unit → ℂ ↦ Statistics.Estim.scalarScore (fun t (w : Unit → ℂ) ↦
        sensingGaussianLikelihood σSq ρg αn μn h ω c t (w ())) d z ^ 2) =
      fun z ↦ (2 * (ω / c) / σSq) ^ 2 * ((star s * (z () - s)).im) ^ 2 := by
    ext z; rw [scalarScore_sensing_eq hσ, star_eval_mul_im_eq]; ring
  have him_sq : ∀ z : Unit → ℂ, ((star s * (z () - s)).im) ^ 2 =
      (‖s‖ ^ 2 * ‖z () - s‖ ^ 2 - ((star s) ^ 2 * ((z () - s) * (z () - s))).re) / 2 := by
    intro z; rw [← Complex.normSq_eq_norm_sq s, ← Complex.normSq_eq_norm_sq (z () - s)]
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]; ring
  have hint2 : Integrable (fun z : Unit → ℂ ↦ ((star s) ^ 2 * ((z () - s) * (z () - s))).re) μ :=
    ((TauCeti.Probability.integrable_mul_sub_properComplexGaussianMeasure _ C () ()).const_mul
      ((star s) ^ 2)).re
  have hi1 : ∫ z : Unit → ℂ, ‖s‖ ^ 2 * ‖z () - s‖ ^ 2 ∂μ = ‖s‖ ^ 2 * σSq := by
    rw [integral_const_mul,
      TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure _ hC_psd ()]
    simp [C]
  have hi2 : ∫ z : Unit → ℂ, ((star s) ^ 2 * ((z () - s) * (z () - s))).re ∂μ = 0 := by
    rw [show (fun z : Unit → ℂ ↦ ((star s) ^ 2 * ((z () - s) * (z () - s))).re) =
        fun z ↦ RCLike.re ((star s) ^ 2 * ((z () - s) * (z () - s))) from rfl,
      integral_re ((TauCeti.Probability.integrable_mul_sub_properComplexGaussianMeasure
        (fun _ : Unit ↦ s) C () ()).const_mul _), integral_const_mul,
      TauCeti.Probability.integral_mul_sub_properComplexGaussianMeasure
        (fun _ : Unit ↦ s) hC_psd () ()]
    simp
  rw [Statistics.Estim.scalarFisherInfo_def, hfun, integral_const_mul]
  simp_rw [him_sq]
  rw [integral_div, integral_sub
    ((TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure _ C ()
      ).const_mul _) hint2, hi1, hi2, sensingFisherInfo_def]
  field_simp [hσ.ne']; ring

/-- Negated expected second derivative of `sensingLogLikelihood` equals
`sensingFisherInfo (‖s‖ ^ 2 / σSq) ω c`. -/
theorem neg_integral_secondDeriv_sensingLogLikelihood_eq {σSq : ℝ} (hσ : 0 < σSq)
    (ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ) :
    let s : ℂ := sensingReceivedSignal ρg αn μn h ω c d 0;
    -(∫ z : Unit → ℂ, deriv (fun t ↦
        deriv (fun u ↦ sensingLogLikelihood σSq ρg αn μn h ω c u (z ())) t) d
        ∂TauCeti.Probability.properComplexGaussianMeasure (fun _ : Unit ↦ s)
          (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ))) =
      sensingFisherInfo (‖s‖ ^ 2 / σSq) ω c := by
  intro s
  let C : Matrix Unit Unit ℂ := Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ)
  let μ := TauCeti.Probability.properComplexGaussianMeasure (fun _ : Unit ↦ s) C
  have h2 : (fun z : Unit → ℂ ↦ deriv (fun t ↦ deriv (fun u ↦
        sensingLogLikelihood σSq ρg αn μn h ω c u (z ())) t) d) =
      fun z ↦ -(2 * (ω / c) ^ 2 / σSq) * (z () * star s).re := by
    ext z
    rw [show (fun t ↦ deriv (fun u ↦ sensingLogLikelihood σSq ρg αn μn h ω c u (z ())) t) =
        fun t ↦ (2 * (ω / c) * (star (z ()) * sensingReceivedSignal ρg αn μn h ω c t 0).im) /
          σSq from funext fun t ↦
            (hasDerivAt_sensingLogLikelihood hσ ρg αn μn h ω c t (z ())).deriv,
      (hasDerivAt_sensingLogLikelihood_score hσ ρg αn μn h ω c d (z ())).deriv,
      show (star (z ()) * s).re = (z () * star s).re by
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring]; ring
  have hint_eval : Integrable (fun z : Unit → ℂ ↦ z ()) μ :=
    (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure _ C () 1
      ENNReal.one_ne_top).integrable le_rfl
  have hint_re : ∫ z : Unit → ℂ, (z () * star s).re ∂μ = ‖s‖ ^ 2 := by
    rw [show (fun z : Unit → ℂ ↦ (z () * star s).re) = fun z ↦ RCLike.re (z () * star s) from rfl,
      integral_re (hint_eval.mul_const (star s)), integral_mul_const,
      properComplexGaussian_eval_integral s C, ← Complex.normSq_eq_norm_sq s,
      RCLike.re_to_complex, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  rw [h2, integral_const_mul, hint_re, sensingFisherInfo_def]; ring

/-- Cramér–Rao lower bound `1 / sensingFisherInfo snr ω c` for target-displacement estimation. -/
noncomputable def displacementCRLB (snr ω c : ℝ) : ℝ := 1 / sensingFisherInfo snr ω c
/-- Definitional unfolding of `displacementCRLB`. -/
theorem displacementCRLB_def (snr ω c : ℝ) :
    displacementCRLB snr ω c = 1 / sensingFisherInfo snr ω c := by rfl
/-- Factored form `(c ^ 2 / ω ^ 2) * (1 / (2 * snr))` for nonzero `snr`, `ω`, `c`. -/
theorem displacementCRLB_eq {snr ω c : ℝ} (hsnr : snr ≠ 0) (hω : ω ≠ 0) (hc : c ≠ 0) :
    displacementCRLB snr ω c = (c ^ 2 / ω ^ 2) * (1 / (2 * snr)) := by
  rw [displacementCRLB_def, sensingFisherInfo_def]; field_simp [hsnr, hω, hc]

private lemma sensingFisherInfo_pos {σSq c ω ρg αn μn : ℝ} {h : ℂ}
    (hσ : 0 < σSq) (hc : 0 < c) (hω : 0 < ω) (hρg : ρg ≠ 0) (hαn : 0 < αn) (hμn : μn ≠ 0)
    (hh : h ≠ 0) (d : ℝ) :
    0 < sensingFisherInfo (‖sensingReceivedSignal ρg αn μn h ω c d 0‖ ^ 2 / σSq) ω c := by
  have hs_pos : 0 < ‖sensingReceivedSignal ρg αn μn h ω c d 0‖ := by
    rw [norm_sensingReceivedSignal_noiseless]
    exact norm_pos_iff.mpr (sensingEffectiveGain_ne_zero hρg hαn hμn hh)
  rw [sensingFisherInfo_def]; positivity

/-- Score-covariance Cramér–Rao lower bound for any square-integrable estimator `dHat`. -/
theorem displacementCRLB_le_variance_of_scoreCov
    {σSq c ω ρg αn μn : ℝ} {h : ℂ} (hσ : 0 < σSq) (hc : 0 < c) (hω : 0 < ω)
    (hρg : ρg ≠ 0) (hαn : 0 < αn) (hμn : μn ≠ 0) (hh : h ≠ 0) (d : ℝ) {dHat : ℂ → ℝ} {g' : ℝ}
    (hdHat_mem : MemLp (fun z : Unit → ℂ ↦ dHat (z ())) 2
      (TauCeti.Probability.properComplexGaussianMeasure
        (fun _ : Unit ↦ sensingReceivedSignal ρg αn μn h ω c d 0)
        (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ))))
    (hg' : g' = ∫ z : Unit → ℂ, (dHat (z ()) -
        ∫ w : Unit → ℂ, dHat (w ()) ∂TauCeti.Probability.properComplexGaussianMeasure
          (fun _ : Unit ↦ sensingReceivedSignal ρg αn μn h ω c d 0)
          (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ))) *
        Statistics.Estim.scalarScore
          (fun t (w : Unit → ℂ) ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c t (w ()))
          d z ∂TauCeti.Probability.properComplexGaussianMeasure
        (fun _ : Unit ↦ sensingReceivedSignal ρg αn μn h ω c d 0)
        (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ))) :
    g' ^ 2 * displacementCRLB (‖sensingReceivedSignal ρg αn μn h ω c d 0‖ ^ 2 / σSq) ω c ≤
      ProbabilityTheory.variance (fun z : Unit → ℂ ↦ dHat (z ()))
        (TauCeti.Probability.properComplexGaussianMeasure
          (fun _ : Unit ↦ sensingReceivedSignal ρg αn μn h ω c d 0)
          (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ))) := by
  let s : ℂ := sensingReceivedSignal ρg αn μn h ω c d 0
  let μ := TauCeti.Probability.properComplexGaussianMeasure (fun _ : Unit ↦ s)
    (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ))
  let p : ℝ → (Unit → ℂ) → ℝ := fun t w ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c t (w ())
  have hI_eq : Statistics.Estim.scalarFisherInfo μ p d = sensingFisherInfo (‖s‖ ^ 2 / σSq) ω c :=
    scalarFisherInfo_sensing_eq hσ ρg αn μn h ω c d
  have hI_pos : 0 < Statistics.Estim.scalarFisherInfo μ p d :=
    hI_eq ▸ sensingFisherInfo_pos hσ hc hω hρg hαn hμn hh d
  have hcr := Statistics.Estim.cramer_rao_scalar hdHat_mem
    (memLp_scalarScore_sensing hσ ρg αn μn h ω c d) hI_pos hg'
  rwa [hI_eq, div_eq_mul_one_div, ← displacementCRLB_def] at hcr

private lemma sensingGaussianLikelihood_eq_properPDF_eval {σSq : ℝ} (hσ : 0 < σSq)
    (ρg αn μn : ℝ) (h : ℂ) (ω c t : ℝ) (z : Unit → ℂ) :
    sensingGaussianLikelihood σSq ρg αn μn h ω c t (z ()) =
      TauCeti.Probability.properComplexGaussianPDFReal
        (fun _ : Unit ↦ sensingReceivedSignal ρg αn μn h ω c t 0)
        (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ)) z := by
  rw [sensingGaussianLikelihood_eq_properComplexGaussianPDFReal hσ,
    show (fun _ : Unit ↦ z ()) = z from funext fun () ↦ rfl]

private lemma hasDerivAt_sensingGaussianLikelihood {σSq : ℝ} (hσ : 0 < σSq)
    (ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ) (y : ℂ) :
    HasDerivAt (fun t : ℝ ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c t y)
      (sensingGaussianLikelihood σSq ρg αn μn h ω c d y *
        ((2 * (ω / c) * (star y * sensingReceivedSignal ρg αn μn h ω c d 0).im) / σSq)) d := by
  have hpos : ∀ t, 0 < sensingGaussianLikelihood σSq ρg αn μn h ω c t y := fun t ↦ by
    rw [sensingGaussianLikelihood]; exact InformationTheory.complexGaussianPDF_pos hσ _
  rw [show (fun t : ℝ ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c t y) =
      fun t : ℝ ↦ Real.exp (sensingLogLikelihood σSq ρg αn μn h ω c t y) from
      funext fun t ↦ (Real.exp_log (hpos t)).symm]
  exact (hasDerivAt_sensingLogLikelihood hσ ρg αn μn h ω c d y).exp.congr_deriv
    (by rw [sensingLogLikelihood_def, Real.exp_log (hpos d)])

private lemma sensingGaussianLikelihood_le_complexGaussianPDF {σSq : ℝ} (hσ : 0 < σSq)
    (ρg αn μn : ℝ) (h : ℂ) (ω c t : ℝ) (y : ℂ) :
    sensingGaussianLikelihood σSq ρg αn μn h ω c t y ≤
      (2 * Real.exp (‖((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h‖ ^ 2 / σSq)) *
        InformationTheory.complexGaussianPDF (2 * σSq) y := by
  let g : ℂ := ((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h
  let s : ℂ := sensingReceivedSignal ρg αn μn h ω c t 0
  have hsq : ‖y‖ ^ 2 ≤ 2 * ‖y - s‖ ^ 2 + 2 * ‖g‖ ^ 2 := by
    have := norm_sensingReceivedSignal_noiseless ρg αn μn h ω c t
    have htri : ‖y‖ ≤ ‖y - s‖ + ‖s‖ := by simpa using norm_add_le (y - s) s
    nlinarith [norm_nonneg y, norm_nonneg (y - s), sq_nonneg (‖y - s‖ - ‖s‖)]
  have h1 : ‖y‖ ^ 2 / (2 * σSq) ≤ ‖y - s‖ ^ 2 / σSq + ‖g‖ ^ 2 / σSq := by
    rw [← add_div, div_le_div_iff₀ (by positivity) hσ]; nlinarith
  have hexp : Real.exp (-‖y - s‖ ^ 2 / σSq) ≤
      Real.exp (‖g‖ ^ 2 / σSq) * Real.exp (-(‖y‖ ^ 2 / (2 * σSq))) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
  rw [sensingGaussianLikelihood_def, InformationTheory.complexGaussianPDF_def,
    Complex.normSq_eq_norm_sq, one_div,
    show (Real.pi * σSq)⁻¹ = 2 * (Real.pi * (2 * σSq))⁻¹ by field_simp [Real.pi_ne_zero, hσ.ne']]
  exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by ring)

private lemma integrable_one_add_norm_sq_mul_complexGaussianPDF {σSq : ℝ} (hσ : 0 < σSq) :
    Integrable (fun z : Unit → ℂ ↦
      (1 + ‖z ()‖ ^ 2) * InformationTheory.complexGaussianPDF (2 * σSq) (z ())) volume := by
  let C2 : Matrix Unit Unit ℂ := Matrix.diagonal fun _ : Unit ↦ ((2 * σSq : ℝ) : ℂ)
  have hC2 : C2.PosDef := properComplexGaussian_diag_posDef (by linarith)
  have hμ : TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ) C2 =
      Statistics.Estim.paramMeasure volume
        (TauCeti.Probability.properComplexGaussianPDFReal (0 : Unit → ℂ)) C2 := by
    rw [Statistics.Estim.paramMeasure_def,
      TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity _ hC2]
    congr 1; ext z; exact congrFun (TauCeti.Probability.properComplexGaussianPDF_eq_ofReal _ _) z
  have hm : Integrable (fun z : Unit → ℂ ↦ ‖z ()‖ ^ 2)
      (Statistics.Estim.paramMeasure volume
        (TauCeti.Probability.properComplexGaussianPDFReal (0 : Unit → ℂ)) C2) := by
    rw [← hμ]; simpa using
      TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Unit → ℂ)
        C2 ()
  have hint2 := (Statistics.Estim.integrable_paramMeasure_iff
    (TauCeti.Probability.measurable_properComplexGaussianPDFReal _ _).aemeasurable
    (Filter.Eventually.of_forall fun z ↦
      TauCeti.Probability.properComplexGaussianPDFReal_nonneg _ _ _)).mp hm
  refine ((TauCeti.Probability.integrable_properComplexGaussianPDFReal (0 : Unit → ℂ) C2).add
    hint2).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.add_apply]
  rw [InformationTheory.complexGaussianPDF_eq_properComplexGaussianPDFReal (by linarith) (z ()),
    show (fun _ : Unit ↦ z ()) = z from funext fun () ↦ rfl]; ring

private lemma properComplexGaussianMeasure_eq_paramMeasure {σSq : ℝ} (hσ : 0 < σSq)
    (ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ) :
    TauCeti.Probability.properComplexGaussianMeasure
        (fun _ : Unit ↦ sensingReceivedSignal ρg αn μn h ω c d 0)
        (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ)) =
      Statistics.Estim.paramMeasure volume
        (fun (u : Fin 1 → ℝ) (z : Unit → ℂ) ↦
          sensingGaussianLikelihood σSq ρg αn μn h ω c (u 0) (z ()))
        (fun _ ↦ d) := by
  rw [Statistics.Estim.paramMeasure_def,
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity
    _ (properComplexGaussian_diag_posDef hσ)]
  congr 1; ext z
  rw [congrFun (TauCeti.Probability.properComplexGaussianPDF_eq_ofReal _ _) z,
    sensingGaussianLikelihood_eq_properPDF_eval hσ]

private lemma aemeasurable_sensingGaussianLikelihood {σSq : ℝ} (hσ : 0 < σSq)
    (ρg αn μn : ℝ) (h : ℂ) (ω c t : ℝ) :
    AEMeasurable (fun z : Unit → ℂ ↦
      sensingGaussianLikelihood σSq ρg αn μn h ω c t (z ())) volume := by
  rw [show (fun z : Unit → ℂ ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c t (z ())) =
      TauCeti.Probability.properComplexGaussianPDFReal
        (fun _ : Unit ↦ sensingReceivedSignal ρg αn μn h ω c t 0)
        (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ)) from
    funext (sensingGaussianLikelihood_eq_properPDF_eval hσ ρg αn μn h ω c t)]
  exact (TauCeti.Probability.measurable_properComplexGaussianPDFReal _ _).aemeasurable

private lemma add_smul_single_eval (d t : ℝ) :
    (((fun _ : Fin 1 ↦ d) + t • Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) 0) = d + t := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]

private lemma fderiv_proj_sensingGaussianLikelihood {σSq : ℝ} (hσ : 0 < σSq)
    (ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ) (z : Unit → ℂ) :
    (fderiv ℝ (fun u : Fin 1 → ℝ ↦
        sensingGaussianLikelihood σSq ρg αn μn h ω c (u 0) (z ())) (fun _ ↦ d))
      (Pi.single 0 1) =
      deriv (fun t ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c t (z ())) d := by
  have hd := hasDerivAt_sensingGaussianLikelihood hσ ρg αn μn h ω c d (z ())
  have hfd := hd.comp_hasFDerivAt (fun _ : Fin 1 ↦ d)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  rw [show (fun u : Fin 1 → ℝ ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c (u 0) (z ())) =
      (fun t ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c t (z ())) ∘
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) from rfl,
    hfd.fderiv, hd.deriv]; simp

private lemma scoreVec_sensing_eq_scalarScore {σSq : ℝ} (hσ : 0 < σSq)
    (ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ) (z : Unit → ℂ) :
    Statistics.Estim.scoreVec (fun (u : Fin 1 → ℝ) (w : Unit → ℂ) ↦
        sensingGaussianLikelihood σSq ρg αn μn h ω c (u 0) (w ())) (fun _ ↦ d) z 0 =
      Statistics.Estim.scalarScore
        (fun t (w : Unit → ℂ) ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c t (w ())) d z := by
  rw [Statistics.Estim.scoreVec_apply, Statistics.Estim.scalarScore_def]
  have hd := hasDerivAt_sensingLogLikelihood hσ ρg αn μn h ω c d (z ())
  have hfd := hd.comp_hasFDerivAt (fun _ : Fin 1 ↦ d)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  rw [show (fun u : Fin 1 → ℝ ↦
        Real.log (sensingGaussianLikelihood σSq ρg αn μn h ω c (u 0) (z ()))) =
      (fun t ↦ sensingLogLikelihood σSq ρg αn μn h ω c t (z ())) ∘
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) from rfl, hfd.fderiv]
  simp only [FunLike.coe_smul, ContinuousLinearMap.proj_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_eq_same, mul_one]
  exact hd.deriv.symm

private lemma differentiableAt_sensing_vec {σSq : ℝ} (hσ : 0 < σSq)
    (ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ) (z : Unit → ℂ) :
    DifferentiableAt ℝ (fun u : Fin 1 → ℝ ↦
      sensingGaussianLikelihood σSq ρg αn μn h ω c (u 0) (z ())) (fun _ ↦ d) := by
  rw [show (fun u : Fin 1 → ℝ ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c (u 0) (z ())) =
      (fun t ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c t (z ())) ∘
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) from rfl]
  exact ((hasDerivAt_sensingGaussianLikelihood hσ ρg αn μn h ω c d (z ())).comp_hasFDerivAt
    (fun _ : Fin 1 ↦ d)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt).differentiableAt

private lemma integral_scoreVec_sensing_eq_zero {σSq : ℝ} (hσ : 0 < σSq)
    (ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ) :
    ∫ z : Unit → ℂ, Statistics.Estim.scoreVec
        (fun (u : Fin 1 → ℝ) (w : Unit → ℂ) ↦
          sensingGaussianLikelihood σSq ρg αn μn h ω c (u 0) (w ()))
        (fun _ ↦ d) z 0
      ∂Statistics.Estim.paramMeasure volume
        (fun (u : Fin 1 → ℝ) (w : Unit → ℂ) ↦
          sensingGaussianLikelihood σSq ρg αn μn h ω c (u 0) (w ()))
        (fun _ ↦ d) = 0 := by
  let pVec : (Fin 1 → ℝ) → (Unit → ℂ) → ℝ :=
    fun u z ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c (u 0) (z ())
  let θ : Fin 1 → ℝ := fun _ ↦ d
  let g : ℂ := ((ρg * Real.sqrt αn * μn : ℝ) : ℂ) * h
  let C : Matrix Unit Unit ℂ := Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ)
  have hconst : ∀ᶠ t : ℝ in nhds 0, ∫ z : Unit → ℂ, pVec (θ + t • Pi.single 0 1) z ∂volume = 1 :=
    Filter.Eventually.of_forall fun t ↦ by
      rw [show (fun z : Unit → ℂ ↦ pVec (θ + t • Pi.single 0 1) z) =
          TauCeti.Probability.properComplexGaussianPDFReal
            (fun _ : Unit ↦ sensingReceivedSignal ρg αn μn h ω c (d + t) 0) C from funext fun z ↦
          by dsimp only [pVec, θ]; rw [add_smul_single_eval]
             exact sensingGaussianLikelihood_eq_properPDF_eval hσ _ _ _ _ _ _ _ z]
      exact TauCeti.Probability.integral_properComplexGaussianPDFReal_eq_one _
        (properComplexGaussian_diag_posDef hσ)
  let F : ℝ → (Unit → ℂ) → ℝ :=
    fun t z ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c (d + t) (z ())
  let F' : ℝ → (Unit → ℂ) → ℝ := fun t z ↦ F t z *
    ((2 * (ω / c) * (star (z ()) * sensingReceivedSignal ρg αn μn h ω c (d + t) 0).im) / σSq)
  let K : ℝ := (2 * Real.exp (‖g‖ ^ 2 / σSq)) * (2 * |ω / c| * ‖g‖ / σSq)
  let bound : (Unit → ℂ) → ℝ := fun z ↦
    K * ((1 + ‖z ()‖ ^ 2) * InformationTheory.complexGaussianPDF (2 * σSq) (z ()))
  have hF_meas : ∀ᶠ t in nhds (0 : ℝ), AEStronglyMeasurable (F t) volume :=
    Filter.Eventually.of_forall fun t ↦ ((InformationTheory.continuous_complexGaussianPDF σSq).comp
      ((continuous_apply ()).sub continuous_const)).aestronglyMeasurable
  have hF_int : Integrable (F 0) volume := by
    rw [show F 0 = TauCeti.Probability.properComplexGaussianPDFReal
        (fun _ : Unit ↦ sensingReceivedSignal ρg αn μn h ω c d 0) C from funext fun z ↦ by
      dsimp only [F]; rw [add_zero]
      exact sensingGaussianLikelihood_eq_properPDF_eval hσ _ _ _ _ _ _ _ z]
    exact TauCeti.Probability.integrable_properComplexGaussianPDFReal _ _
  have hF'_meas : AEStronglyMeasurable (F' 0) volume := (Continuous.mul
    ((InformationTheory.continuous_complexGaussianPDF σSq).comp
      ((continuous_apply ()).sub continuous_const))
    ((continuous_const.mul (Complex.continuous_im.comp
      ((Complex.continuous_conj.comp (continuous_apply ())).mul continuous_const))).div_const _
      )).aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂volume, ∀ t ∈ (Set.univ : Set ℝ), ‖F' t z‖ ≤ bound z :=
    Filter.Eventually.of_forall fun z t _ ↦ by
      have him_le : |(star (z ()) * sensingReceivedSignal ρg αn μn h ω c (d + t) 0).im| ≤
          (1 + ‖z ()‖ ^ 2) * ‖g‖ :=
        ((Complex.abs_im_le_norm _).trans_eq (by
          rw [norm_mul, norm_star, norm_sensingReceivedSignal_noiseless])).trans
          (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖z ()‖ - 1 / 2)]) (norm_nonneg g))
      have hfac : |(2 * (ω / c) * (star (z ()) *
            sensingReceivedSignal ρg αn μn h ω c (d + t) 0).im) / σSq| ≤
          (2 * |ω / c| * ‖g‖ / σSq) * (1 + ‖z ()‖ ^ 2) := by
        rw [abs_div, abs_of_pos hσ, abs_mul, abs_mul, abs_of_pos two_pos]
        refine (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left him_le (by positivity)) hσ.le).trans_eq (by ring)
      have hF_nn : 0 ≤ F t z := InformationTheory.complexGaussianPDF_nonneg hσ.le _
      dsimp only [F']; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hF_nn]; dsimp only [F]
      exact (mul_le_mul
        (sensingGaussianLikelihood_le_complexGaussianPDF hσ ρg αn μn h ω c (d + t) (z ()))
        hfac (abs_nonneg _) (mul_nonneg (by positivity)
          (InformationTheory.complexGaussianPDF_nonneg (by positivity) _))).trans_eq
        (by dsimp only [bound, K]; ring)
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem hF_meas hF_int
    hF'_meas h_bound ((integrable_one_add_norm_sq_mul_complexGaussianPDF hσ).const_mul K)
    (Filter.Eventually.of_forall fun z (t : ℝ) _ ↦ by
      simpa only [Function.comp_def, mul_one, F, F'] using
        (hasDerivAt_sensingGaussianLikelihood hσ ρg αn μn h ω c (d + t) (z ())).comp t
          ((hasDerivAt_id' t).const_add d))).2
  have hdiff : HasDerivAt (fun t : ℝ ↦ ∫ z : Unit → ℂ, pVec (θ + t • Pi.single 0 1) z ∂volume)
      (∫ z : Unit → ℂ, (fderiv ℝ (fun u ↦ pVec u z) θ) (Pi.single 0 1) ∂volume) (0 : ℝ) := by
    rw [show (fun t : ℝ ↦ ∫ z : Unit → ℂ, pVec (θ + t • Pi.single 0 1) z ∂volume) =
        fun t : ℝ ↦ ∫ z : Unit → ℂ, F t z ∂volume from
        funext fun t ↦ by congr 1; ext z; dsimp only [pVec, F, θ]; rw [add_smul_single_eval],
      show (∫ z : Unit → ℂ, (fderiv ℝ (fun u ↦ pVec u z) θ) (Pi.single 0 1) ∂volume) =
        ∫ z : Unit → ℂ, F' 0 z ∂volume from by
        congr 1; ext z; dsimp only [pVec, θ]
        rw [fderiv_proj_sensingGaussianLikelihood hσ,
          (hasDerivAt_sensingGaussianLikelihood hσ ρg αn μn h ω c d (z ())).deriv]; simp [F', F]]
    exact hparam
  exact Statistics.Estim.integral_scoreVec_eq_zero 0
    (aemeasurable_sensingGaussianLikelihood hσ ρg αn μn h ω c d)
    (Filter.Eventually.of_forall fun z ↦ InformationTheory.complexGaussianPDF_pos hσ _)
    (Filter.Eventually.of_forall fun z ↦ differentiableAt_sensing_vec hσ ρg αn μn h ω c d z)
    hconst hdiff

private lemma hasDerivAt_mean_sensing_comp {σSq : ℝ} (hσ : 0 < σSq)
    (ρg αn μn : ℝ) (h : ℂ) (ω c d : ℝ) (dHat : ℂ → ℝ)
    (hleibniz : HasDerivAt (fun t : ℝ ↦ ∫ z : Unit → ℂ, dHat (z ()) *
        sensingGaussianLikelihood σSq ρg αn μn h ω c t (z ()) ∂volume)
      (∫ z : Unit → ℂ, dHat (z ()) *
        deriv (fun u ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c u (z ())) d ∂volume) d) :
    HasDerivAt (fun t : ℝ ↦ ∫ z : Unit → ℂ, dHat (z ()) *
        sensingGaussianLikelihood σSq ρg αn μn h ω c
          ((((fun _ : Fin 1 ↦ d) + t • Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) 0))
          (z ()) ∂volume)
      (∫ z : Unit → ℂ, dHat (z ()) * (fderiv ℝ (fun u : Fin 1 → ℝ ↦
        sensingGaussianLikelihood σSq ρg αn μn h ω c (u 0) (z ())) (fun _ ↦ d))
          (Pi.single 0 1) ∂volume) (0 : ℝ) := by
  rw [show (fun t : ℝ ↦ ∫ z : Unit → ℂ, dHat (z ()) * sensingGaussianLikelihood σSq ρg αn μn h ω c
          ((((fun _ : Fin 1 ↦ d) + t • Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) 0))
          (z ()) ∂volume) =
      (fun t : ℝ ↦ ∫ z : Unit → ℂ, dHat (z ()) *
        sensingGaussianLikelihood σSq ρg αn μn h ω c t (z ()) ∂volume) ∘ (fun t ↦ d + t) from
      funext fun t ↦ by congr 1; ext z; rw [add_smul_single_eval],
    show (∫ z : Unit → ℂ, dHat (z ()) * (fderiv ℝ (fun u : Fin 1 → ℝ ↦
        sensingGaussianLikelihood σSq ρg αn μn h ω c (u 0) (z ())) (fun _ ↦ d))
        (Pi.single 0 1) ∂volume) =
      (∫ z : Unit → ℂ, dHat (z ()) *
        deriv (fun u ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c u (z ())) d ∂volume) * 1 from
      by rw [mul_one]; congr 1; ext z; rw [fderiv_proj_sensingGaussianLikelihood hσ]]
  exact (by simpa only [add_zero] using hleibniz : HasDerivAt (fun t : ℝ ↦ ∫ z : Unit → ℂ,
      dHat (z ()) * sensingGaussianLikelihood σSq ρg αn μn h ω c t (z ()) ∂volume) _ (d + 0)).comp
    (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add d)

/-- Cramér–Rao lower bound `displacementCRLB ≤ variance` for any locally unbiased estimator `dHat`
satisfying `∂_t|_{t=d} 𝔼_t[dHat] = 1` with Leibniz derivative-integral interchange. -/
theorem displacementCRLB_le_variance_of_locallyUnbiased
    {σSq c ω ρg αn μn : ℝ} {h : ℂ} (hσ : 0 < σSq) (hc : 0 < c) (hω : 0 < ω)
    (hρg : ρg ≠ 0) (hαn : 0 < αn) (hμn : μn ≠ 0) (hh : h ≠ 0) (d : ℝ) {dHat : ℂ → ℝ}
    (hdHat_mem : MemLp (fun z : Unit → ℂ ↦ dHat (z ())) 2
      (TauCeti.Probability.properComplexGaussianMeasure
        (fun _ : Unit ↦ sensingReceivedSignal ρg αn μn h ω c d 0)
        (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ))))
    (hlocal : HasDerivAt
      (fun t : ℝ ↦ ∫ z : Unit → ℂ, dHat (z ()) *
        sensingGaussianLikelihood σSq ρg αn μn h ω c t (z ()) ∂volume) 1 d)
    (hleibniz : HasDerivAt
      (fun t : ℝ ↦ ∫ z : Unit → ℂ, dHat (z ()) *
        sensingGaussianLikelihood σSq ρg αn μn h ω c t (z ()) ∂volume)
      (∫ z : Unit → ℂ, dHat (z ()) *
        deriv (fun u ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c u (z ())) d ∂volume) d) :
    displacementCRLB (‖sensingReceivedSignal ρg αn μn h ω c d 0‖ ^ 2 / σSq) ω c ≤
      ProbabilityTheory.variance (fun z : Unit → ℂ ↦ dHat (z ()))
        (TauCeti.Probability.properComplexGaussianMeasure
          (fun _ : Unit ↦ sensingReceivedSignal ρg αn μn h ω c d 0)
          (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ))) := by
  let s : ℂ := sensingReceivedSignal ρg αn μn h ω c d 0
  let μ := TauCeti.Probability.properComplexGaussianMeasure (fun _ : Unit ↦ s)
    (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ))
  let p : ℝ → (Unit → ℂ) → ℝ := fun t z ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c t (z ())
  let pVec : (Fin 1 → ℝ) → (Unit → ℂ) → ℝ := fun u z ↦ p (u 0) z
  let θ : Fin 1 → ℝ := fun _ ↦ d
  have hμ_eq : μ = Statistics.Estim.paramMeasure volume pVec θ :=
    properComplexGaussianMeasure_eq_paramMeasure hσ ρg αn μn h ω c d
  have hscore_eq : ∀ z : Unit → ℂ,
      Statistics.Estim.scoreVec pVec θ z 0 = Statistics.Estim.scalarScore p d z :=
    scoreVec_sensing_eq_scalarScore hσ ρg αn μn h ω c d
  have hp_meas := aemeasurable_sensingGaussianLikelihood hσ ρg αn μn h ω c d
  have hp_pos : ∀ᵐ z ∂volume, 0 < pVec θ z :=
    Filter.Eventually.of_forall fun z ↦ InformationTheory.complexGaussianPDF_pos hσ _
  have hg_hasFDeriv : HasFDerivAt
      (fun u : Fin 1 → ℝ ↦ ∫ x : Unit → ℂ, (fun y _ ↦ dHat (y ())) x () * pVec u x ∂volume)
      ((1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) θ := by
    rw [show (fun u : Fin 1 → ℝ ↦ ∫ x : Unit → ℂ, (fun y _ ↦ dHat (y ())) x () * pVec u x
          ∂volume) = (fun t : ℝ ↦ ∫ z : Unit → ℂ, dHat (z ()) *
          sensingGaussianLikelihood σSq ρg αn μn h ω c t (z ()) ∂volume) ∘
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0 from rfl]
    exact hlocal.comp_hasFDerivAt θ
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  have hcov := Statistics.Estim.cov_scoreVec_eq_fderiv_mean (T := fun x (_ : Unit) ↦ dHat (x ()))
    () 0 hp_meas hp_pos (Filter.Eventually.of_forall fun z ↦
      differentiableAt_sensing_vec hσ ρg αn μn h ω c d z)
    (integral_scoreVec_sensing_eq_zero hσ ρg αn μn h ω c d) hg_hasFDeriv.differentiableAt
    (hasDerivAt_mean_sensing_comp hσ ρg αn μn h ω c d dHat hleibniz)
    (by rw [← hμ_eq]; simp_rw [hscore_eq]
        exact hdHat_mem.integrable_mul (memLp_scalarScore_sensing hσ ρg αn μn h ω c d))
    (by rw [← hμ_eq]; simp_rw [hscore_eq]
        exact (memLp_scalarScore_sensing hσ ρg αn μn h ω c d).integrable (by norm_num))
  have hmean : ∫ w : Unit → ℂ, dHat (w ()) * pVec θ w ∂volume = ∫ w : Unit → ℂ, dHat (w ()) ∂μ := by
    rw [hμ_eq, Statistics.Estim.integral_paramMeasure hp_meas (hp_pos.mono fun _ h ↦ h.le)]
    congr 1; ext w; ring
  have hcov1 : (1 : ℝ) = ∫ z : Unit → ℂ, (dHat (z ()) - ∫ w : Unit → ℂ, dHat (w ()) ∂μ) *
      Statistics.Estim.scalarScore p d z ∂μ := by
    rw [hg_hasFDeriv.fderiv, smul_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one, ← hμ_eq, hmean] at hcov
    simpa only [hscore_eq] using hcov
  simpa only [one_pow, one_mul] using
    displacementCRLB_le_variance_of_scoreCov hσ hc hω hρg hαn hμn hh d hdHat_mem hcov1

private lemma integral_dHat_properComplexGaussian (σSq c ω d : ℝ) (s s_t : ℂ) :
    ∫ z : Unit → ℂ, (d - (c / (ω * ‖s‖ ^ 2)) * (star s * (z () - s)).im)
      ∂TauCeti.Probability.properComplexGaussianMeasure (fun _ : Unit ↦ s_t)
        (Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ)) =
      d - (c / (ω * ‖s‖ ^ 2)) * ((star s * s_t).im - (star s * s).im) := by
  let C : Matrix Unit Unit ℂ := Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ)
  let k : ℝ := c / (ω * ‖s‖ ^ 2)
  have hint : Integrable (fun z : Unit → ℂ ↦ z ())
      (TauCeti.Probability.properComplexGaussianMeasure (fun _ : Unit ↦ s_t) C) :=
    (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure _ C () 1
      ENNReal.one_ne_top).integrable le_rfl
  rw [show (fun z : Unit → ℂ ↦ d - k * (star s * (z () - s)).im) = fun z ↦
      (d + k * (star s * s).im) - k * (star s * z ()).im from
      funext fun z ↦ by rw [mul_sub, Complex.sub_im]; ring,
    integral_sub (f := fun _ : Unit → ℂ ↦ d + k * (star s * s).im)
      (g := fun z ↦ k * (star s * z ()).im) (integrable_const _)
      ((hint.const_mul (star s)).im.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    integral_star_mul_eval_im s s_t C]; ring

/-- Existence of a locally unbiased estimator attaining exact equality in the displacement CRLB
(matching both the score-covariance formulation and local unbiasedness `∂_t|_{t=d} 𝔼_t[dHat] = 1`).
-/
theorem exists_locallyUnbiased_attains_displacementCRLB
    {σSq c ω ρg αn μn : ℝ} {h : ℂ} (hσ : 0 < σSq) (hc : 0 < c) (hω : 0 < ω)
    (hρg : ρg ≠ 0) (hαn : 0 < αn) (hμn : μn ≠ 0) (hh : h ≠ 0) (d : ℝ) :
    let s : ℂ := sensingReceivedSignal ρg αn μn h ω c d 0
    let C : Matrix Unit Unit ℂ := Matrix.diagonal fun _ : Unit ↦ (σSq : ℂ)
    let μ := TauCeti.Probability.properComplexGaussianMeasure (fun _ : Unit ↦ s) C
    let p : ℝ → (Unit → ℂ) → ℝ := fun t w ↦ sensingGaussianLikelihood σSq ρg αn μn h ω c t (w ())
    ∃ dHat : ℂ → ℝ,
      dHat = (fun y : ℂ ↦ d - (c / (ω * ‖s‖ ^ 2)) * (star s * (y - s)).im) ∧
        MemLp (fun z : Unit → ℂ ↦ dHat (z ())) 2 μ ∧
        (∫ z : Unit → ℂ, dHat (z ()) ∂μ) = d ∧
        (∫ z : Unit → ℂ, (dHat (z ()) - d) * Statistics.Estim.scalarScore p d z ∂μ) = 1 ∧
        HasDerivAt (fun t : ℝ ↦ ∫ z : Unit → ℂ, dHat (z ()) * p t z ∂volume) 1 d ∧
        ProbabilityTheory.variance (fun z : Unit → ℂ ↦ dHat (z ())) μ =
          displacementCRLB (‖s‖ ^ 2 / σSq) ω c := by
  intro s C μ p
  let dHat : ℂ → ℝ := fun y ↦ d - (c / (ω * ‖s‖ ^ 2)) * (star s * (y - s)).im
  have hs_pos : 0 < ‖s‖ := by
    rw [norm_sensingReceivedSignal_noiseless]
    exact norm_pos_iff.mpr (sensingEffectiveGain_ne_zero hρg hαn hμn hh)
  have hI_eq : Statistics.Estim.scalarFisherInfo μ p d = sensingFisherInfo (‖s‖ ^ 2 / σSq) ω c :=
    scalarFisherInfo_sensing_eq hσ ρg αn μn h ω c d
  have hI_pos : 0 < Statistics.Estim.scalarFisherInfo μ p d :=
    hI_eq ▸ sensingFisherInfo_pos hσ hc hω hρg hαn hμn hh d
  have hdHat_mem : MemLp (fun z : Unit → ℂ ↦ dHat (z ())) 2 μ := by
    have hz : MemLp (fun z : Unit → ℂ ↦ z ()) 2 μ :=
      TauCeti.Probability.memLp_apply_properComplexGaussianMeasure _ C () 2 (by norm_num)
    have him_prod : MemLp (fun z : Unit → ℂ ↦ (star s * (z () - s)).im) 2 μ := by
      rw [show (fun z : Unit → ℂ ↦ (star s * (z () - s)).im) =
          fun z ↦ (s.re * (z ()).im - s.im * (z ()).re) - (s.re * s.im - s.im * s.re) from
          funext fun z ↦ by simp; ring]
      exact (((Complex.imCLM.comp_memLp' hz).const_mul s.re).sub
        ((Complex.reCLM.comp_memLp' hz).const_mul s.im)).sub (memLp_const _)
    exact (memLp_const d).sub (him_prod.const_mul _)
  have hint_dHat : ∫ z : Unit → ℂ, dHat (z ()) ∂μ = d := by
    change ∫ z : Unit → ℂ, (d - (c / (ω * ‖s‖ ^ 2)) * (star s * (z () - s)).im) ∂μ = d
    rw [integral_dHat_properComplexGaussian σSq c ω d s s, sub_self, mul_zero, sub_zero]
  have hdHat_score_rel : ∀ z : Unit → ℂ,
      dHat (z ()) - d = displacementCRLB (‖s‖ ^ 2 / σSq) ω c * Statistics.Estim.scalarScore p d z :=
    fun z ↦ by
      dsimp only [dHat]; rw [scalarScore_sensing_eq hσ, displacementCRLB_def, sensingFisherInfo_def,
        star_eval_mul_im_eq (z ()) s]; field_simp [hc.ne', hω.ne', hs_pos.ne', hσ.ne']; ring
  have hint_cov : (∫ z : Unit → ℂ, (dHat (z ()) - d) * Statistics.Estim.scalarScore p d z ∂μ) =
      1 := by
    rw [show (fun z : Unit → ℂ ↦ (dHat (z ()) - d) * Statistics.Estim.scalarScore p d z) =
        fun z ↦ displacementCRLB (‖s‖ ^ 2 / σSq) ω c * Statistics.Estim.scalarScore p d z ^ 2
        from funext fun z ↦ by rw [hdHat_score_rel z]; ring,
      integral_const_mul, ← Statistics.Estim.scalarFisherInfo_def, hI_eq, displacementCRLB_def,
      one_div_mul_cancel (hI_eq ▸ hI_pos).ne']
  have hlocal : HasDerivAt (fun t : ℝ ↦ ∫ z : Unit → ℂ, dHat (z ()) * p t z ∂volume) 1 d := by
    have hmean_t : ∀ t : ℝ, (∫ z : Unit → ℂ, dHat (z ()) * p t z ∂volume) =
        d - (c / ω) * Real.sin ((ω / c) * (d - t)) := fun t ↦ by
      let s_t : ℂ := sensingReceivedSignal ρg αn μn h ω c t 0
      let μ_t := TauCeti.Probability.properComplexGaussianMeasure (fun _ : Unit ↦ s_t) C
      have hbridge : ∫ z : Unit → ℂ, dHat (z ()) * p t z ∂volume =
          ∫ z : Unit → ℂ, dHat (z ()) ∂μ_t := by
        dsimp only [μ_t]
        rw [properComplexGaussianMeasure_eq_paramMeasure hσ ρg αn μn h ω c t,
          Statistics.Estim.integral_paramMeasure (Θ := Fin 1 → ℝ)
            (p := fun (u : Fin 1 → ℝ) w ↦ p (u 0) w) (θ := fun _ ↦ t)
            (aemeasurable_sensingGaussianLikelihood hσ ρg αn μn h ω c t)
            (Filter.Eventually.of_forall fun z ↦
              InformationTheory.complexGaussianPDF_nonneg hσ.le _)]
        congr 1; ext z; ring
      have hphase : (star s * s_t).im = ‖s‖ ^ 2 * Real.sin ((ω / c) * (d - t)) := by
        obtain ⟨hre, him, _⟩ := star_mul_noiseless_re_im 0 ρg αn μn h ω c d
        obtain ⟨_, _, _, hprod⟩ := star_mul_noiseless_re_im s ρg αn μn h ω c t
        rw [show (ω / c) * (d - t) = (ω / c) * d - (ω / c) * t by ring, Real.sin_sub,
          norm_sensingReceivedSignal_noiseless, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          hprod, hre, him]; ring
      rw [hbridge]
      change ∫ z : Unit → ℂ, (d - (c / (ω * ‖s‖ ^ 2)) * (star s * (z () - s)).im) ∂μ_t = _
      rw [integral_dHat_properComplexGaussian σSq c ω d s s_t,
        show (star s * s).im = 0 from by simp; ring, hphase, sub_zero]
      field_simp [hc.ne', hω.ne', hs_pos.ne']
    rw [funext hmean_t]
    have hsin := (Real.hasDerivAt_sin _).comp d
      (by simpa using ((hasDerivAt_id' d).const_sub d).const_mul (ω / c))
    refine ((hasDerivAt_const d d).fun_sub (hsin.const_mul (c / ω))).congr_deriv ?_
    simp [sub_self, Real.cos_zero]; field_simp [hc.ne', hω.ne']
  have hvar : ProbabilityTheory.variance (fun z : Unit → ℂ ↦ dHat (z ())) μ =
      displacementCRLB (‖s‖ ^ 2 / σSq) ω c := by
    have hcr_eq := (Statistics.Estim.cramer_rao_scalar_eq_iff (g' := (1 : ℝ)) hdHat_mem
      (memLp_scalarScore_sensing hσ ρg αn μn h ω c d) hI_pos (hint_dHat.symm ▸ hint_cov.symm)).mpr
      (Filter.Eventually.of_forall fun z ↦ by
        rw [hint_dHat, hI_eq, ← displacementCRLB_def]; exact hdHat_score_rel z)
    rwa [one_pow, hI_eq, ← displacementCRLB_def] at hcr_eq
  exact ⟨dHat, rfl, hdHat_mem, hint_dHat, hint_cov, hlocal, hvar⟩

/-- Normalized Cramér–Rao lower bound `displacementCRLB / uniformDisplacementSecondMoment`. -/
noncomputable def displacementNCRLB (snr ω c : ℝ) : ℝ :=
  displacementCRLB snr ω c / uniformDisplacementSecondMoment c ω
/-- Definitional unfolding of `displacementNCRLB`. -/
theorem displacementNCRLB_def (snr ω c : ℝ) :
    displacementNCRLB snr ω c = displacementCRLB snr ω c / uniformDisplacementSecondMoment c ω := by
  rfl
/-- Frequency-cancellation identity `displacementNCRLB snr ω c = 3 / (2 * π ^ 2 * snr)` for
`0 < snr`, `0 < c`, `0 < ω`. -/
theorem displacementNCRLB_eq_inv_snr {snr : ℝ} (hsnr : 0 < snr) {c ω : ℝ}
    (hc : 0 < c) (hω : 0 < ω) :
    displacementNCRLB snr ω c = 3 / (2 * Real.pi ^ 2 * snr) := by
  rw [displacementNCRLB_def, displacementCRLB_def, sensingFisherInfo_def,
    uniformDisplacementSecondMoment_eq hc hω]
  field_simp [Real.pi_ne_zero, hc.ne', hω.ne', hsnr.ne']

/-- Attention-independent extrinsic-noise floor `3 * B * Sn / (2 * π ^ 2 * ‖h‖ ^ 2)`. -/
noncomputable def sensingConstTerm (B Sn : ℝ) (h : ℂ) : ℝ :=
  3 * B * Sn / (2 * Real.pi ^ 2 * ‖h‖ ^ 2)
/-- Definitional unfolding of `sensingConstTerm`. -/
theorem sensingConstTerm_def (B Sn : ℝ) (h : ℂ) :
    sensingConstTerm B Sn h = 3 * B * Sn / (2 * Real.pi ^ 2 * ‖h‖ ^ 2) := by rfl

/-- Effective sensing weight `3 * q * Ir * B / (2 * π ^ 2 * μn ^ 2 * ρg ^ 2 * ‖h‖ ^ 2)`. -/
noncomputable def sensingXi (q Ir B μn ρg : ℝ) (h : ℂ) : ℝ :=
  3 * q * Ir * B / (2 * Real.pi ^ 2 * μn ^ 2 * ρg ^ 2 * ‖h‖ ^ 2)
/-- Definitional unfolding of `sensingXi`. -/
theorem sensingXi_def (q Ir B μn ρg : ℝ) (h : ℂ) :
    sensingXi q Ir B μn ρg h =
      3 * q * Ir * B / (2 * Real.pi ^ 2 * μn ^ 2 * ρg ^ 2 * ‖h‖ ^ 2) := by rfl
/-- Strict positivity of `sensingXi` for positive charge, bias, bandwidth, and nonzero dipole,
gain, and channel. -/
theorem sensingXi_pos {q Ir B μn ρg : ℝ} {h : ℂ}
    (hq : 0 < q) (hIr : 0 < Ir) (hB : 0 < B) (hμn : μn ≠ 0) (hρg : ρg ≠ 0) (hh : h ≠ 0) :
    0 < sensingXi q Ir B μn ρg h := by
  rw [sensingXi_def]
  have := pow_pos (norm_pos_iff.mpr hh) 2; have := sq_pos_of_ne_zero hμn
  have := sq_pos_of_ne_zero hρg; positivity

/-- Decomposition of `displacementNCRLB` under `decoupledBandSNR` into `sensingConstTerm` plus
`sensingXi / αn`. -/
theorem displacementNCRLB_decoupled_eq {c ω αn μn ρg : ℝ} {h : ℂ}
    (hc : 0 < c) (hω : 0 < ω) (hαn : 0 < αn) (hμn : μn ≠ 0) (hρg : ρg ≠ 0)
    (hh : h ≠ 0) (d : ℝ) {B q Sn Ir : ℝ} (hB : 0 < B) (hq : 0 < q) (hSn : 0 ≤ Sn)
    (hIr : 0 < Ir) :
    displacementNCRLB (decoupledBandSNR αn μn (sensingDataSignal h ω c d) B q Sn Ir ρg) ω c =
      sensingConstTerm B Sn h + sensingXi q Ir B μn ρg h / αn := by
  have hh_ne : ‖h‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.mpr hh) 2).ne'
  have hnum_pos : 0 < αn * μn ^ 2 * ‖sensingDataSignal h ω c d‖ ^ 2 := by
    rw [norm_sensingDataSignal]; have := sq_pos_of_ne_zero hμn; positivity
  have hden_pos : 0 < αn * μn ^ 2 * B * Sn + Ir / ρg ^ 2 * q * B := by
    have := sq_nonneg μn; have := sq_pos_of_ne_zero hρg; positivity
  have hsnr : 0 < decoupledBandSNR αn μn (sensingDataSignal h ω c d) B q Sn Ir ρg := by
    rw [decoupledBandSNR_def]; exact div_pos hnum_pos hden_pos
  rw [displacementNCRLB_eq_inv_snr hsnr hc hω, decoupledBandSNR_def,
    norm_sensingDataSignal h ω c d, sensingConstTerm_def, sensingXi_def]
  set den : ℝ := αn * μn ^ 2 * B * Sn + Ir / ρg ^ 2 * q * B
  field_simp [Real.pi_ne_zero, hαn.ne', hμn, hρg, hh_ne,
    mul_ne_zero (mul_ne_zero hαn.ne' (pow_ne_zero 2 hμn)) hh_ne, hden_pos.ne']
  dsimp only [den]; field_simp [pow_ne_zero 2 hρg]

/-- Multi-band sum decomposition of the total displacement NCRLB across `Fin N`. -/
theorem sum_displacementNCRLB_eq_const_add_sum_div {N : ℕ} {c : ℝ} (hc : 0 < c)
    {ω α μ : Fin N → ℝ} (hω : ∀ n, 0 < ω n) (hα : ∀ n, 0 < α n) (hμ : ∀ n, μ n ≠ 0)
    {ρg : ℝ} (hρg : ρg ≠ 0) {h : Fin N → ℂ} (hh : ∀ n, h n ≠ 0)
    (d : Fin N → ℝ) {B : Fin N → ℝ} (hB : ∀ n, 0 < B n) {q : ℝ} (hq : 0 < q)
    {Sn : Fin N → ℝ} (hSn : ∀ n, 0 ≤ Sn n) {Ir : ℝ} (hIr : 0 < Ir) :
    (∑ n : Fin N, displacementNCRLB (decoupledBandSNR (α n) (μ n)
        (sensingDataSignal (h n) (ω n) c (d n)) (B n) q (Sn n) Ir ρg) (ω n) c) =
      (∑ n : Fin N, sensingConstTerm (B n) (Sn n) (h n)) +
        ∑ n : Fin N, sensingXi q Ir (B n) (μ n) ρg (h n) / α n := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦
    displacementNCRLB_decoupled_eq hc (hω n) (hα n) (hμ n) hρg (hh n) (d n) (hB n) hq (hSn n) hIr

/-! ### Optimal Sensing Rabi Attentions on Positive and Closed Simplices -/

/-- Closed-form optimal sensing Rabi attention `√(ξ n) / ∑ m : Fin N, √(ξ m)`. -/
noncomputable def optimalSensingRabiAttention {N : ℕ} (ξ : Fin N → ℝ) (n : Fin N) : ℝ :=
  Real.sqrt (ξ n) / ∑ m : Fin N, Real.sqrt (ξ m)
/-- Function-level unfolding of `optimalSensingRabiAttention`. -/
theorem optimalSensingRabiAttention_def {N : ℕ} (ξ : Fin N → ℝ) :
    optimalSensingRabiAttention ξ =
      fun n ↦ Real.sqrt (ξ n) / ∑ m : Fin N, Real.sqrt (ξ m) := by rfl
/-- Coordinatewise evaluation of `optimalSensingRabiAttention`. -/
@[simp, grind =]
theorem optimalSensingRabiAttention_apply {N : ℕ} (ξ : Fin N → ℝ) (n : Fin N) :
    optimalSensingRabiAttention ξ n = Real.sqrt (ξ n) / ∑ m : Fin N, Real.sqrt (ξ m) := by rfl

/-- Identification with `Optimization.harmonicSimplexMinimizer ξ Finset.univ 1`. -/
theorem optimalSensingRabiAttention_eq_harmonicSimplexMinimizer {N : ℕ} (ξ : Fin N → ℝ) :
    optimalSensingRabiAttention ξ = Optimization.harmonicSimplexMinimizer ξ Finset.univ 1 := by
  ext n; simp [optimalSensingRabiAttention_apply, Optimization.harmonicSimplexMinimizer_apply]

/-- Order equivalence `optimalSensingRabiAttention ξ m < optimalSensingRabiAttention ξ n ↔
ξ m < ξ n` for strictly positive weights. -/
theorem optimalSensingRabiAttention_lt_iff {N : ℕ} (hN : 0 < N) {ξ : Fin N → ℝ}
    (hξ : ∀ k, 0 < ξ k) (m n : Fin N) :
    optimalSensingRabiAttention ξ m < optimalSensingRabiAttention ξ n ↔ ξ m < ξ n := by
  have hS : 0 < ∑ k : Fin N, Real.sqrt (ξ k) :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (hξ ⟨0, hN⟩))
      (Finset.single_le_sum (fun k _ ↦ Real.sqrt_nonneg (ξ k)) (Finset.mem_univ (⟨0, hN⟩ : Fin N)))
  rw [optimalSensingRabiAttention_apply, optimalSensingRabiAttention_apply,
    div_lt_div_iff_of_pos_right hS, Real.sqrt_lt_sqrt_iff (hξ m).le]

/-- Global optimality, minimum value `(∑ n, √(ξ n)) ^ 2`, and uniqueness of
`optimalSensingRabiAttention ξ` on `Optimization.posSimplexBudgetSet Finset.univ 1`. -/
theorem optimalSensingRabiAttention_isMinOn_posSimplex {N : ℕ} (hN : 0 < N)
    {ξ : Fin N → ℝ} (hξ : ∀ n, 0 < ξ n) :
    optimalSensingRabiAttention ξ ∈ Optimization.posSimplexBudgetSet Finset.univ 1 ∧
      IsMinOn (fun α : Fin N → ℝ ↦ ∑ n : Fin N, ξ n / α n)
        (Optimization.posSimplexBudgetSet Finset.univ 1) (optimalSensingRabiAttention ξ) ∧
      (∑ n : Fin N, ξ n / optimalSensingRabiAttention ξ n) = (∑ n : Fin N, Real.sqrt (ξ n)) ^ 2 ∧
      ∀ α ∈ Optimization.posSimplexBudgetSet Finset.univ 1,
        IsMinOn (fun y : Fin N → ℝ ↦ ∑ n : Fin N, ξ n / y n)
          (Optimization.posSimplexBudgetSet Finset.univ 1) α →
        α = optimalSensingRabiAttention ξ := by
  have hs : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hξ' : ∀ n ∈ (Finset.univ : Finset (Fin N)), 0 < ξ n := fun n _ ↦ hξ n
  rw [optimalSensingRabiAttention_eq_harmonicSimplexMinimizer ξ]
  refine ⟨Optimization.harmonicSimplexMinimizer_mem_pos hs one_pos hξ',
    Optimization.isMinOn_harmonicSimplexMinimizer hs one_pos hξ',
    by rw [Optimization.sum_div_harmonicSimplexMinimizer hs one_pos hξ', div_one],
    fun α hα hα_min ↦ funext fun n ↦
      Optimization.eqOn_of_isMinOn_harmonicSimplex hs one_pos hξ' hα hα_min (Finset.mem_univ n)⟩

/-- Convexity of the positive simplex `Optimization.posSimplexBudgetSet Finset.univ 1` and strict
convexity of the multi-band sum of displacement NCRLBs over it. -/
theorem strictConvexOn_sum_displacementNCRLB {N : ℕ} {c : ℝ} (hc : 0 < c)
    {ω μ : Fin N → ℝ} (hω : ∀ n, 0 < ω n) (hμ : ∀ n, μ n ≠ 0)
    {ρg : ℝ} (hρg : ρg ≠ 0) {h : Fin N → ℂ} (hh : ∀ n, h n ≠ 0)
    {B : Fin N → ℝ} (hB : ∀ n, 0 < B n) {q Ir : ℝ} (hq : 0 < q) (hIr : 0 < Ir)
    {Sn : Fin N → ℝ} (hSn : ∀ n, 0 ≤ Sn n) (d : Fin N → ℝ) :
    StrictConvexOn ℝ (Optimization.posSimplexBudgetSet (Finset.univ : Finset (Fin N)) 1)
      (fun α : Fin N → ℝ ↦ ∑ n : Fin N, displacementNCRLB
        (decoupledBandSNR (α n) (μ n) (sensingDataSignal (h n) (ω n) c (d n))
          (B n) q (Sn n) Ir ρg) (ω n) c) := by
  let ξ : Fin N → ℝ := fun n ↦ sensingXi q Ir (B n) (μ n) ρg (h n)
  let C₀ : ℝ := ∑ n : Fin N, sensingConstTerm (B n) (Sn n) (h n)
  have hξ : ∀ n, 0 < ξ n := fun n ↦ sensingXi_pos hq hIr (hB n) (hμ n) hρg (hh n)
  have hconv : Convex ℝ (Optimization.posSimplexBudgetSet (Finset.univ : Finset (Fin N)) 1) := by
    intro x hx y hy a b ha hb hab
    rw [Optimization.mem_posSimplexBudgetSet_iff] at hx hy ⊢
    refine ⟨fun n _ ↦ ?_, by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]⟩
    have hxn := hx.1 n (Finset.mem_univ n); have hyn := hy.1 n (Finset.mem_univ n)
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have : b = 1 := by linarith
      simp [this, hyn]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hxn) (mul_nonneg hb hyn.le)
  have hterm_diff : ∀ n : Fin N, ∀ {u v a b : ℝ}, 0 < u → 0 < v → 0 < a → 0 < b → a + b = 1 →
      a * (ξ n / u) + b * (ξ n / v) - ξ n / (a * u + b * v) =
        ξ n * a * b * (u - v) ^ 2 / (u * v * (a * u + b * v)) := by
    intro n u v a b hu hv ha hb hab
    have hz : 0 < a * u + b * v := add_pos (mul_pos ha hu) (mul_pos hb hv)
    have hb_eq : b = 1 - a := by linarith
    field_simp [hu.ne', hv.ne', hz.ne']; rw [hb_eq]; ring
  have hterm_le : ∀ n : Fin N, ∀ {u v a b : ℝ}, 0 < u → 0 < v → 0 < a → 0 < b → a + b = 1 →
      ξ n / (a * u + b * v) ≤ a * (ξ n / u) + b * (ξ n / v) :=
    fun n {u v a b} hu hv ha hb hab ↦ by
      have : 0 ≤ ξ n * a * b * (u - v) ^ 2 / (u * v * (a * u + b * v)) :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hξ n).le ha.le) hb.le) (sq_nonneg _))
          (mul_pos (mul_pos hu hv) (add_pos (mul_pos ha hu) (mul_pos hb hv))).le
      linarith [hterm_diff n hu hv ha hb hab]
  have hterm_lt : ∀ n : Fin N, ∀ {u v a b : ℝ}, 0 < u → 0 < v → u ≠ v →
      0 < a → 0 < b → a + b = 1 → ξ n / (a * u + b * v) < a * (ξ n / u) + b * (ξ n / v) :=
    fun n {u v a b} hu hv huv ha hb hab ↦ by
      have : 0 < ξ n * a * b * (u - v) ^ 2 / (u * v * (a * u + b * v)) :=
        div_pos (mul_pos (mul_pos (mul_pos (hξ n) ha) hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv)))
          (mul_pos (mul_pos hu hv) (add_pos (mul_pos ha hu) (mul_pos hb hv)))
      linarith [hterm_diff n hu hv ha hb hab]
  refine ⟨hconv, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hzx := hconv hx hy ha.le hb.le hab
  have hrew : ∀ {z : Fin N → ℝ}, z ∈ Optimization.posSimplexBudgetSet Finset.univ 1 →
      (∑ n : Fin N, displacementNCRLB (decoupledBandSNR (z n) (μ n)
        (sensingDataSignal (h n) (ω n) c (d n)) (B n) q (Sn n) Ir ρg) (ω n) c) =
      C₀ + ∑ n : Fin N, ξ n / z n := fun {z} hz ↦
    sum_displacementNCRLB_eq_const_add_sum_div hc hω
      (fun n ↦ (Optimization.mem_posSimplexBudgetSet_iff.mp hz).1 n (Finset.mem_univ n))
      hμ hρg hh d hB hq hSn hIr
  dsimp only; rw [hrew hzx, hrew hx, hrew hy]
  rw [Optimization.mem_posSimplexBudgetSet_iff] at hx hy
  obtain ⟨n₀, hn₀⟩ := Function.ne_iff.mp hxy
  have hsum_lt := Finset.sum_lt_sum
    (fun n _ ↦ hterm_le n (hx.1 n (Finset.mem_univ n)) (hy.1 n (Finset.mem_univ n)) ha hb hab)
    ⟨n₀, Finset.mem_univ n₀,
      hterm_lt n₀ (hx.1 n₀ (Finset.mem_univ n₀)) (hy.1 n₀ (Finset.mem_univ n₀)) hn₀ ha hb hab⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsum_lt ⊢
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_lt
  rw [mul_add, mul_add]
  linarith [show a * C₀ + b * C₀ = C₀ by rw [show b = 1 - a by linarith]; ring]

/-- Global minimization and uniqueness of `optimalSensingRabiAttention` for the multi-band sum of
displacement NCRLBs over `Optimization.posSimplexBudgetSet Finset.univ 1`. -/
theorem optimalSensingRabiAttention_isMinOn_sum_displacementNCRLB {N : ℕ} (hN : 0 < N)
    {c : ℝ} (hc : 0 < c) {ω μ : Fin N → ℝ} (hω : ∀ n, 0 < ω n) (hμ : ∀ n, μ n ≠ 0)
    {ρg : ℝ} (hρg : ρg ≠ 0) {h : Fin N → ℂ} (hh : ∀ n, h n ≠ 0)
    {B : Fin N → ℝ} (hB : ∀ n, 0 < B n) {q Ir : ℝ} (hq : 0 < q) (hIr : 0 < Ir)
    {Sn : Fin N → ℝ} (hSn : ∀ n, 0 ≤ Sn n) (d : Fin N → ℝ) :
    let ξ : Fin N → ℝ := fun n ↦ sensingXi q Ir (B n) (μ n) ρg (h n)
    let J : (Fin N → ℝ) → ℝ := fun α ↦ ∑ n : Fin N, displacementNCRLB
      (decoupledBandSNR (α n) (μ n) (sensingDataSignal (h n) (ω n) c (d n))
        (B n) q (Sn n) Ir ρg) (ω n) c
    IsMinOn J (Optimization.posSimplexBudgetSet Finset.univ 1) (optimalSensingRabiAttention ξ) ∧
      ∀ α ∈ Optimization.posSimplexBudgetSet Finset.univ 1,
        IsMinOn J (Optimization.posSimplexBudgetSet Finset.univ 1) α →
        α = optimalSensingRabiAttention ξ := by
  intro ξ J
  have hξ : ∀ n, 0 < ξ n := fun n ↦ sensingXi_pos hq hIr (hB n) (hμ n) hρg (hh n)
  obtain ⟨hopt_mem, hopt_min, _, hopt_uniq⟩ := optimalSensingRabiAttention_isMinOn_posSimplex hN hξ
  have hJ_eq : ∀ {α : Fin N → ℝ}, α ∈ Optimization.posSimplexBudgetSet Finset.univ 1 →
      J α = (∑ n : Fin N, sensingConstTerm (B n) (Sn n) (h n)) +
        ∑ n : Fin N, ξ n / α n := fun {α} hα ↦
    sum_displacementNCRLB_eq_const_add_sum_div hc hω
      (fun n ↦ (Optimization.mem_posSimplexBudgetSet_iff.mp hα).1 n (Finset.mem_univ n))
      hμ hρg hh d hB hq hSn hIr
  refine ⟨fun α hα ↦ by
      change J (optimalSensingRabiAttention ξ) ≤ J α
      rw [hJ_eq hopt_mem, hJ_eq hα]; exact add_le_add_right (hopt_min hα) _,
    fun α hα hα_min ↦ hopt_uniq α hα fun y hy ↦ by
      change (∑ n : Fin N, ξ n / α n) ≤ ∑ n : Fin N, ξ n / y n
      have hle : J α ≤ J y := hα_min hy; rw [hJ_eq hα, hJ_eq hy] at hle; linarith⟩

/-- Extended-real (`ℝ≥0∞`) global optimality, finite optimal value, boundary `⊤` blow-up, and
global uniqueness of `optimalSensingRabiAttention ξ` over `Optimization.simplexBudgetSet`. -/
theorem optimalSensingRabiAttention_isMinOn_ennreal_simplex {N : ℕ} (hN : 0 < N)
    {ξ : Fin N → ℝ} (hξ : ∀ n, 0 < ξ n) :
    optimalSensingRabiAttention ξ ∈ Optimization.simplexBudgetSet Finset.univ 1 ∧
      IsMinOn (fun α : Fin N → ℝ ↦ ∑ n : Fin N, ENNReal.ofReal (ξ n) / ENNReal.ofReal (α n))
        (Optimization.simplexBudgetSet Finset.univ 1) (optimalSensingRabiAttention ξ) ∧
      (∑ n : Fin N, ENNReal.ofReal (ξ n) / ENNReal.ofReal (optimalSensingRabiAttention ξ n)) =
        ENNReal.ofReal ((∑ n : Fin N, Real.sqrt (ξ n)) ^ 2) ∧
      (∀ α : Fin N → ℝ, (∃ n, α n = 0) →
        (∑ n : Fin N, ENNReal.ofReal (ξ n) / ENNReal.ofReal (α n)) = ⊤) ∧
      ∀ α ∈ Optimization.simplexBudgetSet Finset.univ 1,
        IsMinOn (fun y : Fin N → ℝ ↦ ∑ n : Fin N, ENNReal.ofReal (ξ n) / ENNReal.ofReal (y n))
          (Optimization.simplexBudgetSet Finset.univ 1) α →
        α = optimalSensingRabiAttention ξ := by
  have hs : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hξ' : ∀ n ∈ (Finset.univ : Finset (Fin N)), 0 < ξ n := fun n _ ↦ hξ n
  rw [optimalSensingRabiAttention_eq_harmonicSimplexMinimizer ξ]
  refine ⟨Optimization.harmonicSimplexMinimizer_mem_simplexBudgetSet hs one_pos hξ',
    Optimization.isMinOn_ennreal_harmonicSimplexMinimizer hs one_pos hξ',
    by rw [Optimization.ennreal_sum_div_harmonicSimplexMinimizer hs one_pos hξ', div_one],
    fun α ⟨n, hn0⟩ ↦
      Optimization.ennreal_sum_div_eq_top_of_exists_zero hξ' ⟨n, Finset.mem_univ n, hn0⟩,
    fun α hα hα_min ↦ funext fun n ↦
      Optimization.eqOn_of_isMinOn_ennreal_harmonicSimplex hs one_pos hξ' hα hα_min
        (Finset.mem_univ n)⟩

/-- Jointly optimal reference Rabi frequency configuration
`reconstructRabiFreq (optimalRabiSumSquare χ₀ Γ) (optimalSensingRabiAttention ξ)`. -/
noncomputable def optimalSensingRefRabiFreq {N : ℕ} (χ₀ Γ : ℝ) (ξ : Fin N → ℝ) : Fin N → ℝ :=
  reconstructRabiFreq (optimalRabiSumSquare χ₀ Γ) (optimalSensingRabiAttention ξ)
/-- Definitional unfolding of `optimalSensingRefRabiFreq`. -/
theorem optimalSensingRefRabiFreq_def {N : ℕ} (χ₀ Γ : ℝ) (ξ : Fin N → ℝ) :
    optimalSensingRefRabiFreq χ₀ Γ ξ =
      reconstructRabiFreq (optimalRabiSumSquare χ₀ Γ) (optimalSensingRabiAttention ξ) := by rfl

/-- Coordinatewise positivity and exact recovery of `optimalRabiSumSquare χ₀ Γ` and
`optimalSensingRabiAttention ξ` from `optimalSensingRefRabiFreq χ₀ Γ ξ`. -/
theorem optimalSensingRefRabiFreq_properties {N : ℕ} (hN : 0 < N) {χ₀ Γ : ℝ}
    (hχ₀ : 0 < χ₀) (hΓ : 0 < Γ) {ξ : Fin N → ℝ} (hξ : ∀ n, 0 < ξ n) :
    (∀ n, 0 < optimalSensingRefRabiFreq χ₀ Γ ξ n) ∧
      rabiSumSquare (optimalSensingRefRabiFreq χ₀ Γ ξ) = optimalRabiSumSquare χ₀ Γ ∧
      rabiAttention (optimalSensingRefRabiFreq χ₀ Γ ξ) = optimalSensingRabiAttention ξ := by
  have hA : 0 < optimalRabiSumSquare χ₀ Γ := optimalRabiSumSquare_pos hχ₀ hΓ
  have hα_pos := (optimalSensingRabiAttention_isMinOn_posSimplex hN hξ).1
  have hα_mem := Optimization.posSimplexBudgetSet_subset hα_pos
  rw [optimalSensingRefRabiFreq_def]
  refine ⟨fun n ↦ ?_, rabiSumSquare_reconstructRabiFreq hA.le hα_mem,
    rabiAttention_reconstructRabiFreq hA hα_mem⟩
  rw [reconstructRabiFreq_apply]; exact Real.sqrt_pos.mpr (mul_pos hA
    ((Optimization.mem_posSimplexBudgetSet_iff.mp hα_pos).1 n (Finset.mem_univ n)))

/-! ### Concrete Cesium Dual-Band End-to-End Sensing Benchmark -/

/-- End-to-end joint benchmark instantiating Section VI-B/C Table I Cesium (`N = 2`) dual-band
sensing parameters in SI units: sensitivity optimality, Lindblad stationarity and uniqueness at
`Ωr⋆`, strict attention ordering `optimalSensingRabiAttention ξ 0 <`
`optimalSensingRabiAttention ξ 1`, and global optimality over the `ENNReal` simplex. -/
theorem cesiumDualBand_sensing_benchmark :
    let q : ℝ := 1.602e-19; let a₀ : ℝ := 52.9e-12; let ħ : ℝ := 1.054571817e-34
    let ε₀ : ℝ := 8.8541878128e-12; let c : ℝ := 3e8; let kB : ℝ := 1.380649e-23
    let Ta : ℝ := 300; let L : ℝ := 0.05; let N₀ : ℝ := 5e14; let lamP : ℝ := 852e-9
    let kp : ℝ := 2 * Real.pi / lamP; let Pin : ℝ := 100e-6; let η : ℝ := 0.8
    let Ωp : ℝ := 2 * Real.pi * 6e6; let Ωc : ℝ := 2 * Real.pi * 10e6
    let γ₂ : ℝ := 2 * Real.pi * 5e6; let μg0g1 : ℝ := (2.586 : ℝ) * q * a₀
    let ω : Fin 2 → ℝ := ![2 * Real.pi * (14.791e9 : ℝ), 2 * Real.pi * (30.618e9 : ℝ)]
    let μ : Fin 2 → ℝ := ![(2013 : ℝ) * q * a₀, (736 : ℝ) * q * a₀]
    let B : Fin 2 → ℝ := ![(50e3 : ℝ), (50e3 : ℝ)]
    let h0c : ℂ := ((1e-5 * Real.sqrt 10 : ℝ) : ℂ); let h : Fin 2 → ℂ := ![h0c, h0c]
    let C₀ : ℝ := absorptionCoeff N₀ μg0g1 kp L ε₀ ħ Ωp
    let χ₀ : ℝ := chi0 (rho0 Ωp γ₂) C₀; let Γ : ℝ := saturationGamma Ωp Ωc γ₂
    let Iin : ℝ := equivInputPhotocurrent q η Pin ħ (2 * Real.pi * c / lamP)
    let Sn : Fin 2 → ℝ := fun n ↦ extrinsicFieldSpectralDensity ħ (ω n) ε₀ c kB Ta
    let Ir : ℝ := optimalDcBias Iin χ₀ Γ; let ρg : ℝ := optimalGlobalGain Iin χ₀ Γ ħ
    let ξ : Fin 2 → ℝ := fun n ↦ sensingXi q Ir (B n) (μ n) ρg (h n)
    let ΩrStar : Fin 2 → ℝ := optimalSensingRefRabiFreq χ₀ Γ ξ
    let ρStar : Matrix (Fin 5) (Fin 5) ℂ := steadyStateRho Ωp Ωc γ₂ ΩrStar
    ((0 : ℝ) < optimalRabiSumSquare χ₀ Γ ∧ (0 : ℝ) < Ir ∧ (0 : ℝ) < ρg ∧
        (∀ n : Fin 2, (0 : ℝ) < Sn n)) ∧
      IsMaxOn (normalizedGlobalGainObj Iin χ₀ Γ ħ) (Set.Ioi (0 : ℝ))
        (optimalRabiSumSquare χ₀ Γ) ∧
      (ρStar.IsHermitian ∧ ρStar.PosSemidef ∧ Matrix.trace ρStar = 1 ∧
        lindbladRHS ħ Ωp Ωc γ₂ ΩrStar ρStar = 0 ∧ HasZeroDarkPopulation ΩrStar ρStar) ∧
      (∀ ρ : Matrix (Fin 5) (Fin 5) ℂ, ρ.PosSemidef → Matrix.trace ρ = 1 →
        lindbladRHS ħ Ωp Ωc γ₂ ΩrStar ρ = 0 → HasZeroDarkPopulation ΩrStar ρ → ρ = ρStar) ∧
      ((∀ n : Fin 2, (0 : ℝ) < ξ n) ∧ ξ 0 < ξ 1 ∧
        optimalSensingRabiAttention ξ 0 < optimalSensingRabiAttention ξ 1) ∧
      (∀ d : Fin 2 → ℝ, IsMinOn (fun α : Fin 2 → ℝ ↦ ∑ n : Fin 2, displacementNCRLB
        (decoupledBandSNR (α n) (μ n) (sensingDataSignal (h n) (ω n) c (d n))
          (B n) q (Sn n) Ir ρg) (ω n) c)
        (Optimization.posSimplexBudgetSet Finset.univ 1) (optimalSensingRabiAttention ξ)) ∧
      IsMinOn (fun α : Fin 2 → ℝ ↦ ∑ n : Fin 2, ENNReal.ofReal (ξ n) / ENNReal.ofReal (α n))
        (Optimization.simplexBudgetSet Finset.univ 1) (optimalSensingRabiAttention ξ) := by
  intro q a₀ ħ ε₀ c kB Ta L N₀ lamP kp Pin η Ωp Ωc γ₂ μg0g1 ω μ B h0c h C₀ χ₀ Γ Iin Sn
    Ir ρg ξ ΩrStar ρStar
  have h2π : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hq : 0 < q := by norm_num [q]
  have ha₀ : 0 < a₀ := by norm_num [a₀]
  have hħ : 0 < ħ := by norm_num [ħ]
  have hε₀ : 0 < ε₀ := by norm_num [ε₀]
  have hc : 0 < c := by norm_num [c]
  have hlamP : 0 < lamP := by norm_num [lamP]
  have hΩp : 0 < Ωp := mul_pos h2π (by norm_num)
  have hΩc : 0 < Ωc := mul_pos h2π (by norm_num)
  have hγ₂ : 0 < γ₂ := mul_pos h2π (by norm_num)
  have hC₀ : 0 < C₀ := absorptionCoeff_pos (by norm_num [N₀])
    (mul_pos (mul_pos (by norm_num) hq) ha₀).ne' (div_pos h2π hlamP)
    (by norm_num [L]) hε₀ hħ hΩp
  have hχ₀ : 0 < χ₀ := chi0_pos (rho0_pos hΩp hγ₂) hC₀
  have hΓ : 0 < Γ := saturationGamma_pos hΩp hγ₂
  have hIin : 0 < Iin := equivInputPhotocurrent_pos hq (by norm_num [η]) (by norm_num [Pin]) hħ
    (div_pos (mul_pos h2π hc) hlamP)
  have hω_pos : ∀ n : Fin 2, 0 < ω n := fun n ↦ by fin_cases n <;> exact mul_pos h2π (by norm_num)
  have hSn_pos : ∀ n : Fin 2, 0 < Sn n := fun n ↦
    extrinsicFieldSpectralDensity_pos hħ (hω_pos n) hε₀ hc (by norm_num [kB]) (by norm_num [Ta])
  have hA_pos : 0 < optimalRabiSumSquare χ₀ Γ := optimalRabiSumSquare_pos hχ₀ hΓ
  have hIr_pos : 0 < Ir := optimalDcBias_pos hIin χ₀ Γ
  have hρg_pos : 0 < ρg := optimalGlobalGain_pos hIin hχ₀ hΓ hħ
  have hh_ne : ∀ n : Fin 2, h n ≠ 0 := fun n ↦ by
    fin_cases n <;> [change h0c ≠ 0; change h0c ≠ 0] <;>
      exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hB_pos : ∀ n : Fin 2, 0 < B n := fun n ↦ by
    fin_cases n <;> [change (0 : ℝ) < 50e3; change (0 : ℝ) < 50e3] <;> norm_num
  have hμ_ne : ∀ n : Fin 2, μ n ≠ 0 := fun n ↦ by
    fin_cases n <;> [change 2013 * q * a₀ ≠ 0; change 736 * q * a₀ ≠ 0] <;> positivity
  have hξ_pos : ∀ n : Fin 2, 0 < ξ n := fun n ↦
    sensingXi_pos hq hIr_pos (hB_pos n) (hμ_ne n) hρg_pos.ne' (hh_ne n)
  have hξ_lt : ξ 0 < ξ 1 := by
    dsimp only [ξ]; rw [sensingXi_def, sensingXi_def, show B 0 = B 1 from rfl,
      show h 0 = h 1 from rfl]
    have hh1 : 0 < ‖h 1‖ := norm_pos_iff.mpr (hh_ne 1)
    have hμ1 : 0 < μ 1 := by change 0 < 736 * q * a₀; positivity
    refine div_lt_div_of_pos_left (by have := hB_pos 1; positivity) (by positivity) ?_
    have hlt := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (show μ 1 < μ 0 by
        change 736 * q * a₀ < 2013 * q * a₀; nlinarith [mul_pos hq ha₀]) hμ1.le two_ne_zero)
      (show 0 < 2 * Real.pi ^ 2 * ρg ^ 2 * ‖h 1‖ ^ 2 by have := Real.pi_pos; positivity)
    linarith [show 2 * Real.pi ^ 2 * μ 1 ^ 2 * ρg ^ 2 * ‖h 1‖ ^ 2 =
        μ 1 ^ 2 * (2 * Real.pi ^ 2 * ρg ^ 2 * ‖h 1‖ ^ 2) by ring,
      show 2 * Real.pi ^ 2 * μ 0 ^ 2 * ρg ^ 2 * ‖h 1‖ ^ 2 =
        μ 0 ^ 2 * (2 * Real.pi ^ 2 * ρg ^ 2 * ‖h 1‖ ^ 2) by ring]
  have hΩ_ne : (∑ n : Fin 2, ΩrStar n ^ 2) ≠ 0 := by
    rw [← rabiSumSquare_def, (optimalSensingRefRabiFreq_properties zero_lt_two hχ₀ hΓ hξ_pos).2.1]
    exact hA_pos.ne'
  refine ⟨⟨hA_pos, hIr_pos, hρg_pos, hSn_pos⟩, (theorem2_optimalRabiSumSquare hIin hχ₀ hΓ hħ).2.2.1,
    ⟨steadyStateRho_isHermitian Ωp Ωc γ₂ ΩrStar, steadyStateRho_posSemidef hΩp Ωc γ₂ ΩrStar,
      steadyStateRho_trace_eq_one hΩp Ωc γ₂ hΩ_ne,
      lindbladRHS_steadyStateRho_eq_zero hħ hΩp Ωc γ₂ hΩ_ne,
      steadyStateRho_hasZeroDarkPopulation Ωp Ωc γ₂ ΩrStar⟩,
    fun ρ hpsd htr hss hdark ↦
      steadyState_unique_of_darkPopulationZero hħ hΩp hΩc hγ₂ hΩ_ne hpsd htr hss hdark,
    ⟨hξ_pos, hξ_lt, (optimalSensingRabiAttention_lt_iff zero_lt_two hξ_pos 0 1).mpr hξ_lt⟩,
    fun d ↦ (optimalSensingRabiAttention_isMinOn_sum_displacementNCRLB zero_lt_two hc hω_pos hμ_ne
      hρg_pos.ne' hh_ne hB_pos hq hIr_pos (fun n ↦ (hSn_pos n).le) d).1,
    (optimalSensingRabiAttention_isMinOn_ennreal_simplex zero_lt_two hξ_pos).2.1⟩

end Papers.arxiv_2505_24168
