module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, "Mutual Information Estimation
via Score-to-Fisher Bridge for Nonlinear Gaussian Noise Channels", arXiv:2510.05496 (v3),
https://arxiv.org/abs/2510.05496. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2510_05496.MultivariateDeBruijn

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2510_05496.MMSEBridge
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Log-Domain Trapezoid Integration, Nonlinear MI Equivalence, and Benchmark Channels

This module formalizes the log-domain Fisher integral numerical methodology, nonlinear AWGN
channel mutual information equivalence and Fisher integral representation, and analytical
benchmark models of Wadayama (`arXiv:2510.05496v3`, Sections I, IV-B, V, VI-B, VI-D):

1. **Log-spaced geometric grid, log-domain Fisher integral, and asymptotic tail correction**:
   - `geomGrid` and `logGridStep`: geometric noise grid
     `t_k = t_min * (t_max / t_min) ^ (k / (M - 1))`, endpoint and monotonicity properties,
     standard-deviation grid invariance `√(t_k) = σ_min * (σ_max / σ_min) ^ (k / (M - 1))`
     (`sqrt_geomGrid_eq`), and uniform log-spacing `log t_k = log t_min + k * Δ_u`
     (`log_geomGrid_eq`).
   - `logFisherIntegrand`, `fisherIntegral_eq_logDomainIntegral`, and
     `awgnMutualInfo_eq_logDomainIntegral`: exact change of variables `u = log t` transforming
     `I(X; Y_T) = (1/2) ∫_{t > T} (n / t - J(Y_t)) dt` into
     `(1/2) ∫_{u > log T} (n - e^u J(Y_{e^u})) du`.
   - `logTrapezoidSum`, `awgnTailCorrection`, `logTrapezoidMIEstimator`, the tail integral
     evaluation (`half_integral_Ioi_div_sq`, `half_integral_Ioi_trace_covMatrix_div_sq`),
     the universal upper bound `awgnMutualInfo_le_awgnTailCorrection`, and the universal
     leading-order high-noise tail asymptotics
     `t_max * I(X; Y_{t_max}) → (1/2) tr Cov(X)` (`tendsto_mul_awgnMutualInfo_atTop`) and
     `I(X; Y_{t_max}) / awgnTailCorrection μ_X t_max → 1`
     (`tendsto_awgnMutualInfo_div_awgnTailCorrection_atTop`).
2. **Nonlinear AWGN channel mutual information equivalence and Fisher integral representation**:
   - General one-sided data-processing inequality `mutualInfoRV_comp_left_le`:
     `I(f(X); Y) ≤ I(X; Y)`.
   - Exact joint and output marginal law representations for `Y_t = f(X) + Z_t`
     (`map_prod_nonlinear_awgn_eq_withDensity`, `map_nonlinear_awgn_eq_withDensity`), pushforward
     formula `awgnMarginalPDF_map`, and mutual information equivalence
     `I(X; f(X) + Z_t) = I(f(X); f(X) + Z_t)` stated both in density form
     (`mutualInfoRV_nonlinear_awgn_eq_of_withDensity`) and on the canonical multivariate Gaussian
     law `multivariateGaussian 0 (t • 1)` (`mutualInfoRV_nonlinear_awgn_eq`).
   - End-to-end nonlinear channel Fisher integral representations in both `t`-domain
     (`mutualInfoRV_nonlinear_awgn_toReal_eq_fisherIntegral`) and `u = log t`-domain
     (`mutualInfoRV_nonlinear_awgn_toReal_eq_logDomainIntegral`).
3. **BPSK discrete prior, composite `tanh(A X)` channel, and KDE-LOO baseline estimator**:
   - `bpskVec` and `bpskMeasure`: equal-probability discrete prior on `{-√P, +√P} ⊂ ℝ¹` with
     `L²` integrability, zero mean, second moment `P`, two-component Gaussian mixture marginal
     density, and closed-form hyperbolic-tangent posterior mean and score
     (`awgnPosteriorMean_bpskMeasure`, `awgnScoreVec_bpskMeasure`).
   - `tanhLinearFrontEnd`: elementwise hyperbolic-tangent front-end `x ↦ tanh(A x)` on
     `EuclideanSpace ℝ (Fin n)` with `‖tanh(A x)‖² ≤ n`, unconditional `L²` integrability,
     mutual information equivalence (`mutualInfoRV_tanhLinearFrontEnd_awgn_eq`), a concrete
     ground-witness instantiation (`mutualInfoRV_nonlinear_awgn_eq_bpsk_tanh_witness`), and full
     Fisher integral representation
     (`mutualInfoRV_tanhLinearFrontEnd_awgn_toReal_eq_fisherIntegral`)
     requiring no `L²` moment assumption on `X`.
   - `kdeLooEstimator` and `kdeLooDensity`: leave-one-out Gaussian kernel density mutual
     information estimator and its exact plug-in log-likelihood-ratio decomposition
     `kdeLooEstimator_eq_sum_log_div`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2510.05496».geomGrid`, `Papers.«arxiv-2510.05496».geomGrid_zero`,
  `Papers.«arxiv-2510.05496».geomGrid_last`, `Papers.«arxiv-2510.05496».geomGrid_pos`,
  `Papers.«arxiv-2510.05496».geomGrid_strictMono`, `Papers.«arxiv-2510.05496».sqrt_geomGrid_eq`,
  `Papers.«arxiv-2510.05496».logGridStep`, `Papers.«arxiv-2510.05496».logGridStep_pos`,
  `Papers.«arxiv-2510.05496».log_geomGrid_eq`.
- `Papers.«arxiv-2510.05496».logFisherIntegrand`,
  `Papers.«arxiv-2510.05496».fisherIntegral_eq_logDomainIntegral`,
  `Papers.«arxiv-2510.05496».awgnMutualInfo_eq_logDomainIntegral`.
- `Papers.«arxiv-2510.05496».logTrapezoidSum`, `Papers.«arxiv-2510.05496».awgnTailCorrection`,
  `Papers.«arxiv-2510.05496».trace_covMatrix_nonneg`,
  `Papers.«arxiv-2510.05496».awgnTailCorrection_nonneg`,
  `Papers.«arxiv-2510.05496».logTrapezoidMIEstimator`,
  `Papers.«arxiv-2510.05496».half_integral_Ioi_div_sq`,
  `Papers.«arxiv-2510.05496».half_integral_Ioi_trace_covMatrix_div_sq`,
  `Papers.«arxiv-2510.05496».awgnMutualInfo_le_awgnTailCorrection`,
  `Papers.«arxiv-2510.05496».tendsto_mul_awgnMutualInfo_atTop`,
  `Papers.«arxiv-2510.05496».tendsto_awgnMutualInfo_div_awgnTailCorrection_atTop`.
- `Papers.«arxiv-2510.05496».mutualInfoRV_comp_left_le`,
  `Papers.«arxiv-2510.05496».awgnMarginalPDF_map`,
  `Papers.«arxiv-2510.05496».map_prod_nonlinear_awgn_eq_withDensity`,
  `Papers.«arxiv-2510.05496».map_nonlinear_awgn_eq_withDensity`,
  `Papers.«arxiv-2510.05496».mutualInfoRV_nonlinear_awgn_eq_of_withDensity`,
  `Papers.«arxiv-2510.05496».mutualInfoRV_nonlinear_awgn_eq`,
  `Papers.«arxiv-2510.05496».mutualInfoRV_nonlinear_awgn_toReal_eq_fisherIntegral`,
  `Papers.«arxiv-2510.05496».mutualInfoRV_nonlinear_awgn_toReal_eq_logDomainIntegral`.
- `Papers.«arxiv-2510.05496».bpskVec`, `Papers.«arxiv-2510.05496».norm_bpskVec_sq`,
  `Papers.«arxiv-2510.05496».bpskMeasure`,
  `Papers.«arxiv-2510.05496».isProbabilityMeasure_bpskMeasure`,
  `Papers.«arxiv-2510.05496».memLp_id_bpskMeasure`,
  `Papers.«arxiv-2510.05496».integral_bpskMeasure`,
  `Papers.«arxiv-2510.05496».integral_id_bpskMeasure`,
  `Papers.«arxiv-2510.05496».integral_norm_sq_bpskMeasure`,
  `Papers.«arxiv-2510.05496».awgnMarginalPDF_bpskMeasure`,
  `Papers.«arxiv-2510.05496».awgnPosteriorMean_bpskMeasure`,
  `Papers.«arxiv-2510.05496».awgnScoreVec_bpskMeasure`.
- `Papers.«arxiv-2510.05496».tanhLinearFrontEnd`,
  `Papers.«arxiv-2510.05496».continuous_tanhLinearFrontEnd`,
  `Papers.«arxiv-2510.05496».measurable_tanhLinearFrontEnd`,
  `Papers.«arxiv-2510.05496».norm_tanhLinearFrontEnd_sq_le`,
  `Papers.«arxiv-2510.05496».memLp_tanhLinearFrontEnd`,
  `Papers.«arxiv-2510.05496».mutualInfoRV_tanhLinearFrontEnd_awgn_eq`,
  `Papers.«arxiv-2510.05496».mutualInfoRV_nonlinear_awgn_eq_bpsk_tanh_witness`,
  `Papers.«arxiv-2510.05496».mutualInfoRV_tanhLinearFrontEnd_awgn_toReal_eq_fisherIntegral`.
- `Papers.«arxiv-2510.05496».kdeLooEstimator`, `Papers.«arxiv-2510.05496».kdeLooDensity`,
  `Papers.«arxiv-2510.05496».kdeLooDensity_pos`,
  `Papers.«arxiv-2510.05496».kdeLooEstimator_eq_sum_log_div`.

## Source correspondence

- Section IV-B, Equations (43)–(46) (`\label{eq:geom-grid}`, `\label{eq:log-integral}`,
  `\label{eq:tail-correction}`): `geomGrid`, `geomGrid_zero`, `geomGrid_last`,
  `geomGrid_strictMono`, `sqrt_geomGrid_eq`, `logGridStep`, `log_geomGrid_eq`,
  `logFisherIntegrand`, `fisherIntegral_eq_logDomainIntegral`,
  `awgnMutualInfo_eq_logDomainIntegral`, `logTrapezoidSum`, `awgnTailCorrection`,
  `logTrapezoidMIEstimator`, `half_integral_Ioi_div_sq`,
  `half_integral_Ioi_trace_covMatrix_div_sq`, `awgnMutualInfo_le_awgnTailCorrection`,
  `tendsto_mul_awgnMutualInfo_atTop`, `tendsto_awgnMutualInfo_div_awgnTailCorrection_atTop`.
- Section I, Equations (3)–(4) (`\label{eq:mutual-info-equivalence}`,
  `\label{eq:fisher-integral-representation}`), Section V-A,
  Proposition 4 (`\label{prop:mutual-info-equivalence}`), and Section V-B:
  `mutualInfoRV_comp_left_le`, `awgnMarginalPDF_map`,
  `map_prod_nonlinear_awgn_eq_withDensity`, `map_nonlinear_awgn_eq_withDensity`,
  `mutualInfoRV_nonlinear_awgn_eq_of_withDensity`, `mutualInfoRV_nonlinear_awgn_eq`,
  `mutualInfoRV_nonlinear_awgn_eq_bpsk_tanh_witness`,
  `mutualInfoRV_nonlinear_awgn_toReal_eq_fisherIntegral`,
  `mutualInfoRV_nonlinear_awgn_toReal_eq_logDomainIntegral`.
- Section VI-B (BPSK discrete input): `bpskVec`, `bpskMeasure`,
  `isProbabilityMeasure_bpskMeasure`, `memLp_id_bpskMeasure`, `integral_id_bpskMeasure`,
  `integral_norm_sq_bpskMeasure`, `awgnMarginalPDF_bpskMeasure`,
  `awgnPosteriorMean_bpskMeasure`, `awgnScoreVec_bpskMeasure`.
- Section VI-D, Equations (50)–(51) (composite `tanh(A X)` channel and KDE-LOO baseline):
  `tanhLinearFrontEnd`, `norm_tanhLinearFrontEnd_sq_le`, `memLp_tanhLinearFrontEnd`,
  `mutualInfoRV_tanhLinearFrontEnd_awgn_eq`,
  `mutualInfoRV_tanhLinearFrontEnd_awgn_toReal_eq_fisherIntegral`, `kdeLooEstimator`,
  `kdeLooDensity`, `kdeLooDensity_pos`, `kdeLooEstimator_eq_sum_log_div`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_05496

open Filter Function InformationTheory InnerProductSpace MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Log-Spaced Geometric Grid, Log-Domain Fisher Integral, and Tail Asymptotics -/

section LogDomainIntegration

/-- Geometric (logarithmically spaced) noise variance grid
`t_k = t_min * (t_max / t_min) ^ (k / (M - 1))` for `k ∈ {0, ..., M - 1}`. -/
def geomGrid (tmin tmax : ℝ) (M k : ℕ) : ℝ :=
  tmin * (tmax / tmin) ^ ((k : ℝ) / ((M : ℝ) - 1))

theorem geomGrid_def (tmin tmax : ℝ) (M k : ℕ) :
    geomGrid tmin tmax M k = tmin * (tmax / tmin) ^ ((k : ℝ) / ((M : ℝ) - 1)) := by rfl

@[simp, grind =]
theorem geomGrid_apply (tmin tmax : ℝ) (M k : ℕ) :
    geomGrid tmin tmax M k = tmin * (tmax / tmin) ^ ((k : ℝ) / ((M : ℝ) - 1)) := by rfl

/-- The initial point `k = 0` of the geometric grid equals `tmin`. -/
theorem geomGrid_zero (tmin tmax : ℝ) (M : ℕ) :
    geomGrid tmin tmax M 0 = tmin := by
  rw [geomGrid_def, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]

/-- The final point `k = M - 1` of the geometric grid with `M ≥ 2` and `tmin > 0` equals `tmax`. -/
theorem geomGrid_last {tmin tmax : ℝ} {M : ℕ} (htmin : 0 < tmin) (hM : 2 ≤ M) :
    geomGrid tmin tmax M (M - 1) = tmax := by
  have hM1 : 1 ≤ M := by omega
  have hM_sub : (M : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
    linarith
  rw [geomGrid_def, Nat.cast_sub hM1, Nat.cast_one, div_self hM_sub, Real.rpow_one,
    mul_div_cancel₀ tmax htmin.ne']

/-- Every point of the geometric grid is strictly positive when `0 < tmin` and `0 < tmax`. -/
theorem geomGrid_pos {tmin tmax : ℝ} (htmin : 0 < tmin) (htmax : 0 < tmax) (M k : ℕ) :
    0 < geomGrid tmin tmax M k :=
  mul_pos htmin (Real.rpow_pos_of_pos (div_pos htmax htmin) _)

/-- When `0 < tmin < tmax` and `2 ≤ M`, the geometric grid `k ↦ geomGrid tmin tmax M k` is
strictly increasing. -/
theorem geomGrid_strictMono {tmin tmax : ℝ} {M : ℕ} (htmin : 0 < tmin) (hlt : tmin < tmax)
    (hM : 2 ≤ M) :
    StrictMono (geomGrid tmin tmax M) := by
  intro k₁ k₂ hk
  have hM_pos : 0 < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
    linarith
  have hratio : 1 < tmax / tmin := (one_lt_div htmin).mpr hlt
  have hexp : (k₁ : ℝ) / ((M : ℝ) - 1) < (k₂ : ℝ) / ((M : ℝ) - 1) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hk) hM_pos
  rw [geomGrid_def, geomGrid_def]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt hratio hexp) htmin

/-- Standard-deviation geometric grid invariance:
`√(t_k) = √t_min * (√t_max / √t_min) ^ (k / (M - 1))` for `0 < tmin` and `0 < tmax`. -/
theorem sqrt_geomGrid_eq {tmin tmax : ℝ} (htmin : 0 < tmin) (htmax : 0 < tmax) (M k : ℕ) :
    Real.sqrt (geomGrid tmin tmax M k) =
      geomGrid (Real.sqrt tmin) (Real.sqrt tmax) M k := by
  have hdiv : 0 ≤ tmax / tmin := (div_pos htmax htmin).le
  rw [geomGrid_def, geomGrid_def, Real.sqrt_mul htmin.le, ← Real.sqrt_div htmax.le,
    Real.sqrt_eq_rpow ((tmax / tmin) ^ _), Real.sqrt_eq_rpow (tmax / tmin),
    ← Real.rpow_mul hdiv, ← Real.rpow_mul hdiv]
  ring_nf

/-- Uniform logarithmic step size `Δ_u = log(t_max / t_min) / (M - 1)` of the geometric grid. -/
def logGridStep (tmin tmax : ℝ) (M : ℕ) : ℝ :=
  Real.log (tmax / tmin) / ((M : ℝ) - 1)

theorem logGridStep_def (tmin tmax : ℝ) (M : ℕ) :
    logGridStep tmin tmax M = Real.log (tmax / tmin) / ((M : ℝ) - 1) := by rfl

@[simp, grind =]
theorem logGridStep_apply (tmin tmax : ℝ) (M : ℕ) :
    logGridStep tmin tmax M = Real.log (tmax / tmin) / ((M : ℝ) - 1) := by rfl

/-- The logarithmic step size `logGridStep tmin tmax M` is strictly positive when
`0 < tmin < tmax` and `2 ≤ M`. -/
theorem logGridStep_pos {tmin tmax : ℝ} {M : ℕ} (htmin : 0 < tmin) (hlt : tmin < tmax)
    (hM : 2 ≤ M) :
    0 < logGridStep tmin tmax M := by
  have hM_pos : 0 < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
    linarith
  rw [logGridStep_def]
  exact div_pos (Real.log_pos ((one_lt_div htmin).mpr hlt)) hM_pos

/-- Taking `log` maps the geometric grid `geomGrid tmin tmax M k` to an arithmetic progression with
initial point `log tmin` and step size `logGridStep tmin tmax M`. -/
theorem log_geomGrid_eq {tmin tmax : ℝ} (htmin : 0 < tmin) (htmax : 0 < tmax) (M k : ℕ) :
    Real.log (geomGrid tmin tmax M k) =
      Real.log tmin + (k : ℝ) * logGridStep tmin tmax M := by
  have hdiv : 0 < tmax / tmin := div_pos htmax htmin
  rw [geomGrid_def, logGridStep_def,
    Real.log_mul htmin.ne' (Real.rpow_pos_of_pos hdiv _).ne', Real.log_rpow hdiv]
  ring

/-- Log-domain Fisher integrand `ℓ(u) = n - e^u J(Y_{e^u})` obtained under the substitution
`t = e^u` (`dt = e^u du`). -/
def logFisherIntegrand (n : ℕ) (J : ℝ → ℝ) (u : ℝ) : ℝ :=
  (n : ℝ) - Real.exp u * J (Real.exp u)

theorem logFisherIntegrand_def (n : ℕ) (J : ℝ → ℝ) (u : ℝ) :
    logFisherIntegrand n J u = (n : ℝ) - Real.exp u * J (Real.exp u) := by rfl

@[simp, grind =]
theorem logFisherIntegrand_apply (n : ℕ) (J : ℝ → ℝ) (u : ℝ) :
    logFisherIntegrand n J u = (n : ℝ) - Real.exp u * J (Real.exp u) := by rfl

/-- **Log-domain Fisher integral change of variables**: for any noise threshold `T > 0` and any
function `J : ℝ → ℝ`, the substitution `t = e^u` transforms the half-line Fisher integral
`(1/2) ∫_{t > T} (n / t - J(t)) dt` into `(1/2) ∫_{u > log T} (n - e^u J(e^u)) du`. -/
theorem fisherIntegral_eq_logDomainIntegral (n : ℕ) (J : ℝ → ℝ) {T : ℝ} (hT : 0 < T) :
    (1 / 2 : ℝ) * (∫ t in Ioi T, ((n : ℝ) / t - J t)) =
      (1 / 2 : ℝ) * ∫ u in Ioi (Real.log T), logFisherIntegrand n J u := by
  congr 1
  have himg : Real.exp '' Ioi (Real.log T) = Ioi T := by
    ext t
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [← Real.exp_log hT]
      exact Real.exp_lt_exp.mpr hu
    · intro ht
      exact ⟨Real.log t, Real.log_lt_log hT ht, Real.exp_log (hT.trans ht)⟩
  rw [← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt)
      Real.exp_injective.injOn (fun t ↦ (n : ℝ) / t - J t)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [abs_of_pos (Real.exp_pos u), smul_eq_mul, logFisherIntegrand_def, mul_sub,
    mul_div_cancel₀ _ (Real.exp_pos u).ne']

/-- **AWGN log-domain Fisher integral representation**: for every square-integrable Borel
probability measure `μ_X` on `EuclideanSpace ℝ (Fin n)` and every noise threshold `T > 0`,
`I(X; Y_T) = (1/2) ∫_{u > log T} (n - e^u J(Y_{e^u})) du`. -/
theorem awgnMutualInfo_eq_logDomainIntegral {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    (hX : MemLp id 2 μX) {T : ℝ} (hT : 0 < T) :
    awgnMutualInfo μX T =
      (1 / 2 : ℝ) * ∫ u in Ioi (Real.log T), logFisherIntegrand n (awgnFisherInfo μX) u := by
  rw [awgnMutualInfo_eq_fisherIntegral μX hX hT]
  simp_rw [awgnFisherIntegrand_apply]
  exact fisherIntegral_eq_logDomainIntegral n (awgnFisherInfo μX) hT

/-- Uniform log-domain composite trapezoid quadrature rule over grid indices
`k ∈ {k_T, ..., M - 2}` with initial log-grid point `u_0` and step size `Δ_u`. -/
def logTrapezoidSum (ell : ℝ → ℝ) (u0 deltaU : ℝ) (kT M : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k ∈ Finset.Ico kT (M - 1),
    ((ell (u0 + (k : ℝ) * deltaU) + ell (u0 + ((k + 1 : ℕ) : ℝ) * deltaU)) / 2) * deltaU

theorem logTrapezoidSum_def (ell : ℝ → ℝ) (u0 deltaU : ℝ) (kT M : ℕ) :
    logTrapezoidSum ell u0 deltaU kT M =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Ico kT (M - 1),
        ((ell (u0 + (k : ℝ) * deltaU) + ell (u0 + ((k + 1 : ℕ) : ℝ) * deltaU)) / 2) *
          deltaU := by rfl

@[simp, grind =]
theorem logTrapezoidSum_apply (ell : ℝ → ℝ) (u0 deltaU : ℝ) (kT M : ℕ) :
    logTrapezoidSum ell u0 deltaU kT M =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Ico kT (M - 1),
        ((ell (u0 + (k : ℝ) * deltaU) + ell (u0 + ((k + 1 : ℕ) : ℝ) * deltaU)) / 2) *
          deltaU := by rfl

/-- Asymptotic upper-tail mutual information correction `(1/2) * (tr Cov(X) / t_max)` above `t_max`
for an input distribution `μ_X` on `EuclideanSpace ℝ (Fin n)`. -/
def awgnTailCorrection {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (tmax : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((TauCeti.covMatrix μX).trace / tmax)

theorem awgnTailCorrection_def {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (tmax : ℝ) :
    awgnTailCorrection μX tmax = (1 / 2 : ℝ) * ((TauCeti.covMatrix μX).trace / tmax) := by rfl

@[simp, grind =]
theorem awgnTailCorrection_apply {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) (tmax : ℝ) :
    awgnTailCorrection μX tmax = (1 / 2 : ℝ) * ((TauCeti.covMatrix μX).trace / tmax) := by rfl

/-- The trace of `TauCeti.covMatrix μX` is nonnegative for any measure `μX`. -/
theorem trace_covMatrix_nonneg {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n))) :
    0 ≤ (TauCeti.covMatrix μX).trace := by
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Matrix.diag_apply, TauCeti.covMatrix_apply, covariance]
  exact integral_nonneg fun _ ↦ mul_self_nonneg _

/-- The asymptotic tail correction `awgnTailCorrection μX tmax` is nonnegative for `0 ≤ tmax`. -/
theorem awgnTailCorrection_nonneg {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    {tmax : ℝ} (htmax : 0 ≤ tmax) :
    0 ≤ awgnTailCorrection μX tmax :=
  mul_nonneg (by positivity) (div_nonneg (trace_covMatrix_nonneg μX) htmax)

/-- Log-domain trapezoid mutual information estimator combining the uniform log-grid trapezoid rule
with the covariance-trace upper-tail correction `awgnTailCorrection μX tmax`. -/
def logTrapezoidMIEstimator {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    (Jhat : ℝ → ℝ) (tmin tmax : ℝ) (kT M : ℕ) : ℝ :=
  logTrapezoidSum (logFisherIntegrand n Jhat) (Real.log tmin) (logGridStep tmin tmax M) kT M +
    awgnTailCorrection μX tmax

theorem logTrapezoidMIEstimator_def {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    (Jhat : ℝ → ℝ) (tmin tmax : ℝ) (kT M : ℕ) :
    logTrapezoidMIEstimator μX Jhat tmin tmax kT M =
      logTrapezoidSum (logFisherIntegrand n Jhat) (Real.log tmin) (logGridStep tmin tmax M) kT M +
        awgnTailCorrection μX tmax := by rfl

@[simp, grind =]
theorem logTrapezoidMIEstimator_apply {n : ℕ} (μX : Measure (EuclideanSpace ℝ (Fin n)))
    (Jhat : ℝ → ℝ) (tmin tmax : ℝ) (kT M : ℕ) :
    logTrapezoidMIEstimator μX Jhat tmin tmax kT M =
      logTrapezoidSum (logFisherIntegrand n Jhat) (Real.log tmin) (logGridStep tmin tmax M) kT M +
        awgnTailCorrection μX tmax := by rfl

/-- Exact evaluation of the asymptotic upper-tail integral:
for any constant `C : ℝ` and `tmax > 0`,
`(1 / 2) * ∫_{t > tmax} (C / t²) dt = (1 / 2) * (C / tmax)`. -/
theorem half_integral_Ioi_div_sq (C : ℝ) {tmax : ℝ} (htmax : 0 < tmax) :
    (1 / 2 : ℝ) * (∫ t in Ioi tmax, (C / t ^ 2)) = (1 / 2 : ℝ) * (C / tmax) := by
  have h1 : ∫ t in Ioi tmax, (1 / t ^ 2) = 1 / tmax := by
    have hderiv : ∀ t ∈ Ici tmax, HasDerivAt (fun s : ℝ ↦ -(s⁻¹)) (1 / t ^ 2) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le htmax ht
      convert (hasDerivAt_inv ht_pos.ne').neg using 1
      rw [neg_neg, one_div]
    have hnonneg : ∀ t ∈ Ioi tmax, 0 ≤ (1 : ℝ) / t ^ 2 := fun _ _ ↦ by positivity
    have hlim : Tendsto (fun s : ℝ ↦ -(s⁻¹)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim, sub_neg_eq_add, zero_add,
      one_div]
  have hrew : (fun t : ℝ ↦ C / t ^ 2) = fun t ↦ C * (1 / t ^ 2) :=
    funext fun t ↦ by ring
  rw [hrew, integral_const_mul, h1, mul_one_div]

/-- Specializing `half_integral_Ioi_div_sq` to `C = (TauCeti.covMatrix μX).trace` shows that the
asymptotic upper-tail integral `(1/2) ∫_{t > tmax} (tr Cov(X) / t²) dt` equals
`awgnTailCorrection μX tmax`. -/
theorem half_integral_Ioi_trace_covMatrix_div_sq {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) {tmax : ℝ} (htmax : 0 < tmax) :
    (1 / 2 : ℝ) * (∫ t in Ioi tmax, ((TauCeti.covMatrix μX).trace / t ^ 2)) =
      awgnTailCorrection μX tmax :=
  half_integral_Ioi_div_sq (TauCeti.covMatrix μX).trace htmax

/-- **Universal tail upper bound**: for any square-integrable probability measure `μ_X` on
`EuclideanSpace ℝ (Fin n)` and any `tmax > 0`, the upper-tail mutual information is bounded above
by `awgnTailCorrection μX tmax = (1/2) * (tr Cov(X) / tmax)`. -/
theorem awgnMutualInfo_le_awgnTailCorrection {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    (hX : MemLp id 2 μX) {tmax : ℝ} (htmax : 0 < tmax) :
    awgnMutualInfo μX tmax ≤ awgnTailCorrection μX tmax := by
  rw [awgnTailCorrection_apply]
  have h := awgnMutualInfo_le_trace_covMatrix_div μX hX htmax
  linarith [show (TauCeti.covMatrix μX).trace / (2 * tmax) =
    (1 / 2 : ℝ) * ((TauCeti.covMatrix μX).trace / tmax) by ring]

/-- **Universal leading-order high-noise tail asymptotics**: for every square-integrable Borel
probability measure `μ_X` on `EuclideanSpace ℝ (Fin n)`,
`lim_{tmax → ∞} tmax * I(X; Y_{tmax}) = (1 / 2) * tr Cov(X)`. -/
theorem tendsto_mul_awgnMutualInfo_atTop {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    (hX : MemLp id 2 μX) :
    Tendsto (fun tmax ↦ tmax * awgnMutualInfo μX tmax) atTop
      (𝓝 ((1 / 2 : ℝ) * (TauCeti.covMatrix μX).trace)) := by
  set V : ℝ := (TauCeti.covMatrix μX).trace
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlow_ev : ∀ᶠ t in atTop, V - ε < awgnMMSE μX t :=
    (tendsto_order.mp (tendsto_awgnMMSE_atTop μX hX)).1 (V - ε) (by linarith)
  rcases eventually_atTop.mp hlow_ev with ⟨T0, hT0⟩
  refine ⟨max T0 1, fun tmax htmax_ge ↦ ?_⟩
  have htmax_pos : 0 < tmax := lt_of_lt_of_le one_pos ((le_max_right T0 1).trans htmax_ge)
  have htmax_T0 : T0 ≤ tmax := (le_max_left T0 1).trans htmax_ge
  have hupper : tmax * awgnMutualInfo μX tmax ≤ (1 / 2 : ℝ) * V := by
    have hle := awgnMutualInfo_le_awgnTailCorrection μX hX htmax_pos
    rw [awgnTailCorrection_apply] at hle
    calc tmax * awgnMutualInfo μX tmax
        ≤ tmax * ((1 / 2 : ℝ) * (V / tmax)) := mul_le_mul_of_nonneg_left hle htmax_pos.le
      _ = (1 / 2 : ℝ) * V := by field_simp [htmax_pos.ne']
  have hint_mmse : IntegrableOn (fun t ↦ awgnMMSE μX t / t ^ 2) (Ioi tmax) volume := by
    have hderiv : ∀ t ∈ Ici tmax,
        HasDerivAt (fun s ↦ -2 * awgnMutualInfo μX s) (awgnMMSE μX t / t ^ 2) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le htmax_pos ht
      refine ((hasDerivAt_awgnMutualInfo_eq_neg_mmse_div μX hX ht_pos).const_mul (-2)).congr_deriv
        ?_
      field_simp [ht_pos.ne']
    have hnonneg : ∀ t ∈ Ioi tmax, 0 ≤ awgnMMSE μX t / t ^ 2 := fun t _ ↦
      div_nonneg (awgnMMSE_nonneg μX t) (sq_nonneg t)
    have htend : Tendsto (fun s ↦ -2 * awgnMutualInfo μX s) atTop (𝓝 0) := by
      simpa using (tendsto_awgnMutualInfo_atTop μX hX).const_mul (-2)
    exact integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend
  have hint_const : IntegrableOn (fun t : ℝ ↦ (V - ε) / t ^ 2) (Ioi tmax) volume := by
    have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioi tmax) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) htmax_pos
    refine IntegrableOn.congr_fun (hrpow.const_mul (V - ε)) (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_pos : 0 < t := htmax_pos.trans ht
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
      Real.rpow_natCast, div_eq_mul_inv]
  have hmono : ∫ t in Ioi tmax, (V - ε) / t ^ 2 ≤ ∫ t in Ioi tmax, awgnMMSE μX t / t ^ 2 := by
    refine setIntegral_mono_on hint_const hint_mmse measurableSet_Ioi fun t ht ↦ ?_
    exact div_le_div_of_nonneg_right (hT0 t (htmax_T0.trans (le_of_lt ht))).le (sq_nonneg t)
  have hlower : (1 / 2 : ℝ) * (V - ε) ≤ tmax * awgnMutualInfo μX tmax := by
    have hmi_ge : (1 / 2 : ℝ) * ((V - ε) / tmax) ≤ awgnMutualInfo μX tmax := by
      rw [awgnMutualInfo_eq_mmseIntegral μX hX htmax_pos, ← half_integral_Ioi_div_sq (V - ε)
        htmax_pos]
      exact mul_le_mul_of_nonneg_left hmono (by positivity)
    calc (1 / 2 : ℝ) * (V - ε)
        = tmax * ((1 / 2 : ℝ) * ((V - ε) / tmax)) := by field_simp [htmax_pos.ne']
      _ ≤ tmax * awgnMutualInfo μX tmax := mul_le_mul_of_nonneg_left hmi_ge htmax_pos.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Asymptotic exactness of the tail correction**: whenever `0 < tr Cov(X)`, the ratio of the
true upper-tail mutual information to `awgnTailCorrection μX tmax` converges to `1` as
`tmax → ∞`. -/
theorem tendsto_awgnMutualInfo_div_awgnTailCorrection_atTop {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    (hX : MemLp id 2 μX) (hV : 0 < (TauCeti.covMatrix μX).trace) :
    Tendsto (fun tmax ↦ awgnMutualInfo μX tmax / awgnTailCorrection μX tmax) atTop (𝓝 1) := by
  set c : ℝ := (1 / 2 : ℝ) * (TauCeti.covMatrix μX).trace
  have hc : 0 < c := mul_pos (by positivity) hV
  have hdiv : Tendsto (fun tmax ↦ (tmax * awgnMutualInfo μX tmax) / c) atTop (𝓝 (c / c)) :=
    (tendsto_mul_awgnMutualInfo_atTop μX hX).div_const c
  rw [div_self hc.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with tmax htmax
  rw [awgnTailCorrection_apply]
  dsimp only [c]
  field_simp [htmax.ne', hV.ne']

end LogDomainIntegration

/-! ### 2. Nonlinear AWGN Channel Mutual Information Equivalence and Fisher Integral -/

section NonlinearChannelEquivalence

/-- Identification of the canonical isotropic Gaussian law `multivariateGaussian 0 (t • 1)` with
the Lebesgue-density measure `volume.withDensity (ENNReal.ofReal ∘ isotropicGaussianPDF t)` for
`t > 0`. -/
private lemma multivariateGaussian_zero_smul_one_eq_withDensity {n : ℕ} {t : ℝ} (ht : 0 < t) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (t • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      volume.withDensity fun z ↦ ENNReal.ofReal (isotropicGaussianPDF t z) := by
  have hS : (t • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul ht
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
    TauCeti.Probability.multivariateGaussianPDF_def]
  congr 1
  funext z
  congr 1
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, isotropicGaussianPDF_apply ht,
    finrank_euclideanSpace_fin, Fintype.card_fin]
  dsimp only
  rw [sub_zero]
  have hdet : (t • (1 : Matrix (Fin n) (Fin n) ℝ)).det = t ^ n := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hinv : (t • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = t⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, mul_one]
  have hlin : (t • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin z = t⁻¹ • z := by
    rw [hinv, map_smul, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
    rfl
  have hquad : -⟪z, (t • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin z⟫ / 2 =
      -‖z‖ ^ 2 / (2 * t) := by
    rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [ht.ne']
  have hnorm_const :
      (2 * π) ^ (-(n : ℝ) / 2) * (t ^ n : ℝ) ^ (-(1 : ℝ) / 2) =
        (2 * π * t) ^ (-(n : ℝ) / 2) := by
    rw [← Real.rpow_natCast t n, ← Real.rpow_mul ht.le,
      show (n : ℝ) * (-(1 : ℝ) / 2) = -(n : ℝ) / 2 by ring,
      ← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * π) ht.le]
  rw [hdet, hquad, hnorm_const]

/-- One-sided data-processing inequality for random-variable mutual information:
for any measurable deterministic mapping `f : α → β`, `I(f(X); Y) ≤ I(X; Y)`. -/
theorem mutualInfoRV_comp_left_le {α β γ Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → γ} {f : α → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hf : Measurable f) :
    mutualInfoRV (f ∘ X) Y P ≤ mutualInfoRV X Y P := by
  simpa using mutualInfoRV_comp_le hX hY hf measurable_id

/-- Pushforward formula for the AWGN channel marginal density under `W = f(X) ∼ μ_X.map f`:
`awgnMarginalPDF (μ_X.map f) t y = ∫ x, M_t(y - f(x)) ∂μ_X`. -/
theorem awgnMarginalPDF_map {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μX : Measure α) {f : α → EuclideanSpace ℝ (Fin n)} (hf : AEMeasurable f μX)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    awgnMarginalPDF (μX.map f) t y = ∫ x, isotropicGaussianPDF t (y - f x) ∂μX := by
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ isotropicGaussianPDF t (y - w)) :=
    (contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.comp (continuous_const.sub continuous_id)
  rw [awgnMarginalPDF_apply, integral_map hf hcont.aestronglyMeasurable]

/-- Measurable shear equivalence `(x, z) ↦ (x, f x + z)` on `α × EuclideanSpace ℝ (Fin n)` for a
measurable map `f : α → EuclideanSpace ℝ (Fin n)`. -/
private def nonlinearShearEquiv {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f : α → EuclideanSpace ℝ (Fin n)} (hf : Measurable f) :
    α × EuclideanSpace ℝ (Fin n) ≃ᵐ α × EuclideanSpace ℝ (Fin n) where
  toFun p := (p.1, f p.1 + p.2)
  invFun p := (p.1, p.2 - f p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (hf.comp measurable_fst))

private lemma prod_withDensity_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    {h : β → ℝ≥0∞} (hh : Measurable h) [SigmaFinite (ν.withDensity h)] :
    μ.prod (ν.withDensity h) = (μ.prod ν).withDensity (h ∘ Prod.snd) := by
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [withDensity_apply _ (hs.prod ht), ← Measure.prod_restrict s t,
    lintegral_prod (h ∘ Prod.snd) (hh.comp measurable_snd).aemeasurable]
  simp_rw [Function.comp_apply, lintegral_const, Measure.restrict_apply_univ,
    ← withDensity_apply _ ht]
  rw [mul_comm]

private lemma map_nonlinearShearEquiv_prod_volume {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μX : Measure α) [SigmaFinite μX]
    {f : α → EuclideanSpace ℝ (Fin n)} (hf : Measurable f) :
    (μX.prod (volume : Measure (EuclideanSpace ℝ (Fin n)))).map (nonlinearShearEquiv hf) =
      μX.prod volume := by
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  have he := (nonlinearShearEquiv hf).measurable
  rw [Measure.map_apply he (hs.prod ht), Measure.prod_apply (he (hs.prod ht))]
  have hslice (x : α) :
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (Prod.mk x ⁻¹' ((nonlinearShearEquiv hf) ⁻¹' (s ×ˢ t))) =
        s.indicator (fun _ ↦ volume t) x := by
    by_cases hx : x ∈ s
    · have hpre : Prod.mk x ⁻¹' ((nonlinearShearEquiv hf) ⁻¹' (s ×ˢ t)) =
          (fun z : EuclideanSpace ℝ (Fin n) ↦ f x + z) ⁻¹' t := by
        ext z
        simp [nonlinearShearEquiv, hx]
      rw [hpre, Set.indicator_of_mem hx, ← Measure.map_apply (measurable_const_add (f x)) ht,
        map_add_left_eq_self]
    · have hpre : Prod.mk x ⁻¹' ((nonlinearShearEquiv hf) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext z
        simp [nonlinearShearEquiv, hx]
      rw [hpre, Set.indicator_of_notMem hx, measure_empty]
  simp_rw [hslice, lintegral_indicator hs, setLIntegral_const, mul_comm]

private lemma fst_map_prodMk {α β Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]
    (P : Measure Ω) {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) :
    (P.map fun ω ↦ (X ω, Y ω)).fst = P.map X := by
  rw [Measure.fst, Measure.map_map measurable_fst (hX.prodMk hY)]
  rfl

private lemma snd_map_prodMk {α β Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]
    (P : Measure Ω) {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) :
    (P.map fun ω ↦ (X ω, Y ω)).snd = P.map Y := by
  rw [Measure.snd, Measure.map_map measurable_snd (hX.prodMk hY)]
  rfl

/-- Joint law of `(X, f(X) + Z_t)` when `X ⟂ᵢ[P] Z_t` and `Z_t` has Lebesgue density
`isotropicGaussianPDF t`: the joint distribution has density `(x, y) ↦ M_t(y - f(x))` with respect
to `(P.map X).prod volume`. -/
theorem map_prod_nonlinear_awgn_eq_withDensity {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Zt : Ω → EuclideanSpace ℝ (Fin n)}
    {f : α → EuclideanSpace ℝ (Fin n)}
    (hX : Measurable X) (hZ : Measurable Zt) (hf : Measurable f)
    (hindep : X ⟂ᵢ[P] Zt) {t : ℝ}
    (hZ_law : P.map Zt = volume.withDensity fun z ↦ ENNReal.ofReal (isotropicGaussianPDF t z)) :
    P.map (fun ω ↦ (X ω, f (X ω) + Zt ω)) =
      ((P.map X).prod volume).withDensity
        (fun p : α × EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (isotropicGaussianPDF t (p.2 - f p.1))) := by
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by simp [Measure.map_apply hX MeasurableSet.univ]⟩
  have : SigmaFinite (volume.withDensity fun z : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (isotropicGaussianPDF t z)) :=
    SigmaFinite.withDensity_ofReal _
  have hcomp : (fun ω ↦ (X ω, f (X ω) + Zt ω)) =
      (nonlinearShearEquiv hf) ∘ (fun ω ↦ (X ω, Zt ω)) := by rfl
  have hprod : P.map (fun ω ↦ (X ω, Zt ω)) = (P.map X).prod (P.map Zt) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable).mp hindep
  have hmeas_g : Measurable fun z : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (isotropicGaussianPDF t z) :=
    (contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.measurable.ennreal_ofReal
  rw [hcomp, ← Measure.map_map (nonlinearShearEquiv hf).measurable (hX.prodMk hZ), hprod,
    hZ_law, prod_withDensity_snd (P.map X) volume hmeas_g,
    MeasurableEquiv.map_withDensity (nonlinearShearEquiv hf),
    map_nonlinearShearEquiv_prod_volume (P.map X) hf]
  rfl

/-- Marginal law of the nonlinear AWGN channel output `Y_t = f(X) + Z_t`:
`P.map (fun ω ↦ f (X ω) + Zt ω)` has Lebesgue density `awgnMarginalPDF (P.map (f ∘ X)) t`. -/
theorem map_nonlinear_awgn_eq_withDensity {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Zt : Ω → EuclideanSpace ℝ (Fin n)}
    {f : α → EuclideanSpace ℝ (Fin n)}
    (hX : Measurable X) (hZ : Measurable Zt) (hf : Measurable f)
    (hindep : X ⟂ᵢ[P] Zt) {t : ℝ}
    (hZ_law : P.map Zt = volume.withDensity fun z ↦ ENNReal.ofReal (isotropicGaussianPDF t z)) :
    P.map (fun ω ↦ f (X ω) + Zt ω) =
      volume.withDensity
        (fun y ↦ ENNReal.ofReal (awgnMarginalPDF (P.map (f ∘ X)) t y)) := by
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by simp [Measure.map_apply hX MeasurableSet.univ]⟩
  have hsnd : P.map (fun ω ↦ f (X ω) + Zt ω) =
      (P.map (fun ω ↦ (X ω, f (X ω) + Zt ω))).snd :=
    (snd_map_prodMk P hX ((hf.comp hX).add hZ)).symm
  have hmeas_k : Measurable fun p : α × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (isotropicGaussianPDF t (p.2 - f p.1)) :=
    ((contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.measurable.comp
      (measurable_snd.sub (hf.comp measurable_fst))).ennreal_ofReal
  rw [hsnd, map_prod_nonlinear_awgn_eq_withDensity hX hZ hf hindep hZ_law]
  ext s hs
  have hpre_snd : Prod.snd ⁻¹' s = (Set.univ : Set α) ×ˢ s := by
    ext ⟨x, y⟩; simp
  rw [Measure.snd_apply hs, withDensity_apply _ (measurable_snd hs),
    withDensity_apply _ hs, hpre_snd,
    ← Measure.prod_restrict Set.univ s, Measure.restrict_univ,
    lintegral_prod_symm _ hmeas_k.aemeasurable]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  rw [← Measure.map_map hf hX, awgnMarginalPDF_map (P.map X) hf.aemeasurable t y]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((integrable_isotropicGaussianPDF_sub ((P.map X).map f) t y).comp_measurable hf)
    (ae_of_all _ fun x ↦ isotropicGaussianPDF_nonneg t (y - f x))).symm

/-- **Nonlinear channel mutual information equivalence (density form)**:
for any measurable deterministic front-end `f : α → EuclideanSpace ℝ (Fin n)`, input random
variable `X : Ω → α`, and independent Gaussian noise `Z_t : Ω → EuclideanSpace ℝ (Fin n)` with
density `isotropicGaussianPDF t` (`t > 0`),
`I(X; f(X) + Z_t) = I(f(X); f(X) + Z_t)`. -/
theorem mutualInfoRV_nonlinear_awgn_eq_of_withDensity {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Zt : Ω → EuclideanSpace ℝ (Fin n)}
    {f : α → EuclideanSpace ℝ (Fin n)}
    (hX : Measurable X) (hZ : Measurable Zt) (hf : Measurable f)
    (hindep : X ⟂ᵢ[P] Zt) {t : ℝ} (ht : 0 < t)
    (hZ_law : P.map Zt = volume.withDensity fun z ↦ ENNReal.ofReal (isotropicGaussianPDF t z)) :
    mutualInfoRV X (fun ω ↦ f (X ω) + Zt ω) P =
      mutualInfoRV (f ∘ X) (fun ω ↦ f (X ω) + Zt ω) P := by
  let E := EuclideanSpace ℝ (Fin n)
  let Y : Ω → E := fun ω ↦ f (X ω) + Zt ω
  have hW : Measurable (f ∘ X) := hf.comp hX
  have hY : Measurable Y := hW.add hZ
  let μX : Measure α := P.map X
  let μW : Measure E := P.map (f ∘ X)
  let μY : Measure E := P.map Y
  have : IsProbabilityMeasure μX := ⟨by simp [μX, Measure.map_apply hX MeasurableSet.univ]⟩
  have : IsProbabilityMeasure μW := ⟨by simp [μW, Measure.map_apply hW MeasurableSet.univ]⟩
  have : IsProbabilityMeasure μY := ⟨by simp [μY, Measure.map_apply hY MeasurableSet.univ]⟩
  have : SigmaFinite (volume.withDensity fun y : E ↦
      ENNReal.ofReal (awgnMarginalPDF μW t y)) :=
    SigmaFinite.withDensity_ofReal _
  have hμW_eq : μX.map f = μW := Measure.map_map hf hX
  have hμY_eq : μY = volume.withDensity (fun y ↦ ENNReal.ofReal (awgnMarginalPDF μW t y)) :=
    map_nonlinear_awgn_eq_withDensity hX hZ hf hindep hZ_law
  have hcont_m : Continuous (awgnMarginalPDF μW t) := continuous_awgnMarginalPDF μW t
  let g : E × E → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (isotropicGaussianPDF t (q.2 - q.1) / awgnMarginalPDF μW t q.2)
  have hcont_g : Continuous fun q : E × E ↦
      isotropicGaussianPDF t (q.2 - q.1) / awgnMarginalPDF μW t q.2 :=
    ((contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.comp
      (continuous_snd.sub continuous_fst)).div
      (hcont_m.comp continuous_snd) fun q ↦ (awgnMarginalPDF_pos μW ht q.2).ne'
  have hmeas_g : Measurable g := hcont_g.measurable.ennreal_ofReal
  have hρXY : P.map (fun ω ↦ (X ω, Y ω)) = (μX.prod μY).withDensity (g ∘ Prod.map f id) := by
    rw [map_prod_nonlinear_awgn_eq_withDensity hX hZ hf hindep hZ_law, hμY_eq,
      prod_withDensity_snd μX volume hcont_m.measurable.ennreal_ofReal,
      ← withDensity_mul (μX.prod volume)
        (hcont_m.measurable.ennreal_ofReal.comp measurable_snd)
        (hmeas_g.comp (hf.prodMap measurable_id))]
    refine withDensity_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only [g, Pi.mul_apply, Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
    rw [← ENNReal.ofReal_mul (awgnMarginalPDF_nonneg μW t p.2),
      mul_div_cancel₀ _ (awgnMarginalPDF_pos μW ht p.2).ne']
  have hindep_W : (f ∘ X) ⟂ᵢ[P] Zt := hindep.comp hf measurable_id
  have hρWY : P.map (fun ω ↦ ((f ∘ X) ω, Y ω)) = (μW.prod μY).withDensity g := by
    have h1 := map_prod_nonlinear_awgn_eq_withDensity (f := id) hW hZ measurable_id hindep_W hZ_law
    dsimp only [id_eq] at h1
    have hfun_eq : (fun ω ↦ ((f ∘ X) ω, Y ω)) = fun ω ↦ ((f ∘ X) ω, (f ∘ X) ω + Zt ω) := by rfl
    rw [hfun_eq, h1, hμY_eq, prod_withDensity_snd μW volume hcont_m.measurable.ennreal_ofReal,
      ← withDensity_mul (μW.prod volume)
        (hcont_m.measurable.ennreal_ofReal.comp measurable_snd) hmeas_g]
    refine withDensity_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only [g, Pi.mul_apply, Function.comp_apply]
    rw [← ENNReal.ofReal_mul (awgnMarginalPDF_nonneg μW t q.2),
      mul_div_cancel₀ _ (awgnMarginalPDF_pos μW ht q.2).ne']
  have hmap_prod : (μX.prod μY).map (Prod.map f id) = μW.prod μY := by
    rw [← Measure.map_prod_map μX μY hf measurable_id, hμW_eq, Measure.map_id]
  have hfit : (μX.prod μY).fitLaw (Prod.map f id) (P.map (fun ω ↦ ((f ∘ X) ω, Y ω))) =
      P.map (fun ω ↦ (X ω, Y ω)) := by
    have : SigmaFinite ((μX.prod μY).map (Prod.map f id)) := by
      rw [hmap_prod]; infer_instance
    have hmeas_g_ae : AEMeasurable g ((μX.prod μY).map (Prod.map f id)) := hmeas_g.aemeasurable
    have hfit1 := (μX.prod μY).fitLaw_withDensity (hf.prodMap measurable_id) hmeas_g_ae
    rw [hmap_prod] at hfit1
    rw [hρWY, hfit1, hρXY]
    rfl
  have hac : P.map (fun ω ↦ ((f ∘ X) ω, Y ω)) ≪ (μX.prod μY).map (Prod.map f id) := by
    rw [hρWY, hmap_prod]
    exact withDensity_absolutelyContinuous _ _
  rw [mutualInfoRV_def, mutualInfoRV_def, mutualInfo_def, mutualInfo_def,
    fst_map_prodMk P hX hY, snd_map_prodMk P hX hY,
    fst_map_prodMk P hW hY, snd_map_prodMk P hW hY]
  change klDiv (P.map fun ω ↦ (X ω, Y ω)) (μX.prod μY) =
    klDiv (P.map fun ω ↦ ((f ∘ X) ω, Y ω)) (μW.prod μY)
  rw [← hfit, TauCeti.klDiv_fitLaw (hf.prodMap measurable_id) hac, hmap_prod]

/-- **Nonlinear channel mutual information equivalence**:
for any measurable deterministic front-end `f : α → EuclideanSpace ℝ (Fin n)`, input random
variable `X : Ω → α`, and independent multivariate Gaussian noise
`Z_t ∼ N(0, t I_n)` (`t > 0`),
`I(X; f(X) + Z_t) = I(f(X); f(X) + Z_t)`. -/
theorem mutualInfoRV_nonlinear_awgn_eq {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Zt : Ω → EuclideanSpace ℝ (Fin n)}
    {f : α → EuclideanSpace ℝ (Fin n)}
    (hX : Measurable X) (hZ : Measurable Zt) (hf : Measurable f)
    (hindep : X ⟂ᵢ[P] Zt) {t : ℝ} (ht : 0 < t)
    (hZ_law : P.map Zt =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (t • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    mutualInfoRV X (fun ω ↦ f (X ω) + Zt ω) P =
      mutualInfoRV (f ∘ X) (fun ω ↦ f (X ω) + Zt ω) P :=
  mutualInfoRV_nonlinear_awgn_eq_of_withDensity hX hZ hf hindep ht
    (hZ_law.trans (multivariateGaussian_zero_smul_one_eq_withDensity ht))

/-- **End-to-end nonlinear channel Fisher integral representation**: for any measurable front-end
`f : α → EuclideanSpace ℝ (Fin n)` with `f ∘ X ∈ L²(P)` and independent multivariate Gaussian
noise `Z_T ∼ N(0, T I_n)` (`T > 0`),
`I(X; f(X) + Z_T) = (1/2) ∫_{t > T} (n / t - J(Y_t)) dt` where `Y_t` has input law `P.map (f ∘ X)`.
-/
theorem mutualInfoRV_nonlinear_awgn_toReal_eq_fisherIntegral {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {ZT : Ω → EuclideanSpace ℝ (Fin n)}
    {f : α → EuclideanSpace ℝ (Fin n)}
    (hX : Measurable X) (hZ : Measurable ZT) (hf : Measurable f)
    (hindep : X ⟂ᵢ[P] ZT) (hfX2 : MemLp (f ∘ X) 2 P) {T : ℝ} (hT : 0 < T)
    (hZ_law : P.map ZT =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (T • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    (mutualInfoRV X (fun ω ↦ f (X ω) + ZT ω) P).toReal =
      (1 / 2 : ℝ) * ∫ t in Ioi T, awgnFisherIntegrand (P.map (f ∘ X)) t := by
  rw [mutualInfoRV_nonlinear_awgn_eq hX hZ hf hindep hT hZ_law]
  exact mutualInfoRV_awgn_toReal_eq_fisherIntegral (hf.comp hX) hZ
    (hindep.comp hf measurable_id) hfX2 hT
    (hZ_law.trans (multivariateGaussian_zero_smul_one_eq_withDensity hT))

/-- **End-to-end nonlinear channel log-domain Fisher integral representation**: for any measurable
front-end `f : α → EuclideanSpace ℝ (Fin n)` with `f ∘ X ∈ L²(P)` and independent multivariate
Gaussian noise `Z_T ∼ N(0, T I_n)` (`T > 0`),
`I(X; f(X) + Z_T) = (1/2) ∫_{u > log T} (n - e^u J(Y_{e^u})) du`. -/
theorem mutualInfoRV_nonlinear_awgn_toReal_eq_logDomainIntegral {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {ZT : Ω → EuclideanSpace ℝ (Fin n)}
    {f : α → EuclideanSpace ℝ (Fin n)}
    (hX : Measurable X) (hZ : Measurable ZT) (hf : Measurable f)
    (hindep : X ⟂ᵢ[P] ZT) (hfX2 : MemLp (f ∘ X) 2 P) {T : ℝ} (hT : 0 < T)
    (hZ_law : P.map ZT =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (T • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    (mutualInfoRV X (fun ω ↦ f (X ω) + ZT ω) P).toReal =
      (1 / 2 : ℝ) * ∫ u in Ioi (Real.log T),
        logFisherIntegrand n (awgnFisherInfo (P.map (f ∘ X))) u := by
  rw [mutualInfoRV_nonlinear_awgn_toReal_eq_fisherIntegral hX hZ hf hindep hfX2 hT hZ_law]
  simp_rw [awgnFisherIntegrand_apply]
  exact fisherIntegral_eq_logDomainIntegral n (awgnFisherInfo (P.map (f ∘ X))) hT

end NonlinearChannelEquivalence

/-! ### 3. BPSK Discrete Prior, Composite `tanh(A X)` Channel, and KDE-LOO Baseline Estimator -/

section BenchmarksAndKDELOO

/-- BPSK constellation point `(±√P) ∈ EuclideanSpace ℝ (Fin 1)` indexed by `b : Bool`
(`true ↦ +√P`, `false ↦ -√P`). -/
def bpskVec (P : ℝ) (b : Bool) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (if b then Real.sqrt P else -Real.sqrt P)

theorem bpskVec_def (P : ℝ) (b : Bool) :
    bpskVec P b = EuclideanSpace.single 0 (if b then Real.sqrt P else -Real.sqrt P) := by rfl

@[simp, grind =]
theorem bpskVec_apply (P : ℝ) (b : Bool) (i : Fin 1) :
    bpskVec P b i = if b then Real.sqrt P else -Real.sqrt P := by
  rw [bpskVec_def, Subsingleton.elim i 0]
  simp

/-- The squared Euclidean norm of either BPSK constellation point `bpskVec P b` equals `P` when
`0 ≤ P`. -/
theorem norm_bpskVec_sq {P : ℝ} (hP : 0 ≤ P) (b : Bool) :
    ‖bpskVec P b‖ ^ 2 = P := by
  rw [bpskVec_def, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
  cases b <;> simp [Real.sq_sqrt hP]

/-- Equal-probability BPSK discrete input measure
`(1/2) δ_{+√P} + (1/2) δ_{-√P}` on `EuclideanSpace ℝ (Fin 1)`. -/
def bpskMeasure (P : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (bpskVec P true) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (bpskVec P false)

theorem bpskMeasure_def (P : ℝ) :
    bpskMeasure P =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (bpskVec P true) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (bpskVec P false) := by rfl

/-- For any `P : ℝ`, `bpskMeasure P` is a Borel probability measure on
`EuclideanSpace ℝ (Fin 1)`. -/
instance isProbabilityMeasure_bpskMeasure (P : ℝ) :
    IsProbabilityMeasure (bpskMeasure P) where
  measure_univ := by
    rw [bpskMeasure_def]
    simp [ENNReal.inv_two_add_inv_two]

/-- The BPSK discrete prior `bpskMeasure P` has finite second moment (`MemLp id 2`). -/
theorem memLp_id_bpskMeasure (P : ℝ) :
    MemLp id 2 (bpskMeasure P) := by
  refine MemLp.of_bound aestronglyMeasurable_id (Real.sqrt P) ?_
  have hnorm (b : Bool) : ‖bpskVec P b‖ ≤ Real.sqrt P := by
    rw [bpskVec_def, PiLp.norm_single, Real.norm_eq_abs]
    cases b <;> simp [abs_of_nonneg (Real.sqrt_nonneg P)]
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | ‖x‖ ≤ Real.sqrt P}ᶜ :=
    (measurableSet_le continuous_norm.measurable measurable_const).compl
  rw [Filter.Eventually, mem_ae_iff, bpskMeasure_def]
  change ((1 / 2 : ℝ≥0∞) • Measure.dirac (bpskVec P true) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (bpskVec P false))
      {x : EuclideanSpace ℝ (Fin 1) | ‖x‖ ≤ Real.sqrt P}ᶜ = 0
  rw [add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas]
  simp [hnorm true, hnorm false]

/-- Bochner integral of any function `g : EuclideanSpace ℝ (Fin 1) → F` against `bpskMeasure P`. -/
theorem integral_bpskMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (P : ℝ) (g : EuclideanSpace ℝ (Fin 1) → F) :
    ∫ x, g x ∂(bpskMeasure P) = (1 / 2 : ℝ) • (g (bpskVec P true) + g (bpskVec P false)) := by
  have hhalf_lt : (1 / 2 : ℝ≥0∞) < ∞ := ENNReal.div_lt_top ENNReal.one_ne_top (by norm_num)
  have hint (b : Bool) :
      Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (bpskVec P b)) :=
    (integrable_dirac (a := bpskVec P b) (by simp)).smul_measure hhalf_lt.ne
  have htoReal : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  rw [bpskMeasure_def, integral_add_measure (hint true) (hint false),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    htoReal, smul_add]

/-- The BPSK input distribution `bpskMeasure P` has zero mean. -/
theorem integral_id_bpskMeasure (P : ℝ) :
    ∫ x, x ∂(bpskMeasure P) = 0 := by
  rw [integral_bpskMeasure]
  have hsum : bpskVec P true + bpskVec P false = 0 := by
    ext i
    simp
  rw [hsum, smul_zero]

/-- The BPSK input distribution `bpskMeasure P` has second moment `P` for `0 ≤ P`. -/
theorem integral_norm_sq_bpskMeasure {P : ℝ} (hP : 0 ≤ P) :
    ∫ x, ‖x‖ ^ 2 ∂(bpskMeasure P) = P := by
  rw [integral_bpskMeasure, norm_bpskVec_sq hP true, norm_bpskVec_sq hP false, smul_eq_mul]
  ring

/-- The AWGN channel output marginal density under `bpskMeasure P` is the equal-weight two-component
Gaussian mixture `(1/2) (M_t(y - √P e_0) + M_t(y + √P e_0))`. -/
theorem awgnMarginalPDF_bpskMeasure (P t : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    awgnMarginalPDF (bpskMeasure P) t y =
      (1 / 2 : ℝ) *
        (isotropicGaussianPDF t (y - bpskVec P true) +
          isotropicGaussianPDF t (y - bpskVec P false)) := by
  rw [awgnMarginalPDF_apply, integral_bpskMeasure, smul_eq_mul]

/-- Closed-form BPSK posterior mean estimator: for `t > 0`,
`E[X | Y_t = y] = √P * tanh(√P * y_0 / t) • e_0`. -/
theorem awgnPosteriorMean_bpskMeasure (P : ℝ) {t : ℝ} (ht : 0 < t)
    (y : EuclideanSpace ℝ (Fin 1)) :
    awgnPosteriorMean (bpskMeasure P) t y =
      EuclideanSpace.single 0 (Real.sqrt P * Real.tanh (Real.sqrt P * y 0 / t)) := by
  set a : ℝ := Real.sqrt P
  set u : ℝ := a * y 0 / t
  set C : ℝ := (2 * π * t) ^ (-(1 : ℝ) / 2) * Real.exp (-(y 0 ^ 2 + a ^ 2) / (2 * t))
  have hC_pos : 0 < C := by positivity
  have hplus : isotropicGaussianPDF t (y - bpskVec P true) = C * Real.exp u := by
    rw [isotropicGaussianPDF_apply ht, finrank_euclideanSpace_fin, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_one, PiLp.sub_apply, bpskVec_apply, ↓reduceIte, Real.norm_eq_abs,
      sq_abs, Nat.cast_one]
    rw [show C * Real.exp u = (2 * π * t) ^ (-(1 : ℝ) / 2) *
        (Real.exp (-(y 0 ^ 2 + a ^ 2) / (2 * t)) * Real.exp u) by dsimp only [C]; ring,
      ← Real.exp_add]
    congr 2
    dsimp only [u, a]
    field_simp [ht.ne']
    ring
  have hminus : isotropicGaussianPDF t (y - bpskVec P false) = C * Real.exp (-u) := by
    rw [isotropicGaussianPDF_apply ht, finrank_euclideanSpace_fin, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_one, PiLp.sub_apply, bpskVec_apply, Bool.false_eq_true, ↓reduceIte,
      sub_neg_eq_add, Real.norm_eq_abs, sq_abs, Nat.cast_one]
    rw [show C * Real.exp (-u) = (2 * π * t) ^ (-(1 : ℝ) / 2) *
        (Real.exp (-(y 0 ^ 2 + a ^ 2) / (2 * t)) * Real.exp (-u)) by dsimp only [C]; ring,
      ← Real.exp_add]
    congr 2
    dsimp only [u, a]
    field_simp [ht.ne']
    ring
  have hmarg : awgnMarginalPDF (bpskMeasure P) t y = C * Real.cosh u := by
    rw [awgnMarginalPDF_bpskMeasure, hplus, hminus, Real.cosh_eq]
    ring
  rw [awgnPosteriorMean_apply, integral_bpskMeasure, hmarg, hplus, hminus]
  ext i
  rw [Subsingleton.elim i 0]
  simp only [PiLp.smul_apply, PiLp.add_apply, bpskVec_apply, ↓reduceIte, Bool.false_eq_true,
    smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  have hcosh : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  dsimp only [a]
  field_simp [hC_pos.ne', hcosh]
  ring

/-- Closed-form BPSK AWGN score vector: for `t > 0`,
`s_{Y_t}(y) = ((√P * tanh(√P * y_0 / t) - y_0) / t) • e_0`. -/
theorem awgnScoreVec_bpskMeasure (P : ℝ) {t : ℝ} (ht : 0 < t)
    (y : EuclideanSpace ℝ (Fin 1)) :
    awgnScoreVec (bpskMeasure P) t y =
      EuclideanSpace.single 0
        ((Real.sqrt P * Real.tanh (Real.sqrt P * y 0 / t) - y 0) / t) := by
  rw [awgnScoreVec_eq (bpskMeasure P) ht y, awgnPosteriorMean_bpskMeasure P ht y]
  ext i
  rw [Subsingleton.elim i 0]
  simp [div_eq_inv_mul]

/-- Composite nonlinear front-end `x ↦ tanh(A x)` on `EuclideanSpace ℝ (Fin n)` applying a linear
mixing matrix `A : Matrix (Fin n) (Fin n) ℝ` followed by elementwise hyperbolic tangent. -/
def tanhLinearFrontEnd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ Real.tanh (A.toEuclideanLin x i))

theorem tanhLinearFrontEnd_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    tanhLinearFrontEnd A x =
      WithLp.toLp 2 (fun i : Fin n ↦ Real.tanh (A.toEuclideanLin x i)) := by rfl

@[simp, grind =]
theorem tanhLinearFrontEnd_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    tanhLinearFrontEnd A x i = Real.tanh (A.toEuclideanLin x i) := by rfl

/-- The composite nonlinear front-end `tanhLinearFrontEnd A` is continuous. -/
@[continuity, fun_prop]
theorem continuous_tanhLinearFrontEnd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (tanhLinearFrontEnd A) := by
  rw [show tanhLinearFrontEnd A =
      fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ Real.tanh (A.toEuclideanLin x i)) from
    funext (tanhLinearFrontEnd_def A)]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact Real.continuous_tanh.comp
    ((PiLp.continuous_apply 2 _ i).comp A.toEuclideanLin.toContinuousLinearMap.continuous)

/-- The composite nonlinear front-end `tanhLinearFrontEnd A` is Borel-measurable. -/
@[fun_prop]
theorem measurable_tanhLinearFrontEnd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (tanhLinearFrontEnd A) :=
  (continuous_tanhLinearFrontEnd A).measurable

/-- Uniform Euclidean norm bound `‖tanh(A x)‖² ≤ n` on `EuclideanSpace ℝ (Fin n)`. -/
theorem norm_tanhLinearFrontEnd_sq_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖tanhLinearFrontEnd A x‖ ^ 2 ≤ (n : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin n, ‖tanhLinearFrontEnd A x i‖ ^ 2
      ≤ ∑ _i : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [tanhLinearFrontEnd_apply, Real.norm_eq_abs, sq_abs]
        have h := Real.one_sub_tanh_sq (A.toEuclideanLin x i)
        have hpos : 0 ≤ 1 / Real.cosh (A.toEuclideanLin x i) ^ 2 := by positivity
        linarith
    _ = (n : ℝ) := by simp

/-- Because `tanhLinearFrontEnd A` is continuous and uniformly bounded by `√n`, it belongs to
`L²(μ_X)` under every finite Borel measure `μ_X`. -/
theorem memLp_tanhLinearFrontEnd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μX] :
    MemLp (tanhLinearFrontEnd A) 2 μX := by
  refine MemLp.of_bound (continuous_tanhLinearFrontEnd A).aestronglyMeasurable
    (Real.sqrt n) (ae_of_all _ fun x ↦ ?_)
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (norm_tanhLinearFrontEnd_sq_le A x)

/-- Mutual information equivalence specialized to the composite nonlinear AWGN channel
`Y_t = tanh(A X) + Z_t` with `Z_t ∼ N(0, t I_n)`:
`I(X; tanh(A X) + Z_t) = I(tanh(A X); tanh(A X) + Z_t)`. -/
theorem mutualInfoRV_tanhLinearFrontEnd_awgn_eq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Zt : Ω → EuclideanSpace ℝ (Fin n)} (A : Matrix (Fin n) (Fin n) ℝ)
    (hX : Measurable X) (hZ : Measurable Zt) (hindep : X ⟂ᵢ[P] Zt)
    {t : ℝ} (ht : 0 < t)
    (hZ_law : P.map Zt =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (t • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    mutualInfoRV X (fun ω ↦ tanhLinearFrontEnd A (X ω) + Zt ω) P =
      mutualInfoRV (tanhLinearFrontEnd A ∘ X) (fun ω ↦ tanhLinearFrontEnd A (X ω) + Zt ω) P :=
  mutualInfoRV_nonlinear_awgn_eq hX hZ (measurable_tanhLinearFrontEnd A) hindep ht hZ_law

/-- Concrete ground-witness instantiation of Proposition 4 (`mutualInfoRV_nonlinear_awgn_eq`) for
the BPSK input law `bpskMeasure 1`, the composite nonlinearity `tanhLinearFrontEnd 1`, and
unit-variance isotropic Gaussian noise `Z_1 ∼ N(0, I_1)`. -/
theorem mutualInfoRV_nonlinear_awgn_eq_bpsk_tanh_witness :
    mutualInfoRV (Prod.fst : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → _)
        (fun p ↦ tanhLinearFrontEnd (1 : Matrix (Fin 1) (Fin 1) ℝ) p.1 + p.2)
        ((bpskMeasure 1).prod
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
            ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))) =
      mutualInfoRV
        (tanhLinearFrontEnd (1 : Matrix (Fin 1) (Fin 1) ℝ) ∘
          (Prod.fst : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → _))
        (fun p ↦ tanhLinearFrontEnd (1 : Matrix (Fin 1) (Fin 1) ℝ) p.1 + p.2)
        ((bpskMeasure 1).prod
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
            ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))) := by
  set μX : Measure (EuclideanSpace ℝ (Fin 1)) := bpskMeasure 1
  set ν : Measure (EuclideanSpace ℝ (Fin 1)) :=
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
      ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
  have hfst : (μX.prod ν).map Prod.fst = μX := by
    simp [Measure.map_fst_prod]
  have hsnd : (μX.prod ν).map Prod.snd = ν := by
    simp [Measure.map_snd_prod]
  have hindep : IndepFun
      (Prod.fst : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → _)
      Prod.snd (μX.prod ν) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hfst, hsnd]
    exact Measure.map_id
  exact mutualInfoRV_nonlinear_awgn_eq
    (X := (Prod.fst : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → _))
    (Zt := Prod.snd)
    measurable_fst measurable_snd (measurable_tanhLinearFrontEnd 1) hindep
    (one_pos : (0 : ℝ) < 1) hsnd

/-- **Full Fisher integral representation for the composite `tanh(A X)` AWGN channel**:
for ANY measurable input `X` (with no moment assumption on `X`) and independent Gaussian noise
`Z_T ∼ N(0, T I_n)` (`T > 0`),
`I(X; tanh(A X) + Z_T) = (1/2) ∫_{t > T} (n / t - J(Y_t)) dt` for `W = tanh(A X)`. -/
theorem mutualInfoRV_tanhLinearFrontEnd_awgn_toReal_eq_fisherIntegral {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X ZT : Ω → EuclideanSpace ℝ (Fin n)} (A : Matrix (Fin n) (Fin n) ℝ)
    (hX : Measurable X) (hZ : Measurable ZT) (hindep : X ⟂ᵢ[P] ZT)
    {T : ℝ} (hT : 0 < T)
    (hZ_law : P.map ZT =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (T • (1 : Matrix (Fin n) (Fin n) ℝ))) :
    (mutualInfoRV X (fun ω ↦ tanhLinearFrontEnd A (X ω) + ZT ω) P).toReal =
      (1 / 2 : ℝ) * ∫ t in Ioi T,
        awgnFisherIntegrand (P.map (tanhLinearFrontEnd A ∘ X)) t := by
  have hfX2 : MemLp (tanhLinearFrontEnd A ∘ X) 2 P := by
    refine MemLp.of_bound ((measurable_tanhLinearFrontEnd A).comp hX).aestronglyMeasurable
      (Real.sqrt n) (ae_of_all _ fun ω ↦ ?_)
    rw [Function.comp_apply, ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (norm_tanhLinearFrontEnd_sq_le A (X ω))
  exact mutualInfoRV_nonlinear_awgn_toReal_eq_fisherIntegral hX hZ
    (measurable_tanhLinearFrontEnd A) hindep hfX2 hT hZ_law

/-- Leave-one-out kernel density mutual information estimator (KDE-LOO)
`(1 / N) ∑_{i=1}^N (-‖y_i - w_i‖² / (2t) - log((1 / (N - 1)) ∑_{j ≠ i} exp(-‖y_i - w_j‖² / (2t))))`
for paired channel input-output samples `{(w_i, y_i)}_{i=1}^N`. -/
def kdeLooEstimator {n N : ℕ} (w y : Fin N → EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    (-‖y i - w i‖ ^ 2 / (2 * t) -
      Real.log (((N : ℝ) - 1)⁻¹ *
        ∑ j ∈ Finset.univ.erase i, Real.exp (-‖y i - w j‖ ^ 2 / (2 * t))))

theorem kdeLooEstimator_def {n N : ℕ} (w y : Fin N → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    kdeLooEstimator w y t =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        (-‖y i - w i‖ ^ 2 / (2 * t) -
          Real.log (((N : ℝ) - 1)⁻¹ *
            ∑ j ∈ Finset.univ.erase i, Real.exp (-‖y i - w j‖ ^ 2 / (2 * t)))) := by rfl

@[simp, grind =]
theorem kdeLooEstimator_apply {n N : ℕ} (w y : Fin N → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    kdeLooEstimator w y t =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        (-‖y i - w i‖ ^ 2 / (2 * t) -
          Real.log (((N : ℝ) - 1)⁻¹ *
            ∑ j ∈ Finset.univ.erase i, Real.exp (-‖y i - w j‖ ^ 2 / (2 * t)))) := by rfl

/-- Leave-one-out Gaussian kernel density estimate
`p̂_{-i}(y) = (1 / (N - 1)) ∑_{j ≠ i} M_t(y - w_j)` of the channel output marginal density at sample
index `i`. -/
def kdeLooDensity {n N : ℕ} (w : Fin N → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (i : Fin N) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, isotropicGaussianPDF t (y - w j)

theorem kdeLooDensity_def {n N : ℕ} (w : Fin N → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (i : Fin N) (y : EuclideanSpace ℝ (Fin n)) :
    kdeLooDensity w t i y =
      ((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, isotropicGaussianPDF t (y - w j) := by rfl

@[simp, grind =]
theorem kdeLooDensity_apply {n N : ℕ} (w : Fin N → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (i : Fin N) (y : EuclideanSpace ℝ (Fin n)) :
    kdeLooDensity w t i y =
      ((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i, isotropicGaussianPDF t (y - w j) := by rfl

/-- For `N ≥ 2` and `t > 0`, the leave-one-out Gaussian kernel density estimate
`kdeLooDensity w t i y` is strictly positive everywhere. -/
theorem kdeLooDensity_pos {n N : ℕ} (w : Fin N → EuclideanSpace ℝ (Fin n))
    {t : ℝ} (hN : 2 ≤ N) (ht : 0 < t) (i : Fin N) (y : EuclideanSpace ℝ (Fin n)) :
    0 < kdeLooDensity w t i y := by
  have hN_pos : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  have hne : (Finset.univ.erase i : Finset (Fin N)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    omega
  rw [kdeLooDensity_def]
  exact mul_pos (inv_pos.mpr hN_pos)
    (Finset.sum_pos (fun j _ ↦ isotropicGaussianPDF_pos ht (y - w j)) hne)

/-- **Plug-in log-likelihood-ratio identity for the KDE-LOO mutual information estimator**:
for `N ≥ 2` and `t > 0`, the Gaussian normalizing constant `(2πt)^(-n/2)` cancels between the
conditional density `M_t(y_i - w_i)` and the leave-one-out marginal estimate `kdeLooDensity w t i`,
giving `kdeLooEstimator w y t = (1 / N) ∑_i (log M_t(y_i - w_i) - log p̂_{-i}(y_i))`. -/
theorem kdeLooEstimator_eq_sum_log_div {n N : ℕ} (w y : Fin N → EuclideanSpace ℝ (Fin n))
    {t : ℝ} (hN : 2 ≤ N) (ht : 0 < t) :
    kdeLooEstimator w y t =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        (Real.log (isotropicGaussianPDF t (y i - w i)) -
          Real.log (kdeLooDensity w t i (y i))) := by
  have hN_pos : 0 < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  set c : ℝ := (2 * π * t) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2)
  have hc : 0 < c := by positivity
  rw [kdeLooEstimator_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : (Finset.univ.erase i : Finset (Fin N)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    omega
  set S : ℝ := ((N : ℝ) - 1)⁻¹ *
    ∑ j ∈ Finset.univ.erase i, Real.exp (-‖y i - w j‖ ^ 2 / (2 * t))
  have hS_pos : 0 < S :=
    mul_pos (inv_pos.mpr hN_pos) (Finset.sum_pos (fun j _ ↦ Real.exp_pos _) hne)
  have hnum : Real.log (isotropicGaussianPDF t (y i - w i)) =
      Real.log c + (-‖y i - w i‖ ^ 2 / (2 * t)) := by
    rw [isotropicGaussianPDF_apply ht, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hden_eq : kdeLooDensity w t i (y i) = c * S := by
    rw [kdeLooDensity_def]
    simp_rw [isotropicGaussianPDF_apply ht]
    rw [← Finset.mul_sum, mul_left_comm]
  have hden : Real.log (kdeLooDensity w t i (y i)) = Real.log c + Real.log S := by
    rw [hden_eq, Real.log_mul hc.ne' hS_pos.ne']
  rw [hnum, hden]
  ring

end BenchmarksAndKDELOO

end Papers.arxiv_2510_05496
end
