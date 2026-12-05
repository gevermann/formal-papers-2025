module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Polling on a circle with non-uniform batch arrivals", arXiv:2503.04448v1,
   https://arxiv.org/abs/2503.04448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF
public import Papers.arxiv_2503_04448.CircleCalculus

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Cdf

/-!
# Continuous Polling on the Circle: Canonical Model, Measures, and FPE Definitions

Canonical carrier `PollingCircle`, moments, rate-scaling operator `scaleRate`, arrival and
server stationary probability measures, and fixed-point equation predicates `InCPi` and
`IsFPESolution` for Tim Engels, Ivo Adan, Onno Boxma, and Jacques Resing, *Polling on a circle
with non-uniform batch arrivals* (`arXiv:2503.04448`, Section 2 and Section 4.2).

## Main declarations

* `Papers.«arxiv-2503.04448».PollingCircle`: continuous single-server polling model on $[0, 1)$.
* `Papers.«arxiv-2503.04448».serverDensityFn`, `fpeKernelFn`, `fpeInhomogFn`: parameterized
  server density and FPE operators.
* `Papers.«arxiv-2503.04448».PollingCircle.meanBatch`, `secondBatch`, `secondFactBatch`,
  `invBatchSuccMean`, `batchRatioMean`, `meanService`, `secondService`, `residualServiceMean`,
  `rho`, `serverDensity`, `fpeKernel`, `fpeInhomog`, `scaleRate`.
* `Papers.«arxiv-2503.04448».PollingCircle.arrivalMeasure`, `arrivalCDF`, `serverMeasure`.
* `Papers.«arxiv-2503.04448».InCPi`, `Papers.«arxiv-2503.04448».IsFPESolution`.

## Source correspondence

* Section 2 (`main.tex`, lines 94–108): model parameters
  ($\alpha, \lambda, K, B, \pi, \rho$) and server density \eqref{eq:serverlocation}.
* Section 4.2 (`main.tex`, lines 341–355): class $C_\pi$ (`InCPi`) and integral equation
  \eqref{eq:integraleq} (`IsFPESolution`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_04448

section PollingModel

/-- Continuous single-server polling model on the unit circle `[0, 1)` with batch Poisson
arrivals, general service times, bounded arrival location density `pi`, and subcritical
traffic intensity `rho < 1`. -/
@[ext]
structure PollingCircle where
  /-- Full circle traversal time $\alpha > 0$ excluding service times. -/
  α : ℝ
  /-- Poisson batch arrival intensity $\lambda > 0$. -/
  lam : ℝ
  /-- Probability law of the batch size $K \ge 1$. -/
  batchLaw : Measure ℕ
  /-- Probability law of the nonnegative customer service time $B$. -/
  serviceLaw : Measure ℝ≥0
  /-- Arrival location probability density $\pi$ on $[0, 1]$. -/
  pi : ℝ → ℝ
  /-- Positivity of the full-circle travel time. -/
  hα : 0 < α
  /-- Positivity of the Poisson batch arrival rate. -/
  hlam : 0 < lam
  /-- `batchLaw` is a probability measure. -/
  hbatch_prob : IsProbabilityMeasure batchLaw
  /-- Batches are nonempty almost surely (`batchLaw {0} = 0`). -/
  hbatch_pos : batchLaw {0} = 0
  /-- Finite second moment $\mathbb{E}[K^2] < \infty$ of the batch size. -/
  hbatch_sq : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) batchLaw
  /-- `serviceLaw` is a probability measure. -/
  hservice_prob : IsProbabilityMeasure serviceLaw
  /-- Strictly positive mean service time $\mathbb{E}[B] > 0$. -/
  hservice_pos : 0 < ∫ b : ℝ≥0, (b : ℝ) ∂serviceLaw
  /-- Finite second moment $\mathbb{E}[B^2] < \infty$ of the service time. -/
  hservice_sq : Integrable (fun b : ℝ≥0 ↦ (b : ℝ) ^ 2) serviceLaw
  /-- Measurability of the arrival location density $\pi$. -/
  hpi_meas : Measurable pi
  /-- Nonnegativity of $\pi$ on $[0, 1]$. -/
  hpi_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ pi x
  /-- Boundedness of $\pi$ on $[0, 1]$. -/
  hpi_bdd : ∃ M : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, pi x ≤ M
  /-- Unit total mass $\int_0^1 \pi(x)\,\mathrm{d}x = 1$. -/
  hpi_int : ∫ x in (0 : ℝ)..1, pi x = 1
  /-- Subcritical stability condition $\rho = \lambda \mathbb{E}[K]\mathbb{E}[B] < 1$. -/
  hρ : lam * (∫ k : ℕ, (k : ℝ) ∂batchLaw) * (∫ b : ℝ≥0, (b : ℝ) ∂serviceLaw) < 1

/-- Parameterized server location density $\rho \pi(y) + 1 - \rho$. -/
def serverDensityFn (ρ : ℝ) (π : ℝ → ℝ) (y : ℝ) : ℝ := ρ * π y + (1 - ρ)

/-- Definitional formula for `serverDensityFn`. -/
theorem serverDensityFn_def (ρ : ℝ) (π : ℝ → ℝ) (y : ℝ) :
    serverDensityFn ρ π y = ρ * π y + (1 - ρ) := (rfl)

/-- Parameterized homogeneous integral operator of the customer-spread fixed-point equation. -/
def fpeKernelFn (ρ : ℝ) (π : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ρ * circleIntegral x y (fun u ↦ serverDensityFn ρ π u * (π y * f x u + π x * f y u))

/-- Definitional formula for `fpeKernelFn`. -/
theorem fpeKernelFn_def (ρ : ℝ) (π : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    fpeKernelFn ρ π f x y = ρ * circleIntegral x y
      (fun u ↦ serverDensityFn ρ π u * (π y * f x u + π x * f y u)) := (rfl)

/-- Parameterized inhomogeneous driving term of the customer-spread fixed-point equation. -/
def fpeInhomogFn (α lam meanK meanB secondB secondFactK : ℝ)
    (π : ℝ → ℝ) (x y : ℝ) : ℝ :=
  let ρ := lam * meanK * meanB
  lam * meanK * π x *
    (α * circleIntegral x y (serverDensityFn ρ π) + (ρ * secondB / (2 * meanB)) * π y +
      meanB * π y * (secondFactK / meanK) * circleIntegral x y (serverDensityFn ρ π))

/-- Definitional formula for `fpeInhomogFn`. -/
theorem fpeInhomogFn_def (α lam meanK meanB secondB secondFactK : ℝ)
    (π : ℝ → ℝ) (x y : ℝ) :
    fpeInhomogFn α lam meanK meanB secondB secondFactK π x y =
      let ρ := lam * meanK * meanB
      lam * meanK * π x *
        (α * circleIntegral x y (serverDensityFn ρ π) + (ρ * secondB / (2 * meanB)) * π y +
          meanB * π y * (secondFactK / meanK) * circleIntegral x y (serverDensityFn ρ π)) :=
  (rfl)

namespace PollingCircle

/-- Probability-measure instance for the batch-size law of a `PollingCircle`. -/
instance instIsProbabilityMeasureBatchLaw (pc : PollingCircle) :
    IsProbabilityMeasure pc.batchLaw := pc.hbatch_prob

/-- Probability-measure instance for the service-time law of a `PollingCircle`. -/
instance instIsProbabilityMeasureServiceLaw (pc : PollingCircle) :
    IsProbabilityMeasure pc.serviceLaw := pc.hservice_prob

/-- Mean batch size $\mathbb{E}[K]$. -/
def meanBatch (pc : PollingCircle) : ℝ := ∫ k : ℕ, (k : ℝ) ∂pc.batchLaw

/-- Definitional formula for `PollingCircle.meanBatch`. -/
theorem meanBatch_def (pc : PollingCircle) :
    pc.meanBatch = ∫ k : ℕ, (k : ℝ) ∂pc.batchLaw := (rfl)

/-- Second moment $\mathbb{E}[K^2]$ of the batch size. -/
def secondBatch (pc : PollingCircle) : ℝ := ∫ k : ℕ, (k : ℝ) ^ 2 ∂pc.batchLaw

/-- Definitional formula for `PollingCircle.secondBatch`. -/
theorem secondBatch_def (pc : PollingCircle) :
    pc.secondBatch = ∫ k : ℕ, (k : ℝ) ^ 2 ∂pc.batchLaw := (rfl)

/-- Second factorial moment $\mathbb{E}[K(K - 1)]$ of the batch size. -/
def secondFactBatch (pc : PollingCircle) : ℝ :=
  ∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) ∂pc.batchLaw

/-- Definitional formula for `PollingCircle.secondFactBatch`. -/
theorem secondFactBatch_def (pc : PollingCircle) :
    pc.secondFactBatch = ∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) ∂pc.batchLaw := (rfl)

/-- Expectation $\mathbb{E}[1 / (K + 1)]$ of the batch size. -/
def invBatchSuccMean (pc : PollingCircle) : ℝ := ∫ k : ℕ, ((k : ℝ) + 1)⁻¹ ∂pc.batchLaw

/-- Definitional formula for `PollingCircle.invBatchSuccMean`. -/
theorem invBatchSuccMean_def (pc : PollingCircle) :
    pc.invBatchSuccMean = ∫ k : ℕ, ((k : ℝ) + 1)⁻¹ ∂pc.batchLaw := (rfl)

/-- Expectation $\mathbb{E}[K / (K + 1)]$ of the batch size. -/
def batchRatioMean (pc : PollingCircle) : ℝ := ∫ k : ℕ, (k : ℝ) / ((k : ℝ) + 1) ∂pc.batchLaw

/-- Definitional formula for `PollingCircle.batchRatioMean`. -/
theorem batchRatioMean_def (pc : PollingCircle) :
    pc.batchRatioMean = ∫ k : ℕ, (k : ℝ) / ((k : ℝ) + 1) ∂pc.batchLaw := (rfl)

/-- Mean service time $\mathbb{E}[B]$. -/
def meanService (pc : PollingCircle) : ℝ := ∫ b : ℝ≥0, (b : ℝ) ∂pc.serviceLaw

/-- Definitional formula for `PollingCircle.meanService`. -/
theorem meanService_def (pc : PollingCircle) :
    pc.meanService = ∫ b : ℝ≥0, (b : ℝ) ∂pc.serviceLaw := (rfl)

/-- Second moment $\mathbb{E}[B^2]$ of the service time. -/
def secondService (pc : PollingCircle) : ℝ := ∫ b : ℝ≥0, (b : ℝ) ^ 2 ∂pc.serviceLaw

/-- Definitional formula for `PollingCircle.secondService`. -/
theorem secondService_def (pc : PollingCircle) :
    pc.secondService = ∫ b : ℝ≥0, (b : ℝ) ^ 2 ∂pc.serviceLaw := (rfl)

/-- Mean residual service time $\mathbb{E}[B^R] = \mathbb{E}[B^2] / (2 \mathbb{E}[B])$. -/
def residualServiceMean (pc : PollingCircle) : ℝ := pc.secondService / (2 * pc.meanService)

/-- Definitional formula for `PollingCircle.residualServiceMean`. -/
theorem residualServiceMean_def (pc : PollingCircle) :
    pc.residualServiceMean = pc.secondService / (2 * pc.meanService) := (rfl)

/-- Traffic intensity $\rho = \lambda \mathbb{E}[K]\mathbb{E}[B]$. -/
def rho (pc : PollingCircle) : ℝ := pc.lam * pc.meanBatch * pc.meanService

/-- Definitional formula for `PollingCircle.rho`. -/
theorem rho_def (pc : PollingCircle) :
    pc.rho = pc.lam * pc.meanBatch * pc.meanService := (rfl)

/-- Stationary server location density $\rho \pi(y) + 1 - \rho$. -/
def serverDensity (pc : PollingCircle) (y : ℝ) : ℝ := serverDensityFn pc.rho pc.pi y

/-- Definitional formula for `PollingCircle.serverDensity`. -/
theorem serverDensity_def (pc : PollingCircle) (y : ℝ) :
    pc.serverDensity y = pc.rho * pc.pi y + (1 - pc.rho) := (rfl)

/-- Homogeneous integral operator of the customer-spread fixed-point equation. -/
def fpeKernel (pc : PollingCircle) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  fpeKernelFn pc.rho pc.pi f x y

/-- Definitional formula for `PollingCircle.fpeKernel`. -/
theorem fpeKernel_def (pc : PollingCircle) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    pc.fpeKernel f x y = pc.rho * circleIntegral x y
      (fun u ↦ pc.serverDensity u * (pc.pi y * f x u + pc.pi x * f y u)) := (rfl)

/-- Inhomogeneous driving term of the customer-spread fixed-point equation. -/
def fpeInhomog (pc : PollingCircle) (x y : ℝ) : ℝ :=
  fpeInhomogFn pc.α pc.lam pc.meanBatch pc.meanService pc.secondService
    pc.secondFactBatch pc.pi x y

/-- Definitional formula for `PollingCircle.fpeInhomog`. -/
theorem fpeInhomog_def (pc : PollingCircle) (x y : ℝ) :
    pc.fpeInhomog x y =
      pc.lam * pc.meanBatch * pc.pi x *
        (pc.α * circleIntegral x y pc.serverDensity +
          (pc.rho * pc.secondService / (2 * pc.meanService)) * pc.pi y +
          pc.meanService * pc.pi y * (pc.secondFactBatch / pc.meanBatch) *
            circleIntegral x y pc.serverDensity) := (rfl)

/-- Integrability of `(k : ℝ)` under `pc.batchLaw`. -/
lemma integrable_natCast_batchLaw (pc : PollingCircle) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) pc.batchLaw := by
  refine pc.hbatch_sq.mono' (by fun_prop) (ae_of_all _ fun k ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
  rcases k with _ | k
  · norm_num
  · have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by norm_cast; omega
    nlinarith

/-- Integrability of `k * (k - 1)` under `pc.batchLaw`. -/
lemma integrable_secondFact_batchLaw (pc : PollingCircle) :
    Integrable (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1)) pc.batchLaw := by
  refine pc.hbatch_sq.mono' (by fun_prop) (ae_of_all _ fun k ↦ ?_)
  rcases k with _ | k
  · norm_num
  · have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
    rw [Real.norm_of_nonneg (by nlinarith)]; nlinarith

/-- Integrability of `(k + 1)⁻¹` under `pc.batchLaw`. -/
lemma integrable_invBatchSucc_batchLaw (pc : PollingCircle) :
    Integrable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) pc.batchLaw := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun k ↦ ?_)
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
  exact inv_le_one_of_one_le₀ hk

/-- Integrability of `k / (k + 1)` under `pc.batchLaw`. -/
lemma integrable_batchRatio_batchLaw (pc : PollingCircle) :
    Integrable (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1)) pc.batchLaw := by
  refine (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun k ↦ ?_)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [Real.norm_of_nonneg (div_nonneg hk0 (by linarith)), div_le_one (by linarith)]
  linarith

/-- Integrability of `(b : ℝ)` under `pc.serviceLaw`. -/
lemma integrable_coe_serviceLaw (pc : PollingCircle) :
    Integrable (fun b : ℝ≥0 ↦ (b : ℝ)) pc.serviceLaw := by
  refine ((integrable_const (1 : ℝ)).add pc.hservice_sq).mono' (by fun_prop)
    (ae_of_all _ fun b ↦ ?_)
  rw [Real.norm_of_nonneg b.coe_nonneg]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg ((b : ℝ) - 1)]

/-- Mean batch size is at least `1`. -/
theorem one_le_meanBatch (pc : PollingCircle) : 1 ≤ pc.meanBatch := by
  have hae : ∀ᵐ (k : ℕ) ∂pc.batchLaw, (1 : ℝ) ≤ (k : ℝ) := by
    rw [ae_iff]
    have hset : ({k : ℕ | ¬ (1 : ℝ) ≤ (k : ℝ)} : Set ℕ) = {(0 : ℕ)} := by
      ext k; rcases k with _ | k <;> simp
    rw [hset, pc.hbatch_pos]
  calc (1 : ℝ) = ∫ _ : ℕ, (1 : ℝ) ∂pc.batchLaw := by simp
    _ ≤ pc.meanBatch :=
      integral_mono_ae (integrable_const 1) pc.integrable_natCast_batchLaw hae

/-- Mean batch size is strictly positive. -/
theorem meanBatch_pos (pc : PollingCircle) : 0 < pc.meanBatch :=
  lt_of_lt_of_le zero_lt_one pc.one_le_meanBatch

/-- Mean service time is strictly positive. -/
theorem meanService_pos (pc : PollingCircle) : 0 < pc.meanService := pc.hservice_pos

/-- Traffic intensity $\rho$ is strictly positive. -/
theorem rho_pos (pc : PollingCircle) : 0 < pc.rho :=
  mul_pos (mul_pos pc.hlam pc.meanBatch_pos) pc.meanService_pos

/-- Traffic intensity $\rho$ is strictly less than `1`. -/
theorem rho_lt_one (pc : PollingCircle) : pc.rho < 1 := pc.hρ

/-- `1 - pc.rho` is strictly positive. -/
theorem one_sub_rho_pos (pc : PollingCircle) : 0 < 1 - pc.rho :=
  sub_pos.mpr pc.rho_lt_one

/-- Second moment of batch size is nonnegative. -/
theorem secondBatch_nonneg (pc : PollingCircle) : 0 ≤ pc.secondBatch :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Second factorial moment of batch size is nonnegative. -/
theorem secondFactBatch_nonneg (pc : PollingCircle) : 0 ≤ pc.secondFactBatch := by
  refine integral_nonneg fun k ↦ ?_
  rw [Pi.zero_apply]
  rcases k with _ | k
  · norm_num
  · have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
    nlinarith

/-- Relation $\mathbb{E}[K(K - 1)] = \mathbb{E}[K^2] - \mathbb{E}[K]$. -/
theorem secondFactBatch_eq_secondBatch_sub_meanBatch (pc : PollingCircle) :
    pc.secondFactBatch = pc.secondBatch - pc.meanBatch := by
  rw [secondFactBatch_def, secondBatch_def, meanBatch_def,
    ← integral_sub pc.hbatch_sq pc.integrable_natCast_batchLaw]
  refine integral_congr_ae (ae_of_all _ fun k ↦ ?_); ring

/-- `invBatchSuccMean` is nonnegative. -/
theorem invBatchSuccMean_nonneg (pc : PollingCircle) : 0 ≤ pc.invBatchSuccMean :=
  integral_nonneg fun k ↦ inv_nonneg.mpr (by positivity)

/-- `invBatchSuccMean` is at most `1`. -/
theorem invBatchSuccMean_le_one (pc : PollingCircle) : pc.invBatchSuccMean ≤ 1 := by
  calc pc.invBatchSuccMean ≤ ∫ _ : ℕ, (1 : ℝ) ∂pc.batchLaw :=
        integral_mono pc.integrable_invBatchSucc_batchLaw (integrable_const 1) fun k ↦
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    _ = 1 := by simp

/-- `batchRatioMean` is nonnegative. -/
theorem batchRatioMean_nonneg (pc : PollingCircle) : 0 ≤ pc.batchRatioMean :=
  integral_nonneg fun k ↦ div_nonneg (Nat.cast_nonneg k) (by positivity)

/-- `batchRatioMean` is at most `1`. -/
theorem batchRatioMean_le_one (pc : PollingCircle) : pc.batchRatioMean ≤ 1 := by
  calc pc.batchRatioMean ≤ ∫ _ : ℕ, (1 : ℝ) ∂pc.batchLaw :=
        integral_mono pc.integrable_batchRatio_batchLaw (integrable_const 1) fun k ↦
          (div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) k])).mpr (by linarith)
    _ = 1 := by simp

/-- Identity $\mathbb{E}[1/(K+1)] + \mathbb{E}[K/(K+1)] = 1$. -/
theorem invBatchSuccMean_add_batchRatioMean (pc : PollingCircle) :
    pc.invBatchSuccMean + pc.batchRatioMean = 1 := by
  rw [invBatchSuccMean_def, batchRatioMean_def,
    ← integral_add pc.integrable_invBatchSucc_batchLaw pc.integrable_batchRatio_batchLaw]
  calc ∫ k : ℕ, (((k : ℝ) + 1)⁻¹ + (k : ℝ) / ((k : ℝ) + 1)) ∂pc.batchLaw
        = ∫ _ : ℕ, (1 : ℝ) ∂pc.batchLaw := integral_congr_ae (ae_of_all _ fun k ↦ by
          have hk : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hk]; ring)
    _ = 1 := by simp

/-- Second moment of service time is nonnegative. -/
theorem secondService_nonneg (pc : PollingCircle) : 0 ≤ pc.secondService :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Mean residual service time is nonnegative. -/
theorem residualServiceMean_nonneg (pc : PollingCircle) : 0 ≤ pc.residualServiceMean :=
  div_nonneg pc.secondService_nonneg (mul_pos two_pos pc.meanService_pos).le

private lemma integrable_Icc_of_intervalIntegrable {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) : Integrable g (volume.restrict (Set.Icc a b)) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hg
  rwa [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hg

private lemma intervalIntegrable_of_integrable_Icc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : Integrable g (volume.restrict (Set.Icc a b))) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  rwa [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- Uniform bound on `|pc.pi x|` over `[0, 1]`. -/
lemma abs_pi_bdd (pc : PollingCircle) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, |pc.pi x| ≤ M := by
  obtain ⟨M, hM⟩ := pc.hpi_bdd
  refine ⟨max 0 M, le_max_left _ _, fun x hx ↦ ?_⟩
  rw [abs_of_nonneg (pc.hpi_nonneg x hx)]; exact le_trans (hM x hx) (le_max_right _ _)

/-- Interval integrability of `pc.pi` on `[0, 1]`. -/
lemma pi_intervalIntegrable (pc : PollingCircle) : IntervalIntegrable pc.pi volume 0 1 := by
  obtain ⟨M, _, hM⟩ := pc.abs_pi_bdd
  refine intervalIntegrable_of_integrable_Icc zero_le_one
    ⟨pc.hpi_meas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := M)
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ hM x hx)⟩

/-- Measurability of the stationary server-location density. -/
lemma measurable_serverDensity (pc : PollingCircle) : Measurable pc.serverDensity :=
  (measurable_const.mul pc.hpi_meas).add measurable_const

/-- Interval integrability of `pc.serverDensity` on `[0, 1]`. -/
lemma serverDensity_intervalIntegrable (pc : PollingCircle) :
    IntervalIntegrable pc.serverDensity volume 0 1 :=
  (pc.pi_intervalIntegrable.const_mul pc.rho).add intervalIntegrable_const

/-- Nonnegativity of `pc.serverDensity` on `[0, 1]`. -/
lemma serverDensity_nonneg (pc : PollingCircle) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ pc.serverDensity y :=
  add_nonneg (mul_nonneg pc.rho_pos.le (pc.hpi_nonneg y hy)) pc.one_sub_rho_pos.le

/-- Strict positivity of `pc.serverDensity` on `[0, 1]`. -/
lemma serverDensity_pos (pc : PollingCircle) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 < pc.serverDensity y :=
  add_pos_of_nonneg_of_pos (mul_nonneg pc.rho_pos.le (pc.hpi_nonneg y hy)) pc.one_sub_rho_pos

/-- The stationary server-location density integrates to `1` over `[0, 1]`. -/
lemma integral_serverDensity (pc : PollingCircle) :
    ∫ y in (0 : ℝ)..1, pc.serverDensity y = 1 := by
  have heq : pc.serverDensity = fun y ↦ pc.rho * pc.pi y + (1 - pc.rho) := rfl
  rw [heq, intervalIntegral.integral_add (pc.pi_intervalIntegrable.const_mul pc.rho)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, pc.hpi_int,
    intervalIntegral.integral_const]; simp

/-- Re-scale the Poisson arrival rate `lam` while preserving travel time, batch size, service
time, and arrival location density (used for light- and heavy-traffic asymptotics). -/
def scaleRate (pc : PollingCircle) (lam' : ℝ) (hlam' : 0 < lam')
    (hρ' : lam' * pc.meanBatch * pc.meanService < 1) : PollingCircle where
  α := pc.α
  lam := lam'
  batchLaw := pc.batchLaw
  serviceLaw := pc.serviceLaw
  pi := pc.pi
  hα := pc.hα
  hlam := hlam'
  hbatch_prob := pc.hbatch_prob
  hbatch_pos := pc.hbatch_pos
  hbatch_sq := pc.hbatch_sq
  hservice_prob := pc.hservice_prob
  hservice_pos := pc.hservice_pos
  hservice_sq := pc.hservice_sq
  hpi_meas := pc.hpi_meas
  hpi_nonneg := pc.hpi_nonneg
  hpi_bdd := pc.hpi_bdd
  hpi_int := pc.hpi_int
  hρ := hρ'

@[simp] theorem scaleRate_α (pc : PollingCircle) (lam' : ℝ) (hlam' : 0 < lam')
    (hρ' : lam' * pc.meanBatch * pc.meanService < 1) :
    (pc.scaleRate lam' hlam' hρ').α = pc.α := by rfl
@[simp] theorem scaleRate_lam (pc : PollingCircle) (lam' : ℝ) (hlam' : 0 < lam')
    (hρ' : lam' * pc.meanBatch * pc.meanService < 1) :
    (pc.scaleRate lam' hlam' hρ').lam = lam' := by rfl
@[simp] theorem scaleRate_batchLaw (pc : PollingCircle) (lam' : ℝ) (hlam' : 0 < lam')
    (hρ' : lam' * pc.meanBatch * pc.meanService < 1) :
    (pc.scaleRate lam' hlam' hρ').batchLaw = pc.batchLaw := by rfl
@[simp] theorem scaleRate_serviceLaw (pc : PollingCircle) (lam' : ℝ) (hlam' : 0 < lam')
    (hρ' : lam' * pc.meanBatch * pc.meanService < 1) :
    (pc.scaleRate lam' hlam' hρ').serviceLaw = pc.serviceLaw := by rfl
@[simp] theorem scaleRate_pi (pc : PollingCircle) (lam' : ℝ) (hlam' : 0 < lam')
    (hρ' : lam' * pc.meanBatch * pc.meanService < 1) :
    (pc.scaleRate lam' hlam' hρ').pi = pc.pi := by rfl
@[simp] theorem scaleRate_meanBatch (pc : PollingCircle) (lam' : ℝ) (hlam' : 0 < lam')
    (hρ' : lam' * pc.meanBatch * pc.meanService < 1) :
    (pc.scaleRate lam' hlam' hρ').meanBatch = pc.meanBatch := by
  rw [meanBatch_def, scaleRate_batchLaw, ← meanBatch_def]
@[simp] theorem scaleRate_secondBatch (pc : PollingCircle) (lam' : ℝ) (hlam' : 0 < lam')
    (hρ' : lam' * pc.meanBatch * pc.meanService < 1) :
    (pc.scaleRate lam' hlam' hρ').secondBatch = pc.secondBatch := by
  rw [secondBatch_def, scaleRate_batchLaw, ← secondBatch_def]
@[simp] theorem scaleRate_secondFactBatch (pc : PollingCircle) (lam' : ℝ) (hlam' : 0 < lam')
    (hρ' : lam' * pc.meanBatch * pc.meanService < 1) :
    (pc.scaleRate lam' hlam' hρ').secondFactBatch = pc.secondFactBatch := by
  rw [secondFactBatch_def, scaleRate_batchLaw, ← secondFactBatch_def]
@[simp] theorem scaleRate_invBatchSuccMean (pc : PollingCircle) (lam' : ℝ) (hlam' : 0 < lam')
    (hρ' : lam' * pc.meanBatch * pc.meanService < 1) :
    (pc.scaleRate lam' hlam' hρ').invBatchSuccMean = pc.invBatchSuccMean := by
  rw [invBatchSuccMean_def, scaleRate_batchLaw, ← invBatchSuccMean_def]
@[simp] theorem scaleRate_batchRatioMean (pc : PollingCircle) (lam' : ℝ) (hlam' : 0 < lam')
    (hρ' : lam' * pc.meanBatch * pc.meanService < 1) :
    (pc.scaleRate lam' hlam' hρ').batchRatioMean = pc.batchRatioMean := by
  rw [batchRatioMean_def, scaleRate_batchLaw, ← batchRatioMean_def]
@[simp] theorem scaleRate_meanService (pc : PollingCircle) (lam' : ℝ) (hlam' : 0 < lam')
    (hρ' : lam' * pc.meanBatch * pc.meanService < 1) :
    (pc.scaleRate lam' hlam' hρ').meanService = pc.meanService := by
  rw [meanService_def, scaleRate_serviceLaw, ← meanService_def]
@[simp] theorem scaleRate_secondService (pc : PollingCircle) (lam' : ℝ) (hlam' : 0 < lam')
    (hρ' : lam' * pc.meanBatch * pc.meanService < 1) :
    (pc.scaleRate lam' hlam' hρ').secondService = pc.secondService := by
  rw [secondService_def, scaleRate_serviceLaw, ← secondService_def]
@[simp] theorem scaleRate_residualServiceMean (pc : PollingCircle) (lam' : ℝ) (hlam' : 0 < lam')
    (hρ' : lam' * pc.meanBatch * pc.meanService < 1) :
    (pc.scaleRate lam' hlam' hρ').residualServiceMean = pc.residualServiceMean := by
  rw [residualServiceMean_def, scaleRate_secondService, scaleRate_meanService,
    ← residualServiceMean_def]
@[simp] theorem scaleRate_rho (pc : PollingCircle) (lam' : ℝ) (hlam' : 0 < lam')
    (hρ' : lam' * pc.meanBatch * pc.meanService < 1) :
    (pc.scaleRate lam' hlam' hρ').rho = lam' * pc.meanBatch * pc.meanService := by
  rw [rho_def, scaleRate_lam, scaleRate_meanBatch, scaleRate_meanService]

/-- Probability measure of a customer's arrival location on `[0, 1]`. -/
def arrivalMeasure (pc : PollingCircle) : Measure ℝ :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (pc.pi x))

/-- Definitional formula for `PollingCircle.arrivalMeasure`. -/
theorem arrivalMeasure_def (pc : PollingCircle) : pc.arrivalMeasure =
    (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (pc.pi x)) := (rfl)

/-- `pc.arrivalMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureArrivalMeasure (pc : PollingCircle) :
    IsProbabilityMeasure pc.arrivalMeasure := by
  refine ⟨?_⟩
  rw [arrivalMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable pc.pi (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    integrable_Icc_of_intervalIntegrable zero_le_one pc.pi_intervalIntegrable
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ pc.hpi_nonneg x hx),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, pc.hpi_int,
    ENNReal.ofReal_one]

/-- `pc.arrivalMeasure` has no atoms. -/
instance instNullSingletonClassArrivalMeasure (pc : PollingCircle) :
    NullSingletonClass pc.arrivalMeasure := by
  rw [arrivalMeasure_def]; infer_instance

/-- Cumulative distribution function $\Pi(x)$ of the arrival location measure. -/
def arrivalCDF (pc : PollingCircle) (x : ℝ) : ℝ := ProbabilityTheory.cdf pc.arrivalMeasure x

/-- Definitional formula for `PollingCircle.arrivalCDF`. -/
theorem arrivalCDF_def (pc : PollingCircle) (x : ℝ) :
    pc.arrivalCDF x = ProbabilityTheory.cdf pc.arrivalMeasure x := (rfl)

/-- On `[0, 1]`, `pc.arrivalCDF x` equals $\int_0^x \pi(t)\,\mathrm{d}t$. -/
theorem arrivalCDF_eq_integral (pc : PollingCircle) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    pc.arrivalCDF x = ∫ t in (0 : ℝ)..x, pc.pi t := by
  rw [arrivalCDF_def, ProbabilityTheory.cdf_eq_real, measureReal_def, arrivalMeasure_def,
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have hset : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 x := by
    ext t; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hx.2⟩⟩
  have hint : Integrable pc.pi (volume.restrict (Set.Icc 0 x)) :=
    integrable_Icc_of_intervalIntegrable hx.1
      (pc.pi_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc (by simp) (by simpa using hx)))
  rw [hset, ← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Icc).mono
      fun t ht ↦ pc.hpi_nonneg t ⟨ht.1, ht.2.trans hx.2⟩),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.1]
  exact ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hx.1
    fun t ht ↦ pc.hpi_nonneg t ⟨ht.1, ht.2.trans hx.2⟩)

@[simp]
theorem arrivalCDF_zero (pc : PollingCircle) : pc.arrivalCDF 0 = 0 := by
  rw [pc.arrivalCDF_eq_integral ⟨le_rfl, zero_le_one⟩]; simp

@[simp]
theorem arrivalCDF_one (pc : PollingCircle) : pc.arrivalCDF 1 = 1 := by
  rw [pc.arrivalCDF_eq_integral ⟨zero_le_one, le_rfl⟩, pc.hpi_int]

/-- Monotonicity of `pc.arrivalCDF`. -/
theorem monotone_arrivalCDF (pc : PollingCircle) : Monotone pc.arrivalCDF :=
  ProbabilityTheory.monotone_cdf pc.arrivalMeasure

/-- Nonnegativity of `pc.arrivalCDF`. -/
theorem arrivalCDF_nonneg (pc : PollingCircle) (x : ℝ) : 0 ≤ pc.arrivalCDF x :=
  ProbabilityTheory.cdf_nonneg pc.arrivalMeasure x

/-- Upper bound `pc.arrivalCDF x ≤ 1`. -/
theorem arrivalCDF_le_one (pc : PollingCircle) (x : ℝ) : pc.arrivalCDF x ≤ 1 :=
  ProbabilityTheory.cdf_le_one pc.arrivalMeasure x

/-- Stationary server-location probability measure with density $\rho \pi(y) + 1 - \rho$. -/
def serverMeasure (pc : PollingCircle) : Measure ℝ :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity (fun y ↦ ENNReal.ofReal (pc.serverDensity y))

/-- Definitional formula for `PollingCircle.serverMeasure`. -/
theorem serverMeasure_def (pc : PollingCircle) : pc.serverMeasure =
    (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
      (fun y ↦ ENNReal.ofReal (pc.serverDensity y)) := (rfl)

/-- `pc.serverMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureServerMeasure (pc : PollingCircle) :
    IsProbabilityMeasure pc.serverMeasure := by
  refine ⟨?_⟩
  rw [serverMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable pc.serverDensity (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    integrable_Icc_of_intervalIntegrable zero_le_one pc.serverDensity_intervalIntegrable
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ pc.serverDensity_nonneg hy),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    pc.integral_serverDensity, ENNReal.ofReal_one]

/-- Expectation of `g` under `pc.serverMeasure` equals
$\int_0^1 [\rho\pi(y)+1-\rho]g(y)\,\mathrm{d}y$. -/
theorem integral_serverMeasure (pc : PollingCircle) (g : ℝ → ℝ) :
    ∫ y, g y ∂pc.serverMeasure = ∫ y in (0 : ℝ)..1, pc.serverDensity y * g y := by
  rw [serverMeasure_def]
  have hm : Measurable (fun y ↦ ENNReal.ofReal (pc.serverDensity y)) :=
    ENNReal.measurable_ofReal.comp pc.measurable_serverDensity
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) g,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
  rw [ENNReal.toReal_ofReal (pc.serverDensity_nonneg hy), smul_eq_mul]

end PollingCircle

/-- Function class $C_\pi$ of measurable functions $f : [0, 1]^2 \to [0, \infty)$ satisfying
$f(x, y) \le C \pi(x)$ for some constant $C \ge 0$. -/
def InCPi (pc : PollingCircle) (f : ℝ → ℝ → ℝ) : Prop :=
  Measurable ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator (Function.uncurry f)) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x y) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, f x y ≤ C * pc.pi x)

/-- Unfolding equivalence for `InCPi`. -/
theorem inCPi_iff (pc : PollingCircle) (f : ℝ → ℝ → ℝ) : InCPi pc f ↔
    Measurable ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator (Function.uncurry f)) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x y) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, f x y ≤ C * pc.pi x) :=
  Iff.rfl

/-- Predicate that $f$ solves the continuous polling fixed-point integral equation
\eqref{eq:integraleq} on $[0, 1]^2$. -/
def IsFPESolution (pc : PollingCircle) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    pc.serverDensity y * f x y = pc.fpeKernel f x y + pc.fpeInhomog x y

/-- Unfolding equivalence for `IsFPESolution`. -/
theorem isFPESolution_iff (pc : PollingCircle) (f : ℝ → ℝ → ℝ) : IsFPESolution pc f ↔
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      pc.serverDensity y * f x y = pc.fpeKernel f x y + pc.fpeInhomog x y :=
  Iff.rfl

end PollingModel

end Papers.arxiv_2503_04448
