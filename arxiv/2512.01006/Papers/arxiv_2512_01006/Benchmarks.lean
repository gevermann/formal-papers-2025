module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wilten Nicola, "The Coupling Strength Is a Scale
Parameter in Threshold Power-Law Reservoirs and Does Not Influence Training Accuracy",
arXiv:2512.01006 (v1), https://arxiv.org/abs/2512.01006. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2512_01006/README.md.
-/

public import Papers.arxiv_2512_01006.RefractoryLimits
public import Papers.arxiv_2512_01006.RefractoryPeriod
public import Papers.arxiv_2512_01006.Scaling
public import Papers.arxiv_2512_01006.Supervisors
public import Papers.arxiv_2512_01006.TrainedReservoir

import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Concrete Multi-Neuron Reservoir Benchmarks

This module instantiates and connects the threshold power-law reservoir dynamics, scale-parameter
conjugacy, low-rank trained reservoir rescaling, refractory-period weak-coupling asymptotics,
target dynamical supervisors, and online Recursive Least Squares (RLS) updates on concrete,
non-degenerate multi-neuron models from Wilten Nicola, *The Coupling Strength Is a Scale Parameter
in Threshold Power-Law Reservoirs and Does Not Influence Training Accuracy* (`arXiv:2512.01006v1`).

## Main declarations

- **Intended-domain coupling parameters and balanced recurrent weights**:
  - `Papers.arxiv_2512_01006.paperCouplingStar`,
    `Papers.arxiv_2512_01006.paperCouplingBar`: concrete $1 / \sqrt{N}$-scaled reservoir
    coupling strengths $g^* = 1.1 / \sqrt{N}$ and $\bar{g} = 1.9 / \sqrt{N}$, with positivity,
    strict inequality, and $N$-independent coupling ratios
    (`Papers.arxiv_2512_01006.paperCouplingStar_pos`,
    `Papers.arxiv_2512_01006.paperCouplingBar_pos`,
    `Papers.arxiv_2512_01006.paperCouplingStar_lt_paperCouplingBar`,
    `Papers.arxiv_2512_01006.paperCouplingStar_ne_paperCouplingBar`,
    `Papers.arxiv_2512_01006.paperCouplingStar_div_paperCouplingBar`,
    `Papers.arxiv_2512_01006.paperCouplingBar_div_paperCouplingStar`).
  - `Papers.arxiv_2512_01006.benchmarkWeights`: concrete balanced two-neuron recurrent weight
    matrix $\begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$ with zero empirical entry mean and
    unit empirical entry variance (`Papers.arxiv_2512_01006.benchmarkWeights_sum_eq_zero`,
    `Papers.arxiv_2512_01006.benchmarkWeights_empiricalMean_eq_zero`,
    `Papers.arxiv_2512_01006.benchmarkWeights_empiricalVariance_eq_one`).
- **Benchmark 1 — Multi-frequency oscillator supervisor and RLS scaling**:
  - `Papers.arxiv_2512_01006.paperOscillatorTask`,
    `Papers.arxiv_2512_01006.continuous_paperOscillatorTask`,
    `Papers.arxiv_2512_01006.periodic_paperOscillatorTask`,
    `Papers.arxiv_2512_01006.paperOscillatorTask_concrete_ne`: $1$-dimensional three-mode
    oscillatory target supervisor with frequencies $(1/6, 1/8, 1/10)$ and $120$-periodic
    non-constant dynamics.
  - `Papers.arxiv_2512_01006.benchmark_oscillator_rescaling`: for arbitrary $N \ge 1$ at the
    quadratic integrate-and-fire exponent $k = 1 / 2$ over the test horizon $[0, 50]$, forward
    solution existence at $g^* = 1.1 / \sqrt{N}$, interval integrability and nonnegativity of the
    test loss, exact trajectory/readout/loss conjugacy at $\bar{g} = 1.9 / \sqrt{N}$, and equality
    of optimal test losses.
  - `Papers.arxiv_2512_01006.benchmark_oscillator_fin2_rls`: concrete $N = 2$ instantiation on
    `Papers.arxiv_2512_01006.benchmarkWeights` witnessing nonzero initial firing rates,
    non-constant oscillator target, and exact RLS decoder update equivariance under scaled initial
    covariance versus strict mismatch under unscaled unit covariance.
- **Benchmark 2 — Three-dimensional Rössler chaotic supervisor rescaling**:
  - `Papers.arxiv_2512_01006.paperRosslerVecField_initial`,
    `Papers.arxiv_2512_01006.benchmark_rossler_rescaling`: local existence, uniqueness on
    $[0, T]$, and genuine non-constancy of the chaotic Rössler trajectory from $(1, 0, 0)$ at
    parameters $(1/5, 1/5, 57/10)$, coupled with $N = 2$, $k = 1 / 2$ trained reservoir rescaling
    between $g^* = 1.1 / \sqrt{2}$ and $\bar{g} = 1.9 / \sqrt{2}$.
- **Benchmark 3 — Sublinear refractory-period weak-coupling limit**:
  - `Papers.arxiv_2512_01006.benchmark_sublinear_refractory_weak_coupling`: for $N = 2$,
    $k = 1 / 2$, $\tau = 1$, and `Papers.arxiv_2512_01006.benchmarkWeights` on $[0, 1]$ from
    $\bm{y}_0 = (1, 2)$, existence of refractory solutions along $g_n = (n + 1)^{-1}$,
    subsequential uniform convergence to a non-equilibrium threshold power-law trajectory $\bm{y}$
    (together with its amplitude-rescaled trajectory at $g^* = 1.1 / \sqrt{2}$), and full-family
    uniform convergence as $g \to 0^+$ on a positive subinterval $[0, \delta]$ where $\bm{y}$
    remains in the strictly positive orthant $(0, \infty)^2$.

## Source correspondence

- Concrete reservoir scalings $g^* = 1.1 / \sqrt{N}$, $\bar{g} = 1.9 / \sqrt{N}$, and zero-mean
  unit-variance weight statistics (`openwork.tex`, lines 76, 86, 167; Figure 5D–F, line 256):
  `Papers.arxiv_2512_01006.paperCouplingStar`, `Papers.arxiv_2512_01006.paperCouplingBar`,
  `Papers.arxiv_2512_01006.benchmarkWeights`,
  `Papers.arxiv_2512_01006.benchmarkWeights_empiricalMean_eq_zero`,
  `Papers.arxiv_2512_01006.benchmarkWeights_empiricalVariance_eq_one`.
- Multi-frequency oscillator task with test window $T = 50$ and RLS covariance scaling sensitivity
  (`openwork.tex`, lines 161–166, 178, 200–210; Figure 3, line 237; Figure 5A, line 256):
  `Papers.arxiv_2512_01006.paperOscillatorTask`,
  `Papers.arxiv_2512_01006.benchmark_oscillator_rescaling`,
  `Papers.arxiv_2512_01006.benchmark_oscillator_fin2_rls`.
- Three-dimensional Rössler supervisor $(a, b, c) = (0.2, 0.2, 5.7)$ and rescaling from
  $g^* = 1.1 / \sqrt{N}$ to $\bar{g} = 1.9 / \sqrt{N}$ (`openwork.tex`, lines 167–168, 210–216;
  Figure 5B–F, line 256): `Papers.arxiv_2512_01006.paperRosslerVecField_initial`,
  `Papers.arxiv_2512_01006.benchmark_rossler_rescaling`.
- Sublinear ($k = 1 / 2$) refractory-period weak-coupling convergence as $g_\tau \to 0^+$
  (`openwork.tex`, lines 135–143; Figure 2, line 231):
  `Papers.arxiv_2512_01006.benchmark_sublinear_refractory_weak_coupling`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped Matrix Topology

namespace Papers.arxiv_2512_01006

/-! ## Concrete Reservoir Coupling Scalings and Balanced Recurrent Weights -/

/-- Baseline $1 / \sqrt{N}$-scaled reservoir coupling strength $g^* = (11 / 10) / \sqrt{N}$
($1.1 / \sqrt{N}$). -/
noncomputable def paperCouplingStar (N : ℕ) : ℝ :=
  (11 / 10 : ℝ) / Real.sqrt N

/-- Defining formula for `Papers.arxiv_2512_01006.paperCouplingStar`. -/
theorem paperCouplingStar_def (N : ℕ) :
    paperCouplingStar N = (11 / 10 : ℝ) / Real.sqrt N :=
  rfl

/-- Target $1 / \sqrt{N}$-scaled reservoir coupling strength $\bar{g} = (19 / 10) / \sqrt{N}$
($1.9 / \sqrt{N}$). -/
noncomputable def paperCouplingBar (N : ℕ) : ℝ :=
  (19 / 10 : ℝ) / Real.sqrt N

/-- Defining formula for `Papers.arxiv_2512_01006.paperCouplingBar`. -/
theorem paperCouplingBar_def (N : ℕ) :
    paperCouplingBar N = (19 / 10 : ℝ) / Real.sqrt N :=
  rfl

/-- For every positive network size $N > 0$, `Papers.arxiv_2512_01006.paperCouplingStar N` is
strictly positive. -/
theorem paperCouplingStar_pos {N : ℕ} (hN : 0 < N) :
    0 < paperCouplingStar N := by
  rw [paperCouplingStar_def]
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  positivity

/-- For every positive network size $N > 0$, `Papers.arxiv_2512_01006.paperCouplingBar N` is
strictly positive. -/
theorem paperCouplingBar_pos {N : ℕ} (hN : 0 < N) :
    0 < paperCouplingBar N := by
  rw [paperCouplingBar_def]
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  positivity

/-- For every positive network size $N > 0$, $g^* = 1.1 / \sqrt{N}$ is strictly smaller than
$\bar{g} = 1.9 / \sqrt{N}$. -/
theorem paperCouplingStar_lt_paperCouplingBar {N : ℕ} (hN : 0 < N) :
    paperCouplingStar N < paperCouplingBar N := by
  rw [paperCouplingStar_def, paperCouplingBar_def]
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  exact div_lt_div_of_pos_right (by norm_num) hsqrt

/-- For every positive network size $N > 0$, `Papers.arxiv_2512_01006.paperCouplingStar N` and
`Papers.arxiv_2512_01006.paperCouplingBar N` are distinct. -/
theorem paperCouplingStar_ne_paperCouplingBar {N : ℕ} (hN : 0 < N) :
    paperCouplingStar N ≠ paperCouplingBar N :=
  (paperCouplingStar_lt_paperCouplingBar hN).ne

/-- For every positive network size $N > 0$, the coupling ratio $g^* / \bar{g}$ equals $11 / 19$,
independent of $N$. -/
theorem paperCouplingStar_div_paperCouplingBar {N : ℕ} (hN : 0 < N) :
    paperCouplingStar N / paperCouplingBar N = 11 / 19 := by
  rw [paperCouplingStar_def, paperCouplingBar_def]
  have hsqrt : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  field_simp [hsqrt]

/-- For every positive network size $N > 0$, the inverse coupling ratio $\bar{g} / g^*$ equals
$19 / 11$, independent of $N$. -/
theorem paperCouplingBar_div_paperCouplingStar {N : ℕ} (hN : 0 < N) :
    paperCouplingBar N / paperCouplingStar N = 19 / 11 := by
  rw [paperCouplingStar_def, paperCouplingBar_def]
  have hsqrt : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  field_simp [hsqrt]

/-- Concrete balanced two-neuron recurrent weight matrix
$\begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$ with zero empirical entry mean and unit empirical
entry variance. -/
def benchmarkWeights : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), -1], ![-1, 1]]

/-- Defining formula for `Papers.arxiv_2512_01006.benchmarkWeights`. -/
theorem benchmarkWeights_def :
    benchmarkWeights = Matrix.of ![![(1 : ℝ), -1], ![-1, 1]] :=
  rfl

@[simp, grind =]
theorem benchmarkWeights_zero_zero : benchmarkWeights 0 0 = 1 :=
  rfl

@[simp, grind =]
theorem benchmarkWeights_zero_one : benchmarkWeights 0 1 = -1 :=
  rfl

@[simp, grind =]
theorem benchmarkWeights_one_zero : benchmarkWeights 1 0 = -1 :=
  rfl

@[simp, grind =]
theorem benchmarkWeights_one_one : benchmarkWeights 1 1 = 1 :=
  rfl

/-- The entries of `Papers.arxiv_2512_01006.benchmarkWeights` sum to zero
(excitatory-inhibitory balance). -/
theorem benchmarkWeights_sum_eq_zero :
    ∑ i : Fin 2, ∑ j : Fin 2, benchmarkWeights i j = 0 := by
  simp [Fin.sum_univ_two]

/-- `Papers.arxiv_2512_01006.benchmarkWeights` has empirical entry mean $0$ across all four
synaptic weights. -/
theorem benchmarkWeights_empiricalMean_eq_zero :
    (1 / 4 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2, benchmarkWeights i j = 0 := by
  rw [benchmarkWeights_sum_eq_zero, mul_zero]

/-- `Papers.arxiv_2512_01006.benchmarkWeights` has unit empirical entry variance (mean squared
weight $1$). -/
theorem benchmarkWeights_empiricalVariance_eq_one :
    (1 / 4 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2, (benchmarkWeights i j) ^ 2 = 1 := by
  simp only [Fin.sum_univ_two, benchmarkWeights_zero_zero, benchmarkWeights_zero_one,
    benchmarkWeights_one_zero, benchmarkWeights_one_one]
  norm_num

/-! ## Benchmark 1: Multi-Frequency Oscillator Supervisor and RLS Scaling -/

/-- One-dimensional three-frequency oscillatory target supervisor
$t \mapsto (j \mapsto \sum_{l=1}^3 a_l \cos(2\pi t f_l))$ with the paper's fixed frequencies
`Papers.arxiv_2512_01006.paperOscillatorFreqs = ![1 / 6, 1 / 8, 1 / 10]`. -/
noncomputable def paperOscillatorTask (a : Fin 3 → ℝ) (t : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ oscillatorSupervisor a paperOscillatorFreqs t

/-- Defining formula for `Papers.arxiv_2512_01006.paperOscillatorTask`. -/
theorem paperOscillatorTask_def (a : Fin 3 → ℝ) (t : ℝ) :
    paperOscillatorTask a t = fun _ ↦ oscillatorSupervisor a paperOscillatorFreqs t :=
  rfl

@[simp, grind =]
theorem paperOscillatorTask_apply (a : Fin 3 → ℝ) (t : ℝ) (l : Fin 1) :
    paperOscillatorTask a t l = oscillatorSupervisor a paperOscillatorFreqs t :=
  rfl

/-- For every amplitude triple `a`, `Papers.arxiv_2512_01006.paperOscillatorTask a` is continuous
on $\mathbb{R}$. -/
theorem continuous_paperOscillatorTask (a : Fin 3 → ℝ) :
    Continuous (paperOscillatorTask a) :=
  continuous_pi fun _ ↦ continuous_oscillatorSupervisor a paperOscillatorFreqs

/-- For every amplitude triple `a`, `Papers.arxiv_2512_01006.paperOscillatorTask a` is periodic
with period $120$. -/
theorem periodic_paperOscillatorTask (a : Fin 3 → ℝ) :
    Function.Periodic (paperOscillatorTask a) 120 := by
  intro t
  ext l
  rw [paperOscillatorTask_apply, paperOscillatorTask_apply]
  exact periodic_oscillatorSupervisor_paperOscillatorFreqs a t

/-- At amplitudes `![1, -1 / 2, 1 / 3]`, `Papers.arxiv_2512_01006.paperOscillatorTask` takes
distinct values at $t = 0$ and $t = 3$, witnessing that the multi-frequency target trajectory is
genuinely non-constant. -/
theorem paperOscillatorTask_concrete_ne :
    paperOscillatorTask ![1, -1 / 2, 1 / 3] 0 ≠
      paperOscillatorTask ![1, -1 / 2, 1 / 3] 3 := by
  intro h
  have h0 : paperOscillatorTask ![1, -1 / 2, 1 / 3] 0 0 =
      paperOscillatorTask ![1, -1 / 2, 1 / 3] 3 0 :=
    congrFun h 0
  simp only [paperOscillatorTask_apply, oscillatorSupervisor_zero, Fin.sum_univ_three] at h0
  rw [oscillatorSupervisor_def, Fin.sum_univ_three, paperOscillatorFreqs_zero,
    paperOscillatorFreqs_one, paperOscillatorFreqs_two] at h0
  have ha0 : (![(1 : ℝ), -1 / 2, 1 / 3] : Fin 3 → ℝ) 0 = 1 := rfl
  have ha1 : (![(1 : ℝ), -1 / 2, 1 / 3] : Fin 3 → ℝ) 1 = -1 / 2 := rfl
  have ha2 : (![(1 : ℝ), -1 / 2, 1 / 3] : Fin 3 → ℝ) 2 = 1 / 3 := rfl
  have hpi : 2 * Real.pi * 3 * (1 / 6 : ℝ) = Real.pi := by ring
  have hc1 : -1 ≤ Real.cos (2 * Real.pi * 3 * (1 / 8 : ℝ)) := Real.neg_one_le_cos _
  have hc2 : Real.cos (2 * Real.pi * 3 * (1 / 10 : ℝ)) ≤ 1 := Real.cos_le_one _
  rw [ha0, ha1, ha2, hpi, Real.cos_pi] at h0
  linarith

private lemma rescaledDecoder_half_eq_inv_smul {gStar gBar : ℝ} {N m : ℕ}
    (ϕ : Matrix (Fin N) (Fin m) ℝ) :
    rescaledDecoder (1 / 2) gStar gBar ϕ = (gBar / gStar)⁻¹ • ϕ := by
  rw [rescaledDecoder_def]
  have hexp : (1 / 2 : ℝ) / ((1 / 2 : ℝ) - 1) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one]

private lemma firingRateVec_half_rescaledTrajectory {gStar gBar : ℝ} (hgStar : 0 < gStar)
    (hgBar : 0 < gBar) {N : ℕ} (z : ℝ → Fin N → ℝ) (t : ℝ) :
    firingRateVec (1 / 2) (rescaledTrajectory (1 / 2) gStar gBar z t) =
      (gBar / gStar) • firingRateVec (1 / 2) (z t) := by
  rw [rescaledTrajectory_apply]
  have hratio : 0 < gStar / gBar := div_pos hgStar hgBar
  have hc : 0 < (gStar / gBar) ^ (1 / ((1 / 2 : ℝ) - 1)) := Real.rpow_pos_of_pos hratio _
  rw [firingRateVec_smul_of_pos hc, ← Real.rpow_mul hratio.le]
  have hexp : 1 / ((1 / 2 : ℝ) - 1) * (1 / 2 : ℝ) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one, inv_div]

private lemma firingRateVec_half_ne_zero_of_zero_eq_one {N : ℕ} [NeZero N] {v : Fin N → ℝ}
    (hv : v 0 = 1) :
    firingRateVec (1 / 2) v ≠ 0 := by
  intro h0
  have h1 : firingRateVec (1 / 2) v 0 = 0 := congrFun h0 0
  rw [firingRateVec_apply, hv, thresholdPowerLaw_of_pos zero_lt_one, Real.one_rpow] at h1
  exact one_ne_zero h1

/-- Multi-frequency oscillator benchmark for arbitrary network size $N \ge 1$ at quadratic
integrate-and-fire exponent $k = 1 / 2$ over the test horizon $[0, 50]$:
1. from every initial state `z₀`, there exists a trained reservoir trajectory `z` on `[0, 50]` at
   coupling `Papers.arxiv_2512_01006.paperCouplingStar N` ($1.1 / \sqrt{N}$) whose squared readout
   errors against `Papers.arxiv_2512_01006.paperOscillatorTask a` are interval-integrable with
   nonnegative `Papers.arxiv_2512_01006.testLoss`;
2. rescaling $(\bm{\eta}, \bm{\phi}, \bm{z})$ via `Papers.arxiv_2512_01006.rescaledEncoder`,
   `Papers.arxiv_2512_01006.rescaledDecoder`, and `Papers.arxiv_2512_01006.rescaledTrajectory`
   produces a valid trained reservoir trajectory on `[0, 50]` at
   `Papers.arxiv_2512_01006.paperCouplingBar N` ($1.9 / \sqrt{N}$) with identical pointwise
   readout, interval-integrable squared error, and identical `Papers.arxiv_2512_01006.testLoss`;
3. the infimal achievable test losses `Papers.arxiv_2512_01006.optimalTestLoss` at
   `Papers.arxiv_2512_01006.paperCouplingStar N` and
   `Papers.arxiv_2512_01006.paperCouplingBar N` are equal. -/
theorem benchmark_oscillator_rescaling {N : ℕ} (hN : 0 < N)
    (ω : Matrix (Fin N) (Fin N) ℝ) (η ϕ : Matrix (Fin N) (Fin 1) ℝ)
    (z₀ : Fin N → ℝ) (a : Fin 3 → ℝ) :
    (∃ z : ℝ → Fin N → ℝ,
      z 0 = z₀ ∧
      IsTrainedReservoirSolOn (1 / 2) (paperCouplingStar N) ω η ϕ z (Set.Icc 0 50) ∧
      (∀ l : Fin 1, IntervalIntegrable
        (fun t ↦ (decodedOutput (1 / 2) ϕ (z t) l - paperOscillatorTask a t l) ^ 2)
        MeasureTheory.volume 0 50) ∧
      0 ≤ testLoss (1 / 2) 50 ϕ z (paperOscillatorTask a) ∧
      IsTrainedReservoirSolOn (1 / 2) (paperCouplingBar N) ω
        (rescaledEncoder (1 / 2) (paperCouplingStar N) (paperCouplingBar N) η)
        (rescaledDecoder (1 / 2) (paperCouplingStar N) (paperCouplingBar N) ϕ)
        (rescaledTrajectory (1 / 2) (paperCouplingStar N) (paperCouplingBar N) z)
        (Set.Icc 0 50) ∧
      (∀ t : ℝ,
        decodedOutput (1 / 2)
          (rescaledDecoder (1 / 2) (paperCouplingStar N) (paperCouplingBar N) ϕ)
          (rescaledTrajectory (1 / 2) (paperCouplingStar N) (paperCouplingBar N) z t) =
          decodedOutput (1 / 2) ϕ (z t)) ∧
      (∀ l : Fin 1, IntervalIntegrable
        (fun t ↦ (decodedOutput (1 / 2)
          (rescaledDecoder (1 / 2) (paperCouplingStar N) (paperCouplingBar N) ϕ)
          (rescaledTrajectory (1 / 2) (paperCouplingStar N) (paperCouplingBar N) z t) l -
            paperOscillatorTask a t l) ^ 2)
        MeasureTheory.volume 0 50) ∧
      testLoss (1 / 2) 50
        (rescaledDecoder (1 / 2) (paperCouplingStar N) (paperCouplingBar N) ϕ)
        (rescaledTrajectory (1 / 2) (paperCouplingStar N) (paperCouplingBar N) z)
        (paperOscillatorTask a) =
        testLoss (1 / 2) 50 ϕ z (paperOscillatorTask a)) ∧
    optimalTestLoss (1 / 2) 50 (paperCouplingStar N) ω (paperOscillatorTask a) =
      optimalTestLoss (1 / 2) 50 (paperCouplingBar N) ω (paperOscillatorTask a) := by
  have hk₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hk₁ : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hk_ne : (1 / 2 : ℝ) ≠ 1 := by norm_num
  have hT : (0 : ℝ) ≤ 50 := by norm_num
  have hgStar : 0 < paperCouplingStar N := paperCouplingStar_pos hN
  have hgBar : 0 < paperCouplingBar N := paperCouplingBar_pos hN
  obtain ⟨z, hz0, hz⟩ :=
    exists_isTrainedReservoirSolOn_Icc hk₀ hk₁ (paperCouplingStar N) ω η ϕ z₀ hT
  have hint := intervalIntegrable_sq_decodedOutput_sub hk₀ hT ϕ hz.continuousOn
    (continuous_paperOscillatorTask a).continuousOn
  have hdec := decodedOutput_rescaledTrajectory (k := 1 / 2) hgStar hgBar ϕ z
  refine ⟨⟨z, hz0, hz, hint, testLoss_nonneg hT ϕ hint,
    (isTrainedReservoirSolOn_rescaled_iff hk_ne hgStar hgBar ω η ϕ z (Set.Icc 0 50)).mp hz,
    hdec, fun l ↦ ?_, testLoss_rescaled hgStar hgBar ϕ z (paperOscillatorTask a)⟩,
    optimalTestLoss_eq hk_ne hgStar hgBar ω (paperOscillatorTask a)⟩
  simp_rw [hdec]
  exact hint l

/-- Concrete two-neuron ($N = 2$) instantiation of the multi-frequency oscillator benchmark on
`Papers.arxiv_2512_01006.benchmarkWeights` with amplitudes `![1, -1 / 2, 1 / 3]` and initial state
`![1, 0]`, combining trained trajectory rescaling on `[0, 50]` with Recursive Least Squares
covariance scaling analysis:
1. the target supervisor is genuinely non-constant (`t = 0` vs `t = 3`);
2. there exists a trained trajectory `z` on `[0, 50]` at $g^* = 1.1 / \sqrt{2}$ with `z 0 = ![1, 0]`
   and nonzero initial firing-rate vector `firingRateVec (1 / 2) (z 0) ≠ 0`, rescaling to a
   trajectory at $\bar{g} = 1.9 / \sqrt{2}$ with identical readout and test loss;
3. on the initial unit covariance matrix `P = 1 : Matrix (Fin 2) (Fin 2) ℝ`, rescaling `P` by
   `(paperCouplingStar 2 / paperCouplingBar 2) ^ 2` makes
   `Papers.arxiv_2512_01006.rlsDecoderUpdate` commute with
   `Papers.arxiv_2512_01006.rescaledDecoder`, whereas leaving `P = 1` unscaled produces a strictly
   different decoder update for every nonzero prediction error `e ≠ 0`. -/
theorem benchmark_oscillator_fin2_rls (η ϕ : Matrix (Fin 2) (Fin 1) ℝ) :
    paperOscillatorTask ![1, -1 / 2, 1 / 3] 0 ≠ paperOscillatorTask ![1, -1 / 2, 1 / 3] 3 ∧
    ∃ z : ℝ → Fin 2 → ℝ,
      z 0 = ![(1 : ℝ), 0] ∧
      firingRateVec (1 / 2) (z 0) ≠ 0 ∧
      IsTrainedReservoirSolOn (1 / 2) (paperCouplingStar 2) benchmarkWeights η ϕ z
        (Set.Icc 0 50) ∧
      IsTrainedReservoirSolOn (1 / 2) (paperCouplingBar 2) benchmarkWeights
        (rescaledEncoder (1 / 2) (paperCouplingStar 2) (paperCouplingBar 2) η)
        (rescaledDecoder (1 / 2) (paperCouplingStar 2) (paperCouplingBar 2) ϕ)
        (rescaledTrajectory (1 / 2) (paperCouplingStar 2) (paperCouplingBar 2) z)
        (Set.Icc 0 50) ∧
      (∀ t : ℝ,
        decodedOutput (1 / 2)
          (rescaledDecoder (1 / 2) (paperCouplingStar 2) (paperCouplingBar 2) ϕ)
          (rescaledTrajectory (1 / 2) (paperCouplingStar 2) (paperCouplingBar 2) z t) =
          decodedOutput (1 / 2) ϕ (z t)) ∧
      testLoss (1 / 2) 50
        (rescaledDecoder (1 / 2) (paperCouplingStar 2) (paperCouplingBar 2) ϕ)
        (rescaledTrajectory (1 / 2) (paperCouplingStar 2) (paperCouplingBar 2) z)
        (paperOscillatorTask ![1, -1 / 2, 1 / 3]) =
        testLoss (1 / 2) 50 ϕ z (paperOscillatorTask ![1, -1 / 2, 1 / 3]) ∧
      (∀ e : Fin 1 → ℝ,
        rlsDecoderUpdate
          ((paperCouplingStar 2 / paperCouplingBar 2) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (rescaledDecoder (1 / 2) (paperCouplingStar 2) (paperCouplingBar 2) ϕ)
          (firingRateVec (1 / 2)
            (rescaledTrajectory (1 / 2) (paperCouplingStar 2) (paperCouplingBar 2) z 0)) e =
          rescaledDecoder (1 / 2) (paperCouplingStar 2) (paperCouplingBar 2)
            (rlsDecoderUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) ϕ
              (firingRateVec (1 / 2) (z 0)) e)) ∧
      (∀ e : Fin 1 → ℝ, e ≠ 0 →
        rlsDecoderUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (rescaledDecoder (1 / 2) (paperCouplingStar 2) (paperCouplingBar 2) ϕ)
          (firingRateVec (1 / 2)
            (rescaledTrajectory (1 / 2) (paperCouplingStar 2) (paperCouplingBar 2) z 0)) e ≠
          rescaledDecoder (1 / 2) (paperCouplingStar 2) (paperCouplingBar 2)
            (rlsDecoderUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) ϕ
              (firingRateVec (1 / 2) (z 0)) e)) := by
  have hN : 0 < 2 := by norm_num
  have hgStar : 0 < paperCouplingStar 2 := paperCouplingStar_pos hN
  have hgBar : 0 < paperCouplingBar 2 := paperCouplingBar_pos hN
  obtain ⟨⟨z, hz0, hz, -, -, hy, hdec, -, hloss⟩, -⟩ :=
    benchmark_oscillator_rescaling hN benchmarkWeights η ϕ ![(1 : ℝ), 0] ![1, -1 / 2, 1 / 3]
  have hr_ne : firingRateVec (1 / 2) (z 0) ≠ 0 :=
    firingRateVec_half_ne_zero_of_zero_eq_one (by simp [hz0])
  set α : ℝ := paperCouplingBar 2 / paperCouplingStar 2
  have hα_pos : 0 < α := div_pos hgBar hgStar
  have hα_ne_one : α ≠ 1 := by
    dsimp [α]
    rw [paperCouplingBar_div_paperCouplingStar hN]
    norm_num
  have hcov_scale : (paperCouplingStar 2 / paperCouplingBar 2) ^ 2 = (α ^ 2)⁻¹ := by
    dsimp [α]
    rw [← inv_div, inv_pow]
  refine ⟨paperOscillatorTask_concrete_ne, z, hz0, hr_ne, hz, hy, hdec, hloss, ?_, ?_⟩
  · intro e
    rw [hcov_scale, rescaledDecoder_half_eq_inv_smul, rescaledDecoder_half_eq_inv_smul,
      firingRateVec_half_rescaledTrajectory hgStar hgBar]
    exact rlsDecoderUpdate_smul_inv_sq (1 : Matrix (Fin 2) (Fin 2) ℝ) ϕ
      (firingRateVec (1 / 2) (z 0)) e hα_pos.ne'
  · intro e he
    rw [rescaledDecoder_half_eq_inv_smul, rescaledDecoder_half_eq_inv_smul,
      firingRateVec_half_rescaledTrajectory hgStar hgBar]
    have hP : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg Matrix.isHermitian_one fun x ↦ by
        simp only [star_trivial, Matrix.one_mulVec]
        exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    have hPr : (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ firingRateVec (1 / 2) (z 0) ≠ 0 := by
      rwa [Matrix.one_mulVec]
    exact rlsDecoderUpdate_unscaled_ne_of_posSemidef hP ϕ hα_pos hα_ne_one hPr he

/-! ## Benchmark 2: Three-Dimensional Rössler Chaotic Supervisor Rescaling -/

/-- At initial state $(1, 0, 0)$, the Rössler vector field
`Papers.arxiv_2512_01006.paperRosslerVecField` at parameters $(1 / 5, 1 / 5, 57 / 10)$ evaluates
to $(0, 1, 1 / 5)$. -/
theorem paperRosslerVecField_initial :
    paperRosslerVecField ![(1 : ℝ), 0, 0] = ![0, 1, 1 / 5] := by
  ext i
  rw [paperRosslerVecField_def]
  fin_cases i <;> simp

/-- Three-dimensional Rössler benchmark at parameters $(1 / 5, 1 / 5, 57 / 10)$ from
$\bm{x}_0 = (1, 0, 0)$ coupled with a two-neuron ($N = 2$), $k = 1 / 2$ trained reservoir on
`Papers.arxiv_2512_01006.benchmarkWeights` from $\bm{z}_0 = (1, 2)$ with nonzero encoder and
decoder matrices `η ϕ : Matrix (Fin 2) (Fin 3) ℝ`:
1. there exist a positive horizon $T > 0$ and a trajectory `xRossler` on `[0, T]` solving
   `Papers.arxiv_2512_01006.IsRosslerSolOn (1 / 5) (1 / 5) (57 / 10)` from `![1, 0, 0]`, unique
   among all Rössler solutions on `[0, T]` with the same initial state, and genuinely non-constant
   on `[0, T]`;
2. there exist a trained reservoir trajectory `z` on `[0, T]` at
   `Papers.arxiv_2512_01006.paperCouplingStar 2` with `z 0 = ![1, 2]` and nonzero initial firing
   rate, together with a nonzero rescaled encoder/decoder pair
   $(\hat{\bm{\eta}}, \hat{\bm{\phi}})$ and trajectory `y` at
   `Papers.arxiv_2512_01006.paperCouplingBar 2` achieving identical 3D decoded readout,
   interval-integrable squared error, and identical nonnegative
   `Papers.arxiv_2512_01006.testLoss`;
3. `Papers.arxiv_2512_01006.optimalTestLoss` over `[0, T]` against `xRossler` is identical at
   `Papers.arxiv_2512_01006.paperCouplingStar 2` and
   `Papers.arxiv_2512_01006.paperCouplingBar 2`. -/
theorem benchmark_rossler_rescaling {η ϕ : Matrix (Fin 2) (Fin 3) ℝ}
    (hη : η ≠ 0) (hϕ : ϕ ≠ 0) :
    ∃ T > (0 : ℝ), ∃ xRossler : ℝ → Fin 3 → ℝ,
      xRossler 0 = ![(1 : ℝ), 0, 0] ∧
      IsRosslerSolOn (1 / 5) (1 / 5) (57 / 10) xRossler (Set.Icc 0 T) ∧
      (∀ x' : ℝ → Fin 3 → ℝ,
        x' 0 = ![(1 : ℝ), 0, 0] →
        IsRosslerSolOn (1 / 5) (1 / 5) (57 / 10) x' (Set.Icc 0 T) →
        Set.EqOn x' xRossler (Set.Icc 0 T)) ∧
      (∃ t ∈ Set.Icc 0 T, xRossler t ≠ xRossler 0) ∧
      (∃ z : ℝ → Fin 2 → ℝ,
        z 0 = ![(1 : ℝ), 2] ∧
        firingRateVec (1 / 2) (z 0) ≠ 0 ∧
        IsTrainedReservoirSolOn (1 / 2) (paperCouplingStar 2) benchmarkWeights η ϕ z
          (Set.Icc 0 T) ∧
        (∀ l : Fin 3, IntervalIntegrable
          (fun t ↦ (decodedOutput (1 / 2) ϕ (z t) l - xRossler t l) ^ 2)
          MeasureTheory.volume 0 T) ∧
        0 ≤ testLoss (1 / 2) T ϕ z xRossler ∧
        ∃ (ηHat ϕHat : Matrix (Fin 2) (Fin 3) ℝ) (y : ℝ → Fin 2 → ℝ),
          ηHat = rescaledEncoder (1 / 2) (paperCouplingStar 2) (paperCouplingBar 2) η ∧
          ϕHat = rescaledDecoder (1 / 2) (paperCouplingStar 2) (paperCouplingBar 2) ϕ ∧
          ηHat ≠ 0 ∧
          ϕHat ≠ 0 ∧
          IsTrainedReservoirSolOn (1 / 2) (paperCouplingBar 2) benchmarkWeights ηHat ϕHat y
            (Set.Icc 0 T) ∧
          y 0 = (paperCouplingStar 2 / paperCouplingBar 2) ^ (1 / ((1 / 2 : ℝ) - 1)) • z 0 ∧
          (∀ t : ℝ, decodedOutput (1 / 2) ϕHat (y t) = decodedOutput (1 / 2) ϕ (z t)) ∧
          (∀ l : Fin 3, IntervalIntegrable
            (fun t ↦ (decodedOutput (1 / 2) ϕHat (y t) l - xRossler t l) ^ 2)
            MeasureTheory.volume 0 T) ∧
          testLoss (1 / 2) T ϕHat y xRossler = testLoss (1 / 2) T ϕ z xRossler) ∧
      optimalTestLoss (1 / 2) T (paperCouplingStar 2) benchmarkWeights xRossler =
        optimalTestLoss (1 / 2) T (paperCouplingBar 2) benchmarkWeights xRossler := by
  obtain ⟨T, hT, xRossler, hx0, hxSol⟩ :=
    exists_pos_isRosslerSolOn_Icc (1 / 5) (1 / 5) (57 / 10) ![(1 : ℝ), 0, 0]
  have hnonconst : ∃ t ∈ Set.Icc 0 T, xRossler t ≠ xRossler 0 := by
    by_contra! hconst
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
    have hd1 : HasDerivWithinAt xRossler
        (rosslerVecField (1 / 5) (1 / 5) (57 / 10) (xRossler 0)) (Set.Icc 0 T) 0 :=
      isRosslerSolOn_iff.mp hxSol 0 h0_mem
    have hd2 : HasDerivWithinAt xRossler 0 (Set.Icc 0 T) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Icc 0 T) (xRossler 0)).congr hconst rfl
    have hud : UniqueDiffWithinAt ℝ (Set.Icc 0 T) 0 := uniqueDiffOn_Icc hT 0 h0_mem
    have hv0 : paperRosslerVecField ![(1 : ℝ), 0, 0] = 0 := by
      rw [paperRosslerVecField_def, ← hx0]
      simpa using DFunLike.congr_fun (hud.eq hd1 hd2) (1 : ℝ)
    have hv1 : paperRosslerVecField ![(1 : ℝ), 0, 0] 1 = 0 := congrFun hv0 1
    rw [paperRosslerVecField_initial] at hv1
    norm_num at hv1
  have hk₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hk₁ : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hk_ne : (1 / 2 : ℝ) ≠ 1 := by norm_num
  have hN : 0 < 2 := by norm_num
  have hgStar : 0 < paperCouplingStar 2 := paperCouplingStar_pos hN
  have hgBar : 0 < paperCouplingBar 2 := paperCouplingBar_pos hN
  obtain ⟨z, hz0, hz⟩ :=
    exists_isTrainedReservoirSolOn_Icc hk₀ hk₁ (paperCouplingStar 2) benchmarkWeights η ϕ
      ![(1 : ℝ), 2] hT.le
  have hr_ne : firingRateVec (1 / 2) (z 0) ≠ 0 :=
    firingRateVec_half_ne_zero_of_zero_eq_one (by simp [hz0])
  have hint := intervalIntegrable_sq_decodedOutput_sub hk₀ hT.le ϕ hz.continuousOn
    hxSol.continuousOn
  have hdec := decodedOutput_rescaledTrajectory (k := 1 / 2) hgStar hgBar ϕ z
  have hηHat_ne : rescaledEncoder (1 / 2) (paperCouplingStar 2) (paperCouplingBar 2) η ≠ 0 := by
    rw [rescaledEncoder_def]
    exact smul_ne_zero (Real.rpow_pos_of_pos (div_pos hgStar hgBar) _).ne' hη
  have hϕHat_ne : rescaledDecoder (1 / 2) (paperCouplingStar 2) (paperCouplingBar 2) ϕ ≠ 0 := by
    rw [rescaledDecoder_def]
    exact smul_ne_zero (Real.rpow_pos_of_pos (div_pos hgBar hgStar) _).ne' hϕ
  refine ⟨T, hT, xRossler, hx0, hxSol,
    fun x' hx'0 hx'Sol ↦ isRosslerSolOn_eqOn_Icc hx'Sol hxSol (hx'0.trans hx0.symm),
    hnonconst, ⟨z, hz0, hr_ne, hz, hint, testLoss_nonneg hT.le ϕ hint,
      rescaledEncoder (1 / 2) (paperCouplingStar 2) (paperCouplingBar 2) η,
      rescaledDecoder (1 / 2) (paperCouplingStar 2) (paperCouplingBar 2) ϕ,
      rescaledTrajectory (1 / 2) (paperCouplingStar 2) (paperCouplingBar 2) z,
      rfl, rfl, hηHat_ne, hϕHat_ne,
      (isTrainedReservoirSolOn_rescaled_iff hk_ne hgStar hgBar benchmarkWeights η ϕ z
        (Set.Icc 0 T)).mp hz,
      rfl, hdec, fun l ↦ ?_, testLoss_rescaled hgStar hgBar ϕ z xRossler⟩,
    optimalTestLoss_eq hk_ne hgStar hgBar benchmarkWeights xRossler⟩
  simp_rw [hdec]
  exact hint l

/-! ## Benchmark 3: Sublinear Refractory-Period Weak-Coupling Limit -/

/-- Sublinear refractory-period weak-coupling benchmark ($N = 2$, $k = 1 / 2$, $\tau = 1$,
`Papers.arxiv_2512_01006.benchmarkWeights`, $T = 1$, initial rescaled state $\bm{y}_0 = (1, 2)$,
and weak-coupling sequence $g_n = (n + 1)^{-1}$):
1. there exists a sequence of refractory trajectories `zseq n` on `[0, 1]` at couplings
   $g_n = (n + 1)^{-1}$ satisfying $g_n^{1 / (1 / 2 - 1)} \bm{z}_n(0) = (1, 2)$;
2. there exist a strictly increasing subsequence `φ : ℕ → ℕ` and a genuine non-equilibrium
   threshold power-law reservoir trajectory `y` on `[0, 1]` with `y 0 = ![1, 2]`,
   `reservoirVecField (1 / 2) 1 benchmarkWeights (y 0) ≠ 0`,
   `¬ IsReservoirEquilibrium (1 / 2) 1 benchmarkWeights (y 0)` (whose amplitude-rescaled curve
   solves the reservoir ODE at `Papers.arxiv_2512_01006.paperCouplingStar 2`), such that
   $g_{\varphi(n)}^{1 / (1 / 2 - 1)} \bm{z}_{\varphi(n)}$ converges uniformly to `y` on `[0, 1]`;
3. there exists a positive subinterval `[0, δ]` ($0 < \delta \le 1$) on which `y` remains in the
   strictly positive orthant $(0, \infty)^2$, every coupling $g > 0$ admits a refractory trajectory
   on `[0, 1]` with rescaled initial state $(1, 2)$, and every family `zg g` of refractory
   trajectories on `[0, δ]` with $g^{1 / (1 / 2 - 1)} \bm{z}_g(0) = (1, 2)$ converges uniformly on
   `[0, δ]` to `y` as $g \to 0^+$. -/
theorem benchmark_sublinear_refractory_weak_coupling :
    ∃ zseq : ℕ → ℝ → Fin 2 → ℝ,
      (∀ n : ℕ,
        (((n : ℝ) + 1)⁻¹) ^ (1 / ((1 / 2 : ℝ) - 1)) • zseq n 0 = ![(1 : ℝ), 2] ∧
        IsRefractoryReservoirSolOn (1 / 2) 1 (((n : ℝ) + 1)⁻¹) benchmarkWeights (zseq n)
          (Set.Icc 0 1)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ℝ → Fin 2 → ℝ,
        y 0 = ![(1 : ℝ), 2] ∧
        reservoirVecField (1 / 2) 1 benchmarkWeights (y 0) ≠ 0 ∧
        ¬ IsReservoirEquilibrium (1 / 2) 1 benchmarkWeights (y 0) ∧
        IsReservoirSolOn (1 / 2) 1 benchmarkWeights y (Set.Icc 0 1) ∧
        IsReservoirSolOn (1 / 2) (paperCouplingStar 2) benchmarkWeights
          (fun t ↦ (1 / paperCouplingStar 2) ^ (1 / ((1 / 2 : ℝ) - 1)) • y t)
          (Set.Icc 0 1) ∧
        TendstoUniformlyOn
          (fun n t ↦ (((φ n : ℝ) + 1)⁻¹) ^ (1 / ((1 / 2 : ℝ) - 1)) • zseq (φ n) t)
          y Filter.atTop (Set.Icc 0 1) ∧
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
          (∀ t ∈ Set.Icc 0 δ, ∀ j : Fin 2, 0 < y t j) ∧
          (∀ g > 0, ∃ zg : ℝ → Fin 2 → ℝ,
            g ^ (1 / ((1 / 2 : ℝ) - 1)) • zg 0 = ![(1 : ℝ), 2] ∧
            IsRefractoryReservoirSolOn (1 / 2) 1 g benchmarkWeights zg (Set.Icc 0 1)) ∧
          (∀ zg : ℝ → ℝ → Fin 2 → ℝ,
            (∀ g > 0,
              g ^ (1 / ((1 / 2 : ℝ) - 1)) • zg g 0 = ![(1 : ℝ), 2] ∧
              IsRefractoryReservoirSolOn (1 / 2) 1 g benchmarkWeights (zg g) (Set.Icc 0 δ)) →
            TendstoUniformlyOn
              (fun g t ↦ g ^ (1 / ((1 / 2 : ℝ) - 1)) • zg g t)
              y (nhdsWithin 0 (Set.Ioi 0)) (Set.Icc 0 δ)) := by
  have hk₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hk₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hexists_g : ∀ g > (0 : ℝ), ∃ zg : ℝ → Fin 2 → ℝ,
      g ^ (1 / ((1 / 2 : ℝ) - 1)) • zg 0 = ![(1 : ℝ), 2] ∧
      IsRefractoryReservoirSolOn (1 / 2) 1 g benchmarkWeights zg (Set.Icc 0 1) := by
    intro g hg
    obtain ⟨zg, hzg0, hzg⟩ := exists_isRefractoryReservoirSolOn_Icc hk₀ hk₁.le zero_le_one g
      benchmarkWeights (g ^ (-(1 / ((1 / 2 : ℝ) - 1))) • ![(1 : ℝ), 2]) zero_le_one
    refine ⟨zg, ?_, hzg⟩
    rw [hzg0, smul_smul, ← Real.rpow_add hg, add_neg_cancel, Real.rpow_zero, one_smul]
  let gseq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hg_pos : ∀ n : ℕ, 0 < gseq n := fun n ↦ inv_pos.mpr (by positivity)
  have hg_lim : Filter.Tendsto gseq Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  choose zseq hzseq using fun n : ℕ ↦ hexists_g (gseq n) (hg_pos n)
  obtain ⟨φ, hφ, y, hy0, hy_sol, hunif⟩ :=
    exists_subseq_tendstoUniformlyOn_refractory_zero hk₀ hk₁ zero_le_one zero_le_one
      benchmarkWeights hg_pos hg_lim (fun n ↦ (hzseq n).2)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ((hzseq n).1).symm))
  have hvec_ne : reservoirVecField (1 / 2) 1 benchmarkWeights (y 0) ≠ 0 := by
    intro hv0
    have hv : reservoirVecField (1 / 2) 1 benchmarkWeights (y 0) 0 = 0 := congrFun hv0 0
    rw [hy0, reservoirVecField_apply, Fin.sum_univ_two, benchmarkWeights_zero_zero,
      benchmarkWeights_zero_one] at hv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul] at hv
    rw [thresholdPowerLaw_of_pos zero_lt_one, thresholdPowerLaw_of_pos two_pos,
      Real.one_rpow] at hv
    have hsqrt2 : (0 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos two_pos _
    linarith
  have hnot_eq : ¬ IsReservoirEquilibrium (1 / 2) 1 benchmarkWeights (y 0) :=
    isReservoirEquilibrium_iff.not.mpr hvec_ne
  have hev0 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Icc 0 1), 0 < y t 0 :=
    ((continuous_apply 0).comp_continuousOn hy_sol.continuousOn 0 ⟨le_rfl, zero_le_one⟩).eventually
      (Ioi_mem_nhds (by simp [hy0]))
  have hev1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Icc 0 1), 0 < y t 1 :=
    ((continuous_apply 1).comp_continuousOn hy_sol.continuousOn 0 ⟨le_rfl, zero_le_one⟩).eventually
      (Ioi_mem_nhds (by simp [hy0]))
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp (hev0.and hev1)
  let δ : ℝ := min (r / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) zero_lt_one
  have hδ_le : δ ≤ 1 := min_le_right _ _
  have hy_pos : ∀ t ∈ Set.Icc 0 δ, ∀ j : Fin 2, 0 < y t j := by
    intro t ht j
    have ht1 : t ∈ Set.Icc 0 1 := ⟨ht.1, ht.2.trans hδ_le⟩
    have hdist : t ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_pos))
    have hmt : 0 < y t 0 ∧ 0 < y t 1 := hr ⟨hdist, ht1⟩
    fin_cases j
    · exact hmt.1
    · exact hmt.2
  have hy_star : IsReservoirSolOn (1 / 2) (paperCouplingStar 2) benchmarkWeights
      (fun t ↦ (1 / paperCouplingStar 2) ^ (1 / ((1 / 2 : ℝ) - 1)) • y t) (Set.Icc 0 1) :=
    (isReservoirSolOn_rescaled_iff zero_lt_one (paperCouplingStar_pos (by norm_num : 0 < 2))
      (by norm_num : (1 / 2 : ℝ) ≠ 1) benchmarkWeights y (Set.Icc 0 1)).mp hy_sol
  refine ⟨zseq, hzseq, φ, hφ, y, hy0, hvec_ne, hnot_eq, hy_sol, hy_star, hunif,
    δ, hδ_pos, hδ_le, hy_pos, hexists_g, ?_⟩
  intro zg hzg
  exact tendstoUniformlyOn_refractory_zero_of_pos_orthant hk₀ hk₁ zero_le_one hδ_pos.le
    benchmarkWeights (hy_sol.mono (Set.Icc_subset_Icc_right hδ_le)) hy_pos
    (fun g hg ↦ (hzg g hg).2)
    (fun g hg ↦ (hzg g hg).1.trans hy0.symm)

end Papers.arxiv_2512_01006
