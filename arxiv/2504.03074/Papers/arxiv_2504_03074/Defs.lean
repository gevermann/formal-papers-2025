module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Appelo, Jeffrey W. Banks, William D.
   Henshaw, Donald W. Schwendeman, "An Optimal O(N) Helmholtz Solver for Complex Geometry using
   WaveHoltz and Overset Grids", arXiv:2504.03074, https://arxiv.org/abs/2504.03074. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CosineFilter
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Nat.Choose.Central

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Shared Definitions for WaveHoltz Helmholtz Solvers on Overset Grids

This module defines the paper-specific discrete difference operators, time-stepping correction
formulas, discrete $\mathrm{sinc}$ kernel, high-order second-derivative stencil coefficients,
pollution error estimate, points-per-wavelength rule of thumb, and effective convergence rate
from `arXiv:2504.03074`. Continuous and discrete cosine time-averaging filters reuse the
canonical upstream definitions `Real.cosineFilter`, `Real.discreteCosineFilter`,
`Real.uniformTrapWeight`, `Real.trapezoidalCosSum`, and `Real.optimalDiscreteFilterAlpha`.

## Main declarations

* `Papers.arxiv_2504_03074.waveHoltzPeriod`, `Papers.arxiv_2504_03074.waveHoltzFinalTime`:
  fundamental period $T = 2\pi / \omega$ and multi-period integration horizon $\bar{T} = N_p T$.
* `Papers.arxiv_2504_03074.secondOrderDiff`, `Papers.arxiv_2504_03074.centeredDiff`:
  standard divided-difference operators $D_+ D_-$ and $D_0$.
* `Papers.arxiv_2504_03074.discreteSinc`: discrete $\mathrm{sinc}_d(z, T)$ kernel for uniform
  trapezoidal quadrature with $N_t$ steps.
* `Papers.arxiv_2504_03074.explicitTimeStep`, `Papers.arxiv_2504_03074.explicitModifiedFreq`,
  `Papers.arxiv_2504_03074.explicitAdjustedEig`: explicit time-stepping dispersion correction
  parameters $\Delta t$, $\omega_e$, and $\lambda^e_{h,m}$.
* `Papers.arxiv_2504_03074.implicitTimeStep`, `Papers.arxiv_2504_03074.implicitModifiedFreq`,
  `Papers.arxiv_2504_03074.implicitAdjustedEig`: implicit time-stepping dispersion correction
  parameters $\Delta t$, $\omega_i$, and $\lambda^i_{h,m}$.
* `Papers.arxiv_2504_03074.secondDerivCoeff`,
  `Papers.arxiv_2504_03074.highOrderSecondDiffSymbol`,
  `Papers.arxiv_2504_03074.pollutionErrorApprox`, `Papers.arxiv_2504_03074.ppwRule`,
  `Papers.arxiv_2504_03074.effectiveConvRate`: high-order second-derivative coefficients $b_\mu$,
  truncated Fourier symbol, pollution error estimate $\mathcal{E}_p$, points-per-wavelength rule
  $\mathrm{PPW}_p$, and effective convergence rate $\mathrm{ECR}$.

## Source correspondence

* `preliminaries.tex`:
  `waveHoltzPeriod`, `waveHoltzFinalTime`.
* `discreteAnalysis.tex`,
  `timeCorrections.tex`, `discreteBeta.tex`: `secondOrderDiff`, `centeredDiff`, `discreteSinc`,
  `explicitTimeStep`,
  `explicitModifiedFreq`, `explicitAdjustedEig`, `implicitTimeStep`, `implicitModifiedFreq`,
  `implicitAdjustedEig`.
* `pollution.tex`,
  `discreteDispersion.tex`,
  `numericalResults.tex`:
  `secondDerivCoeff`, `highOrderSecondDiffSymbol`, `pollutionErrorApprox`, `ppwRule`,
  `effectiveConvRate`.

## Formalization Notes

None (shared definitions module; compiled-source discrepancies are documented in
`README.md#formalization-notes` and witnessed in `ErrataCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2504_03074

/-! ### Continuous WaveHoltz periods -/

/-- Fundamental time period $T = 2\pi / \omega$ associated with frequency $\omega$. -/
noncomputable def waveHoltzPeriod (ω : ℝ) : ℝ :=
  2 * Real.pi / ω

theorem waveHoltzPeriod_def : waveHoltzPeriod = fun ω ↦ 2 * Real.pi / ω := by rfl

@[simp]
theorem waveHoltzPeriod_apply (ω : ℝ) : waveHoltzPeriod ω = 2 * Real.pi / ω := by rfl

/-- Multi-period WaveHoltz integration horizon $\bar{T} = N_p T = 2\pi N_p / \omega$. -/
noncomputable def waveHoltzFinalTime (ω : ℝ) (Np : ℕ) : ℝ :=
  (Np : ℝ) * waveHoltzPeriod ω

theorem waveHoltzFinalTime_def :
    waveHoltzFinalTime = fun (ω : ℝ) (Np : ℕ) ↦ (Np : ℝ) * waveHoltzPeriod ω := by rfl

@[simp]
theorem waveHoltzFinalTime_apply (ω : ℝ) (Np : ℕ) :
    waveHoltzFinalTime ω Np = (Np : ℝ) * (2 * Real.pi / ω) := by rfl

/-- Positivity of `waveHoltzPeriod` for $\omega > 0$. -/
theorem waveHoltzPeriod_pos {ω : ℝ} (hω : 0 < ω) : 0 < waveHoltzPeriod ω :=
  div_pos (mul_pos two_pos Real.pi_pos) hω

/-- Positivity of `waveHoltzFinalTime` for $\omega > 0$ and $N_p \ge 1$. -/
theorem waveHoltzFinalTime_pos {ω : ℝ} {Np : ℕ} (hω : 0 < ω) (hNp : 1 ≤ Np) :
    0 < waveHoltzFinalTime ω Np := by
  rw [waveHoltzFinalTime_apply]
  have hNp_pos : (0 : ℝ) < Np := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hNp)
  exact mul_pos hNp_pos (div_pos (mul_pos two_pos Real.pi_pos) hω)

/-- The identity $\omega \bar{T} = 2\pi N_p$ for $\omega \neq 0$. -/
theorem mul_waveHoltzFinalTime {ω : ℝ} (hω : ω ≠ 0) (Np : ℕ) :
    ω * waveHoltzFinalTime ω Np = 2 * Real.pi * Np := by
  rw [waveHoltzFinalTime_apply]
  field_simp [hω]

/-! ### Finite-difference operators in time and space -/

/-- Second-order centered divided-difference operator
$D_+ D_- W^n = (W^{n+1} - 2 W^n + W^{n-1}) / h^2$. -/
noncomputable def secondOrderDiff (h : ℝ) (W : ℤ → ℝ) (n : ℤ) : ℝ :=
  (W (n + 1) - 2 * W n + W (n - 1)) / h ^ 2

theorem secondOrderDiff_def :
    secondOrderDiff = fun h W n ↦ (W (n + 1) - 2 * W n + W (n - 1)) / h ^ 2 := by rfl

@[simp]
theorem secondOrderDiff_apply (h : ℝ) (W : ℤ → ℝ) (n : ℤ) :
    secondOrderDiff h W n = (W (n + 1) - 2 * W n + W (n - 1)) / h ^ 2 := by rfl

/-- First-order centered divided-difference operator
$D_0 W^n = (W^{n+1} - W^{n-1}) / (2 h)$. -/
noncomputable def centeredDiff (h : ℝ) (W : ℤ → ℝ) (n : ℤ) : ℝ :=
  (W (n + 1) - W (n - 1)) / (2 * h)

theorem centeredDiff_def :
    centeredDiff = fun h W n ↦ (W (n + 1) - W (n - 1)) / (2 * h) := by rfl

@[simp]
theorem centeredDiff_apply (h : ℝ) (W : ℤ → ℝ) (n : ℤ) :
    centeredDiff h W n = (W (n + 1) - W (n - 1)) / (2 * h) := by rfl

/-- Action of `secondOrderDiff` on a cosine wave $n \mapsto \cos(\theta n)$. -/
theorem secondOrderDiff_cos (h θ : ℝ) (n : ℤ) :
    secondOrderDiff h (fun k ↦ Real.cos (θ * (k : ℝ))) n =
      -(4 * Real.sin (θ / 2) ^ 2 / h ^ 2) * Real.cos (θ * (n : ℝ)) := by
  rw [secondOrderDiff_apply]
  have h1 : θ * ((n + 1 : ℤ) : ℝ) = θ * (n : ℝ) + θ := by push_cast; ring
  have h2 : θ * ((n - 1 : ℤ) : ℝ) = θ * (n : ℝ) - θ := by push_cast; ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2)
    have hsq := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith
  rw [hcos]
  ring

/-- Symmetry characterization of zero centered difference at $n = 0$. -/
theorem centeredDiff_zero_eq_zero_iff {h : ℝ} (hh : h ≠ 0) (W : ℤ → ℝ) :
    centeredDiff h W 0 = 0 ↔ W 1 = W (-1) := by
  rw [centeredDiff_apply]
  simp only [zero_add, zero_sub, div_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero, hh, or_self,
    or_false, sub_eq_zero]

/-! ### Discrete sinc kernel -/

/-- Discrete $\mathrm{sinc}_d(z, T)$ function arising from uniform $N_t$-step trapezoidal
quadrature over $[0, T]$ with step $\Delta t = T / N_t$, extended continuously at
$\sin(z\Delta t / 2) = 0$ (value $1$) and $\cos(z\Delta t / 2) = 0$ (value $0$). -/
noncomputable def discreteSinc (z T : ℝ) (Nt : ℕ) : ℝ :=
  if Real.sin (z * (T / (Nt : ℝ)) / 2) = 0 then 1
  else if Real.cos (z * (T / (Nt : ℝ)) / 2) = 0 then 0
  else Real.sin (z * T) / (T * (Real.tan (z * (T / (Nt : ℝ)) / 2) / ((T / (Nt : ℝ)) / 2)))

theorem discreteSinc_def :
    discreteSinc = fun (z T : ℝ) (Nt : ℕ) ↦
      if Real.sin (z * (T / (Nt : ℝ)) / 2) = 0 then 1
      else if Real.cos (z * (T / (Nt : ℝ)) / 2) = 0 then 0
      else Real.sin (z * T) / (T * (Real.tan (z * (T / (Nt : ℝ)) / 2) / ((T / (Nt : ℝ)) / 2))) :=
  by rfl

@[simp]
theorem discreteSinc_zero (T : ℝ) (Nt : ℕ) : discreteSinc 0 T Nt = 1 := by
  rw [discreteSinc]
  simp

/-- Closed formula for `discreteSinc` away from the removable singularities of $\tan$. -/
theorem discreteSinc_of_sin_ne_zero_of_cos_ne_zero {z T : ℝ} {Nt : ℕ}
    (hsin : Real.sin (z * (T / (Nt : ℝ)) / 2) ≠ 0)
    (hcos : Real.cos (z * (T / (Nt : ℝ)) / 2) ≠ 0) :
    discreteSinc z T Nt =
      Real.sin (z * T) / (T * (Real.tan (z * (T / (Nt : ℝ)) / 2) / ((T / (Nt : ℝ)) / 2))) := by
  rw [discreteSinc, ite_eq_right_iff.mpr (fun h ↦ absurd h hsin),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hcos)]

/-- Exact equivalence between `discreteSinc` and the normalized uniform trapezoidal cosine sum
`Real.trapezoidalCosSum` for every $N_t \ge 1$, $T \neq 0$, and $z \in \mathbb{R}$. -/
theorem discreteSinc_eq_trapezoidalCosSum_div {T : ℝ} {Nt : ℕ}
    (hNt : 1 ≤ Nt) (hT : T ≠ 0) (z : ℝ) :
    discreteSinc z T Nt = (1 / (Nt : ℝ)) * Real.trapezoidalCosSum Nt (z * (T / (Nt : ℝ))) := by
  have hNt_pos : (0 : ℝ) < Nt := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hNt)
  have hNt_ne : (Nt : ℝ) ≠ 0 := ne_of_gt hNt_pos
  have hNdt : (Nt : ℝ) * (z * (T / (Nt : ℝ))) = z * T := by
    field_simp [hNt_ne]
  rw [discreteSinc]
  split_ifs with hsin hcos
  · rw [Real.sin_eq_zero_iff] at hsin
    obtain ⟨k, hk⟩ := hsin
    have hψ : ∃ k : ℤ, z * (T / (Nt : ℝ)) = 2 * Real.pi * k := ⟨k, by linarith⟩
    rw [Real.trapezoidalCosSum_of_mul_eq_two_pi_int hNt hψ]
    field_simp [hNt_ne]
  · have hprod := Real.two_mul_sin_half_mul_trapezoidalCosSum hNt (z * (T / (Nt : ℝ)))
    rw [hcos, mul_zero] at hprod
    have hsum_zero : Real.trapezoidalCosSum Nt (z * (T / (Nt : ℝ))) = 0 := by
      have h2sin : 2 * Real.sin (z * (T / (Nt : ℝ)) / 2) ≠ 0 := mul_ne_zero two_ne_zero hsin
      exact (mul_eq_zero.mp hprod).resolve_left h2sin
    rw [hsum_zero, mul_zero]
  · rw [Real.trapezoidalCosSum_eq_sin_div_two_mul_tan hNt hsin hcos, hNdt]
    have htan_ne : Real.tan (z * (T / (Nt : ℝ)) / 2) ≠ 0 := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_ne_zero hsin hcos
    field_simp [hT, hNt_ne, htan_ne]

/-! ### Explicit and implicit time-stepping dispersion corrections -/

/-- Corrected explicit time-step size $\Delta t = \frac{2}{\omega}\sin(\pi / N_t)$ for $N_t$ steps
per modified period. -/
noncomputable def explicitTimeStep (ω : ℝ) (Nt : ℕ) : ℝ :=
  (2 / ω) * Real.sin (Real.pi / (Nt : ℝ))

theorem explicitTimeStep_def :
    explicitTimeStep = fun (ω : ℝ) (Nt : ℕ) ↦ (2 / ω) * Real.sin (Real.pi / (Nt : ℝ)) := by rfl

@[simp]
theorem explicitTimeStep_apply (ω : ℝ) (Nt : ℕ) :
    explicitTimeStep ω Nt = (2 / ω) * Real.sin (Real.pi / (Nt : ℝ)) := by rfl

/-- Modified forcing frequency $\omega_e = 2\pi / (N_t \Delta t)$ for explicit time-stepping. -/
noncomputable def explicitModifiedFreq (ω : ℝ) (Nt : ℕ) : ℝ :=
  2 * Real.pi / ((Nt : ℝ) * explicitTimeStep ω Nt)

theorem explicitModifiedFreq_def :
    explicitModifiedFreq =
      fun (ω : ℝ) (Nt : ℕ) ↦ 2 * Real.pi / ((Nt : ℝ) * explicitTimeStep ω Nt) := by rfl

@[simp]
theorem explicitModifiedFreq_apply (ω : ℝ) (Nt : ℕ) :
    explicitModifiedFreq ω Nt = 2 * Real.pi / ((Nt : ℝ) * explicitTimeStep ω Nt) := by rfl

/-- Adjusted discrete eigenvalue $\lambda^e = \frac{2}{\Delta t}\arcsin(\lambda\Delta t / 2)$
for explicit time-stepping. -/
noncomputable def explicitAdjustedEig (dt lam : ℝ) : ℝ :=
  (2 / dt) * Real.arcsin (lam * dt / 2)

theorem explicitAdjustedEig_def :
    explicitAdjustedEig = fun dt lam ↦ (2 / dt) * Real.arcsin (lam * dt / 2) := by rfl

@[simp]
theorem explicitAdjustedEig_apply (dt lam : ℝ) :
    explicitAdjustedEig dt lam = (2 / dt) * Real.arcsin (lam * dt / 2) := by rfl

/-- Corrected implicit time-step size
$\Delta t = \frac{1}{\omega}\sqrt{2 / \cos(2\pi / N_t) - 2}$ for $N_t \ge 5$ steps per period. -/
noncomputable def implicitTimeStep (ω : ℝ) (Nt : ℕ) : ℝ :=
  (1 / ω) * Real.sqrt (2 / Real.cos (2 * Real.pi / (Nt : ℝ)) - 2)

theorem implicitTimeStep_def :
    implicitTimeStep =
      fun (ω : ℝ) (Nt : ℕ) ↦ (1 / ω) * Real.sqrt (2 / Real.cos (2 * Real.pi / (Nt : ℝ)) - 2) :=
  by rfl

@[simp]
theorem implicitTimeStep_apply (ω : ℝ) (Nt : ℕ) :
    implicitTimeStep ω Nt =
      (1 / ω) * Real.sqrt (2 / Real.cos (2 * Real.pi / (Nt : ℝ)) - 2) := by rfl

/-- Modified forcing frequency $\omega_i = 2\pi / (N_t \Delta t)$ for implicit time-stepping. -/
noncomputable def implicitModifiedFreq (ω : ℝ) (Nt : ℕ) : ℝ :=
  2 * Real.pi / ((Nt : ℝ) * implicitTimeStep ω Nt)

theorem implicitModifiedFreq_def :
    implicitModifiedFreq =
      fun (ω : ℝ) (Nt : ℕ) ↦ 2 * Real.pi / ((Nt : ℝ) * implicitTimeStep ω Nt) := by rfl

@[simp]
theorem implicitModifiedFreq_apply (ω : ℝ) (Nt : ℕ) :
    implicitModifiedFreq ω Nt = 2 * Real.pi / ((Nt : ℝ) * implicitTimeStep ω Nt) := by rfl

/-- Adjusted discrete eigenvalue
$\lambda^i = \frac{1}{\Delta t}\arccos\bigl(1 / (1 + (\lambda\Delta t)^2 / 2)\bigr)$
for implicit time-stepping. -/
noncomputable def implicitAdjustedEig (dt lam : ℝ) : ℝ :=
  (1 / dt) * Real.arccos (1 / (1 + (lam * dt) ^ 2 / 2))

theorem implicitAdjustedEig_def :
    implicitAdjustedEig =
      fun dt lam ↦ (1 / dt) * Real.arccos (1 / (1 + (lam * dt) ^ 2 / 2)) := by rfl

@[simp]
theorem implicitAdjustedEig_apply (dt lam : ℝ) :
    implicitAdjustedEig dt lam = (1 / dt) * Real.arccos (1 / (1 + (lam * dt) ^ 2 / 2)) := by rfl

/-! ### High-order finite-difference coefficients, pollution estimate, and PPW rule -/

/-- Closed-form coefficient
$b_\mu = \frac{2}{(\mu + 1)^2 \binom{2\mu + 2}{\mu + 1}}$ in the high-order centered
second-derivative series expansion. -/
noncomputable def secondDerivCoeff (μ : ℕ) : ℝ :=
  2 / (((μ + 1 : ℕ) : ℝ) ^ 2 * ((μ + 1).centralBinom : ℝ))

theorem secondDerivCoeff_def :
    secondDerivCoeff =
      fun μ ↦ 2 / (((μ + 1 : ℕ) : ℝ) ^ 2 * ((μ + 1).centralBinom : ℝ)) := by rfl

@[simp]
theorem secondDerivCoeff_apply (μ : ℕ) :
    secondDerivCoeff μ = 2 / (((μ + 1 : ℕ) : ℝ) ^ 2 * ((μ + 1).centralBinom : ℝ)) := by rfl

/-- Positivity of `secondDerivCoeff μ` for every $\mu \in \mathbb{N}$. -/
theorem secondDerivCoeff_pos (μ : ℕ) : 0 < secondDerivCoeff μ := by
  rw [secondDerivCoeff_apply]
  have h1 : (0 : ℝ) < (μ + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos μ)
  have h2 : (0 : ℝ) < (μ + 1).centralBinom := Nat.cast_pos.mpr (Nat.centralBinom_pos (μ + 1))
  exact div_pos two_pos (mul_pos (pow_pos h1 2) h2)

/-- Truncated Fourier symbol
$P_m(\theta) = \sum_{\mu=0}^{m-1} b_\mu \bigl(4\sin^2(\theta/2)\bigr)^{\mu+1}$
of the order-$2m$ centered finite-difference approximation to $-\partial_x^2$. -/
noncomputable def highOrderSecondDiffSymbol (m : ℕ) (θ : ℝ) : ℝ :=
  ∑ μ ∈ Finset.range m, secondDerivCoeff μ * (4 * Real.sin (θ / 2) ^ 2) ^ (μ + 1)

theorem highOrderSecondDiffSymbol_def :
    highOrderSecondDiffSymbol =
      fun m θ ↦ ∑ μ ∈ Finset.range m,
        secondDerivCoeff μ * (4 * Real.sin (θ / 2) ^ 2) ^ (μ + 1) := by rfl

@[simp]
theorem highOrderSecondDiffSymbol_apply (m : ℕ) (θ : ℝ) :
    highOrderSecondDiffSymbol m θ =
      ∑ μ ∈ Finset.range m, secondDerivCoeff μ * (4 * Real.sin (θ / 2) ^ 2) ^ (μ + 1) := by rfl

/-- Leading-order relative phase/pollution error estimate
$\mathcal{E}_p = \frac{1}{2} b_{p/2} (k L) (k \Delta x)^p$ for an even order $p$. -/
noncomputable def pollutionErrorApprox (p : ℕ) (k L dx : ℝ) : ℝ :=
  (1 / 2) * secondDerivCoeff (p / 2) * (k * L) * (k * dx) ^ p

theorem pollutionErrorApprox_def :
    pollutionErrorApprox =
      fun p k L dx ↦ (1 / 2) * secondDerivCoeff (p / 2) * (k * L) * (k * dx) ^ p := by rfl

@[simp]
theorem pollutionErrorApprox_apply (p : ℕ) (k L dx : ℝ) :
    pollutionErrorApprox p k L dx =
      (1 / 2) * secondDerivCoeff (p / 2) * (k * L) * (k * dx) ^ p := by rfl

/-- Points-per-wavelength rule of thumb
$\mathrm{PPW}_p = 2\pi (\pi b_{p/2})^{1/p} (N_\Lambda / \varepsilon)^{1/p}$. -/
noncomputable def ppwRule (p : ℕ) (NLam eps : ℝ) : ℝ :=
  2 * Real.pi * (Real.pi * secondDerivCoeff (p / 2)) ^ ((1 : ℝ) / (p : ℝ)) *
    (NLam / eps) ^ ((1 : ℝ) / (p : ℝ))

theorem ppwRule_def :
    ppwRule = fun p NLam eps ↦
      2 * Real.pi * (Real.pi * secondDerivCoeff (p / 2)) ^ ((1 : ℝ) / (p : ℝ)) *
        (NLam / eps) ^ ((1 : ℝ) / (p : ℝ)) := by rfl

@[simp]
theorem ppwRule_apply (p : ℕ) (NLam eps : ℝ) :
    ppwRule p NLam eps =
      2 * Real.pi * (Real.pi * secondDerivCoeff (p / 2)) ^ ((1 : ℝ) / (p : ℝ)) *
        (NLam / eps) ^ ((1 : ℝ) / (p : ℝ)) := by rfl

/-- Effective convergence rate $\mathrm{ECR} = \mathrm{CR}^{1 / N_p}$ normalized per period. -/
noncomputable def effectiveConvRate (cr : ℝ) (Np : ℕ) : ℝ :=
  cr ^ ((1 : ℝ) / (Np : ℝ))

theorem effectiveConvRate_def :
    effectiveConvRate = fun (cr : ℝ) (Np : ℕ) ↦ cr ^ ((1 : ℝ) / (Np : ℝ)) := by rfl

@[simp]
theorem effectiveConvRate_apply (cr : ℝ) (Np : ℕ) :
    effectiveConvRate cr Np = cr ^ ((1 : ℝ) / (Np : ℝ)) := by rfl

end Papers.arxiv_2504_03074
