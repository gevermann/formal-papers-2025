module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Bobrovnikov, Madison Jones,
   Shriya Prasanna, Josiah Smith, Alexei Rybkin, Efim Pelinovsky, "Reconstruction of the
   non-linear wave at a buoy from shoreline data and applications to the tsunami inverse problem
   for piece-wise sloping bathymetry", arXiv:2510.14177, https://arxiv.org/abs/2510.14177.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import PaperLib.Analysis.SpecialFunctions.BesselZero
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourier–Bessel Eigenfunction Theory and the Forward Shoreline Equation

This module formalizes the Fourier–Bessel spectral decomposition on a finite sloping beach,
the modal harmonic oscillator initial value problems, the forward hodograph potential series,
and the uniform convergence and Laplace-interchange justification from `arXiv:2510.14177` under
standard Lean axioms.

Under the Carrier–Greenspan hodograph transform and radial coordinate $\rho = \sqrt{\sigma /
\sigma_L} \in [0, 1]$, the homogenized forward boundary value problem on $[0, \sigma_L] \times
[0, \infty)$ expands in the zero-order Bessel eigenmodes $J_0(j_{k + 1} \rho)$, where $j_{k + 1}$
denotes the $(k + 1)$-th positive zero of $J_0$. Each modal amplitude $c_{k + 1}(\tau)$ solves a
forced harmonic oscillator ODE driven by $\psi_b''(\tau)$, yielding explicit Duhamel sine
convolutions for the interior hodograph fields $(\psi, \varphi)$ and the shoreline trace
$\psi_{\mathrm{sh}}(\tau) = \psi(0, \tau)$. Two-sided Sonin–Pólya and Sturm–Picone asymptotic
bounds establish $j_{k + 1} \asymp k + 1$, $a_{k + 1} \asymp (k + 1)^2$,
$|b_{k + 1}| \asymp (k + 1)^{-1 / 2}$, and $|b_{k + 1} / \sqrt{a_{k + 1}}| \asymp (k + 1)^{-3 / 2}$,
justifying uniform series convergence, boundary limits as $\sigma \to 0^+$, termwise truncated
Laplace transforms, and the first-order hodograph compatibility relation
$\partial_\tau \varphi + \partial_\sigma \psi = 0$.

## Main declarations

* `Papers.arxiv_2510_14177.besselRoot`, `Papers.arxiv_2510_14177.besselWaveNum`,
  `Papers.arxiv_2510_14177.shorelineFreq`, `Papers.arxiv_2510_14177.shorelineWeight`:
  0-indexed positive zeros $j_{k + 1}$ of $J_0$, wave-number scale $k = \sqrt{1 / (4 \sigma_L)}$,
  squared eigenfrequencies $a_{k + 1} = j_{k + 1}^2 / (4 \sigma_L)$, and modal weights
  $b_{k + 1} = -2 / (j_{k + 1} J_1(j_{k + 1}))$.
* `Papers.arxiv_2510_14177.tendsto_besselJ_div_small_arg`,
  `Papers.arxiv_2510_14177.radial_bessel_ode_besselRoot`,
  `Papers.arxiv_2510_14177.integral_mul_besselJ_zero_besselRoot`,
  `Papers.arxiv_2510_14177.shorelineWeight_eq_neg_two_div_sq_mul_integral`,
  `Papers.arxiv_2510_14177.integral_mul_besselJ_zero_orthog`: small-argument Bessel asymptotic,
  radial Bessel ODE, weighted moment identity, and Lommel orthogonality on $[0, 1]$.
* `Papers.arxiv_2510_14177.exists_besselRoot_bounds`,
  `Papers.arxiv_2510_14177.exists_shorelineFreq_bounds`,
  `Papers.arxiv_2510_14177.exists_abs_shorelineWeight_bounds`,
  `Papers.arxiv_2510_14177.exists_abs_shorelineWeight_div_sqrt_freq_bounds`,
  `Papers.arxiv_2510_14177.summable_abs_shorelineWeight_div_sqrt_freq`,
  `Papers.arxiv_2510_14177.summable_abs_shorelineWeight_div_freq`,
  `Papers.arxiv_2510_14177.summable_besselRoot_mul_abs_shorelineWeight_div_freq`: sharp two-sided
  asymptotic bounds and modal summability.
* `Papers.arxiv_2510_14177.modalCoeff`, `Papers.arxiv_2510_14177.modalIntCoeff`,
  `Papers.arxiv_2510_14177.modalCoeff_solves_ode`,
  `Papers.arxiv_2510_14177.eq_modalCoeff_of_solves_ode`,
  `Papers.arxiv_2510_14177.modalIntCoeff_eq_integral_one_sub_cos`: Duhamel modal coefficients
  $c_{k + 1}(\tau)$ and $d_{k + 1}(\tau)$, forced oscillator ODE, and IVP uniqueness.
* `Papers.arxiv_2510_14177.hodographPsi`, `Papers.arxiv_2510_14177.hodographPhi`,
  `Papers.arxiv_2510_14177.shorelinePsi`,
  `Papers.arxiv_2510_14177.tendstoUniformlyOn_shoreline_series`,
  `Papers.arxiv_2510_14177.tendstoUniformlyOn_hodographPsi_series`,
  `Papers.arxiv_2510_14177.tendsto_hodographPsi_nhdsGT_zero`,
  `Papers.arxiv_2510_14177.intervalIntegral_cexp_mul_shoreline_tsum`,
  `Papers.arxiv_2510_14177.deriv_hodographPhi_add_deriv_hodographPsi_eq_zero`: forward hodograph
  potentials, shoreline convolution series, uniform convergence, shoreline trace limit, truncated
  Laplace interchange, and first-order hodograph compatibility.

## Source correspondence

* Section 2 (`\label{sec:finite_int}`, lines 210–290 of `main.tex`):
  - Radial Bessel decomposition and wave-number parameter (lines 225–237): `besselRoot`,
    `besselWaveNum`, `radial_bessel_ode_besselRoot`, `radial_bessel_boundary`,
    `integral_mul_besselJ_zero_orthog`.
  - Modal ODE and homogeneous initial conditions (`\label{eq:cn_ode}`,
    lines 231–244): `integral_mul_besselJ_zero_besselRoot`,
    `shorelineWeight_eq_neg_two_div_sq_mul_integral`, `modalCoeff`, `modalCoeff_zero`,
    `deriv_modalCoeff`, `deriv_modalCoeff_zero`, `modalCoeff_initial_conditions`,
    `modalCoeff_solves_ode`, `modalCoeff_solves_ode_shorelineWeight`,
    `eq_modalCoeff_of_solves_ode`.
  - Forward hodograph series (`\label{eq:psi_sol}`, lines 247–259):
    `modalIntCoeff`, `modalIntCoeff_eq_integral_one_sub_cos`, `hodographPsi`, `hodographPhi`,
    `hodographPsi_right_boundary`, `hodographPsi_init`, `hodographPhi_init`,
    `deriv_hodographPhi_add_deriv_hodographPsi_eq_zero`.
  - Small-argument Bessel asymptotic and shoreline equation (`\label{discrShorelineeq}`, lines
    260–288): `shorelineFreq`, `shorelineWeight`,
    `tendsto_besselJ_div_small_arg`, `shorelinePsi`, `hodographPsi_zero_eq_shorelinePsi`,
    `tendsto_hodographPsi_nhdsGT_zero`, `continuous_shorelinePsi`.
* Appendix A (`\label{subsec:remarks}`, lines 752–765 of `main.tex`):
  - Spectral root and weight asymptotics (lines 759–763): `exists_besselRoot_bounds`,
    `exists_shorelineFreq_bounds`, `exists_abs_shorelineWeight_bounds`,
    `exists_abs_shorelineWeight_div_sqrt_freq_bounds`,
    `summable_abs_shorelineWeight_div_sqrt_freq`, `summable_abs_shorelineWeight_div_freq`,
    `summable_besselRoot_mul_abs_shorelineWeight_div_freq`.
  - Uniform convergence and swapping integration and summation (lines 754–764):
    `tendstoUniformlyOn_shoreline_series`, `tendstoUniformlyOn_hodographPsi_series`,
    `intervalIntegral_cexp_mul_shoreline_tsum`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real ContDiff

namespace Papers.arxiv_2510_14177

/-! ### 1. Bessel roots and shoreline modal constants -/

/-- The `(k + 1)`-th positive zero $j_{k + 1}$ of $J_0$, indexed from `k = 0` so that infinite
series $\sum_{n = 1}^\infty$ are represented cleanly as `∑' k : ℕ` without a dummy `0` term. -/
def besselRoot (k : ℕ) : ℝ :=
  Real.besselJZero (k + 1)

/-- Unfolding formula for `besselRoot`. -/
theorem besselRoot_def (k : ℕ) : besselRoot k = Real.besselJZero (k + 1) := by rfl

/-- The radial Bessel wave-number parameter $k = \sqrt{1 / (4 \sigma_L)}$ associated with a finite
sloping beach of hodograph length $\sigma_L$. -/
def besselWaveNum (σ_L : ℝ) : ℝ :=
  Real.sqrt (1 / (4 * σ_L))

/-- Unfolding formula for `besselWaveNum`. -/
theorem besselWaveNum_def (σ_L : ℝ) : besselWaveNum σ_L = Real.sqrt (1 / (4 * σ_L)) := by rfl

/-- Squared shoreline modal eigenfrequency $a_{k + 1} = j_{k + 1}^2 / (4 \sigma_L)$. -/
def shorelineFreq (σ_L : ℝ) (k : ℕ) : ℝ :=
  (besselRoot k) ^ 2 / (4 * σ_L)

/-- Unfolding formula for `shorelineFreq`. -/
theorem shorelineFreq_def (σ_L : ℝ) (k : ℕ) :
    shorelineFreq σ_L k = (besselRoot k) ^ 2 / (4 * σ_L) := by rfl

/-- Shoreline modal projection weight $b_{k + 1} = -2 / (j_{k + 1} J_1(j_{k + 1}))$. -/
def shorelineWeight (k : ℕ) : ℝ :=
  -2 / (besselRoot k * Real.besselJ 1 (besselRoot k))

/-- Unfolding formula for `shorelineWeight`. -/
theorem shorelineWeight_def (k : ℕ) :
    shorelineWeight k = -2 / (besselRoot k * Real.besselJ 1 (besselRoot k)) := by rfl

/-- Every `besselRoot k` is strictly positive. -/
@[simp]
theorem besselRoot_pos (k : ℕ) : 0 < besselRoot k :=
  Real.besselJZero_pos (Nat.succ_pos k)

/-- Every `besselRoot k` is nonzero. -/
@[simp]
theorem besselRoot_ne_zero (k : ℕ) : besselRoot k ≠ 0 :=
  (besselRoot_pos k).ne'

/-- Strict monotonicity of the positive zero sequence `besselRoot`. -/
theorem strictMono_besselRoot : StrictMono besselRoot :=
  fun _ _ h ↦ Real.strictMono_besselJZero (Nat.add_lt_add_right h 1)

/-- Each `besselRoot k` is a root of $J_0$. -/
@[simp, grind =]
theorem besselJ_zero_besselRoot (k : ℕ) : Real.besselJ 0 (besselRoot k) = 0 :=
  Real.besselJ_besselJZero (Nat.succ_pos k)

/-- Because positive zeros of $J_0$ are simple and $J_0' = -J_1$, $J_1(j_{k + 1}) \neq 0$. -/
@[simp]
theorem besselJ_one_besselRoot_ne_zero (k : ℕ) : Real.besselJ 1 (besselRoot k) ≠ 0 := by
  intro h
  have hd :=
    Real.deriv_besselJ_zero_ne_zero_of_eq_zero (besselRoot_pos k) (besselJ_zero_besselRoot k)
  rw [Real.deriv_besselJ_zero, h, neg_zero] at hd
  exact hd rfl

/-- Every shoreline modal weight $b_{k + 1}$ is nonzero. -/
@[simp]
theorem shorelineWeight_ne_zero (k : ℕ) : shorelineWeight k ≠ 0 :=
  div_ne_zero (by norm_num) (mul_ne_zero (besselRoot_ne_zero k) (besselJ_one_besselRoot_ne_zero k))

/-- Strict positivity of `besselWaveNum σ_L` when `0 < σ_L`. -/
theorem besselWaveNum_pos {σ_L : ℝ} (hσ : 0 < σ_L) : 0 < besselWaveNum σ_L :=
  Real.sqrt_pos.mpr (by positivity)

/-- Strict positivity of `shorelineFreq σ_L k` when `0 < σ_L`. -/
theorem shorelineFreq_pos {σ_L : ℝ} (hσ : 0 < σ_L) (k : ℕ) : 0 < shorelineFreq σ_L k := by
  rw [shorelineFreq]
  have hr : 0 < besselRoot k := besselRoot_pos k
  positivity

/-- Nonvanishing of `shorelineFreq σ_L k` when `0 < σ_L`. -/
theorem shorelineFreq_ne_zero {σ_L : ℝ} (hσ : 0 < σ_L) (k : ℕ) : shorelineFreq σ_L k ≠ 0 :=
  (shorelineFreq_pos hσ k).ne'

/-- Identity $(j_{k + 1} k)^2 = a_{k + 1}$ linking the modal ODE frequency to `shorelineFreq`. -/
@[simp, grind =]
theorem mul_besselWaveNum_sq {σ_L : ℝ} (hσ : 0 < σ_L) (k : ℕ) :
    (besselRoot k * besselWaveNum σ_L) ^ 2 = shorelineFreq σ_L k := by
  rw [besselWaveNum, shorelineFreq, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- Square-root formula $\sqrt{a_{k + 1}} = j_{k + 1} / (2 \sqrt{\sigma_L})$ for `0 < σ_L`. -/
@[simp, grind =]
theorem sqrt_shorelineFreq {σ_L : ℝ} (hσ : 0 < σ_L) (k : ℕ) :
    Real.sqrt (shorelineFreq σ_L k) = besselRoot k / (2 * Real.sqrt σ_L) := by
  have hsq : shorelineFreq σ_L k = (besselRoot k / (2 * Real.sqrt σ_L)) ^ 2 := by
    rw [shorelineFreq, div_pow, mul_pow, Real.sq_sqrt hσ.le]; ring
  have hnn : 0 ≤ besselRoot k / (2 * Real.sqrt σ_L) :=
    div_nonneg (besselRoot_pos k).le (by positivity)
  rw [hsq, Real.sqrt_sq hnn]

/-! ### 2. Small-argument Bessel asymptotic, radial ODE, moment, and Lommel orthogonality -/

/-- Small-argument asymptotic $J_\alpha(z) / \bigl(\Gamma(\alpha + 1)^{-1} (z / 2)^\alpha\bigr)
\to 1$ as $z \to 0^+$ for every real order $\alpha > -1$. -/
theorem tendsto_besselJ_div_small_arg {α : ℝ} (hα : -1 < α) :
    Tendsto (fun z : ℝ ↦ Real.besselJ α z / ((Real.Gamma (α + 1))⁻¹ * (z / 2) ^ α))
      (𝓝[>] 0) (𝓝 1) := by
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos zero_lt_two α
  have hlim :=
    (PaperLib.Real.tendsto_rpow_neg_mul_besselJ_nhdsGT_zero α).const_mul
      ((2 : ℝ) ^ α * Real.Gamma (α + 1))
  rw [mul_inv_cancel₀ (mul_ne_zero h2.ne' hG.ne')] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  have hzα : 0 < z ^ α := Real.rpow_pos_of_pos hz α
  rw [Real.rpow_neg hz.le, Real.div_rpow hz.le zero_le_two]
  field_simp [hG.ne', h2.ne', hzα.ne']

/-- Radial Bessel eigenfunction ODE: on $(0, \infty)$, $r \mapsto J_0(j_{k + 1} r)$ satisfies
$f''(\rho) + \rho^{-1} f'(\rho) = -j_{k + 1}^2 f(\rho)$. -/
theorem radial_bessel_ode_besselRoot (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    iteratedDeriv 2 (fun r ↦ Real.besselJ 0 (besselRoot k * r)) ρ +
        (1 / ρ) * deriv (fun r ↦ Real.besselJ 0 (besselRoot k * r)) ρ =
      -(besselRoot k) ^ 2 * Real.besselJ 0 (besselRoot k * ρ) := by
  have hd1 : deriv (fun r ↦ Real.besselJ 0 (besselRoot k * r)) ρ =
      besselRoot k * deriv (Real.besselJ 0) (besselRoot k * ρ) := by
    simpa using (Real.hasDerivAt_besselJ_natCast_mul 0 (besselRoot k) ρ).deriv
  have hd2 : iteratedDeriv 2 (fun r ↦ Real.besselJ 0 (besselRoot k * r)) ρ =
      (besselRoot k) ^ 2 * deriv (deriv (Real.besselJ 0)) (besselRoot k * ρ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simpa using (Real.hasDerivAt_deriv_besselJ_natCast_mul 0 (besselRoot k) ρ).deriv
  have ho := Real.besselJ_zero_ode (besselRoot k * ρ)
  rw [hd1, hd2]
  field_simp [hρ.ne']
  linear_combination ho

/-- Homogeneous Dirichlet boundary condition $J_0(j_{k + 1} \cdot 1) = 0$ at the right end
$\rho = 1$. -/
theorem radial_bessel_boundary (k : ℕ) : Real.besselJ 0 (besselRoot k * 1) = 0 := by
  rw [mul_one, besselJ_zero_besselRoot]

/-- Weighted radial moment integral $\int_0^1 \rho J_0(j_{k + 1} \rho)\,d\rho =
J_1(j_{k + 1}) / j_{k + 1}$. -/
theorem integral_mul_besselJ_zero_besselRoot (k : ℕ) :
    ∫ ρ in (0 : ℝ)..1, ρ * Real.besselJ 0 (besselRoot k * ρ) =
      Real.besselJ 1 (besselRoot k) / besselRoot k := by
  have hcont0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  set a := besselRoot k
  have ha : a ≠ 0 := besselRoot_ne_zero k
  let F : ℝ → ℝ := fun ρ ↦ (a * ρ * Real.besselJ 1 (a * ρ)) / a ^ 2
  have hF_deriv : ∀ ρ ∈ uIcc (0 : ℝ) 1, HasDerivAt F (ρ * Real.besselJ 0 (a * ρ)) ρ := fun ρ _ ↦ by
    have hcomp := (Real.hasDerivAt_mul_besselJ_one (a * ρ)).comp ρ
      (by simpa using (hasDerivAt_id' ρ).const_mul a)
    exact (hcomp.div_const (a ^ 2)).congr_deriv (by field_simp [ha])
  have hcont : Continuous (fun ρ : ℝ ↦ ρ * Real.besselJ 0 (a * ρ)) :=
    continuous_id.mul (hcont0.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont.intervalIntegrable 0 1)]
  dsimp only [F]
  rw [mul_one, mul_zero, zero_mul, zero_div, sub_zero]
  field_simp [ha]

/-- Exact identity $-\frac{2}{J_1(j_{k + 1})^2} \int_0^1 \rho J_0(j_{k + 1} \rho)\,d\rho =
b_{k + 1}$ bridging the modal ODE forcing coefficient to `shorelineWeight`. -/
theorem shorelineWeight_eq_neg_two_div_sq_mul_integral (k : ℕ) :
    -(2 / (Real.besselJ 1 (besselRoot k)) ^ 2) *
        (∫ ρ in (0 : ℝ)..1, ρ * Real.besselJ 0 (besselRoot k * ρ)) =
      shorelineWeight k := by
  rw [integral_mul_besselJ_zero_besselRoot, shorelineWeight]
  field_simp [besselRoot_ne_zero k, besselJ_one_besselRoot_ne_zero k]

/-- Lommel's weighted orthogonality relation on $[0, 1]$ for the radial Dirichlet Bessel modes:
$\int_0^1 \rho J_0(j_{k + 1} \rho) J_0(j_{m + 1} \rho)\,d\rho = \frac{1}{2} J_1(j_{k + 1})^2
\delta_{k, m}$. -/
theorem integral_mul_besselJ_zero_orthog (k m : ℕ) :
    ∫ ρ in (0 : ℝ)..1,
        ρ * Real.besselJ 0 (besselRoot k * ρ) * Real.besselJ 0 (besselRoot m * ρ) =
      if k = m then (Real.besselJ 1 (besselRoot k)) ^ 2 / 2 else 0 := by
  have hcont0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  split_ifs with hkm
  · subst hkm
    set a := besselRoot k
    have ha : a ≠ 0 := besselRoot_ne_zero k
    let H : ℝ → ℝ := fun u ↦ u ^ 2 * (Real.besselJ 0 u) ^ 2 + (u * Real.besselJ 1 u) ^ 2
    have hH : ∀ u : ℝ, HasDerivAt H (2 * u * (Real.besselJ 0 u) ^ 2) u := fun u ↦ by
      have h1 := (hasDerivAt_pow 2 u).mul ((Real.hasDerivAt_besselJ_zero u).pow 2)
      have h2 := (Real.hasDerivAt_mul_besselJ_one u).pow 2
      exact (h1.add h2).congr_deriv (by simp only [Pi.pow_apply]; ring)
    let G : ℝ → ℝ := fun ρ ↦ H (a * ρ) / (2 * a ^ 2)
    have hG_deriv : ∀ ρ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt G (ρ * Real.besselJ 0 (a * ρ) * Real.besselJ 0 (a * ρ)) ρ := fun ρ _ ↦ by
      have hcomp := (hH (a * ρ)).comp ρ (by simpa using (hasDerivAt_id' ρ).const_mul a)
      exact (hcomp.div_const (2 * a ^ 2)).congr_deriv (by field_simp [ha])
    have hint : IntervalIntegrable
        (fun ρ ↦ ρ * Real.besselJ 0 (a * ρ) * Real.besselJ 0 (a * ρ)) volume 0 1 :=
      ((continuous_id.mul (hcont0.comp (continuous_const.mul continuous_id))).mul
        (hcont0.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint]
    dsimp only [G, H]
    rw [mul_one, mul_zero, show Real.besselJ 0 a = 0 from besselJ_zero_besselRoot k]
    field_simp [ha]; ring
  · set a := besselRoot k
    set b := besselRoot m
    have hab_ne : a ^ 2 - b ^ 2 ≠ 0 := by
      have hne : a ≠ b := fun h ↦ hkm (strictMono_besselRoot.injective h)
      exact sub_ne_zero.mpr fun hsq ↦
        hne ((sq_eq_sq₀ (besselRoot_pos k).le (besselRoot_pos m).le).mp hsq)
    let fa : ℝ → ℝ := fun ρ ↦ (a * ρ) * Real.besselJ 1 (a * ρ)
    let fb : ℝ → ℝ := fun ρ ↦ (b * ρ) * Real.besselJ 1 (b * ρ)
    let ga : ℝ → ℝ := fun ρ ↦ Real.besselJ 0 (a * ρ)
    let gb : ℝ → ℝ := fun ρ ↦ Real.besselJ 0 (b * ρ)
    let W : ℝ → ℝ := fun ρ ↦ (fa ρ * gb ρ - ga ρ * fb ρ) / (a ^ 2 - b ^ 2)
    have hW_deriv : ∀ ρ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt W (ρ * Real.besselJ 0 (a * ρ) * Real.besselJ 0 (b * ρ)) ρ := fun ρ _ ↦ by
      have hfa : HasDerivAt fa (a ^ 2 * ρ * Real.besselJ 0 (a * ρ)) ρ :=
        ((Real.hasDerivAt_mul_besselJ_one (a * ρ)).comp ρ
          (by simpa using (hasDerivAt_id' ρ).const_mul a)).congr_deriv (by ring)
      have hfb : HasDerivAt fb (b ^ 2 * ρ * Real.besselJ 0 (b * ρ)) ρ :=
        ((Real.hasDerivAt_mul_besselJ_one (b * ρ)).comp ρ
          (by simpa using (hasDerivAt_id' ρ).const_mul b)).congr_deriv (by ring)
      have hga : HasDerivAt ga (-a * Real.besselJ 1 (a * ρ)) ρ :=
        ((Real.hasDerivAt_besselJ_zero (a * ρ)).comp ρ
          (by simpa using (hasDerivAt_id' ρ).const_mul a)).congr_deriv (by ring)
      have hgb : HasDerivAt gb (-b * Real.besselJ 1 (b * ρ)) ρ :=
        ((Real.hasDerivAt_besselJ_zero (b * ρ)).comp ρ
          (by simpa using (hasDerivAt_id' ρ).const_mul b)).congr_deriv (by ring)
      refine (((hfa.mul hgb).sub (hga.mul hfb)).div_const (a ^ 2 - b ^ 2)).congr_deriv ?_
      dsimp only [fa, fb, ga, gb]; field_simp [hab_ne]; ring
    have hint : IntervalIntegrable
        (fun ρ ↦ ρ * Real.besselJ 0 (a * ρ) * Real.besselJ 0 (b * ρ)) volume 0 1 :=
      ((continuous_id.mul (hcont0.comp (continuous_const.mul continuous_id))).mul
        (hcont0.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hW_deriv hint]
    simp [W, fa, fb, ga, gb, a, b, besselJ_zero_besselRoot]

/-! ### 3. Sharp two-sided asymptotic bounds and modal summability -/

/-- Two-sided linear growth bounds $c_1 (k + 1) \le j_{k + 1} \le c_2 (k + 1)$ for the positive
zeros of $J_0$. -/
theorem exists_besselRoot_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ k : ℕ, c₁ * ((k : ℝ) + 1) ≤ besselRoot k ∧ besselRoot k ≤ c₂ * ((k : ℝ) + 1) := by
  have hstep : ∀ k : ℕ, besselRoot (k + 1) ≤ besselRoot k + (Real.pi + 1) := fun k ↦ by
    obtain ⟨x, hx, hx0⟩ :=
      Real.exists_besselJ_zero_mem_Icc (show 0 < besselRoot k + 1 by linarith [besselRoot_pos k])
    have hmem : x ∈ {y : ℝ | Real.besselJZero (k + 1) < y ∧ Real.besselJ 0 y = 0} :=
      ⟨by change besselRoot k < x; linarith [hx.1], hx0⟩
    have hle : besselRoot (k + 1) ≤ x := by
      rw [besselRoot, Real.besselJZero_succ]
      exact csInf_le ⟨Real.besselJZero (k + 1), fun _ hy ↦ hy.1.le⟩ hmem
    linarith [hx.2]
  set c₂ : ℝ := max (besselRoot 0) (Real.pi + 1)
  refine ⟨3 / 4, c₂, by norm_num, lt_max_of_lt_left (besselRoot_pos 0), fun k ↦ ⟨?_, ?_⟩⟩
  · have hlow :=
      Real.sqrt_sub_quarter_sq_add_sq_le_besselJNatZero_zero (m := k + 1) (Nat.succ_pos k)
    rw [Real.besselJNatZero_zero_eq_besselJZero] at hlow
    have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) - 1 / 4 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hnn] at hlow
    change _ ≤ Real.besselJZero (k + 1)
    push_cast at hlow; linarith [Nat.cast_nonneg (α := ℝ) k]
  · induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_add, mul_one]
      exact le_max_left (besselRoot 0) (Real.pi + 1)
    | succ k ih =>
      calc besselRoot (k + 1)
          ≤ besselRoot k + (Real.pi + 1) := hstep k
        _ ≤ c₂ * ((k : ℝ) + 1) + c₂ := add_le_add ih (le_max_right _ _)
        _ = c₂ * (((k + 1 : ℕ) : ℝ) + 1) := by push_cast; ring

/-- Two-sided quadratic growth bounds $c_1 (k + 1)^2 \le a_{k + 1} \le c_2 (k + 1)^2$ for the
shoreline eigenfrequencies when $0 < \sigma_L$. -/
theorem exists_shorelineFreq_bounds {σ_L : ℝ} (hσ : 0 < σ_L) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ k : ℕ,
        c₁ * ((k : ℝ) + 1) ^ 2 ≤ shorelineFreq σ_L k ∧
          shorelineFreq σ_L k ≤ c₂ * ((k : ℝ) + 1) ^ 2 := by
  obtain ⟨d₁, d₂, hd₁, hd₂, hbd⟩ := exists_besselRoot_bounds
  refine ⟨d₁ ^ 2 / (4 * σ_L), d₂ ^ 2 / (4 * σ_L), by positivity, by positivity, fun k ↦ ?_⟩
  obtain ⟨hl, hu⟩ := hbd k
  have hsq1 : (d₁ * ((k : ℝ) + 1)) ^ 2 ≤ (besselRoot k) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hl 2
  have hsq2 : (besselRoot k) ^ 2 ≤ (d₂ * ((k : ℝ) + 1)) ^ 2 :=
    pow_le_pow_left₀ (besselRoot_pos k).le hu 2
  rw [shorelineFreq]
  exact ⟨by calc d₁ ^ 2 / (4 * σ_L) * ((k : ℝ) + 1) ^ 2
        = (d₁ * ((k : ℝ) + 1)) ^ 2 / (4 * σ_L) := by ring
      _ ≤ (besselRoot k) ^ 2 / (4 * σ_L) := div_le_div_of_nonneg_right hsq1 (by positivity),
    by calc (besselRoot k) ^ 2 / (4 * σ_L)
        ≤ (d₂ * ((k : ℝ) + 1)) ^ 2 / (4 * σ_L) := div_le_div_of_nonneg_right hsq2 (by positivity)
      _ = d₂ ^ 2 / (4 * σ_L) * ((k : ℝ) + 1) ^ 2 := by ring⟩

private lemma exists_besselRoot_mul_sq_besselJ_one_bounds :
    ∃ m₀ M₀ : ℝ, 0 < m₀ ∧ 0 < M₀ ∧
      ∀ k : ℕ,
        m₀ ^ 2 ≤ besselRoot k * (Real.besselJ 1 (besselRoot k)) ^ 2 ∧
          besselRoot k * (Real.besselJ 1 (besselRoot k)) ^ 2 ≤ M₀ ^ 2 := by
  set r₀ : ℝ := besselRoot 0
  have hr₀ : 0 < r₀ := besselRoot_pos 0
  let u : ℝ → ℝ := fun x ↦ √x * Real.besselJ 0 x
  let v : ℝ → ℝ := fun x ↦ 1 / (2 * √x) * Real.besselJ 0 x - √x * Real.besselJ 1 x
  let q : ℝ → ℝ := fun x ↦ 1 + 1 / (4 * x ^ 2)
  have huv_deriv : ∀ {x : ℝ}, 0 < x →
      HasDerivAt u (v x) x ∧ HasDerivAt v (-q x * u x) x := fun {x} hx ↦ by
    have hs : √x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hu : HasDerivAt u (v x) x :=
      ((Real.hasDerivAt_sqrt hx.ne').mul (Real.hasDerivAt_besselJ_zero x)).congr_deriv
        (by dsimp only [v]; ring)
    have hd_inv : HasDerivAt (fun y : ℝ ↦ 1 / (2 * √y)) (-(1 / (4 * x * √x))) x := by
      refine ((((Real.hasDerivAt_sqrt hx.ne').const_mul 2).inv
        (mul_ne_zero two_ne_zero hs)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ one_div (2 * √y))).congr_deriv ?_
      field_simp [hx.ne', hs]; rw [Real.sq_sqrt hx.le]; ring
    have hd_b1 : DifferentiableAt ℝ (Real.besselJ 1) x := by
      simpa using (Real.analyticAt_besselJ_natCast 1 x).differentiableAt
    have hrel : 1 * Real.besselJ 1 x + x * deriv (Real.besselJ 1) x = x * Real.besselJ 0 x :=
      ((hasDerivAt_id' x).mul hd_b1.hasDerivAt).unique (Real.hasDerivAt_mul_besselJ_one x)
    have hv : HasDerivAt v (-q x * u x) x := by
      refine ((hd_inv.mul (Real.hasDerivAt_besselJ_zero x)).sub
        ((Real.hasDerivAt_sqrt hx.ne').mul hd_b1.hasDerivAt)).congr_deriv ?_
      dsimp only [q, u]; field_simp [hx.ne', hs]; rw [Real.sq_sqrt hx.le]
      linear_combination -8 * x ^ 2 * hrel
    exact ⟨hu, hv⟩
  have hq_deriv : ∀ {x : ℝ}, 0 < x → HasDerivAt q (-(1 / (2 * x ^ 3))) x := fun {x} hx ↦ by
    have hp : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 2) (8 * x) x :=
      ((hasDerivAt_pow 2 x).const_mul 4).congr_deriv (by ring)
    refine ((hp.inv (by positivity)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ one_div (4 * y ^ 2)) |>.const_add 1).congr_deriv ?_
    field_simp [hx.ne']; ring
  let E₁ : ℝ → ℝ := fun x ↦ q x * (u x) ^ 2 + (v x) ^ 2
  let E₂ : ℝ → ℝ := fun x ↦ (u x) ^ 2 + (v x) ^ 2 / q x
  have hE₁_deriv : ∀ x ∈ Ici r₀, HasDerivAt E₁ (-(1 / (2 * x ^ 3)) * (u x) ^ 2) x :=
    fun x (hx : r₀ ≤ x) ↦ by
      have hx0 : 0 < x := hr₀.trans_le hx
      obtain ⟨hu, hv⟩ := huv_deriv hx0
      exact (((hq_deriv hx0).mul (hu.pow 2)).add (hv.pow 2)).congr_deriv
        (by simp only [Pi.pow_apply]; ring)
  have hE₂_deriv : ∀ x ∈ Ici r₀,
      HasDerivAt E₂ ((v x) ^ 2 * (1 / (2 * x ^ 3)) / (q x) ^ 2) x :=
    fun x (hx : r₀ ≤ x) ↦ by
      have hx0 : 0 < x := hr₀.trans_le hx
      have hqx : 0 < q x := by dsimp only [q]; positivity
      obtain ⟨hu, hv⟩ := huv_deriv hx0
      refine ((hu.pow 2).add ((hv.pow 2).div (hq_deriv hx0) hqx.ne')).congr_deriv ?_
      simp only [Pi.pow_apply]; field_simp [hqx.ne']; ring
  have hE₁_anti : AntitoneOn E₁ (Ici r₀) :=
    antitoneOn_of_deriv_nonpos (convex_Ici r₀)
      (fun x hx ↦ (hE₁_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hE₁_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hx0 : 0 < x := hr₀.trans_le (interior_subset hx)
        rw [(hE₁_deriv x (interior_subset hx)).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
  have hE₂_mono : MonotoneOn E₂ (Ici r₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ici r₀)
      (fun x hx ↦ (hE₂_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hE₂_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hx0 : 0 < x := hr₀.trans_le (interior_subset hx)
        rw [(hE₂_deriv x (interior_subset hx)).deriv]; positivity
  have hu_root : ∀ k : ℕ, u (besselRoot k) = 0 := fun k ↦ by simp [u, besselJ_zero_besselRoot]
  have hv_sq_root : ∀ k : ℕ, (v (besselRoot k)) ^ 2 =
      besselRoot k * (Real.besselJ 1 (besselRoot k)) ^ 2 := fun k ↦ by
    dsimp only [v]
    rw [besselJ_zero_besselRoot, mul_zero, zero_sub, neg_sq, mul_pow,
      Real.sq_sqrt (besselRoot_pos k).le]
  have hE₂_pos : 0 < E₂ r₀ := by
    dsimp only [E₂, r₀]; rw [hu_root 0, hv_sq_root 0]
    have hq0 : 0 < q (besselRoot 0) := by dsimp only [q]; positivity
    have hb1 : 0 < (Real.besselJ 1 (besselRoot 0)) ^ 2 :=
      sq_pos_of_ne_zero (besselJ_one_besselRoot_ne_zero 0)
    positivity
  have hE₁_pos : 0 < E₁ r₀ := by
    dsimp only [E₁, r₀]; rw [hu_root 0, hv_sq_root 0]
    have hb1 : 0 < (Real.besselJ 1 (besselRoot 0)) ^ 2 :=
      sq_pos_of_ne_zero (besselJ_one_besselRoot_ne_zero 0)
    positivity
  refine ⟨√(E₂ r₀), √(E₁ r₀), Real.sqrt_pos.mpr hE₂_pos, Real.sqrt_pos.mpr hE₁_pos, fun k ↦ ?_⟩
  rw [Real.sq_sqrt hE₂_pos.le, Real.sq_sqrt hE₁_pos.le]
  have hle_k : r₀ ≤ besselRoot k := strictMono_besselRoot.monotone (Nat.zero_le k)
  have h1 := hE₁_anti self_mem_Ici hle_k hle_k
  have h2 := hE₂_mono self_mem_Ici hle_k hle_k
  have hqk_ge : 1 ≤ q (besselRoot k) := by
    dsimp only [q]
    have : 0 ≤ 1 / (4 * (besselRoot k) ^ 2) := by positivity
    linarith
  have hE₁_k : E₁ (besselRoot k) = besselRoot k * (Real.besselJ 1 (besselRoot k)) ^ 2 := by
    dsimp only [E₁]; rw [hu_root k, hv_sq_root k]; ring
  have hE₂_k : E₂ (besselRoot k) =
      besselRoot k * (Real.besselJ 1 (besselRoot k)) ^ 2 / q (besselRoot k) := by
    dsimp only [E₂]; rw [hu_root k, hv_sq_root k]; ring
  rw [hE₁_k] at h1
  rw [hE₂_k] at h2
  exact ⟨h2.trans (div_le_self (mul_nonneg (besselRoot_pos k).le (sq_nonneg _)) hqk_ge), h1⟩

/-- Sharp two-sided Sonin–Pólya bounds $c_1 (k + 1)^{-1 / 2} \le |b_{k + 1}| \le
c_2 (k + 1)^{-1 / 2}$ for the shoreline modal weights. -/
theorem exists_abs_shorelineWeight_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ k : ℕ,
        c₁ * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ |shorelineWeight k| ∧
          |shorelineWeight k| ≤ c₂ * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨d₁, d₂, hd₁, hd₂, hroot⟩ := exists_besselRoot_bounds
  obtain ⟨m₀, M₀, hm₀, hM₀, hJ1⟩ := exists_besselRoot_mul_sq_besselJ_one_bounds
  refine ⟨2 / (M₀ * √d₂), 2 / (m₀ * √d₁), by positivity, by positivity, fun k ↦ ?_⟩
  obtain ⟨hr1, hr2⟩ := hroot k
  obtain ⟨hj1, hj2⟩ := hJ1 k
  set n : ℝ := (k : ℝ) + 1
  have hn : 0 < n := by positivity
  have hrk : 0 < besselRoot k := besselRoot_pos k
  have hprod_pos : 0 < besselRoot k * |Real.besselJ 1 (besselRoot k)| :=
    mul_pos hrk (abs_pos.mpr (besselJ_one_besselRoot_ne_zero k))
  have hsq_prod : (besselRoot k * |Real.besselJ 1 (besselRoot k)|) ^ 2 =
      besselRoot k * (besselRoot k * (Real.besselJ 1 (besselRoot k)) ^ 2) := by
    rw [mul_pow, sq_abs]; ring
  have hprod_le : besselRoot k * |Real.besselJ 1 (besselRoot k)| ≤ M₀ * √d₂ * √n := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hsq_prod, mul_pow, mul_pow, Real.sq_sqrt hd₂.le, Real.sq_sqrt hn.le]
    exact (mul_le_mul hr2 hj2 (by positivity) (by positivity)).trans_eq (by ring)
  have hprod_ge : m₀ * √d₁ * √n ≤ besselRoot k * |Real.besselJ 1 (besselRoot k)| := by
    refine le_of_sq_le_sq ?_ hprod_pos.le
    rw [hsq_prod, mul_pow, mul_pow, Real.sq_sqrt hd₁.le, Real.sq_sqrt hn.le]
    exact (show m₀ ^ 2 * d₁ * n = (d₁ * n) * m₀ ^ 2 by ring).trans_le
      (mul_le_mul hr1 hj1 (by positivity) hrk.le)
  have hrpow : n ^ (-(1 / 2 : ℝ)) = (√n)⁻¹ := by
    rw [Real.rpow_neg hn.le, ← Real.sqrt_eq_rpow]
  have habs : |shorelineWeight k| = 2 / (besselRoot k * |Real.besselJ 1 (besselRoot k)|) := by
    rw [shorelineWeight, abs_div, abs_neg, abs_of_pos zero_lt_two, abs_mul, abs_of_pos hrk]
  rw [habs, hrpow]
  refine ⟨?_, ?_⟩
  · calc 2 / (M₀ * √d₂) * (√n)⁻¹
        = 2 / (M₀ * √d₂ * √n) := by rw [← div_eq_mul_inv, div_div]
      _ ≤ 2 / (besselRoot k * |Real.besselJ 1 (besselRoot k)|) :=
          div_le_div_of_nonneg_left zero_le_two hprod_pos hprod_le
  · calc 2 / (besselRoot k * |Real.besselJ 1 (besselRoot k)|)
        ≤ 2 / (m₀ * √d₁ * √n) :=
          div_le_div_of_nonneg_left zero_le_two (by positivity) hprod_ge
      _ = 2 / (m₀ * √d₁) * (√n)⁻¹ := by rw [← div_div, div_eq_mul_inv]

/-- Sharp two-sided decay bounds $c_1 (k + 1)^{-3 / 2} \le |b_{k + 1} / \sqrt{a_{k + 1}}| \le
c_2 (k + 1)^{-3 / 2}$ for the shoreline convolution coefficients when $0 < \sigma_L$. -/
theorem exists_abs_shorelineWeight_div_sqrt_freq_bounds {σ_L : ℝ} (hσ : 0 < σ_L) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ k : ℕ,
        c₁ * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤
            |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)| ∧
          |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)| ≤
            c₂ * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨d₁, d₂, hd₁, hd₂, hroot⟩ := exists_besselRoot_bounds
  obtain ⟨b₁, b₂, hb₁, hb₂, hw⟩ := exists_abs_shorelineWeight_bounds
  refine ⟨2 * √σ_L * b₁ / d₂, 2 * √σ_L * b₂ / d₁, by positivity, by positivity, fun k ↦ ?_⟩
  obtain ⟨hr1, hr2⟩ := hroot k
  obtain ⟨hw1, hw2⟩ := hw k
  set n : ℝ := (k : ℝ) + 1
  have hn : 0 < n := by positivity
  have hrk : 0 < besselRoot k := besselRoot_pos k
  have hsσ : 0 < 2 * √σ_L := by positivity
  have hrew : |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)| =
      2 * √σ_L * |shorelineWeight k| / besselRoot k := by
    rw [sqrt_shorelineFreq hσ, abs_div, abs_of_pos (div_pos hrk hsσ)]
    field_simp [hrk.ne', hsσ.ne']
  have hexp : n ^ (-(1 / 2 : ℝ)) / n = n ^ (-(3 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn]; norm_num
  rw [hrew]
  constructor
  · calc 2 * √σ_L * b₁ / d₂ * n ^ (-(3 / 2 : ℝ))
        = (2 * √σ_L * (b₁ * n ^ (-(1 / 2 : ℝ)))) / (d₂ * n) := by
          rw [← hexp]
          field_simp [hd₂.ne', hn.ne']
      _ ≤ (2 * √σ_L * |shorelineWeight k|) / besselRoot k :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hw1 hsσ.le) hrk hr2
  · calc (2 * √σ_L * |shorelineWeight k|) / besselRoot k
        ≤ (2 * √σ_L * (b₂ * n ^ (-(1 / 2 : ℝ)))) / (d₁ * n) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hw2 hsσ.le) (by positivity) hr1
      _ = 2 * √σ_L * b₂ / d₁ * n ^ (-(3 / 2 : ℝ)) := by
          rw [← hexp]
          field_simp [hd₁.ne', hn.ne']

/-- Summability $\sum_{k = 0}^\infty |b_{k + 1} / \sqrt{a_{k + 1}}| < \infty$ for $0 < \sigma_L$. -/
theorem summable_abs_shorelineWeight_div_sqrt_freq {σ_L : ℝ} (hσ : 0 < σ_L) :
    Summable (fun k : ℕ ↦ |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)|) := by
  obtain ⟨_, c₂, _, _, hbd⟩ := exists_abs_shorelineWeight_div_sqrt_freq_bounds hσ
  have hp : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1))
  exact (hp.mul_left c₂).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun k ↦ (hbd k).2

/-- Summability $\sum_{k = 0}^\infty |b_{k + 1}| / a_{k + 1} < \infty$ for $0 < \sigma_L$. -/
theorem summable_abs_shorelineWeight_div_freq {σ_L : ℝ} (hσ : 0 < σ_L) :
    Summable (fun k : ℕ ↦ |shorelineWeight k| / shorelineFreq σ_L k) := by
  obtain ⟨a₁, _, ha₁, _, hfreq⟩ := exists_shorelineFreq_bounds hσ
  obtain ⟨_, b₂, _, hb₂, hw⟩ := exists_abs_shorelineWeight_bounds
  have hp : Summable (fun k : ℕ ↦ (b₂ / a₁) * ((k : ℝ) + 1) ^ (-(5 / 2 : ℝ))) := by
    refine Summable.mul_left (b₂ / a₁) ?_
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : -(5 / 2 : ℝ) < -1))
  refine hp.of_nonneg_of_le (fun k ↦ div_nonneg (abs_nonneg _) (shorelineFreq_pos hσ k).le)
    fun k ↦ ?_
  set n : ℝ := (k : ℝ) + 1
  have hn : 0 < n := by positivity
  have hexp : n ^ (-(1 / 2 : ℝ)) / n ^ 2 = n ^ (-(5 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast n 2, ← Real.rpow_neg hn.le, ← Real.rpow_add hn]
    norm_num
  calc |shorelineWeight k| / shorelineFreq σ_L k
      ≤ (b₂ * n ^ (-(1 / 2 : ℝ))) / (a₁ * n ^ 2) :=
        div_le_div₀ (by positivity) (hw k).2 (by positivity) (hfreq k).1
    _ = (b₂ / a₁) * (n ^ (-(1 / 2 : ℝ)) / n ^ 2) := by rw [div_mul_div_comm]
    _ = (b₂ / a₁) * n ^ (-(5 / 2 : ℝ)) := by rw [hexp]

/-- Summability $\sum_{k = 0}^\infty j_{k + 1} |b_{k + 1}| / a_{k + 1} < \infty$ for
$0 < \sigma_L$. -/
theorem summable_besselRoot_mul_abs_shorelineWeight_div_freq {σ_L : ℝ} (hσ : 0 < σ_L) :
    Summable (fun k : ℕ ↦ besselRoot k * |shorelineWeight k| / shorelineFreq σ_L k) := by
  refine ((summable_abs_shorelineWeight_div_sqrt_freq hσ).mul_left (2 * √σ_L)).congr fun k ↦ ?_
  have hrk : 0 < besselRoot k := besselRoot_pos k
  have hsσ : 0 < √σ_L := Real.sqrt_pos.mpr hσ
  rw [sqrt_shorelineFreq hσ, shorelineFreq, abs_div,
    abs_of_pos (div_pos hrk (mul_pos zero_lt_two hsσ))]
  field_simp [hrk.ne', hsσ.ne', hσ.ne']
  rw [Real.sq_sqrt hσ.le]; ring

/-! ### 4. Modal ODE (`c_n`, `d_n`) and forward hodograph / shoreline series -/

/-- Modal amplitude $c_{k + 1}(\tau) = \frac{b_{k + 1}}{\sqrt{a_{k + 1}}} \int_0^\tau
\sin\bigl(\sqrt{a_{k + 1}} (\tau - \xi)\bigr) \psi_b''(\xi)\,d\xi$ solving the forced radial
eigenmode ODE. -/
def modalCoeff (σ_L : ℝ) (ψ_b : ℝ → ℝ) (k : ℕ) (τ : ℝ) : ℝ :=
  (shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)) *
    ∫ ξ in (0 : ℝ)..τ,
      Real.sin (Real.sqrt (shorelineFreq σ_L k) * (τ - ξ)) * iteratedDeriv 2 ψ_b ξ

/-- Unfolding formula for `modalCoeff`. -/
theorem modalCoeff_def (σ_L : ℝ) (ψ_b : ℝ → ℝ) (k : ℕ) (τ : ℝ) :
    modalCoeff σ_L ψ_b k τ =
      (shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)) *
        ∫ ξ in (0 : ℝ)..τ,
          Real.sin (Real.sqrt (shorelineFreq σ_L k) * (τ - ξ)) * iteratedDeriv 2 ψ_b ξ := by rfl

/-- Time-integrated modal amplitude $d_{k + 1}(\tau) = \int_0^\tau c_{k + 1}(\xi)\,d\xi$ entering
the hodograph velocity potential $\varphi(\sigma, \tau)$. -/
def modalIntCoeff (σ_L : ℝ) (ψ_b : ℝ → ℝ) (k : ℕ) (τ : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..τ, modalCoeff σ_L ψ_b k ξ

/-- Unfolding formula for `modalIntCoeff`. -/
theorem modalIntCoeff_def (σ_L : ℝ) (ψ_b : ℝ → ℝ) (k : ℕ) (τ : ℝ) :
    modalIntCoeff σ_L ψ_b k τ = ∫ ξ in (0 : ℝ)..τ, modalCoeff σ_L ψ_b k ξ := by rfl

/-- Forward hodograph elevation potential $\psi(\sigma, \tau) = \sum_{k = 0}^\infty c_{k + 1}(\tau)
J_0\bigl(j_{k + 1} \sqrt{\sigma / \sigma_L}\bigr) + \psi_b(\tau)$. -/
def hodographPsi (σ_L : ℝ) (ψ_b : ℝ → ℝ) (σ τ : ℝ) : ℝ :=
  (∑' k : ℕ, modalCoeff σ_L ψ_b k τ * Real.besselJ 0 (besselRoot k * Real.sqrt (σ / σ_L))) +
    ψ_b τ

/-- Unfolding formula for `hodographPsi`. -/
theorem hodographPsi_def (σ_L : ℝ) (ψ_b : ℝ → ℝ) (σ τ : ℝ) :
    hodographPsi σ_L ψ_b σ τ =
      (∑' k : ℕ, modalCoeff σ_L ψ_b k τ * Real.besselJ 0 (besselRoot k * Real.sqrt (σ / σ_L))) +
        ψ_b τ := by rfl

/-- Forward hodograph velocity potential $\varphi(\sigma, \tau) = \frac{1}{2 \sigma_L}
\sqrt{\sigma_L / \sigma} \sum_{k = 0}^\infty j_{k + 1} d_{k + 1}(\tau)
J_1\bigl(j_{k + 1} \sqrt{\sigma / \sigma_L}\bigr)$. -/
def hodographPhi (σ_L : ℝ) (ψ_b : ℝ → ℝ) (σ τ : ℝ) : ℝ :=
  (1 / (2 * σ_L)) * Real.sqrt (σ_L / σ) *
    ∑' k : ℕ,
      besselRoot k * modalIntCoeff σ_L ψ_b k τ *
        Real.besselJ 1 (besselRoot k * Real.sqrt (σ / σ_L))

/-- Unfolding formula for `hodographPhi`. -/
theorem hodographPhi_def (σ_L : ℝ) (ψ_b : ℝ → ℝ) (σ τ : ℝ) :
    hodographPhi σ_L ψ_b σ τ =
      (1 / (2 * σ_L)) * Real.sqrt (σ_L / σ) *
        ∑' k : ℕ,
          besselRoot k * modalIntCoeff σ_L ψ_b k τ *
            Real.besselJ 1 (besselRoot k * Real.sqrt (σ / σ_L)) := by rfl

/-- Shoreline trace potential $\psi_{\mathrm{sh}}(\tau) = \sum_{k = 0}^\infty
\frac{b_{k + 1}}{\sqrt{a_{k + 1}}} \int_0^\tau \sin\bigl(\sqrt{a_{k + 1}} (\tau - \xi)\bigr)
\psi_b''(\xi)\,d\xi + \psi_b(\tau)$. -/
def shorelinePsi (σ_L : ℝ) (ψ_b : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (∑' k : ℕ,
    (shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)) *
      ∫ ξ in (0 : ℝ)..τ,
        Real.sin (Real.sqrt (shorelineFreq σ_L k) * (τ - ξ)) * iteratedDeriv 2 ψ_b ξ) +
    ψ_b τ

/-- Unfolding formula for `shorelinePsi`. -/
theorem shorelinePsi_def (σ_L : ℝ) (ψ_b : ℝ → ℝ) (τ : ℝ) :
    shorelinePsi σ_L ψ_b τ =
      (∑' k : ℕ,
        (shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)) *
          ∫ ξ in (0 : ℝ)..τ,
            Real.sin (Real.sqrt (shorelineFreq σ_L k) * (τ - ξ)) * iteratedDeriv 2 ψ_b ξ) +
        ψ_b τ := by rfl

/-- Representation of `shorelinePsi` in terms of `modalCoeff`. -/
@[simp, grind =]
theorem shorelinePsi_eq_tsum_modalCoeff (σ_L : ℝ) (ψ_b : ℝ → ℝ) (τ : ℝ) :
    shorelinePsi σ_L ψ_b τ = (∑' k : ℕ, modalCoeff σ_L ψ_b k τ) + ψ_b τ := by rfl

private lemma hasDerivAt_integral_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (fun u ↦ ∫ t in a..u, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private lemma duhamel_sin_eq (μ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (τ : ℝ) :
    ∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * f ξ =
      Real.sin (μ * τ) * (∫ ξ in (0 : ℝ)..τ, Real.cos (μ * ξ) * f ξ) -
        Real.cos (μ * τ) * (∫ ξ in (0 : ℝ)..τ, Real.sin (μ * ξ) * f ξ) := by
  have hcongr : (fun ξ ↦ Real.sin (μ * (τ - ξ)) * f ξ) =
      fun ξ ↦ Real.sin (μ * τ) * (Real.cos (μ * ξ) * f ξ) -
        Real.cos (μ * τ) * (Real.sin (μ * ξ) * f ξ) :=
    funext fun ξ ↦ by rw [show μ * (τ - ξ) = μ * τ - μ * ξ by ring, Real.sin_sub]; ring
  have hc : IntervalIntegrable (fun ξ ↦ Real.sin (μ * τ) * (Real.cos (μ * ξ) * f ξ)) volume 0 τ :=
    (by fun_prop : Continuous _).intervalIntegrable 0 τ
  have hs : IntervalIntegrable (fun ξ ↦ Real.cos (μ * τ) * (Real.sin (μ * ξ) * f ξ)) volume 0 τ :=
    (by fun_prop : Continuous _).intervalIntegrable 0 τ
  rw [hcongr, intervalIntegral.integral_sub hc hs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

private lemma duhamel_cos_eq (μ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (τ : ℝ) :
    ∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * f ξ =
      Real.cos (μ * τ) * (∫ ξ in (0 : ℝ)..τ, Real.cos (μ * ξ) * f ξ) +
        Real.sin (μ * τ) * (∫ ξ in (0 : ℝ)..τ, Real.sin (μ * ξ) * f ξ) := by
  have hcongr : (fun ξ ↦ Real.cos (μ * (τ - ξ)) * f ξ) =
      fun ξ ↦ Real.cos (μ * τ) * (Real.cos (μ * ξ) * f ξ) +
        Real.sin (μ * τ) * (Real.sin (μ * ξ) * f ξ) :=
    funext fun ξ ↦ by rw [show μ * (τ - ξ) = μ * τ - μ * ξ by ring, Real.cos_sub]; ring
  have hc : IntervalIntegrable (fun ξ ↦ Real.cos (μ * τ) * (Real.cos (μ * ξ) * f ξ)) volume 0 τ :=
    (by fun_prop : Continuous _).intervalIntegrable 0 τ
  have hs : IntervalIntegrable (fun ξ ↦ Real.sin (μ * τ) * (Real.sin (μ * ξ) * f ξ)) volume 0 τ :=
    (by fun_prop : Continuous _).intervalIntegrable 0 τ
  rw [hcongr, intervalIntegral.integral_add hc hs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

private lemma hasDerivAt_duhamel_sin (μ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (τ : ℝ) :
    HasDerivAt (fun t ↦ ∫ ξ in (0 : ℝ)..t, Real.sin (μ * (t - ξ)) * f ξ)
      (μ * ∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * f ξ) τ := by
  have hc_cont : Continuous (fun ξ ↦ Real.cos (μ * ξ) * f ξ) := by fun_prop
  have hs_cont : Continuous (fun ξ ↦ Real.sin (μ * ξ) * f ξ) := by fun_prop
  have hsin : HasDerivAt (fun t ↦ Real.sin (μ * t)) (μ * Real.cos (μ * τ)) τ :=
    (((hasDerivAt_id' τ).const_mul μ).sin).congr_deriv (by ring)
  have hcos : HasDerivAt (fun t ↦ Real.cos (μ * t)) (-μ * Real.sin (μ * τ)) τ :=
    (((hasDerivAt_id' τ).const_mul μ).cos).congr_deriv (by ring)
  refine (((hsin.mul (hasDerivAt_integral_of_continuous hc_cont 0 τ)).sub
    (hcos.mul (hasDerivAt_integral_of_continuous hs_cont 0 τ))).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simpa using duhamel_sin_eq μ hf t)).congr_deriv ?_
  rw [duhamel_cos_eq μ hf τ]; ring

private lemma hasDerivAt_duhamel_cos (μ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (τ : ℝ) :
    HasDerivAt (fun t ↦ ∫ ξ in (0 : ℝ)..t, Real.cos (μ * (t - ξ)) * f ξ)
      (f τ - μ * ∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * f ξ) τ := by
  have hc_cont : Continuous (fun ξ ↦ Real.cos (μ * ξ) * f ξ) := by fun_prop
  have hs_cont : Continuous (fun ξ ↦ Real.sin (μ * ξ) * f ξ) := by fun_prop
  have hsin : HasDerivAt (fun t ↦ Real.sin (μ * t)) (μ * Real.cos (μ * τ)) τ :=
    (((hasDerivAt_id' τ).const_mul μ).sin).congr_deriv (by ring)
  have hcos : HasDerivAt (fun t ↦ Real.cos (μ * t)) (-μ * Real.sin (μ * τ)) τ :=
    (((hasDerivAt_id' τ).const_mul μ).cos).congr_deriv (by ring)
  refine (((hcos.mul (hasDerivAt_integral_of_continuous hc_cont 0 τ)).add
    (hsin.mul (hasDerivAt_integral_of_continuous hs_cont 0 τ))).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simpa using duhamel_cos_eq μ hf t)).congr_deriv ?_
  rw [duhamel_sin_eq μ hf τ]
  linear_combination f τ * Real.cos_sq_add_sin_sq (μ * τ)

/-- Initial value $c_{k + 1}(0) = 0$. -/
@[simp, grind =]
theorem modalCoeff_zero (σ_L : ℝ) (ψ_b : ℝ → ℝ) (k : ℕ) :
    modalCoeff σ_L ψ_b k 0 = 0 := by simp [modalCoeff]

/-- Initial value $d_{k + 1}(0) = 0$. -/
@[simp, grind =]
theorem modalIntCoeff_zero (σ_L : ℝ) (ψ_b : ℝ → ℝ) (k : ℕ) :
    modalIntCoeff σ_L ψ_b k 0 = 0 := by simp [modalIntCoeff]

private lemma hasDerivAt_modalCoeff {σ_L : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ_b) (k : ℕ) (τ : ℝ) :
    HasDerivAt (modalCoeff σ_L ψ_b k)
      (shorelineWeight k *
        ∫ ξ in (0 : ℝ)..τ,
          Real.cos (Real.sqrt (shorelineFreq σ_L k) * (τ - ξ)) * iteratedDeriv 2 ψ_b ξ) τ := by
  have hf : Continuous (iteratedDeriv 2 ψ_b) := hψ.continuous_iteratedDeriv' 2
  have hμ : Real.sqrt (shorelineFreq σ_L k) ≠ 0 :=
    (Real.sqrt_pos.mpr (shorelineFreq_pos hσ k)).ne'
  refine ((hasDerivAt_duhamel_sin (Real.sqrt (shorelineFreq σ_L k)) hf τ).const_mul
    (shorelineWeight k / Real.sqrt (shorelineFreq σ_L k))).congr_deriv ?_
  field_simp [hμ]

/-- First derivative $c_{k + 1}'(\tau) = b_{k + 1} \int_0^\tau
\cos\bigl(\sqrt{a_{k + 1}} (\tau - \xi)\bigr) \psi_b''(\xi)\,d\xi$. -/
theorem deriv_modalCoeff {σ_L : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ_b)
    (k : ℕ) (τ : ℝ) :
    deriv (modalCoeff σ_L ψ_b k) τ =
      shorelineWeight k *
        ∫ ξ in (0 : ℝ)..τ,
          Real.cos (Real.sqrt (shorelineFreq σ_L k) * (τ - ξ)) * iteratedDeriv 2 ψ_b ξ :=
  (hasDerivAt_modalCoeff hσ hψ k τ).deriv

/-- Initial velocity $c_{k + 1}'(0) = 0$ for $C^2$ boundary data $\psi_b$. -/
@[simp, grind =]
theorem deriv_modalCoeff_zero {σ_L : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ_b)
    (k : ℕ) : deriv (modalCoeff σ_L ψ_b k) 0 = 0 := by
  rw [deriv_modalCoeff hσ hψ, intervalIntegral.integral_same, mul_zero]

/-- Modal initial-condition projection identities matching the homogeneous initial data
$\psi_b(0) = \psi_b'(0) = 0$. -/
theorem modalCoeff_initial_conditions {σ_L : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0) (k : ℕ) :
    modalCoeff σ_L ψ_b k 0 =
        ψ_b 0 * (2 / (Real.besselJ 1 (besselRoot k)) ^ 2) *
          (∫ ρ in (0 : ℝ)..1, ρ * Real.besselJ 0 (besselRoot k * ρ)) ∧
      deriv (modalCoeff σ_L ψ_b k) 0 =
        -deriv ψ_b 0 * (2 / (Real.besselJ 1 (besselRoot k)) ^ 2) *
          (∫ ρ in (0 : ℝ)..1, ρ * Real.besselJ 0 (besselRoot k * ρ)) := by
  simp [hψ0, hdψ0, deriv_modalCoeff_zero hσ hψ]

private lemma hasDerivAt_deriv_modalCoeff {σ_L : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ_b) (k : ℕ) (τ : ℝ) :
    HasDerivAt (deriv (modalCoeff σ_L ψ_b k))
      (shorelineWeight k * iteratedDeriv 2 ψ_b τ -
        shorelineFreq σ_L k * modalCoeff σ_L ψ_b k τ) τ := by
  have hf : Continuous (iteratedDeriv 2 ψ_b) := hψ.continuous_iteratedDeriv' 2
  have hfreq := shorelineFreq_pos hσ k
  have hμ : Real.sqrt (shorelineFreq σ_L k) ≠ 0 := (Real.sqrt_pos.mpr hfreq).ne'
  rw [funext (deriv_modalCoeff hσ hψ k)]
  refine ((hasDerivAt_duhamel_cos (Real.sqrt (shorelineFreq σ_L k)) hf τ).const_mul
    (shorelineWeight k)).congr_deriv ?_
  rw [modalCoeff]
  have hsq : Real.sqrt (shorelineFreq σ_L k) ^ 2 = shorelineFreq σ_L k :=
    Real.sq_sqrt hfreq.le
  field_simp [hμ]
  linear_combination
    -(∫ ξ in (0 : ℝ)..τ,
      Real.sin (Real.sqrt (shorelineFreq σ_L k) * (τ - ξ)) * iteratedDeriv 2 ψ_b ξ) * hsq

/-- Smoothness (`C^2`) of `modalCoeff σ_L ψ_b k` whenever `0 < σ_L` and `ContDiff ℝ 2 ψ_b`. -/
theorem contDiff_modalCoeff {σ_L : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ_b)
    (k : ℕ) : ContDiff ℝ 2 (modalCoeff σ_L ψ_b k) := by
  have hd0 : Differentiable ℝ (modalCoeff σ_L ψ_b k) :=
    fun τ ↦ (hasDerivAt_modalCoeff hσ hψ k τ).differentiableAt
  have hd1 : Differentiable ℝ (deriv (modalCoeff σ_L ψ_b k)) :=
    fun τ ↦ (hasDerivAt_deriv_modalCoeff hσ hψ k τ).differentiableAt
  have hc2 : Continuous (iteratedDeriv 2 (modalCoeff σ_L ψ_b k)) := by
    have heq : iteratedDeriv 2 (modalCoeff σ_L ψ_b k) = fun τ ↦
        shorelineWeight k * iteratedDeriv 2 ψ_b τ -
          shorelineFreq σ_L k * modalCoeff σ_L ψ_b k τ :=
      funext fun τ ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_modalCoeff hσ hψ k τ).deriv]
    rw [heq]
    exact (continuous_const.mul (hψ.continuous_iteratedDeriv' 2)).sub
      (continuous_const.mul hd0.continuous)
  refine contDiff_nat_iff_iteratedDeriv.mpr ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · interval_cases m
    · simpa [iteratedDeriv_zero] using hd0.continuous
    · simpa [iteratedDeriv_one] using hd1.continuous
    · exact hc2
  · interval_cases m
    · simpa [iteratedDeriv_zero] using hd0
    · simpa [iteratedDeriv_one] using hd1

/-- Forced harmonic oscillator ODE for `modalCoeff` in shoreline-weight form:
$c_{k + 1}''(\tau) + a_{k + 1} c_{k + 1}(\tau) = b_{k + 1} \psi_b''(\tau)$. -/
theorem modalCoeff_solves_ode_shorelineWeight {σ_L : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ_b) (k : ℕ) (τ : ℝ) :
    iteratedDeriv 2 (modalCoeff σ_L ψ_b k) τ +
        shorelineFreq σ_L k * modalCoeff σ_L ψ_b k τ =
      shorelineWeight k * iteratedDeriv 2 ψ_b τ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_modalCoeff hσ hψ k τ).deriv]
  ring

/-- Forced harmonic oscillator ODE for `modalCoeff` in weighted Bessel moment form:
$c_{k + 1}''(\tau) + (j_{k + 1} k)^2 c_{k + 1}(\tau) = -\frac{2}{J_1(j_{k + 1})^2} \psi_b''(\tau)
\int_0^1 \rho J_0(j_{k + 1} \rho)\,d\rho$. -/
theorem modalCoeff_solves_ode {σ_L : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ_b)
    (k : ℕ) (τ : ℝ) :
    iteratedDeriv 2 (modalCoeff σ_L ψ_b k) τ +
        (besselRoot k * besselWaveNum σ_L) ^ 2 * modalCoeff σ_L ψ_b k τ =
      -(2 / (Real.besselJ 1 (besselRoot k)) ^ 2) * iteratedDeriv 2 ψ_b τ *
        ∫ ρ in (0 : ℝ)..1, ρ * Real.besselJ 0 (besselRoot k * ρ) := by
  rw [mul_besselWaveNum_sq hσ, modalCoeff_solves_ode_shorelineWeight hσ hψ]
  linear_combination -iteratedDeriv 2 ψ_b τ * shorelineWeight_eq_neg_two_div_sq_mul_integral k

/-- Uniqueness of the modal ODE initial value problem: any $C^2$ function $c$ solving the forced
modal oscillator ODE with $c(0) = 0$ and $c'(0) = 0$ coincides with `modalCoeff σ_L ψ_b k`. -/
theorem eq_modalCoeff_of_solves_ode {σ_L : ℝ} (hσ : 0 < σ_L) {ψ_b c : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ_b) (k : ℕ) (hc : ContDiff ℝ 2 c)
    (hode : ∀ τ : ℝ,
      iteratedDeriv 2 c τ + (besselRoot k * besselWaveNum σ_L) ^ 2 * c τ =
        -(2 / (Real.besselJ 1 (besselRoot k)) ^ 2) * iteratedDeriv 2 ψ_b τ *
          ∫ ρ in (0 : ℝ)..1, ρ * Real.besselJ 0 (besselRoot k * ρ))
    (hc0 : c 0 = 0) (hdc0 : deriv c 0 = 0) :
    c = modalCoeff σ_L ψ_b k := by
  set c₀ := modalCoeff σ_L ψ_b k
  set a := shorelineFreq σ_L k
  have ha : 0 < a := shorelineFreq_pos hσ k
  have hc₀ : ContDiff ℝ 2 c₀ := contDiff_modalCoeff hσ hψ k
  let w : ℝ → ℝ := fun τ ↦ c τ - c₀ τ
  have hdw0 : ∀ t : ℝ, HasDerivAt w (deriv c t - deriv c₀ t) t := fun t ↦
    (hc.differentiable (by norm_num) t).hasDerivAt.fun_sub
      (hc₀.differentiable (by norm_num) t).hasDerivAt
  have hdw1 : ∀ t : ℝ, HasDerivAt (deriv w) (iteratedDeriv 2 c t - iteratedDeriv 2 c₀ t) t :=
    fun t ↦ by
      have hdc : DifferentiableAt ℝ (deriv c) t := by
        simpa [iteratedDeriv_one] using hc.differentiable_iteratedDeriv 1 (by norm_num) t
      have hdc₀ : DifferentiableAt ℝ (deriv c₀) t := by
        simpa [iteratedDeriv_one] using hc₀.differentiable_iteratedDeriv 1 (by norm_num) t
      rw [funext fun u ↦ (hdw0 u).deriv]
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hdc.hasDerivAt.fun_sub hdc₀.hasDerivAt
  let E : ℝ → ℝ := fun τ ↦ (deriv w τ) ^ 2 + a * (w τ) ^ 2
  have hE_deriv : ∀ τ : ℝ, HasDerivAt E 0 τ := fun τ ↦ by
    have h1 := hode τ
    have h2 := modalCoeff_solves_ode hσ hψ k τ
    rw [mul_besselWaveNum_sq hσ] at h1 h2
    have hsub : iteratedDeriv 2 c τ - iteratedDeriv 2 c₀ τ = -a * w τ := by
      dsimp only [w, a, c₀] at h1 h2 ⊢; linarith
    refine (((hdw1 τ).pow 2).add (((hdw0 τ).pow 2).const_mul a)).congr_deriv ?_
    simp only [hsub, (hdw0 τ).deriv]; ring
  have hE0 : E 0 = 0 := by
    simp [E, w, c₀, hc0, (hdw0 0).deriv, hdc0, deriv_modalCoeff_zero hσ hψ]
  ext τ
  have hEτ : E τ = 0 :=
    (is_const_of_deriv_eq_zero (fun t ↦ (hE_deriv t).differentiableAt)
      (fun t ↦ (hE_deriv t).deriv) τ 0).trans hE0
  dsimp only [E] at hEτ
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (deriv w τ), sq_nonneg (w τ)]))

/-- Explicit single-integral representation of `modalIntCoeff`:
$d_{k + 1}(\tau) = \frac{b_{k + 1}}{a_{k + 1}} \int_0^\tau \bigl(1 - \cos(\sqrt{a_{k + 1}}
(\tau - \xi))\bigr) \psi_b''(\xi)\,d\xi$. -/
theorem modalIntCoeff_eq_integral_one_sub_cos {σ_L : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ_b) (k : ℕ) (τ : ℝ) :
    modalIntCoeff σ_L ψ_b k τ =
      (shorelineWeight k / shorelineFreq σ_L k) *
        ∫ ξ in (0 : ℝ)..τ,
          (1 - Real.cos (Real.sqrt (shorelineFreq σ_L k) * (τ - ξ))) * iteratedDeriv 2 ψ_b ξ := by
  set μ := Real.sqrt (shorelineFreq σ_L k)
  have hfreq := shorelineFreq_pos hσ k
  have hμ : 0 < μ := Real.sqrt_pos.mpr hfreq
  have hf : Continuous (iteratedDeriv 2 ψ_b) := hψ.continuous_iteratedDeriv' 2
  let G : ℝ → ℝ := fun t ↦
    (shorelineWeight k / shorelineFreq σ_L k) *
      ∫ ξ in (0 : ℝ)..t, (1 - Real.cos (μ * (t - ξ))) * iteratedDeriv 2 ψ_b ξ
  have hG_eq : ∀ t : ℝ, G t = (shorelineWeight k / shorelineFreq σ_L k) *
      ((∫ ξ in (0 : ℝ)..t, iteratedDeriv 2 ψ_b ξ) -
        ∫ ξ in (0 : ℝ)..t, Real.cos (μ * (t - ξ)) * iteratedDeriv 2 ψ_b ξ) := fun t ↦ by
    dsimp only [G]
    congr 1
    rw [show (fun ξ ↦ (1 - Real.cos (μ * (t - ξ))) * iteratedDeriv 2 ψ_b ξ) =
      fun ξ ↦ iteratedDeriv 2 ψ_b ξ - Real.cos (μ * (t - ξ)) * iteratedDeriv 2 ψ_b ξ from
      funext fun _ ↦ by ring]
    exact intervalIntegral.integral_sub (hf.intervalIntegrable 0 t)
      ((by fun_prop : Continuous _).intervalIntegrable 0 t)
  have hG_deriv : ∀ t ∈ uIcc (0 : ℝ) τ, HasDerivAt G (modalCoeff σ_L ψ_b k t) t := fun t _ ↦ by
    have hd := ((hasDerivAt_integral_of_continuous hf 0 t).fun_sub
      (hasDerivAt_duhamel_cos μ hf t)).const_mul (shorelineWeight k / shorelineFreq σ_L k)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall hG_eq)).congr_deriv ?_
    rw [modalCoeff]
    have hsq : μ ^ 2 = shorelineFreq σ_L k := Real.sq_sqrt hfreq.le
    dsimp only [μ] at hsq ⊢
    field_simp [hμ.ne']
    linear_combination
      (∫ ξ in (0 : ℝ)..t,
        Real.sin (Real.sqrt (shorelineFreq σ_L k) * (t - ξ)) * iteratedDeriv 2 ψ_b ξ) * hsq
  rw [modalIntCoeff, intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
    ((contDiff_modalCoeff hσ hψ k).continuous.intervalIntegrable 0 τ)]
  simp [G]

private lemma abs_duhamel_sin_le {a b M : ℝ} {f : ℝ → ℝ}
    (hf_bdd : ∀ ξ ∈ Icc a b, |f ξ| ≤ M) (μ : ℝ) {τ : ℝ} (h0 : 0 ∈ Icc a b) (hτ : τ ∈ Icc a b) :
    |∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * f ξ| ≤ M * |τ| := by
  have h : ‖∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * f ξ‖ ≤ M * |τ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ ?_
    have hξ_mem : ξ ∈ Icc a b := (uIoc_subset_uIcc.trans (uIcc_subset_Icc h0 hτ)) hξ
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (hf_bdd ξ hξ_mem)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  simpa [Real.norm_eq_abs] using h

/-- Uniform convergence on $[0, T]$ of the shoreline Fourier–Bessel convolution partial sums
whenever $0 < \sigma_L$, $0 \le T$, and $|f(\xi)| \le M$ on $[0, T]$. -/
theorem tendstoUniformlyOn_shoreline_series {σ_L T M : ℝ} (hσ : 0 < σ_L) (hT : 0 ≤ T)
    {f : ℝ → ℝ} (hf_bdd : ∀ ξ ∈ Icc 0 T, |f ξ| ≤ M) :
    TendstoUniformlyOn
      (fun (N : ℕ) (τ : ℝ) ↦
        ∑ k ∈ Finset.range N,
          (shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)) *
            ∫ ξ in (0 : ℝ)..τ,
              Real.sin (Real.sqrt (shorelineFreq σ_L k) * (τ - ξ)) * f ξ)
      (fun τ : ℝ ↦
        ∑' k : ℕ,
          (shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)) *
            ∫ ξ in (0 : ℝ)..τ,
              Real.sin (Real.sqrt (shorelineFreq σ_L k) * (τ - ξ)) * f ξ)
      atTop (Icc 0 T) := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bdd 0 ⟨le_rfl, hT⟩)
  refine tendstoUniformlyOn_tsum_nat
    ((summable_abs_shorelineWeight_div_sqrt_freq hσ).mul_right (M * T)) fun k τ hτ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  have hint := abs_duhamel_sin_le hf_bdd (Real.sqrt (shorelineFreq σ_L k)) ⟨le_rfl, hT⟩ hτ
  rw [abs_of_nonneg hτ.1] at hint
  exact mul_le_mul_of_nonneg_left
    (hint.trans (mul_le_mul_of_nonneg_left hτ.2 hM)) (abs_nonneg _)

/-- Uniform convergence on $[0, \sigma_L] \times [0, T]$ of the forward hodograph potential
partial sums to `hodographPsi` whenever $0 < \sigma_L$, $0 \le T$, and $|\psi_b''(\xi)| \le M$
on $[0, T]$. -/
theorem tendstoUniformlyOn_hodographPsi_series {σ_L T M : ℝ} (hσ : 0 < σ_L) (hT : 0 ≤ T)
    {ψ_b : ℝ → ℝ} (hψ_bdd : ∀ ξ ∈ Icc 0 T, |iteratedDeriv 2 ψ_b ξ| ≤ M) :
    TendstoUniformlyOn
      (fun (N : ℕ) (p : ℝ × ℝ) ↦
        (∑ k ∈ Finset.range N,
          modalCoeff σ_L ψ_b k p.2 * Real.besselJ 0 (besselRoot k * Real.sqrt (p.1 / σ_L))) +
          ψ_b p.2)
      (fun p : ℝ × ℝ ↦ hodographPsi σ_L ψ_b p.1 p.2)
      atTop (Icc 0 σ_L ×ˢ Icc 0 T) := by
  have hM : 0 ≤ M := (abs_nonneg (iteratedDeriv 2 ψ_b 0)).trans (hψ_bdd 0 ⟨le_rfl, hT⟩)
  have htsum : TendstoUniformlyOn
      (fun (N : ℕ) (p : ℝ × ℝ) ↦
        ∑ k ∈ Finset.range N,
          modalCoeff σ_L ψ_b k p.2 * Real.besselJ 0 (besselRoot k * Real.sqrt (p.1 / σ_L)))
      (fun p : ℝ × ℝ ↦
        ∑' k : ℕ,
          modalCoeff σ_L ψ_b k p.2 * Real.besselJ 0 (besselRoot k * Real.sqrt (p.1 / σ_L)))
      atTop (Icc 0 σ_L ×ˢ Icc 0 T) := by
    refine tendstoUniformlyOn_tsum_nat
      ((summable_abs_shorelineWeight_div_sqrt_freq hσ).mul_right (M * T)) fun k p hp ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, modalCoeff, abs_mul]
    have hJ : |Real.besselJ 0 (besselRoot k * Real.sqrt (p.1 / σ_L))| ≤ 1 := by
      simpa using Real.abs_besselJ_natCast_le_one 0 (besselRoot k * Real.sqrt (p.1 / σ_L))
    have hint := abs_duhamel_sin_le hψ_bdd (Real.sqrt (shorelineFreq σ_L k)) ⟨le_rfl, hT⟩ hp.2
    rw [abs_of_nonneg hp.2.1] at hint
    have hMT := hint.trans (mul_le_mul_of_nonneg_left hp.2.2 hM)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hMT (abs_nonneg _)) hJ (abs_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  rw [Metric.tendstoUniformlyOn_iff] at htsum ⊢
  intro ε hε
  filter_upwards [htsum ε hε] with N hN p hp
  simpa [hodographPsi, dist_eq_norm] using hN p hp

/-- Right boundary evaluation $\psi(\sigma_L, \tau) = \psi_b(\tau)$ for $0 < \sigma_L$. -/
@[simp, grind =]
theorem hodographPsi_right_boundary {σ_L : ℝ} (hσ : 0 < σ_L) (ψ_b : ℝ → ℝ) (τ : ℝ) :
    hodographPsi σ_L ψ_b σ_L τ = ψ_b τ := by
  simp [hodographPsi, div_self hσ.ne']

/-- Homogeneous initial condition $\psi(\sigma, 0) = 0$ whenever $\psi_b(0) = 0$. -/
theorem hodographPsi_init {ψ_b : ℝ → ℝ} (hψ0 : ψ_b 0 = 0) (σ_L σ : ℝ) :
    hodographPsi σ_L ψ_b σ 0 = 0 := by
  simp [hodographPsi, hψ0]

/-- Homogeneous initial condition $\varphi(\sigma, 0) = 0$. -/
@[simp, grind =]
theorem hodographPhi_init (σ_L : ℝ) (ψ_b : ℝ → ℝ) (σ : ℝ) :
    hodographPhi σ_L ψ_b σ 0 = 0 := by
  simp [hodographPhi]

/-- Shoreline evaluation $\psi(0, \tau) = \psi_{\mathrm{sh}}(\tau)$. -/
@[simp, grind =]
theorem hodographPsi_zero_eq_shorelinePsi (σ_L : ℝ) (ψ_b : ℝ → ℝ) (τ : ℝ) :
    hodographPsi σ_L ψ_b 0 τ = shorelinePsi σ_L ψ_b τ := by
  simp [hodographPsi, shorelinePsi, modalCoeff]

private lemma abs_modalCoeff_le_on_Icc (σ_L : ℝ) {ψ_b : ℝ → ℝ} {R M : ℝ} (hR : 0 ≤ R)
    (hM : 0 ≤ M) (hf_bdd : ∀ ξ ∈ Icc (-R) R, |iteratedDeriv 2 ψ_b ξ| ≤ M)
    (k : ℕ) {τ : ℝ} (hτ : τ ∈ Icc (-R) R) :
    |modalCoeff σ_L ψ_b k τ| ≤
      |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)| * (M * R) := by
  rw [modalCoeff, abs_mul]
  have hint := abs_duhamel_sin_le hf_bdd
    (Real.sqrt (shorelineFreq σ_L k)) ⟨by linarith, hR⟩ hτ
  exact mul_le_mul_of_nonneg_left
    (hint.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hτ) hM)) (abs_nonneg _)

/-- Shoreline limit $\lim_{\sigma \to 0^+} \psi(\sigma, \tau) = \psi_{\mathrm{sh}}(\tau)$ for
$0 < \sigma_L$ and $C^2$ boundary data $\psi_b$. -/
theorem tendsto_hodographPsi_nhdsGT_zero {σ_L : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ_b) (τ : ℝ) :
    Tendsto (fun σ ↦ hodographPsi σ_L ψ_b σ τ) (𝓝[>] 0) (𝓝 (shorelinePsi σ_L ψ_b τ)) := by
  set R : ℝ := |τ|
  have hR : 0 ≤ R := abs_nonneg τ
  obtain ⟨ξm, _, hξm⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, by simp [R]⟩ : (Icc (-R) R).Nonempty)
    (hψ.continuous_iteratedDeriv' 2).abs.continuousOn
  set M : ℝ := |iteratedDeriv 2 ψ_b ξm|
  have hcont0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  have hcont_sum : Continuous (fun σ : ℝ ↦
      ∑' k : ℕ, modalCoeff σ_L ψ_b k τ * Real.besselJ 0 (besselRoot k * Real.sqrt (σ / σ_L))) := by
    refine continuous_tsum
      (fun k ↦ continuous_const.mul (hcont0.comp (continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_id.div_const σ_L)))))
      ((summable_abs_shorelineWeight_div_sqrt_freq hσ).mul_right (M * R)) fun k σ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hJ : |Real.besselJ 0 (besselRoot k * Real.sqrt (σ / σ_L))| ≤ 1 := by
      simpa using Real.abs_besselJ_natCast_le_one 0 (besselRoot k * Real.sqrt (σ / σ_L))
    have hm := abs_modalCoeff_le_on_Icc σ_L hR (abs_nonneg _) (fun ξ hξ ↦ hξm hξ) k
      (abs_le.mp (le_rfl : |τ| ≤ R))
    exact (mul_le_mul hm hJ (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  rw [← hodographPsi_zero_eq_shorelinePsi]
  exact (hcont_sum.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Global continuity of the shoreline trace `shorelinePsi σ_L ψ_b` on $\mathbb{R}$ when
$0 < \sigma_L$ and $\psi_b \in C^2(\mathbb{R})$. -/
theorem continuous_shorelinePsi {σ_L : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ_b) : Continuous (shorelinePsi σ_L ψ_b) := by
  refine (continuous_iff_continuousAt.mpr fun τ₀ ↦ ?_).add hψ.continuous
  set R : ℝ := |τ₀| + 1
  have hR : 0 ≤ R := by positivity
  obtain ⟨ξm, _, hξm⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, ⟨by linarith [abs_nonneg τ₀], hR⟩⟩ : (Icc (-R) R).Nonempty)
    (hψ.continuous_iteratedDeriv' 2).abs.continuousOn
  set M : ℝ := |iteratedDeriv 2 ψ_b ξm|
  have hcont_on : ContinuousOn (fun τ : ℝ ↦ ∑' k : ℕ, modalCoeff σ_L ψ_b k τ) (Icc (-R) R) := by
    refine continuousOn_tsum
      (fun k ↦ (contDiff_modalCoeff hσ hψ k).continuous.continuousOn)
      ((summable_abs_shorelineWeight_div_sqrt_freq hσ).mul_right (M * R)) fun k τ hτ ↦ ?_
    rw [Real.norm_eq_abs]
    exact abs_modalCoeff_le_on_Icc σ_L hR (abs_nonneg _) (fun ξ hξ ↦ hξm hξ) k hτ
  exact hcont_on.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le τ₀])
    (by linarith [le_abs_self τ₀]))

/-- Truncated Laplace transform interchange on $[0, T]$: for $0 < \sigma_L$, $\psi_b \in C^2$,
$0 \le T$, and $s \in \mathbb{C}$, integration against $e^{-s \tau}$ commutes with the shoreline
modal series $\sum_{k = 0}^\infty c_{k + 1}(\tau)$. -/
theorem intervalIntegral_cexp_mul_shoreline_tsum {σ_L T : ℝ} (hσ : 0 < σ_L) {ψ_b : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ_b) (hT : 0 ≤ T) (s : ℂ) :
    ∫ τ in (0 : ℝ)..T,
        Complex.exp (-s * (τ : ℂ)) * ((∑' k : ℕ, modalCoeff σ_L ψ_b k τ : ℝ) : ℂ) =
      ∑' k : ℕ, ∫ τ in (0 : ℝ)..T, Complex.exp (-s * (τ : ℂ)) * (modalCoeff σ_L ψ_b k τ : ℂ) := by
  obtain ⟨ξm, _, hξm⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr hT⟩ : (Icc 0 T).Nonempty)
    (hψ.continuous_iteratedDeriv' 2).abs.continuousOn
  set M : ℝ := |iteratedDeriv 2 ψ_b ξm|
  have hM : 0 ≤ M := abs_nonneg _
  have hexp_cont : Continuous (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ))) := by fun_prop
  obtain ⟨τm, _, hτm⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr hT⟩ : (Icc 0 T).Nonempty) hexp_cont.norm.continuousOn
  set B : ℝ := ‖Complex.exp (-s * (τm : ℂ))‖
  have hB : 0 ≤ B := norm_nonneg _
  have hdom : Summable (fun k : ℕ ↦
      B * (|shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)| * (M * T))) :=
    ((summable_abs_shorelineWeight_div_sqrt_freq hσ).mul_right (M * T)).mul_left B
  have hm_bdd : ∀ (k : ℕ) {τ : ℝ}, τ ∈ Icc 0 T →
      |modalCoeff σ_L ψ_b k τ| ≤
        |shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)| * (M * T) := fun k {τ} hτ ↦ by
    rw [modalCoeff, abs_mul]
    have hint := abs_duhamel_sin_le (fun ξ hξ ↦ hξm hξ) (Real.sqrt (shorelineFreq σ_L k))
      ⟨le_rfl, hT⟩ hτ
    rw [abs_of_nonneg hτ.1] at hint
    exact mul_le_mul_of_nonneg_left (hint.trans (mul_le_mul_of_nonneg_left hτ.2 hM)) (abs_nonneg _)
  have hhasSum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (F := fun k τ ↦ Complex.exp (-s * (τ : ℂ)) * (modalCoeff σ_L ψ_b k τ : ℂ))
    (f := fun τ ↦ Complex.exp (-s * (τ : ℂ)) * ((∑' k : ℕ, modalCoeff σ_L ψ_b k τ : ℝ) : ℂ))
    (fun k _ ↦ B * (|shorelineWeight k / Real.sqrt (shorelineFreq σ_L k)| * (M * T)))
    (fun k ↦ (hexp_cont.mul (Complex.continuous_ofReal.comp
      (contDiff_modalCoeff hσ hψ k).continuous)).aestronglyMeasurable)
    (fun k ↦ ae_of_all _ fun τ hτ ↦ by
      rw [uIoc_of_le hT] at hτ
      have hτ_mem : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hτm hτ_mem) (hm_bdd k hτ_mem) (abs_nonneg _) hB)
    (ae_of_all _ fun _ _ ↦ hdom)
    (intervalIntegrable_const (μ := volume))
    (ae_of_all _ fun τ hτ ↦ by
      rw [uIoc_of_le hT] at hτ
      have hsum_real : Summable (fun k : ℕ ↦ modalCoeff σ_L ψ_b k τ) :=
        Summable.of_norm_bounded
          ((summable_abs_shorelineWeight_div_sqrt_freq hσ).mul_right (M * T))
          fun k ↦ by rw [Real.norm_eq_abs]; exact hm_bdd k ⟨hτ.1.le, hτ.2⟩
      exact (Complex.hasSum_ofReal.mpr hsum_real.hasSum).mul_left _)
  exact hhasSum.tsum_eq.symm

private lemma modalCoeff_eq_of_iteratedDeriv_two_zero {σ_L : ℝ} (hσ : 0 < σ_L)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ_b) (hψ2 : iteratedDeriv 2 ψ_b 0 = 0) (k : ℕ) (τ : ℝ) :
    modalCoeff σ_L ψ_b k τ =
      (shorelineWeight k / shorelineFreq σ_L k) *
        (iteratedDeriv 2 ψ_b τ -
          ∫ ξ in (0 : ℝ)..τ,
            Real.cos (Real.sqrt (shorelineFreq σ_L k) * (τ - ξ)) * iteratedDeriv 3 ψ_b ξ) := by
  set μ := Real.sqrt (shorelineFreq σ_L k)
  have hfreq := shorelineFreq_pos hσ k
  have hμ : 0 < μ := Real.sqrt_pos.mpr hfreq
  have hf_diff : Differentiable ℝ (iteratedDeriv 2 ψ_b) :=
    hψ.differentiable_iteratedDeriv 2 (by norm_num)
  have hf'_cont : Continuous (iteratedDeriv 3 ψ_b) := hψ.continuous_iteratedDeriv' 3
  let P : ℝ → ℝ := fun ξ ↦ (1 / μ) * Real.cos (μ * (τ - ξ)) * iteratedDeriv 2 ψ_b ξ
  have hP_deriv : ∀ ξ ∈ uIcc (0 : ℝ) τ, HasDerivAt P
      (Real.sin (μ * (τ - ξ)) * iteratedDeriv 2 ψ_b ξ +
        (1 / μ) * Real.cos (μ * (τ - ξ)) * iteratedDeriv 3 ψ_b ξ) ξ := fun ξ _ ↦ by
    have hcos : HasDerivAt (fun u ↦ (1 / μ) * Real.cos (μ * (τ - u)))
        (Real.sin (μ * (τ - ξ))) ξ := by
      refine (((((hasDerivAt_id' ξ).const_sub τ).const_mul μ).cos).const_mul (1 / μ)).congr_deriv ?_
      field_simp [hμ.ne']
    have hdf : HasDerivAt (iteratedDeriv 2 ψ_b) (iteratedDeriv 3 ψ_b ξ) ξ := by
      have h3 : iteratedDeriv 3 ψ_b ξ = deriv (iteratedDeriv 2 ψ_b) ξ := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
      rw [h3]
      exact (hf_diff ξ).hasDerivAt
    exact (hcos.mul hdf).congr_deriv (by ring)
  have hint1 : IntervalIntegrable (fun ξ ↦ Real.sin (μ * (τ - ξ)) * iteratedDeriv 2 ψ_b ξ)
      volume 0 τ := by
    have hc : Continuous (iteratedDeriv 2 ψ_b) := hf_diff.continuous
    exact (by fun_prop : Continuous _).intervalIntegrable 0 τ
  have hint2 : IntervalIntegrable
      (fun ξ ↦ (1 / μ) * Real.cos (μ * (τ - ξ)) * iteratedDeriv 3 ψ_b ξ) volume 0 τ :=
    (by fun_prop : Continuous _).intervalIntegrable 0 τ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hconst : ∫ ξ in (0 : ℝ)..τ, (1 / μ) * Real.cos (μ * (τ - ξ)) * iteratedDeriv 3 ψ_b ξ =
      (1 / μ) * ∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * iteratedDeriv 3 ψ_b ξ := by
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul _ _
  rw [hconst, show P τ = (1 / μ) * iteratedDeriv 2 ψ_b τ by simp [P],
    show P 0 = 0 by simp [P, hψ2], sub_zero] at hftc
  have hsin_eq : ∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * iteratedDeriv 2 ψ_b ξ =
      (1 / μ) * (iteratedDeriv 2 ψ_b τ -
        ∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * iteratedDeriv 3 ψ_b ξ) := by
    linear_combination hftc
  have hsq : μ ^ 2 = shorelineFreq σ_L k := Real.sq_sqrt hfreq.le
  rw [modalCoeff]
  change (shorelineWeight k / μ) *
      (∫ ξ in (0 : ℝ)..τ, Real.sin (μ * (τ - ξ)) * iteratedDeriv 2 ψ_b ξ) =
    (shorelineWeight k / shorelineFreq σ_L k) *
      (iteratedDeriv 2 ψ_b τ -
        ∫ ξ in (0 : ℝ)..τ, Real.cos (μ * (τ - ξ)) * iteratedDeriv 3 ψ_b ξ)
  rw [hsin_eq, ← hsq]
  field_simp [hμ.ne']

/-- First-order hodograph compatibility $\partial_\tau \varphi(\sigma, \tau) +
\partial_\sigma \psi(\sigma, \tau) = 0$ on $(0, \infty) \times \mathbb{R}$ for $0 < \sigma_L$
and $\psi_b \in C^3(\mathbb{R})$ satisfying $\psi_b''(0) = 0$. -/
theorem deriv_hodographPhi_add_deriv_hodographPsi_eq_zero {σ_L σ : ℝ} (hσL : 0 < σ_L)
    (hσ : 0 < σ) {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ_b) (hψ2 : iteratedDeriv 2 ψ_b 0 = 0)
    (τ : ℝ) :
    deriv (fun τ' ↦ hodographPhi σ_L ψ_b σ τ') τ +
        deriv (fun σ' ↦ hodographPsi σ_L ψ_b σ' τ) σ = 0 := by
  have hψ_c2 : ContDiff ℝ 2 ψ_b := hψ.of_le (by norm_num)
  set R : ℝ := |τ| + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨ξ0, _, hξ0⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, ⟨by linarith, hR_pos.le⟩⟩ : (Icc (-R) R).Nonempty)
    (hψ_c2.continuous_iteratedDeriv' 2).abs.continuousOn
  obtain ⟨ξ1, _, hξ1⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, ⟨by linarith, hR_pos.le⟩⟩ : (Icc (-R) R).Nonempty)
    (hψ.continuous_iteratedDeriv' 3).abs.continuousOn
  set M₀ : ℝ := |iteratedDeriv 2 ψ_b ξ0|
  set M₁ : ℝ := |iteratedDeriv 3 ψ_b ξ1|
  set K : ℝ := M₀ + M₁ * R
  have hK_nn : 0 ≤ K := add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hR_pos.le)
  have hmc_bdd : ∀ (k : ℕ) {t : ℝ}, t ∈ Ioo (-R) R →
      |modalCoeff σ_L ψ_b k t| ≤ (|shorelineWeight k| / shorelineFreq σ_L k) * K := by
    intro k t ht
    have hsf := shorelineFreq_pos hσL k
    rw [modalCoeff_eq_of_iteratedDeriv_two_zero hσL hψ hψ2, abs_mul, abs_div, abs_of_pos hsf]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg _) hsf.le)
    have ht_Icc : t ∈ Icc (-R) R := ⟨ht.1.le, ht.2.le⟩
    have hint : ‖∫ ξ in (0 : ℝ)..t,
        Real.cos (Real.sqrt (shorelineFreq σ_L k) * (t - ξ)) * iteratedDeriv 3 ψ_b ξ‖ ≤
        M₁ * |t - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ ?_
      have hξ_Icc : ξ ∈ Icc (-R) R :=
        (uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨by linarith, hR_pos.le⟩ ht_Icc)) hξ
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one _) (hξ1 hξ_Icc)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul M₁)
    rw [Real.norm_eq_abs, sub_zero] at hint
    exact (abs_sub _ _).trans (add_le_add (hξ0 ht_Icc)
      (hint.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht_Icc) (abs_nonneg _))))
  have hsum_root : Summable (fun k : ℕ ↦
      K * (besselRoot k * |shorelineWeight k| / shorelineFreq σ_L k)) :=
    (summable_besselRoot_mul_abs_shorelineWeight_div_freq hσL).mul_left K
  have hτ_mem : τ ∈ Ioo (-R) R :=
    ⟨by dsimp only [R]; linarith [neg_abs_le τ], by dsimp only [R]; linarith [le_abs_self τ]⟩
  have h0_mem : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR_pos⟩
  set r := Real.sqrt (σ / σ_L)
  have hd_phi : HasDerivAt (fun τ' ↦ hodographPhi σ_L ψ_b σ τ')
      ((1 / (2 * σ_L)) * Real.sqrt (σ_L / σ) *
        ∑' k : ℕ, besselRoot k * modalCoeff σ_L ψ_b k τ * Real.besselJ 1 (besselRoot k * r)) τ := by
    have htsum := hasDerivAt_tsum_of_isPreconnected
      (g := fun k τ' ↦ besselRoot k * modalIntCoeff σ_L ψ_b k τ' *
        Real.besselJ 1 (besselRoot k * r))
      (g' := fun k τ' ↦ besselRoot k * modalCoeff σ_L ψ_b k τ' *
        Real.besselJ 1 (besselRoot k * r))
      hsum_root isOpen_Ioo isPreconnected_Ioo
      (fun k τ' _ ↦ ((hasDerivAt_integral_of_continuous
        (contDiff_modalCoeff hσL hψ_c2 k).continuous 0 τ').const_mul (besselRoot k)).mul_const
        (Real.besselJ 1 (besselRoot k * r)))
      (fun k τ' hτ' ↦ by
        have hsf := shorelineFreq_pos hσL k
        have hrk := besselRoot_pos k
        have hJ1 : |Real.besselJ 1 (besselRoot k * r)| ≤ 1 := by
          simpa using Real.abs_besselJ_natCast_le_one 1 (besselRoot k * r)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hrk]
        calc besselRoot k * |modalCoeff σ_L ψ_b k τ'| * |Real.besselJ 1 (besselRoot k * r)|
            ≤ besselRoot k * ((|shorelineWeight k| / shorelineFreq σ_L k) * K) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hmc_bdd k hτ') hrk.le) hJ1 (abs_nonneg _)
                (mul_nonneg hrk.le (mul_nonneg (div_nonneg (abs_nonneg _) hsf.le) hK_nn))
          _ = K * (besselRoot k * |shorelineWeight k| / shorelineFreq σ_L k) := by ring)
      h0_mem (by simp) hτ_mem
    exact htsum.const_mul ((1 / (2 * σ_L)) * Real.sqrt (σ_L / σ))
  set σ₀ : ℝ := min (σ / 2) (σ_L / 2)
  have hσ₀_pos : 0 < σ₀ := lt_min (half_pos hσ) (half_pos hσL)
  have hσ_mem : σ ∈ Ioi σ₀ := (min_le_left _ _).trans_lt (half_lt_self hσ)
  have hσL_mem : σ_L ∈ Ioi σ₀ := (min_le_right _ _).trans_lt (half_lt_self hσL)
  set Cσ : ℝ := 1 / (2 * σ_L * Real.sqrt (σ₀ / σ_L))
  have hCσ_pos : 0 < Cσ := by positivity
  have hd_psi : HasDerivAt (fun σ' ↦ hodographPsi σ_L ψ_b σ' τ)
      (∑' k : ℕ,
        -(modalCoeff σ_L ψ_b k τ * besselRoot k * Real.besselJ 1 (besselRoot k * r)) /
          (2 * σ_L * r)) σ := by
    have htsum := hasDerivAt_tsum_of_isPreconnected
      (u := fun k : ℕ ↦
        (Cσ * K) * (besselRoot k * |shorelineWeight k| / shorelineFreq σ_L k))
      (g := fun k σ' ↦
        modalCoeff σ_L ψ_b k τ * Real.besselJ 0 (besselRoot k * Real.sqrt (σ' / σ_L)))
      (g' := fun k σ' ↦
        -(modalCoeff σ_L ψ_b k τ * besselRoot k *
            Real.besselJ 1 (besselRoot k * Real.sqrt (σ' / σ_L))) /
          (2 * σ_L * Real.sqrt (σ' / σ_L)))
      ((summable_besselRoot_mul_abs_shorelineWeight_div_freq hσL).mul_left (Cσ * K))
      isOpen_Ioi isPreconnected_Ioi
      (fun k σ' (hσ' : σ₀ < σ') ↦ by
        have hσ'_pos : 0 < σ' := hσ₀_pos.trans hσ'
        have hq_pos : 0 < σ' / σ_L := div_pos hσ'_pos hσL
        have harg : HasDerivAt (fun y : ℝ ↦ besselRoot k * Real.sqrt (y / σ_L))
            (besselRoot k * (1 / (2 * Real.sqrt (σ' / σ_L)) * (1 / σ_L))) σ' :=
          (((Real.hasDerivAt_sqrt hq_pos.ne').comp σ'
            ((hasDerivAt_id' σ').div_const σ_L)).const_mul (besselRoot k)).congr_deriv
            (by simp [one_div])
        refine (((Real.hasDerivAt_besselJ_zero _).comp σ' harg).const_mul
          (modalCoeff σ_L ψ_b k τ)).congr_deriv ?_
        have hsq_ne : Real.sqrt (σ' / σ_L) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
        field_simp [hσL.ne', hsq_ne])
      (fun k σ' (hσ' : σ₀ < σ') ↦ by
        have hσ'_pos : 0 < σ' := hσ₀_pos.trans hσ'
        have hsf := shorelineFreq_pos hσL k
        have hrk := besselRoot_pos k
        have hden_pos : 0 < 2 * σ_L * Real.sqrt (σ' / σ_L) := by positivity
        have hden_le : 2 * σ_L * Real.sqrt (σ₀ / σ_L) ≤ 2 * σ_L * Real.sqrt (σ' / σ_L) :=
          mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hσ'.le hσL.le)) (by positivity)
        have hinv_le : 1 / (2 * σ_L * Real.sqrt (σ' / σ_L)) ≤ Cσ :=
          one_div_le_one_div_of_le (by positivity) hden_le
        have hJ1 : |Real.besselJ 1 (besselRoot k * Real.sqrt (σ' / σ_L))| ≤ 1 := by
          simpa using Real.abs_besselJ_natCast_le_one 1 (besselRoot k * Real.sqrt (σ' / σ_L))
        have hupp_nn : 0 ≤ (|shorelineWeight k| / shorelineFreq σ_L k) * K * besselRoot k :=
          mul_nonneg (mul_nonneg (div_nonneg (abs_nonneg _) hsf.le) hK_nn) hrk.le
        rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos hrk,
          abs_of_pos hden_pos, div_eq_mul_inv, ← one_div]
        calc |modalCoeff σ_L ψ_b k τ| * besselRoot k *
                |Real.besselJ 1 (besselRoot k * Real.sqrt (σ' / σ_L))| *
                (1 / (2 * σ_L * Real.sqrt (σ' / σ_L)))
            ≤ ((|shorelineWeight k| / shorelineFreq σ_L k) * K * besselRoot k * 1) * Cσ :=
              mul_le_mul
                (mul_le_mul (mul_le_mul_of_nonneg_right (hmc_bdd k hτ_mem) hrk.le)
                  hJ1 (abs_nonneg _) hupp_nn)
                hinv_le (one_div_nonneg.mpr hden_pos.le) (mul_nonneg hupp_nn zero_le_one)
          _ = (Cσ * K) * (besselRoot k * |shorelineWeight k| / shorelineFreq σ_L k) := by ring)
      hσL_mem (by simp [div_self hσL.ne']) hσ_mem
    exact htsum.add_const (ψ_b τ)
  rw [hd_phi.deriv, hd_psi.deriv]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hσ hσL)
  have hsqrt_inv : Real.sqrt (σ_L / σ) = 1 / r := by
    dsimp only [r]
    rw [show σ_L / σ = (σ / σ_L)⁻¹ by rw [inv_div], Real.sqrt_inv, one_div]
  have hfactor : ∀ k : ℕ,
      -(modalCoeff σ_L ψ_b k τ * besselRoot k * Real.besselJ 1 (besselRoot k * r)) /
          (2 * σ_L * r) =
        -((1 / (2 * σ_L)) * Real.sqrt (σ_L / σ)) *
          (besselRoot k * modalCoeff σ_L ψ_b k τ * Real.besselJ 1 (besselRoot k * r)) := fun k ↦ by
    rw [hsqrt_inv]
    field_simp [hσL.ne', hr_pos.ne']
  simp_rw [hfactor, tsum_mul_left]
  ring

end Papers.arxiv_2510_14177

end
