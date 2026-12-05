module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen-Long Jin, Irene Martinez, "Monotone
   three-dimensional surface and equivalent formulations of the generalized bathtub model",
   arXiv:2505.10014 (v1), https://arxiv.org/abs/2505.10014v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10014.Defs
public import Papers.arxiv_2505_10014.MonotoneSurface
public import Papers.arxiv_2505_10014.NumericalMethod

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Analytical Benchmark Example of the Generalized Bathtub Model

This module formalizes Section 5.2 of `arXiv:2505.10014v1` under standard Lean axioms. We define
the benchmark road network ($L = 10$ lane-miles, piecewise speed-density relation $V(\rho)$ with
free-flow, two congested hyperbolic branches, and jam density $\rho = 200$) together with the
peak-period demand functions (symmetric trapezoidal inflow $f(t)$, symmetric trapezoidal average
trip distance $\tilde B(t)$, and time-dependent uniform trip-length cumulative distribution
$\phi(t, x)$), and prove their regime characterizations, monotonicity, symmetry, peak plateaus,
monotone three-dimensional surface properties, and the next-step speed comparison between Method 1
and Method 2.

## Main declarations

* `exampleLaneMiles`, `exampleMaxTripDist`, `exampleSpeed`, `exampleInflow`, `exampleAvgDist`,
  `exampleLengthCDF`: benchmark network and demand functions.
* `exampleSpeed_eq_of_pos`, `exampleSpeed_regimes`, `exampleSpeed_antitone`,
  `exampleSpeed_antitoneOn`, `continuous_exampleSpeed`: speed-density regimes, antitonicity, and
  continuity.
* `exampleInflow_nonneg`, `exampleInflow_symm`, `exampleInflow_peak`, `exampleInflow_le_peak`,
  `exampleAvgDist_bounds`, `exampleAvgDist_symm`, `exampleAvgDist_peak`,
  `exampleLengthCDF_mono_space`, `exampleLengthCDF_strictMonoOn_space`: inflow, average trip
  distance, and trip-length CDF properties.
* `exampleCumulFlow_mono`, `example_method1_vs_method2_speed`: monotone three-dimensional surface
  verification and Method 1 vs. Method 2 speed comparison for the benchmark example.

## Source correspondence

* `WA20-01_v13-arxiv.tex` (`arXiv:2505.10014v1`):
  * Section 5.2 (lines 527–575): `exampleLaneMiles`, `exampleMaxTripDist`, `exampleSpeed`,
    `exampleInflow`, `exampleAvgDist`, `exampleLengthCDF`, `exampleSpeed_regimes`,
    `exampleSpeed_antitoneOn`, `exampleInflow_symm`, `exampleInflow_peak`,
    `exampleAvgDist_bounds`, `exampleAvgDist_symm`, `exampleAvgDist_peak`,
    `exampleLengthCDF_mono_space`, `exampleCumulFlow_mono`, `example_method1_vs_method2_speed`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace Papers.arxiv_2505_10014

section AnalyticalExample

/-- Total network lane-miles $L = 10$ in the benchmark example. -/
def exampleLaneMiles : ℝ := 10

@[simp]
theorem exampleLaneMiles_eq : exampleLaneMiles = 10 := by rfl

/-- Maximum trip distance $X = 10$ miles in the benchmark example. -/
def exampleMaxTripDist : ℝ := 10

@[simp]
theorem exampleMaxTripDist_eq : exampleMaxTripDist = 10 := by rfl

/-- Piecewise speed-density relation
$V(\rho) = \min\{30, 750 / \rho, 10(200 / \rho - 1)\}$ for $\rho > 0$, continuously extended by
its free-flow value $30$ for $\rho \le 0$. -/
def exampleSpeed (ρ : ℝ) : ℝ :=
  if ρ ≤ 0 then 30 else min 30 (min (750 / ρ) (10 * (200 / ρ - 1)))

theorem exampleSpeed_def :
    exampleSpeed = fun ρ ↦
      if ρ ≤ 0 then 30 else min 30 (min (750 / ρ) (10 * (200 / ρ - 1))) := by rfl

theorem exampleSpeed_apply (ρ : ℝ) :
    exampleSpeed ρ =
      if ρ ≤ 0 then 30 else min 30 (min (750 / ρ) (10 * (200 / ρ - 1))) := by rfl

/-- Trapezoidal peak-period inflow rate
$f(t) = \max\{0, \min\{10000 t, 4000, 10000(1 - t)\}\}$. -/
def exampleInflow (t : ℝ) : ℝ :=
  max 0 (min (10000 * t) (min 4000 (10000 * (1 - t))))

theorem exampleInflow_def :
    exampleInflow = fun t ↦ max 0 (min (10000 * t) (min 4000 (10000 * (1 - t)))) := by rfl

theorem exampleInflow_apply (t : ℝ) :
    exampleInflow t = max 0 (min (10000 * t) (min 4000 (10000 * (1 - t)))) := by rfl

/-- Trapezoidal time-dependent average trip distance
$\tilde B(t) = 2 + \max\{0, \min\{7.5 t, 3, 7.5(1 - t)\}\}$. -/
def exampleAvgDist (t : ℝ) : ℝ :=
  2 + max 0 (min (7.5 * t) (min 3 (7.5 * (1 - t))))

theorem exampleAvgDist_def :
    exampleAvgDist = fun t ↦ 2 + max 0 (min (7.5 * t) (min 3 (7.5 * (1 - t)))) := by rfl

theorem exampleAvgDist_apply (t : ℝ) :
    exampleAvgDist t = 2 + max 0 (min (7.5 * t) (min 3 (7.5 * (1 - t)))) := by rfl

/-- Time-dependent uniform trip-length cumulative distribution
$\phi(t, x) = \min\{1, x / (2 \tilde B(t))\}$. -/
def exampleLengthCDF (t x : ℝ) : ℝ :=
  min 1 (x / (2 * exampleAvgDist t))

theorem exampleLengthCDF_def :
    exampleLengthCDF = fun t x ↦ min 1 (x / (2 * exampleAvgDist t)) := by rfl

theorem exampleLengthCDF_apply (t x : ℝ) :
    exampleLengthCDF t x = min 1 (x / (2 * exampleAvgDist t)) := by rfl

/-- For strictly positive density $\rho > 0$, `exampleSpeed` reduces to
$\min\{30, 750 / \rho, 10(200 / \rho - 1)\}$. -/
theorem exampleSpeed_eq_of_pos {ρ : ℝ} (hρ : 0 < ρ) :
    exampleSpeed ρ = min 30 (min (750 / ρ) (10 * (200 / ρ - 1))) := by
  rw [exampleSpeed_apply, ite_eq_right_iff.mpr fun hle ↦ absurd hρ (not_lt.mpr hle)]

/-- For nonpositive density $\rho \le 0$, `exampleSpeed` equals the free-flow speed $30$. -/
theorem exampleSpeed_of_nonpos {ρ : ℝ} (hρ : ρ ≤ 0) : exampleSpeed ρ = 30 := by
  rw [exampleSpeed_apply, ite_eq_left_iff.mpr fun h ↦ absurd hρ h]

@[simp]
theorem exampleSpeed_zero : exampleSpeed 0 = 30 := exampleSpeed_of_nonpos le_rfl

/-- Free-flow regime ($\rho \le 25$): `exampleSpeed ρ = 30`. -/
theorem exampleSpeed_of_le_25 {ρ : ℝ} (hρ : ρ ≤ 25) : exampleSpeed ρ = 30 := by
  rcases le_or_gt ρ 0 with hle | hpos
  · exact exampleSpeed_of_nonpos hle
  · rw [exampleSpeed_eq_of_pos hpos]
    have h1 : (30 : ℝ) ≤ 750 / ρ := by rw [le_div_iff₀ hpos]; linarith
    have h2 : (30 : ℝ) ≤ 10 * (200 / ρ - 1) := by
      have hdiv : (4 : ℝ) ≤ 200 / ρ := by rw [le_div_iff₀ hpos]; linarith
      linarith
    exact min_eq_left (le_min h1 h2)

/-- First congested regime ($25 \le \rho \le 125$): `exampleSpeed ρ = 750 / ρ`. -/
theorem exampleSpeed_of_mem_Icc_25_125 {ρ : ℝ} (hρ : ρ ∈ Icc (25 : ℝ) 125) :
    exampleSpeed ρ = 750 / ρ := by
  have hpos : 0 < ρ := by linarith [hρ.1]
  rw [exampleSpeed_eq_of_pos hpos]
  have hle30 : 750 / ρ ≤ 30 := by rw [div_le_iff₀ hpos]; linarith [hρ.1]
  have hle2 : 750 / ρ ≤ 10 * (200 / ρ - 1) := by
    have heq : 10 * (200 / ρ - 1) = (2000 - 10 * ρ) / ρ := by field_simp [hpos.ne']; ring
    rw [heq, div_le_div_iff_of_pos_right hpos]; linarith [hρ.2]
  rw [min_eq_left hle2, min_eq_right hle30]

/-- Second congested regime ($125 \le \rho \le 200$):
`exampleSpeed ρ = 10 * (200 / ρ - 1)`. -/
theorem exampleSpeed_of_mem_Icc_125_200 {ρ : ℝ} (hρ : ρ ∈ Icc (125 : ℝ) 200) :
    exampleSpeed ρ = 10 * (200 / ρ - 1) := by
  have hpos : 0 < ρ := by linarith [hρ.1]
  rw [exampleSpeed_eq_of_pos hpos]
  have hle1 : 10 * (200 / ρ - 1) ≤ 750 / ρ := by
    have heq : 10 * (200 / ρ - 1) = (2000 - 10 * ρ) / ρ := by field_simp [hpos.ne']; ring
    rw [heq, div_le_div_iff_of_pos_right hpos]; linarith [hρ.1]
  have h750 : 750 / ρ ≤ 30 := by rw [div_le_iff₀ hpos]; linarith [hρ.1]
  rw [min_eq_right hle1, min_eq_right (hle1.trans h750)]

/-- Gridlock density ($\rho = 200$): `exampleSpeed 200 = 0`. -/
@[simp]
theorem exampleSpeed_gridlock : exampleSpeed 200 = 0 := by
  rw [exampleSpeed_of_mem_Icc_125_200 ⟨by norm_num, le_rfl⟩]; norm_num

/-- Complete piecewise regime characterization of `exampleSpeed` across free-flow, both congested
branches, and gridlock. -/
theorem exampleSpeed_regimes :
    (∀ ρ ∈ Icc (0 : ℝ) 25, exampleSpeed ρ = 30) ∧
    (∀ ρ ∈ Icc (25 : ℝ) 125, exampleSpeed ρ = 750 / ρ) ∧
    (∀ ρ ∈ Icc (125 : ℝ) 200, exampleSpeed ρ = 10 * (200 / ρ - 1)) ∧
    exampleSpeed 200 = 0 :=
  ⟨fun _ hρ ↦ exampleSpeed_of_le_25 hρ.2, fun _ hρ ↦ exampleSpeed_of_mem_Icc_25_125 hρ,
    fun _ hρ ↦ exampleSpeed_of_mem_Icc_125_200 hρ, exampleSpeed_gridlock⟩

/-- `exampleSpeed` is strictly positive below the jam density $\rho < 200$. -/
theorem exampleSpeed_pos {ρ : ℝ} (hρ : ρ < 200) : 0 < exampleSpeed ρ := by
  rcases le_or_gt ρ 0 with hle | hpos
  · rw [exampleSpeed_of_nonpos hle]; norm_num
  · rw [exampleSpeed_eq_of_pos hpos]
    refine lt_min (by norm_num) (lt_min (div_pos (by norm_num) hpos) ?_)
    linarith [(one_lt_div hpos).mpr hρ]

/-- `exampleSpeed` is nonnegative up to the jam density $\rho \le 200$. -/
theorem exampleSpeed_nonneg {ρ : ℝ} (hρ : ρ ≤ 200) : 0 ≤ exampleSpeed ρ := by
  rcases eq_or_lt_of_le hρ with rfl | hlt
  · simp
  · exact (exampleSpeed_pos hlt).le

/-- `exampleSpeed` is globally antitone on $\mathbb{R}$. -/
theorem exampleSpeed_antitone : Antitone exampleSpeed := by
  intro ρ₁ ρ₂ hle
  rcases le_or_gt ρ₂ 0 with h₂ | h₂
  · rw [exampleSpeed_of_nonpos (hle.trans h₂), exampleSpeed_of_nonpos h₂]
  · rcases le_or_gt ρ₁ 0 with h₁ | h₁
    · rw [exampleSpeed_of_nonpos h₁, exampleSpeed_eq_of_pos h₂]; exact min_le_left _ _
    · rw [exampleSpeed_eq_of_pos h₁, exampleSpeed_eq_of_pos h₂]
      refine min_le_min_left 30 (min_le_min (div_le_div_of_nonneg_left (by norm_num) h₁ hle) ?_)
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 200) h₁ hle]

/-- `exampleSpeed` is antitone on the physical density interval $[0, 200]$. -/
theorem exampleSpeed_antitoneOn : AntitoneOn exampleSpeed (Icc 0 200) :=
  exampleSpeed_antitone.antitoneOn _

/-- `exampleSpeed` is globally continuous on $\mathbb{R}$. -/
theorem continuous_exampleSpeed : Continuous exampleSpeed := by
  rw [continuous_iff_continuousAt]
  intro ρ
  rcases lt_or_ge ρ 25 with hlt | hge
  · have heq : exampleSpeed =ᶠ[𝓝 ρ] fun _ ↦ (30 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with u hu using exampleSpeed_of_le_25 hu.le
    exact continuousAt_const.congr heq.symm
  · have hpos : 0 < ρ := by linarith
    have heq : exampleSpeed =ᶠ[𝓝 ρ] fun u ↦ min 30 (min (750 / u) (10 * (200 / u - 1))) := by
      filter_upwards [Ioi_mem_nhds hpos] with u hu using exampleSpeed_eq_of_pos hu
    have hc : ContinuousAt (fun u : ℝ ↦ min 30 (min (750 / u) (10 * (200 / u - 1)))) ρ :=
      continuousAt_const.min ((continuousAt_const.div continuousAt_id hpos.ne').min
        (continuousAt_const.mul
          ((continuousAt_const.div continuousAt_id hpos.ne').sub continuousAt_const)))
    exact hc.congr heq.symm

/-- `exampleInflow` is everywhere nonnegative. -/
theorem exampleInflow_nonneg (t : ℝ) : 0 ≤ exampleInflow t := le_max_left 0 _

/-- `exampleInflow` is bounded above by its peak rate $4000$. -/
theorem exampleInflow_le_peak (t : ℝ) : exampleInflow t ≤ 4000 := by
  rw [exampleInflow_apply]
  exact max_le (by norm_num) ((min_le_right _ _).trans (min_le_left _ _))

/-- Time-reversal symmetry of `exampleInflow` about $t = 0.5$: $f(1 - t) = f(t)$. -/
theorem exampleInflow_symm (t : ℝ) : exampleInflow (1 - t) = exampleInflow t := by
  rw [exampleInflow_apply, exampleInflow_apply, sub_sub_cancel, min_comm 4000 (10000 * t),
    min_left_comm, min_comm (10000 * (1 - t)) 4000]

/-- Peak plateau of `exampleInflow`: for $t \in [0.4, 0.6]$, $f(t) = 4000$. -/
theorem exampleInflow_peak {t : ℝ} (ht : t ∈ Icc (0.4 : ℝ) (0.6 : ℝ)) :
    exampleInflow t = 4000 := by
  rw [exampleInflow_apply]
  have h1 : (4000 : ℝ) ≤ 10000 * t := by linarith [ht.1]
  have h2 : (4000 : ℝ) ≤ 10000 * (1 - t) := by linarith [ht.2]
  rw [min_eq_left h2, min_eq_right h1, max_eq_right (by norm_num)]

/-- `exampleInflow` vanishes for $t \le 0$. -/
theorem exampleInflow_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : exampleInflow t = 0 := by
  rw [exampleInflow_apply]; exact max_eq_left ((min_le_left _ _).trans (by linarith))

/-- `exampleInflow` is strictly positive on $(0, 1)$. -/
theorem exampleInflow_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < exampleInflow t := by
  rw [exampleInflow_apply]
  exact lt_max_of_lt_right
    (lt_min (by linarith [ht.1]) (lt_min (by norm_num) (by linarith [ht.2])))

/-- `exampleInflow` is globally continuous on $\mathbb{R}$. -/
theorem continuous_exampleInflow : Continuous exampleInflow := by rw [exampleInflow_def]; fun_prop

/-- Sharp lower and upper bounds $2 \le \tilde B(t) \le 5$ for the average trip distance. -/
theorem exampleAvgDist_bounds (t : ℝ) : 2 ≤ exampleAvgDist t ∧ exampleAvgDist t ≤ 5 := by
  rw [exampleAvgDist_apply]
  refine ⟨by linarith [le_max_left (0 : ℝ) (min (7.5 * t) (min 3 (7.5 * (1 - t))))], ?_⟩
  linarith [max_le (by norm_num : (0 : ℝ) ≤ 3)
    ((min_le_right (7.5 * t) (min 3 (7.5 * (1 - t)))).trans (min_le_left 3 _))]

/-- Strict positivity of `exampleAvgDist` at all times. -/
theorem exampleAvgDist_pos (t : ℝ) : 0 < exampleAvgDist t :=
  lt_of_lt_of_le (by norm_num) (exampleAvgDist_bounds t).1

/-- Time-reversal symmetry of `exampleAvgDist` about $t = 0.5$:
$\tilde B(1 - t) = \tilde B(t)$. -/
theorem exampleAvgDist_symm (t : ℝ) : exampleAvgDist (1 - t) = exampleAvgDist t := by
  rw [exampleAvgDist_apply, exampleAvgDist_apply, sub_sub_cancel, min_comm 3 (7.5 * t),
    min_left_comm, min_comm (7.5 * (1 - t)) 3]

/-- Peak plateau of `exampleAvgDist`: for $t \in [0.4, 0.6]$, $\tilde B(t) = 5$. -/
theorem exampleAvgDist_peak {t : ℝ} (ht : t ∈ Icc (0.4 : ℝ) (0.6 : ℝ)) :
    exampleAvgDist t = 5 := by
  rw [exampleAvgDist_apply]
  have h1 : (3 : ℝ) ≤ 7.5 * t := by linarith [ht.1]
  have h2 : (3 : ℝ) ≤ 7.5 * (1 - t) := by linarith [ht.2]
  rw [min_eq_left h2, min_eq_right h1, max_eq_right (by norm_num)]; norm_num

/-- Upper support endpoint $2\tilde B(t)$ never exceeds $X = 10$. -/
theorem two_mul_exampleAvgDist_le_maxTripDist (t : ℝ) :
    2 * exampleAvgDist t ≤ exampleMaxTripDist := by
  rw [exampleMaxTripDist_eq]; linarith [(exampleAvgDist_bounds t).2]

/-- During the peak period $t \in [0.4, 0.6]$, $2\tilde B(t) = X = 10$. -/
theorem two_mul_exampleAvgDist_peak {t : ℝ} (ht : t ∈ Icc (0.4 : ℝ) (0.6 : ℝ)) :
    2 * exampleAvgDist t = exampleMaxTripDist := by
  rw [exampleAvgDist_peak ht, exampleMaxTripDist_eq]; norm_num

/-- `exampleAvgDist` is globally continuous on $\mathbb{R}$. -/
theorem continuous_exampleAvgDist : Continuous exampleAvgDist := by
  rw [exampleAvgDist_def]; fun_prop

/-- Joint continuity of `(t, x) ↦ exampleLengthCDF t x` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_exampleLengthCDF : Continuous (Function.uncurry exampleLengthCDF) := by
  have hne : ∀ p : ℝ × ℝ, 2 * exampleAvgDist p.1 ≠ 0 :=
    fun p ↦ (mul_pos zero_lt_two (exampleAvgDist_pos p.1)).ne'
  have heq : Function.uncurry exampleLengthCDF = fun p : ℝ × ℝ ↦
      min 1 (p.2 / (2 * exampleAvgDist p.1)) := funext fun ⟨_, _⟩ ↦ exampleLengthCDF_apply _ _
  rw [heq]
  exact continuous_const.min (continuous_snd.div
    (continuous_const.mul (continuous_exampleAvgDist.comp continuous_fst)) hne)

@[simp]
theorem exampleLengthCDF_zero (t : ℝ) : exampleLengthCDF t 0 = 0 := by
  rw [exampleLengthCDF_apply, zero_div, min_eq_right zero_le_one]

/-- `exampleLengthCDF t x` is nonnegative for all $x \ge 0$. -/
theorem exampleLengthCDF_nonneg {t x : ℝ} (hx : 0 ≤ x) : 0 ≤ exampleLengthCDF t x := by
  rw [exampleLengthCDF_apply]
  exact le_min zero_le_one (div_nonneg hx (mul_pos zero_lt_two (exampleAvgDist_pos t)).le)

/-- `exampleLengthCDF t x` never exceeds $1$. -/
theorem exampleLengthCDF_le_one (t x : ℝ) : exampleLengthCDF t x ≤ 1 := by
  rw [exampleLengthCDF_apply]; exact min_le_left 1 _

/-- For $x \ge 10 = X$, every entering trip has length at most $x$, so $\phi(t, x) = 1$. -/
theorem exampleLengthCDF_eq_one_of_ge_maxTripDist {t x : ℝ} (hx : exampleMaxTripDist ≤ x) :
    exampleLengthCDF t x = 1 := by
  rw [exampleLengthCDF_apply]
  have hpos : 0 < 2 * exampleAvgDist t := mul_pos zero_lt_two (exampleAvgDist_pos t)
  exact min_eq_left ((one_le_div hpos).mpr ((two_mul_exampleAvgDist_le_maxTripDist t).trans hx))

/-- Spatial monotonicity of `exampleLengthCDF t` on $\mathbb{R}$. -/
theorem exampleLengthCDF_mono_space (t : ℝ) : Monotone (exampleLengthCDF t) := fun _ _ hx ↦ by
  rw [exampleLengthCDF_apply, exampleLengthCDF_apply]
  exact min_le_min_left 1
    (div_le_div_of_nonneg_right hx (mul_pos zero_lt_two (exampleAvgDist_pos t)).le)

/-- Strict spatial monotonicity of `exampleLengthCDF t` on $(-\infty, 2\tilde B(t)]$. -/
theorem exampleLengthCDF_strictMonoOn_space (t : ℝ) :
    StrictMonoOn (exampleLengthCDF t) (Iic (2 * exampleAvgDist t)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hpos : 0 < 2 * exampleAvgDist t := mul_pos zero_lt_two (exampleAvgDist_pos t)
  rw [exampleLengthCDF_apply, min_eq_right ((div_le_one hpos).mpr hx₁),
    exampleLengthCDF_apply, min_eq_right ((div_le_one hpos).mpr hx₂)]
  exact div_lt_div_of_pos_right hlt hpos

/-- For the benchmark example with empty initial network ($F_0 = 0$) and any continuous
nonnegative speed profile $v$ on $[0, T]$, $N(t, x) = F(t)$ identically for all $x \ge 10$. -/
theorem exampleCumulFlow_eq_totalEntering_of_ge_maxTripDist {v : ℝ → ℝ} {T t x : ℝ}
    (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (hv_cont : ContinuousOn v (Icc 0 T))
    (hv_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ v s) (hx : exampleMaxTripDist ≤ x) :
    cumulFlow (fun _ ↦ 0) exampleInflow exampleLengthCDF v t x =
      totalEntering 0 exampleInflow t := by
  have hv_u : ContinuousOn v [[0, T]] := by rwa [uIcc_of_le hT]
  have hz_mono := monotoneOn_networkTravelDist hT hv_u.intervalIntegrable hv_nonneg
  rw [cumulFlow_apply, totalEntering_apply, zero_add, zero_add]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  have hzs := hz_mono ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2
  have hge : exampleMaxTripDist ≤ x + networkTravelDist v t - networkTravelDist v s := by linarith
  rw [enteringRate_apply, exampleLengthCDF_eq_one_of_ge_maxTripDist hge, mul_one]

/-- Monotone three-dimensional surface and boundary properties for the benchmark example with
empty initial network ($F_0 = 0$):
(1) $N(0, 0) = 0$ and $N(0, x) = F(0, x) = 0$;
(2) $\lim_{x \to +\infty} N(t, x) = F(t)$;
(3) $F(t, x)$ is nondecreasing in time and space on $[0, T] \times [0, \infty)$; and
(4) $N(t, x)$ is nondecreasing in both time and space on $[0, T] \times [0, \infty)$ for any
continuous nonnegative network travel speed $v$. -/
theorem exampleCumulFlow_mono {v : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ v s) :
    cumulFlow (fun _ ↦ 0) exampleInflow exampleLengthCDF v 0 0 = 0 ∧
    (∀ x : ℝ, cumulFlow (fun _ ↦ 0) exampleInflow exampleLengthCDF v 0 x =
      cumulDemand (fun _ ↦ 0) exampleInflow exampleLengthCDF 0 x) ∧
    (∀ t ∈ Icc 0 T, Tendsto
      (fun x ↦ cumulFlow (fun _ ↦ 0) exampleInflow exampleLengthCDF v t x)
      atTop (𝓝 (totalEntering 0 exampleInflow t))) ∧
    (∀ ⦃t₁ t₂ x₁ x₂ : ℝ⦄, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T → t₁ ≤ t₂ →
      0 ≤ x₁ → x₁ ≤ x₂ →
      cumulDemand (fun _ ↦ 0) exampleInflow exampleLengthCDF t₁ x₁ ≤
        cumulDemand (fun _ ↦ 0) exampleInflow exampleLengthCDF t₂ x₂) ∧
    (∀ ⦃t₁ t₂ x₁ x₂ : ℝ⦄, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T → t₁ ≤ t₂ →
      0 ≤ x₁ → x₁ ≤ x₂ →
      cumulFlow (fun _ ↦ 0) exampleInflow exampleLengthCDF v t₁ x₁ ≤
        cumulFlow (fun _ ↦ 0) exampleInflow exampleLengthCDF v t₂ x₂) := by
  have hf_cont : ContinuousOn exampleInflow (Icc 0 T) := continuous_exampleInflow.continuousOn
  have hφ_cont : ContinuousOn (Function.uncurry exampleLengthCDF) (Icc 0 T ×ˢ univ) :=
    continuous_exampleLengthCDF.continuousOn
  refine ⟨cumulFlow_zero_zero exampleInflow exampleLengthCDF v rfl,
    cumulFlow_zero_eq_cumulDemand_zero (fun _ ↦ 0) exampleInflow exampleLengthCDF v,
    fun t ht ↦ tendsto_const_nhds.congr' (by
      filter_upwards [Filter.mem_atTop exampleMaxTripDist] with x hx
      exact
        (exampleCumulFlow_eq_totalEntering_of_ge_maxTripDist hT ht hv_cont hv_nonneg hx).symm),
    ?_, ?_⟩
  · intro t₁ t₂ x₁ x₂ ht₁ ht₂ ht₁₂ hx₁ hx₁₂
    have hfφ : ∀ y : ℝ, Continuous (fun s ↦ enteringRate exampleInflow exampleLengthCDF s y) :=
      fun y ↦ continuous_exampleInflow.mul
        (continuous_exampleLengthCDF.comp (continuous_id.prodMk continuous_const))
    exact (cumulDemand_mono_time hT ht₁ ht₂ ht₁₂ ((hfφ x₁).intervalIntegrable 0 T)
      fun s _ ↦ mul_nonneg (exampleInflow_nonneg s) (exampleLengthCDF_nonneg hx₁)).trans
      (cumulDemand_mono_space ht₂.1 (monotone_const.monotoneOn univ)
        (fun s _ ↦ exampleInflow_nonneg s)
        (fun s _ ↦ (exampleLengthCDF_mono_space s).monotoneOn univ)
        ((hfφ x₁).intervalIntegrable 0 t₂) ((hfφ x₂).intervalIntegrable 0 t₂)
        trivial trivial hx₁₂)
  · intro t₁ t₂ x₁ x₂ ht₁ ht₂ ht₁₂ hx₁ hx₁₂
    exact (cumulFlow_mono_time_of_continuousOn hT ht₁ ht₂ ht₁₂ hv_cont hv_nonneg monotone_const
      hf_cont (fun s _ ↦ exampleInflow_nonneg s) hφ_cont
      (fun s _ ↦ exampleLengthCDF_mono_space s) (fun s _ ↦ exampleLengthCDF_nonneg hx₁)).trans
      (cumulFlow_mono_space_of_continuousOn ht₂.1 ht₂.2 monotone_const hf_cont
        (fun s _ ↦ exampleInflow_nonneg s) hφ_cont
        (fun s _ ↦ exampleLengthCDF_mono_space s) hv_cont hx₁₂)

/-- On the benchmark example below jam density ($(F_j - N_j^0) / L < 200$), for any step with
$\Delta z \ge 0$, constant inflow $f_j \ge 0$, and time slice $t$, Method 1 produces lower
cumulative flow, higher active trips, and no greater next-step network travel speed than
Method 2. -/
theorem example_method1_vs_method2_speed {Δz f_j t F_j : ℝ} {N_j : ℕ → ℝ}
    (hΔz : 0 ≤ Δz) (hf : 0 ≤ f_j)
    (hsub_jam : (F_j - N_j 0) / exampleLaneMiles < 200) :
    let step1 := method1Step exampleSpeed exampleLaneMiles Δz f_j
      (fun i ↦ exampleLengthCDF t ((i : ℝ) * Δz)) F_j N_j
    let step2 := method2Step exampleSpeed exampleLaneMiles Δz f_j
      (fun i ↦ exampleLengthCDF t (((i : ℝ) + 1 / 2) * Δz)) F_j N_j
    (∀ i : ℕ, step1.2 i ≤ step2.2 i) ∧
      discreteStepActiveTrips step2.1 step2.2 ≤ discreteStepActiveTrips step1.1 step1.2 ∧
      discreteStepSpeed exampleSpeed exampleLaneMiles step1.1 step1.2 ≤
        discreteStepSpeed exampleSpeed exampleLaneMiles step2.1 step2.2 := by
  dsimp only
  have hv_pos : 0 < discreteStepSpeed exampleSpeed exampleLaneMiles F_j N_j := by
    rw [discreteStepSpeed_apply]
    exact exampleSpeed_pos hsub_jam
  obtain ⟨hN, hlam⟩ := method1_vs_method2_of_monotone_profile (V := exampleSpeed)
    (L := exampleLaneMiles) hΔz hv_pos hf
    (by rw [exampleLengthCDF_zero]) (exampleLengthCDF_mono_space t)
  refine ⟨hN, hlam, ?_⟩
  rw [discreteStepSpeed_def]
  dsimp only
  apply exampleSpeed_antitone
  exact div_le_div_of_nonneg_right hlam (by rw [exampleLaneMiles_eq]; norm_num)

end AnalyticalExample

end Papers.arxiv_2505_10014

end
