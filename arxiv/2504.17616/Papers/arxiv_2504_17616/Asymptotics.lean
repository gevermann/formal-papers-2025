module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Akin, "One-dimensional $q$-state
   modified Potts model and its thermodynamic functions", arXiv:2504.17616 (v1),
   https://arxiv.org/abs/2504.17616. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17616.CriticalFieldAndPeaks

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# High/Low-Temperature Asymptotics and Specific Heat Capacity Peaks

This module completes the formalization of Hasan Akın, *One-dimensional $q$-state modified Potts
model and its thermodynamic functions* (`arXiv:2504.17616v1`), proving the $T \to +\infty$ and
$T \to 0^+$ asymptotic limits for `freeEnergyTemp`, `entropyTemp`, `magnetizationTemp`,
`susceptibilityTemp`, and `heatCapacityTemp` (abstract lines 78–79; low-temperature negative
entropy on lines 590 and 611–612), the `cosh`-squared form and global peak attainment of
`heatCapacityTemp` on $(0, \infty)$ (lines 808–810), and the analysis of the specific heat peak
claim in Section 4.4 (line 867).

## Main declarations

- `Papers.arxiv_2504_17616.tendsto_freeEnergyTemp_atTop_div_T`,
  `Papers.arxiv_2504_17616.tendsto_freeEnergyTemp_atTop`,
  `Papers.arxiv_2504_17616.tendsto_entropyTemp_atTop`,
  `Papers.arxiv_2504_17616.tendsto_magnetizationTemp_atTop_div_T`,
  `Papers.arxiv_2504_17616.tendsto_susceptibilityTemp_atTop_div_T`,
  `Papers.arxiv_2504_17616.tendsto_susceptibilityTemp_atTop`,
  `Papers.arxiv_2504_17616.tendsto_heatCapacityTemp_atTop`: high-temperature ($T \to +\infty$)
  limits.
- `Papers.arxiv_2504_17616.tendsto_freeEnergyTemp_nhdsGT_zero`,
  `Papers.arxiv_2504_17616.tendsto_entropyTemp_nhdsGT_zero_of_J_neg`,
  `Papers.arxiv_2504_17616.tendsto_entropyTemp_nhdsGT_zero_of_J_pos`,
  `Papers.arxiv_2504_17616.eventually_entropyTemp_neg_fig4`,
  `Papers.arxiv_2504_17616.tendsto_magnetizationTemp_nhdsGT_zero`,
  `Papers.arxiv_2504_17616.eventually_magnetizationTemp_neg_Icc_of_J_neg`,
  `Papers.arxiv_2504_17616.tendsto_susceptibilityTemp_nhdsGT_zero`,
  `Papers.arxiv_2504_17616.tendsto_heatCapacityTemp_nhdsGT_zero`: low-temperature ($T \to 0^+$)
  limits and negative-entropy / negative-magnetization regimes.
- `Papers.arxiv_2504_17616.heatCapacityTemp_eq_div_cosh_sq`,
  `Papers.arxiv_2504_17616.exists_isGreatest_heatCapacityTemp`: $\cosh^{-2}$ formula and peak
  attainment on $(0, \infty)$.
- `Papers.arxiv_2504_17616.heatCapacity_peak_counterexample`,
  `Papers.arxiv_2504_17616.heatCapacityTemp_strictAnti_q_of_pos_J`,
  `Papers.arxiv_2504_17616.heatCapacityTemp_peak_strictAnti_q`: counterexample to the unrestricted
  peak-monotonicity claim in Section 4.4 (line 867) at $h = 4, J = -1$ ($q = 2$ vs $q = 20$) and
  the valid ferromagnetic decreasing-$q$ regime ($J > 0$ unconditionally on peaks;
  $h \ge -\frac{1}{2}\ln(q_1 - 1)$ pointwise in $T$).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17616

open Filter Topology
open scoped Topology

/-! ### 1. High-Temperature ($T \to \infty$) and Low-Temperature ($T \to 0^+$) Asymptotics -/

section Asymptotics

private lemma cast_sub_one_pos {q : ℕ} (hq : 2 ≤ q) : (0 : ℝ) < (q : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  linarith

private lemma cast_sub_one_nonneg {q : ℕ} (hq : 1 ≤ q) : (0 : ℝ) ≤ (q : ℝ) - 1 :=
  sub_nonneg.mpr (Nat.one_le_cast.mpr hq)

private lemma tendsto_one_div_zero :
    Tendsto (fun T : ℝ ↦ 1 / T) atTop (𝓝 0) := by
  simpa only [one_div] using tendsto_inv_atTop_zero

private lemma tendsto_one_div_nhdsGT_zero :
    Tendsto (fun T : ℝ ↦ 1 / T) (𝓝[>] 0) atTop := by
  simpa only [one_div] using tendsto_inv_nhdsGT_zero

private lemma tendsto_exp_div_T_atTop (h J : ℝ) :
    Tendsto (fun T : ℝ ↦ Real.exp (2 * (h + J / T))) atTop (𝓝 (Real.exp (2 * h))) := by
  have hlin : Tendsto (fun T : ℝ ↦ 2 * (h + J / T)) atTop (𝓝 (2 * h)) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_zero))
  exact (Real.continuous_exp.continuousAt.tendsto).comp hlin

private lemma tendsto_pow_mul_exp_atTop (n : ℕ) (c : ℝ) {k : ℝ} (hk : k < 0) :
    Tendsto (fun β : ℝ ↦ β ^ n * Real.exp (2 * (c + k * β))) atTop (𝓝 0) := by
  have hlim := _root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (-2 * k) (by linarith)
  have hmul : Tendsto (fun β : ℝ ↦ Real.exp (2 * c) *
      (β ^ (n : ℝ) * Real.exp (-(-2 * k) * β))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := Real.exp (2 * c))).mul hlim
  refine hmul.congr fun β ↦ ?_
  rw [Real.rpow_natCast, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

private lemma tendsto_exp_atTop_of_neg (c : ℝ) {k : ℝ} (hk : k < 0) :
    Tendsto (fun β : ℝ ↦ Real.exp (2 * (c + k * β))) atTop (𝓝 0) := by
  simpa using tendsto_pow_mul_exp_atTop 0 c hk

private lemma pottsDenom_factor {q : ℕ} (hq : 2 ≤ q) (x : ℝ) :
    1 + ((q : ℝ) - 1) * Real.exp (2 * x) =
      (((q : ℝ) - 1) * Real.exp (2 * x)) *
        (1 + ((q : ℝ) - 1)⁻¹ * Real.exp (-2 * x)) := by
  have hq1 := cast_sub_one_pos hq
  have hexp_pos : 0 < Real.exp (2 * x) := Real.exp_pos _
  have hinv_exp : Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hinv_exp]
  field_simp [hq1.ne', hexp_pos.ne']
  ring

private lemma sub_one_div_add_one_mem_Icc {A : ℝ} (hA : 0 ≤ A) :
    (-1 : ℝ) ≤ (-1 + A) / (1 + A) ∧ (-1 + A) / (1 + A) ≤ 1 := by
  constructor
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_one (by linarith)]; linarith

/-- High-temperature free-energy scaling limit (`T → +∞`):
`freeEnergyTemp T h J q / T → h - Real.log (1 + (q - 1) * exp (2 * h))` for `1 ≤ q`. -/
theorem tendsto_freeEnergyTemp_atTop_div_T {q : ℕ} (hq : 1 ≤ q) (h J : ℝ) :
    Tendsto (fun T : ℝ ↦ freeEnergyTemp T h J q / T) atTop
      (𝓝 (h - Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * h)))) := by
  have hexp : Tendsto (fun T : ℝ ↦ 1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J / T))) atTop
      (𝓝 (1 + ((q : ℝ) - 1) * Real.exp (2 * h))) := by
    simpa only [Function.comp_def] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_exp_div_T_atTop h J))
  have hden0 : 1 + ((q : ℝ) - 1) * Real.exp (2 * h) ≠ 0 := by
    have := cast_sub_one_nonneg hq
    positivity
  have hlog : Tendsto (fun T : ℝ ↦ Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J / T))))
      atTop (𝓝 (Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * h)))) := by
    simpa only [Function.comp_def] using (Real.continuousAt_log hden0).tendsto.comp hexp
  have hlin : Tendsto (fun T : ℝ ↦ h + J * (1 / T)) atTop (𝓝 h) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_zero)
  refine (hlin.sub hlog).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [freeEnergyTemp_eq hq hT.ne']
  field_simp [hT.ne']

/-- For `2 ≤ q`, `freeEnergyTemp T h J q → -∞` as `T → +∞`. -/
theorem tendsto_freeEnergyTemp_atTop {q : ℕ} (hq : 2 ≤ q) (h J : ℝ) :
    Tendsto (fun T : ℝ ↦ freeEnergyTemp T h J q) atTop atBot := by
  set L := h - Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * h))
  have hLneg : L < 0 := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have he1 : Real.exp h < 1 + ((q : ℝ) - 1) * Real.exp (2 * h) := by
      have hsq : 0 ≤ (Real.exp h - 1) ^ 2 := sq_nonneg _
      have hexp2 : Real.exp (2 * h) = Real.exp h ^ 2 := by rw [two_mul, Real.exp_add, sq]
      nlinarith
    have hlt := Real.log_lt_log (Real.exp_pos h) he1
    rw [Real.log_exp] at hlt
    dsimp only [L]
    linarith
  have hmul := (tendsto_freeEnergyTemp_atTop_div_T (by omega : 1 ≤ q) h J).neg_mul_atTop
    hLneg tendsto_id
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp [div_mul_cancel₀ _ hT.ne']

/-- High-temperature entropy limit (`T → +∞`, `1 ≤ q`):
$S(T, h, J, q) \to -h + \ln(1 + (q-1)e^{2h})$. -/
theorem tendsto_entropyTemp_atTop {q : ℕ} (hq : 1 ≤ q) (h J : ℝ) :
    Tendsto (fun T : ℝ ↦ entropyTemp T h J q) atTop
      (𝓝 (-h + Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * h)))) := by
  have hcomp : Tendsto (fun T : ℝ ↦ entropy (1 / T) h J q) atTop (𝓝 (entropy 0 h J q)) :=
    ((contDiff_entropy_beta hq h J).continuous.continuousAt).tendsto.comp tendsto_one_div_zero
  have h0 : entropy 0 h J q = -h + Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * h)) := by
    rw [entropy_eq_simplified hq]
    simp
  rw [h0] at hcomp
  exact hcomp.congr fun T ↦ (entropyTemp_def T h J q).symm

/-- High-temperature magnetization scaling limit (`T → +∞`, `1 ≤ q`):
$m(T, h, J, q) / T \to \frac{-1 + e^{2h}(q-1)}{1 + e^{2h}(q-1)}$. -/
theorem tendsto_magnetizationTemp_atTop_div_T {q : ℕ} (hq : 1 ≤ q) (h J : ℝ) :
    Tendsto (fun T : ℝ ↦ magnetizationTemp T h J q / T) atTop
      (𝓝 ((-1 + Real.exp (2 * h) * ((q : ℝ) - 1)) /
        (1 + Real.exp (2 * h) * ((q : ℝ) - 1)))) := by
  have hexp := tendsto_exp_div_T_atTop h J
  have hden0 : 1 + Real.exp (2 * h) * ((q : ℝ) - 1) ≠ 0 := by
    have := cast_sub_one_nonneg hq
    positivity
  have hratio : Tendsto (fun T : ℝ ↦ (-1 + Real.exp (2 * (h + J / T)) * ((q : ℝ) - 1)) /
      (1 + Real.exp (2 * (h + J / T)) * ((q : ℝ) - 1))) atTop
      (𝓝 ((-1 + Real.exp (2 * h) * ((q : ℝ) - 1)) /
        (1 + Real.exp (2 * h) * ((q : ℝ) - 1)))) := by
    simpa only [Pi.div_def] using
      (tendsto_const_nhds.add (hexp.mul tendsto_const_nhds)).div
        (tendsto_const_nhds.add (hexp.mul tendsto_const_nhds)) hden0
  refine hratio.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [magnetizationTemp_eq hT.ne']
  field_simp [hT.ne']

/-- High-temperature susceptibility scaling limit (`T → +∞`, `1 ≤ q`):
$\chi(T, h, J, q) / T \to \frac{4 e^{2h}(q-1)}{(1 + e^{2h}(q-1))^2}$. -/
theorem tendsto_susceptibilityTemp_atTop_div_T {q : ℕ} (hq : 1 ≤ q) (h J : ℝ) :
    Tendsto (fun T : ℝ ↦ susceptibilityTemp T h J q / T) atTop
      (𝓝 ((4 * Real.exp (2 * h) * ((q : ℝ) - 1)) /
        (1 + Real.exp (2 * h) * ((q : ℝ) - 1)) ^ 2)) := by
  have hexp := tendsto_exp_div_T_atTop h J
  have hden0 : (1 + Real.exp (2 * h) * ((q : ℝ) - 1)) ^ 2 ≠ 0 := by
    have := cast_sub_one_nonneg hq
    positivity
  have hratio : Tendsto (fun T : ℝ ↦ (4 * Real.exp (2 * (h + J / T)) * ((q : ℝ) - 1)) /
      (1 + Real.exp (2 * (h + J / T)) * ((q : ℝ) - 1)) ^ 2) atTop
      (𝓝 ((4 * Real.exp (2 * h) * ((q : ℝ) - 1)) /
        (1 + Real.exp (2 * h) * ((q : ℝ) - 1)) ^ 2)) := by
    simpa only [Pi.div_def] using
      ((tendsto_const_nhds.mul hexp).mul tendsto_const_nhds).div
        ((tendsto_const_nhds.add (hexp.mul tendsto_const_nhds)).pow 2) hden0
  refine hratio.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [susceptibilityTemp_eq hT.ne']
  field_simp [hT.ne']

/-- For `2 ≤ q`, `susceptibilityTemp T h J q → +∞` as `T → +∞` (lines 750–752, 760–762). -/
theorem tendsto_susceptibilityTemp_atTop {q : ℕ} (hq : 2 ≤ q) (h J : ℝ) :
    Tendsto (fun T : ℝ ↦ susceptibilityTemp T h J q) atTop atTop := by
  set c := (4 * Real.exp (2 * h) * ((q : ℝ) - 1)) /
      (1 + Real.exp (2 * h) * ((q : ℝ) - 1)) ^ 2
  have hc : 0 < c := by
    have hq1 := cast_sub_one_pos hq
    positivity
  have hmul := (tendsto_susceptibilityTemp_atTop_div_T (by omega : 1 ≤ q) h J).pos_mul_atTop
    hc tendsto_id
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp [div_mul_cancel₀ _ hT.ne']

/-- High-temperature specific heat limit (`T → +∞`, `1 ≤ q`):
$C(T, h, J, q) \to 0$. -/
theorem tendsto_heatCapacityTemp_atTop {q : ℕ} (hq : 1 ≤ q) (h J : ℝ) :
    Tendsto (fun T : ℝ ↦ heatCapacityTemp T h J q) atTop (𝓝 0) := by
  have hcomp : Tendsto (fun T : ℝ ↦ heatCapacity (1 / T) h J q) atTop
      (𝓝 (heatCapacity 0 h J q)) :=
    ((contDiff_heatCapacity_beta hq h J).continuous.continuousAt).tendsto.comp tendsto_one_div_zero
  have h0 : heatCapacity 0 h J q = 0 := by simp [heatCapacity_def]
  rw [h0] at hcomp
  exact hcomp.congr fun T ↦ (heatCapacityTemp_def T h J q).symm

/-- Low-temperature free energy limit (`T → 0+`, `2 ≤ q`):
$F(T, h, J, q) \to -|J|$. -/
theorem tendsto_freeEnergyTemp_nhdsGT_zero {q : ℕ} (hq : 2 ≤ q) (h J : ℝ) :
    Tendsto (fun T : ℝ ↦ freeEnergyTemp T h J q) (𝓝[>] 0) (𝓝 (-|J|)) := by
  have hid : Tendsto (fun T : ℝ ↦ T) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  rcases lt_trichotomy J 0 with hJ | rfl | hJ
  · rw [abs_of_neg hJ, neg_neg]
    have hlog : Tendsto (fun T : ℝ ↦ Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J / T))))
        (𝓝[>] 0) (𝓝 0) := by
      have hexp : Tendsto (fun T : ℝ ↦ 1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J / T)))
          (𝓝[>] 0) (𝓝 1) := by
        have hcomp := (tendsto_exp_atTop_of_neg h hJ).comp tendsto_one_div_nhdsGT_zero
        simpa [Function.comp_def, mul_one_div, div_eq_mul_inv] using
          tendsto_const_nhds.add (tendsto_const_nhds.mul hcomp)
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hexp
    have hlim : Tendsto (fun T : ℝ ↦ T * h + J -
        T * Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J / T)))) (𝓝[>] 0) (𝓝 J) := by
      simpa using ((hid.mul tendsto_const_nhds).add tendsto_const_nhds).sub (hid.mul hlog)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    exact (freeEnergyTemp_eq (by omega) hT.ne' h J).symm
  · simp only [abs_zero, neg_zero]
    have hlim : Tendsto (fun T : ℝ ↦ T * h -
        T * Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * h))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hid.mul tendsto_const_nhds).sub (hid.mul tendsto_const_nhds)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    rw [freeEnergyTemp_eq (by omega) hT.ne' h 0]
    simp
  · rw [abs_of_pos hJ]
    have hq1 := cast_sub_one_pos hq
    have hlog : Tendsto (fun T : ℝ ↦
        Real.log (1 + ((q : ℝ) - 1)⁻¹ * Real.exp (-2 * (h + J / T)))) (𝓝[>] 0) (𝓝 0) := by
      have hexp : Tendsto (fun T : ℝ ↦ 1 + ((q : ℝ) - 1)⁻¹ * Real.exp (-2 * (h + J / T)))
          (𝓝[>] 0) (𝓝 1) := by
        have h1 : Tendsto (fun β : ℝ ↦ Real.exp (2 * (-h + (-J) * β))) atTop (𝓝 0) :=
          tendsto_exp_atTop_of_neg (-h) (neg_lt_zero.mpr hJ)
        have h2 : Tendsto (fun T : ℝ ↦ Real.exp (-2 * (h + J / T))) (𝓝[>] 0) (𝓝 0) := by
          refine (h1.comp tendsto_one_div_nhdsGT_zero).congr fun T ↦ ?_
          dsimp only [Function.comp_def]
          congr 1
          ring
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h2)
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hexp
    have hsum : Tendsto (fun T : ℝ ↦ h + Real.log ((q : ℝ) - 1) +
        Real.log (1 + ((q : ℝ) - 1)⁻¹ * Real.exp (-2 * (h + J / T))))
        (𝓝[>] 0) (𝓝 (h + Real.log ((q : ℝ) - 1))) := by
      simpa using (tendsto_const_nhds (x := h + Real.log ((q : ℝ) - 1))).add hlog
    have hlim : Tendsto (fun T : ℝ ↦ -J - T * (h + Real.log ((q : ℝ) - 1) +
        Real.log (1 + ((q : ℝ) - 1)⁻¹ * Real.exp (-2 * (h + J / T)))))
        (𝓝[>] 0) (𝓝 (-J)) := by
      simpa using tendsto_const_nhds.sub (hid.mul hsum)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    rw [freeEnergyTemp_eq (by omega) hT.ne' h J, pottsDenom_factor hq (h + J / T)]
    have hexp_pos : 0 < ((q : ℝ) - 1) * Real.exp (2 * (h + J / T)) := by positivity
    have hd_pos : 0 < 1 + ((q : ℝ) - 1)⁻¹ * Real.exp (-2 * (h + J / T)) := by positivity
    rw [Real.log_mul hexp_pos.ne' hd_pos.ne',
      Real.log_mul hq1.ne' (Real.exp_pos _).ne', Real.log_exp]
    field_simp [hT.ne']
    ring

/-- Low-temperature entropy limit in the antiferromagnetic regime `J < 0` (`1 ≤ q`):
$S(T, h, J, q) \to -h$ as $T \to 0^+$. -/
theorem tendsto_entropyTemp_nhdsGT_zero_of_J_neg {q : ℕ} (hq : 1 ≤ q) (h : ℝ) {J : ℝ}
    (hJ : J < 0) :
    Tendsto (fun T : ℝ ↦ entropyTemp T h J q) (𝓝[>] 0) (𝓝 (-h)) := by
  have hexp : Tendsto (fun β : ℝ ↦ Real.exp (2 * (h + J * β))) atTop (𝓝 0) :=
    tendsto_exp_atTop_of_neg h hJ
  have hbmul : Tendsto (fun β : ℝ ↦ β * Real.exp (2 * (h + J * β))) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_atTop 1 h hJ
  have hden : Tendsto (fun β : ℝ ↦ 1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β)))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
  have hlog : Tendsto (fun β : ℝ ↦ Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hden
  have hfrac : Tendsto (fun β : ℝ ↦
      (2 * J * β * ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) /
        (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β)))) atTop (𝓝 0) := by
    have hnum : Tendsto (fun β : ℝ ↦
        (2 * J * ((q : ℝ) - 1)) * (β * Real.exp (2 * (h + J * β)))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hbmul
    simpa [Pi.div_def, mul_assoc, mul_left_comm, mul_comm] using hnum.div hden one_ne_zero
  have hbeta : Tendsto (fun β : ℝ ↦ entropy β h J q) atTop (𝓝 (-h)) := by
    have hs : Tendsto (fun β : ℝ ↦
        -h + Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) -
          (2 * J * β * ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) /
            (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β)))) atTop (𝓝 (-h)) := by
      simpa using (tendsto_const_nhds.add hlog).sub hfrac
    exact hs.congr fun β ↦ (entropy_eq_simplified hq β h J).symm
  exact (hbeta.comp tendsto_one_div_nhdsGT_zero).congr fun T ↦ (entropyTemp_def T h J q).symm

/-- Low-temperature entropy limit in the ferromagnetic regime `0 < J` (`2 ≤ q`):
$S(T, h, J, q) \to h + \ln(q - 1)$ as $T \to 0^+$. -/
theorem tendsto_entropyTemp_nhdsGT_zero_of_J_pos {q : ℕ} (hq : 2 ≤ q) (h : ℝ) {J : ℝ}
    (hJ : 0 < J) :
    Tendsto (fun T : ℝ ↦ entropyTemp T h J q) (𝓝[>] 0) (𝓝 (h + Real.log ((q : ℝ) - 1))) := by
  have hq1 := cast_sub_one_pos hq
  have hexp : Tendsto (fun β : ℝ ↦ Real.exp (-2 * (h + J * β))) atTop (𝓝 0) := by
    have h1 := tendsto_exp_atTop_of_neg (-h) (neg_lt_zero.mpr hJ)
    exact h1.congr fun β ↦ by congr 1; ring
  have hbmul : Tendsto (fun β : ℝ ↦ β * Real.exp (-2 * (h + J * β))) atTop (𝓝 0) := by
    have h1 := tendsto_pow_mul_exp_atTop 1 (-h) (neg_lt_zero.mpr hJ)
    refine h1.congr fun β ↦ ?_
    rw [pow_one]
    congr 2
    ring
  have hden : Tendsto (fun β : ℝ ↦ 1 + ((q : ℝ) - 1)⁻¹ * Real.exp (-2 * (h + J * β)))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
  have hlog : Tendsto (fun β : ℝ ↦ Real.log (1 + ((q : ℝ) - 1)⁻¹ * Real.exp (-2 * (h + J * β))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hden
  have hfrac : Tendsto (fun β : ℝ ↦
      (2 * J * β) / (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β)))) atTop (𝓝 0) := by
    have hnum : Tendsto (fun β : ℝ ↦
        (2 * J * ((q : ℝ) - 1)⁻¹) * (β * Real.exp (-2 * (h + J * β)))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hbmul
    have hdiv : Tendsto (fun β : ℝ ↦
        (2 * J * ((q : ℝ) - 1)⁻¹ * (β * Real.exp (-2 * (h + J * β)))) /
          (1 + ((q : ℝ) - 1)⁻¹ * Real.exp (-2 * (h + J * β)))) atTop (𝓝 0) := by
      simpa [Pi.div_def] using hnum.div hden one_ne_zero
    refine hdiv.congr fun β ↦ ?_
    have hexp_pos : 0 < Real.exp (2 * (h + J * β)) := Real.exp_pos _
    have hinv_exp : Real.exp (-2 * (h + J * β)) = (Real.exp (2 * (h + J * β)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hd_main : 1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β)) ≠ 0 := by positivity
    have hd_sub : 1 + ((q : ℝ) - 1)⁻¹ * (Real.exp (2 * (h + J * β)))⁻¹ ≠ 0 := by positivity
    rw [hinv_exp]
    field_simp [hq1.ne', hexp_pos.ne', hd_main, hd_sub]
    ring
  have hbeta : Tendsto (fun β : ℝ ↦ entropy β h J q) atTop
      (𝓝 (h + Real.log ((q : ℝ) - 1))) := by
    have hlim : Tendsto (fun β : ℝ ↦ h + Real.log ((q : ℝ) - 1) +
        Real.log (1 + ((q : ℝ) - 1)⁻¹ * Real.exp (-2 * (h + J * β))) +
        (2 * J * β) / (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β)))) atTop
        (𝓝 (h + Real.log ((q : ℝ) - 1))) := by
      simpa using ((tendsto_const_nhds.add hlog).add hfrac)
    refine hlim.congr fun β ↦ ?_
    rw [entropy_eq_simplified (by omega)]
    nth_rw 2 [pottsDenom_factor hq (h + J * β)]
    have hexp_pos : 0 < Real.exp (2 * (h + J * β)) := Real.exp_pos _
    have hd_pos : 0 < 1 + ((q : ℝ) - 1)⁻¹ * Real.exp (-2 * (h + J * β)) := by positivity
    rw [Real.log_mul (mul_pos hq1 hexp_pos).ne' hd_pos.ne',
      Real.log_mul hq1.ne' hexp_pos.ne', Real.log_exp]
    set E := Real.exp (2 * (h + J * β))
    set L := Real.log (1 + ((q : ℝ) - 1)⁻¹ * Real.exp (-2 * (h + J * β)))
    have hd_main : 1 + ((q : ℝ) - 1) * E ≠ 0 := by positivity
    field_simp [hd_main]
    ring
  exact (hbeta.comp tendsto_one_div_nhdsGT_zero).congr fun T ↦ (entropyTemp_def T h J q).symm

/-- Low-temperature negative entropy in Figure `Graph-2D-ENTROPY` regimes (lines 590, 611–612):
- left panel (`h = -3, J = 5.3, q = 7`, since `-3 + log 6 < 0`), and
- right panel (`h = 2, J = -5.3, q = 17` and `q = 22`, since `-h = -2 < 0`). -/
theorem eventually_entropyTemp_neg_fig4 :
    (∀ᶠ T : ℝ in 𝓝[>] 0, entropyTemp T (-3) (53 / 10) 7 < 0) ∧
      (∀ᶠ T : ℝ in 𝓝[>] 0, entropyTemp T 2 (-53 / 10) 17 < 0) ∧
      (∀ᶠ T : ℝ in 𝓝[>] 0, entropyTemp T 2 (-53 / 10) 22 < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have hlim := tendsto_entropyTemp_nhdsGT_zero_of_J_pos (by omega : 2 ≤ 7) (-3)
      (by norm_num : (0 : ℝ) < 53 / 10)
    have hneg : (-3 : ℝ) + Real.log ((7 : ℝ) - 1) < 0 := by
      have hlt : Real.log 6 < 3 := by
        have he3 : (6 : ℝ) < Real.exp 3 := by
          have he : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
          have hp : (2 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
          rw [← Real.exp_nat_mul] at hp
          norm_num at hp ⊢
          linarith
        have h := Real.log_lt_log (by norm_num) he3
        rwa [Real.log_exp] at h
      norm_num at *
      linarith
    exact hlim.eventually (Iio_mem_nhds hneg)
  · have hlim := tendsto_entropyTemp_nhdsGT_zero_of_J_neg (by omega : 1 ≤ 17) 2
      (by norm_num : (-53 / 10 : ℝ) < 0)
    exact hlim.eventually (Iio_mem_nhds (by norm_num))
  · have hlim := tendsto_entropyTemp_nhdsGT_zero_of_J_neg (by omega : 1 ≤ 22) 2
      (by norm_num : (-53 / 10 : ℝ) < 0)
    exact hlim.eventually (Iio_mem_nhds (by norm_num))

/-- Low-temperature magnetization limit (`T → 0+`, `1 ≤ q`):
$m(T, h, J, q) \to 0$ for all `h, J`. -/
theorem tendsto_magnetizationTemp_nhdsGT_zero {q : ℕ} (hq : 1 ≤ q) (h J : ℝ) :
    Tendsto (fun T : ℝ ↦ magnetizationTemp T h J q) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun T : ℝ ↦ T) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hid.neg) hid ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    rw [magnetizationTemp_eq hT.ne']
    have hA : 0 ≤ Real.exp (2 * (h + J / T)) * ((q : ℝ) - 1) :=
      mul_nonneg (Real.exp_pos _).le (cast_sub_one_nonneg hq)
    nlinarith [(sub_one_div_add_one_mem_Icc hA).1]
  · filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    rw [magnetizationTemp_eq hT.ne']
    have hA : 0 ≤ Real.exp (2 * (h + J / T)) * ((q : ℝ) - 1) :=
      mul_nonneg (Real.exp_pos _).le (cast_sub_one_nonneg hq)
    nlinarith [(sub_one_div_add_one_mem_Icc hA).2]

/-- In the antiferromagnetic regime `J < 0` (`2 ≤ q`), for any bounded field interval `h ∈ [a, b]`
(matching Figure `Graph-3DMAGNET-T-1`, lines 668–670), `magnetizationTemp T h J q < 0`
simultaneously for all `h ∈ [a, b]` once `T > 0` is sufficiently small. -/
theorem eventually_magnetizationTemp_neg_Icc_of_J_neg {q : ℕ} (hq : 2 ≤ q) (a b : ℝ) {J : ℝ}
    (hJ : J < 0) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ∈ Set.Ioo 0 T₀, ∀ h ∈ Set.Icc a b,
      magnetizationTemp T h J q < 0 := by
  have hq1 := cast_sub_one_pos hq
  set B := max 1 (2 * |b| + Real.log ((q : ℝ) - 1) + 1)
  have hB : 0 < B := by positivity
  refine ⟨-J / B, div_pos (neg_pos.mpr hJ) hB, fun T hT h hh ↦ ?_⟩
  rw [magnetizationTemp_eq hT.1.ne']
  have hden : 0 < 1 + Real.exp (2 * (h + J / T)) * ((q : ℝ) - 1) := by positivity
  have hlt_exp : Real.exp (2 * (h + J / T)) * ((q : ℝ) - 1) < 1 := by
    have hJT : J / T < -B := by
      rw [div_lt_iff₀ hT.1]
      have hTB : T * B < -J := by
        have := mul_lt_mul_of_pos_right hT.2 hB
        rwa [div_mul_cancel₀ _ hB.ne'] at this
      linarith
    have harg : 2 * (h + J / T) < -Real.log ((q : ℝ) - 1) := by
      have hb : h ≤ |b| := hh.2.trans (le_abs_self b)
      have hB1 : 2 * |b| + Real.log ((q : ℝ) - 1) + 1 ≤ B := le_max_right _ _
      linarith [abs_nonneg b]
    have hexp : Real.exp (2 * (h + J / T)) < ((q : ℝ) - 1)⁻¹ := by
      simpa [Real.exp_neg, Real.exp_log hq1] using Real.exp_lt_exp.mpr harg
    have hmul := mul_lt_mul_of_pos_right hexp hq1
    rwa [inv_mul_cancel₀ hq1.ne'] at hmul
  exact mul_neg_of_pos_of_neg hT.1 (div_neg_of_neg_of_pos (by linarith) hden)

/-- Low-temperature susceptibility limit (`T → 0+`, `1 ≤ q`):
$\chi(T, h, J, q) \to 0$ for all `h, J`. -/
theorem tendsto_susceptibilityTemp_nhdsGT_zero {q : ℕ} (hq : 1 ≤ q) (h J : ℝ) :
    Tendsto (fun T : ℝ ↦ susceptibilityTemp T h J q) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun T : ℝ ↦ T) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hid ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    rw [susceptibilityTemp_eq hT.ne']
    have := cast_sub_one_nonneg hq
    positivity
  · filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    have hle := susceptibility_le_inv_beta hq (one_div_pos.mpr hT) h J
    simpa [susceptibilityTemp_def, one_div_one_div] using hle

/-- Low-temperature specific heat limit (`T → 0+`, `1 ≤ q`):
$C(T, h, J, q) \to 0$ for all `h, J`. -/
theorem tendsto_heatCapacityTemp_nhdsGT_zero {q : ℕ} (hq : 1 ≤ q) (h J : ℝ) :
    Tendsto (fun T : ℝ ↦ heatCapacityTemp T h J q) (𝓝[>] 0) (𝓝 0) := by
  rcases lt_trichotomy J 0 with hJ | rfl | hJ
  · have hbound : Tendsto (fun T : ℝ ↦
        4 * J ^ 2 * ((q : ℝ) - 1) *
          ((1 / T) ^ 2 * Real.exp (2 * (h + J * (1 / T))))) (𝓝[>] 0) (𝓝 0) := by
      have h0 := (tendsto_pow_mul_exp_atTop 2 h hJ).comp tendsto_one_div_nhdsGT_zero
      simpa [Function.comp_def] using
        (tendsto_const_nhds (x := 4 * J ^ 2 * ((q : ℝ) - 1))).mul h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun T ↦ heatCapacityTemp_nonneg hq T h J) ?_
    filter_upwards [self_mem_nhdsWithin] with T _
    rw [heatCapacityTemp_def, heatCapacity_def]
    have hden1 : 1 ≤ 1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * (1 / T))) := by
      linarith [mul_nonneg (cast_sub_one_nonneg hq) (Real.exp_pos (2 * (h + J * (1 / T)))).le]
    have hden_sq : 1 ≤ (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * (1 / T)))) ^ 2 := by
      nlinarith
    have hnum_nn : 0 ≤ 4 * (1 / T) ^ 2 * J ^ 2 * ((q : ℝ) - 1) *
        Real.exp (2 * (h + J * (1 / T))) := by
      have := cast_sub_one_nonneg hq
      positivity
    calc
      (4 * (1 / T) ^ 2 * J ^ 2 * ((q : ℝ) - 1) * Real.exp (2 * (h + J * (1 / T)))) /
          (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * (1 / T)))) ^ 2
        ≤ (4 * (1 / T) ^ 2 * J ^ 2 * ((q : ℝ) - 1) * Real.exp (2 * (h + J * (1 / T)))) / 1 :=
          div_le_div_of_nonneg_left hnum_nn zero_lt_one hden_sq
      _ = 4 * J ^ 2 * ((q : ℝ) - 1) * ((1 / T) ^ 2 * Real.exp (2 * (h + J * (1 / T)))) := by ring
  · simp [heatCapacityTemp_def, heatCapacity_def]
  · rcases Nat.eq_or_lt_of_le hq with rfl | hq2
    · simp [heatCapacityTemp_def, heatCapacity_def]
    · have hq1 := cast_sub_one_pos hq2
      have hbound : Tendsto (fun T : ℝ ↦
          (4 * J ^ 2 / ((q : ℝ) - 1)) *
            ((1 / T) ^ 2 * Real.exp (2 * (-h + (-J) * (1 / T))))) (𝓝[>] 0) (𝓝 0) := by
        have h0 := (tendsto_pow_mul_exp_atTop 2 (-h) (neg_lt_zero.mpr hJ)).comp
          tendsto_one_div_nhdsGT_zero
        simpa [Function.comp_def] using
          (tendsto_const_nhds (x := 4 * J ^ 2 / ((q : ℝ) - 1))).mul h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
        (Eventually.of_forall fun T ↦ heatCapacityTemp_nonneg hq T h J) ?_
      filter_upwards [self_mem_nhdsWithin] with T _
      rw [heatCapacityTemp_def, heatCapacity_def, mul_assoc (4 * (1 / T) ^ 2 * J ^ 2)]
      set A := ((q : ℝ) - 1) * Real.exp (2 * (h + J * (1 / T)))
      have hA : 0 < A := by positivity
      have hden_ge : 4 * (1 / T) ^ 2 * J ^ 2 * A / (1 + A) ^ 2 ≤
          4 * (1 / T) ^ 2 * J ^ 2 * A / A ^ 2 := by
        refine div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hA) ?_
        nlinarith
      refine hden_ge.trans_eq ?_
      have hinv_exp : Real.exp (2 * (-h + (-J) * (1 / T))) =
          (Real.exp (2 * (h + J * (1 / T))))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      dsimp only [A]
      rw [hinv_exp]
      field_simp [hq1.ne', (Real.exp_pos (2 * (h + J * (1 / T)))).ne']

end Asymptotics

/-! ### 2. Specific Heat Capacity Peak Attainment and $q$-Monotonicity Analysis -/

section HeatCapacityPeakAndErrata

private lemma cosh_strictMono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Real.cosh a < Real.cosh b := by
  have hprod1 : Real.exp b * Real.exp (-(a + b)) = Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; ring
  have hprod2 : Real.exp a * Real.exp (-(a + b)) = Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul : 0 < (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) :=
    mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hab))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  rw [Real.cosh_eq, Real.cosh_eq]
  linarith [show (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) =
    (Real.exp b + Real.exp (-b)) - (Real.exp a + Real.exp (-a)) by
    rw [mul_sub, mul_one, sub_mul, hprod1, hprod2]; ring]

/-- `cosh`-squared identity for `heatCapacityTemp` when `2 ≤ q` and `T ≠ 0`:
$C(T, h, J, q) = \frac{(J/T)^2}{\cosh^2(J/T + h + \frac{1}{2}\ln(q - 1))}$. -/
theorem heatCapacityTemp_eq_div_cosh_sq {q : ℕ} (hq : 2 ≤ q) {T : ℝ} (hT : T ≠ 0) (h J : ℝ) :
    heatCapacityTemp T h J q =
      (J / T) ^ 2 / Real.cosh (J / T + h + (1 / 2 : ℝ) * Real.log ((q : ℝ) - 1)) ^ 2 := by
  have hq1 := cast_sub_one_pos hq
  set u := J / T + h + (1 / 2 : ℝ) * Real.log ((q : ℝ) - 1)
  have hexp2 : Real.exp (2 * u) = ((q : ℝ) - 1) * Real.exp (2 * (h + J / T)) := by
    rw [show 2 * u = Real.log ((q : ℝ) - 1) + 2 * (h + J / T) by dsimp only [u]; ring,
      Real.exp_add, Real.exp_log hq1]
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hsq : Real.exp u ^ 2 = Real.exp (2 * u) := by rw [sq, ← Real.exp_add, two_mul]
  have hcosh : Real.cosh u = (Real.exp (2 * u) + 1) / (2 * Real.exp u) := by
    rw [Real.cosh_eq, Real.exp_neg, ← hsq, eq_div_iff (by positivity)]
    have hexp_ne : Real.exp u ≠ 0 := hexp_pos.ne'
    calc
      (Real.exp u + (Real.exp u)⁻¹) / 2 * (2 * Real.exp u)
        = Real.exp u * Real.exp u + (Real.exp u)⁻¹ * Real.exp u := by ring
      _ = Real.exp u ^ 2 + 1 := by rw [sq, inv_mul_cancel₀ hexp_ne]
  rw [heatCapacityTemp_eq hT, hcosh, div_pow, div_pow, div_div_eq_mul_div]
  have he1 : 2 * h + 2 * J / T = 2 * (h + J / T) := by ring
  have hnum : 4 * Real.exp (2 * h + 2 * J / T) * J ^ 2 * ((q : ℝ) - 1) =
      4 * Real.exp (2 * u) * J ^ 2 := by
    rw [he1, mul_assoc, mul_comm (J ^ 2), ← mul_assoc, mul_assoc 4,
      mul_comm (Real.exp _), ← hexp2]
  rw [hnum, ← hexp2]
  set E := Real.exp (2 * u)
  set e := Real.exp u
  have hden1 : 1 + E ≠ 0 := by dsimp only [E]; positivity
  have hden2 : E + 1 ≠ 0 := by dsimp only [E]; positivity
  calc
    4 * E * J ^ 2 / ((1 + E) ^ 2 * T ^ 2)
      = (J ^ 2 / T ^ 2) * (4 * E) / (E + 1) ^ 2 := by
        field_simp [hT, hden1, hden2]; ring
    _ = (J ^ 2 / T ^ 2) * (2 * e) ^ 2 / (E + 1) ^ 2 := by
        rw [mul_pow, hsq]; ring

/-- For `2 ≤ q` and `J ≠ 0`, `heatCapacityTemp · h J q` attains a global maximum on `(0, ∞)`
(lines 808–810). -/
theorem exists_isGreatest_heatCapacityTemp {q : ℕ} (hq : 2 ≤ q) (h : ℝ) {J : ℝ} (hJ : J ≠ 0) :
    ∃ C_max : ℝ, IsGreatest
      (Set.range fun T : Set.Ioi (0 : ℝ) ↦ heatCapacityTemp T.1 h J q) C_max := by
  let f : ℝ → ℝ := fun T ↦ heatCapacityTemp T h J q
  have hf1 : 0 < f 1 := heatCapacityTemp_pos hq one_ne_zero h hJ
  have hlim0 := tendsto_heatCapacityTemp_nhdsGT_zero (by omega : 1 ≤ q) h J
  have hlimInf := tendsto_heatCapacityTemp_atTop (by omega : 1 ≤ q) h J
  obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim0 (f 1) hf1
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hlimInf.eventually (Metric.ball_mem_nhds 0 hf1))
  let a := min (1 / 2 : ℝ) (δ / 2)
  let b := max 2 B
  have ha0 : 0 < a := lt_min (by norm_num) (half_pos hδpos)
  have ha1 : a < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hb1 : 1 < b := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
  have hcont : ContinuousOn f (Set.Ioi 0) := by
    have hcont_beta : Continuous (fun β : ℝ ↦ heatCapacity β h J q) :=
      (contDiff_heatCapacity_beta (by omega : 1 ≤ q) h J).continuous
    have hcont_inv : ContinuousOn (fun T : ℝ ↦ 1 / T) (Set.Ioi 0) :=
      continuousOn_const.div continuousOn_id fun T (hT : 0 < T) ↦ hT.ne'
    have hf_eq : f = fun T : ℝ ↦ heatCapacity (1 / T) h J q := by
      ext T; exact heatCapacityTemp_def T h J q
    rw [hf_eq]
    exact hcont_beta.comp_continuousOn hcont_inv
  have hcompact : IsCompact (Set.Icc a b) := isCompact_Icc
  have hne : (Set.Icc a b).Nonempty := ⟨1, ha1.le, hb1.le⟩
  obtain ⟨T₀, hT₀_mem, hT₀_max⟩ :=
    hcompact.exists_isMaxOn hne (hcont.mono fun T hT ↦ ha0.trans_le hT.1)
  refine ⟨f T₀, ⟨⟨⟨T₀, ha0.trans_le hT₀_mem.1⟩, rfl⟩, ?_⟩⟩
  rintro _ ⟨⟨T, (hT : 0 < T)⟩, rfl⟩
  have hf1_le : f 1 ≤ f T₀ := hT₀_max ⟨ha1.le, hb1.le⟩
  rcases lt_or_ge T a with hTa | hTa
  · have hTδ : dist T 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hT]
      exact hTa.trans_le ((min_le_right _ _).trans (half_lt_self hδpos).le)
    have hlt := hδ hT hTδ
    rw [Real.dist_eq, sub_zero] at hlt
    exact (le_of_lt (lt_of_le_of_lt (le_abs_self _) hlt)).trans hf1_le
  · rcases le_or_gt T b with hTb | hTb
    · exact hT₀_max ⟨hTa, hTb⟩
    · have hB_le : B ≤ T := (le_max_right 2 B).trans hTb.le
      have hlt := hB T hB_le
      rw [Real.dist_eq, sub_zero] at hlt
      exact (le_of_lt (lt_of_le_of_lt (le_abs_self _) hlt)).trans hf1_le

/-- Exact global upper bound `heatCapacityTemp T 4 (-1) 2 ≤ 25` for all `T > 0`. -/
theorem heatCapacityTemp_four_neg_one_two_le {T : ℝ} (hT : 0 < T) :
    heatCapacityTemp T 4 (-1) 2 ≤ 25 := by
  rw [heatCapacityTemp_eq_div_cosh_sq (by omega) hT.ne']
  have hlog : Real.log (((2 : ℕ) : ℝ) - 1) = 0 := by norm_num
  rw [hlog, mul_zero, add_zero, div_pow, div_le_iff₀ (sq_pos_of_pos (Real.cosh_pos _))]
  have hcosh : 1 / T ≤ 5 * Real.cosh (-1 / T + 4) := by
    rw [show -1 / T + 4 = -(1 / T - 4) by ring, Real.cosh_neg]
    rcases le_or_gt (1 / T) 5 with hle | hgt
    · have h1 : 1 ≤ Real.cosh (1 / T - 4) := by
        rw [Real.cosh_eq]
        linarith [Real.add_one_le_exp (1 / T - 4), Real.add_one_le_exp (-(1 / T - 4))]
      linarith
    · set u := 1 / T - 4
      have hu : 1 < u := by dsimp only [u]; linarith
      have hexp : (1 + u / 2) ^ 2 ≤ Real.exp u := by
        have h1 : 1 + u / 2 ≤ Real.exp (u / 2) := by
          simpa [add_comm] using Real.add_one_le_exp (u / 2)
        have hsq : (1 + u / 2) ^ 2 ≤ Real.exp (u / 2) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h1 2
        simpa [sq, ← Real.exp_add, add_halves] using hsq
      have h2cosh : 1 + u + u ^ 2 / 4 < 2 * Real.cosh u := by
        rw [Real.cosh_eq]
        have heneg : 0 < Real.exp (-u) := Real.exp_pos _
        linarith
      have hpoly : 4 + u ≤ (5 / 2 : ℝ) * (1 + u + u ^ 2 / 4) := by
        nlinarith [sq_nonneg (u - 1)]
      have h1T : 1 / T = 4 + u := by dsimp only [u]; ring
      rw [h1T]
      linarith
  have hneg : (-1 : ℝ) ^ 2 / T ^ 2 = (1 / T) ^ 2 := by ring
  rw [hneg]
  nlinarith [sq_nonneg (5 * Real.cosh (-1 / T + 4) - 1 / T), one_div_pos.mpr hT]

/-- Explicit witness `25 < heatCapacityTemp (2 / 11) 4 (-1) 20` for `q = 20`. -/
theorem heatCapacityTemp_four_neg_one_twenty_gt :
    25 < heatCapacityTemp (2 / 11) 4 (-1) 20 := by
  rw [heatCapacityTemp_eq (by norm_num)]
  have hexp_lo : (19 : ℝ) < Real.exp 3 := by
    have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hp : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp ⊢
    linarith
  have hexp_hi : Real.exp 3 < 21 := by
    have he : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hp : Real.exp 1 ^ 3 < (2.72 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he (Real.exp_pos _).le (by norm_num)
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp ⊢
    linarith
  set x := Real.exp 3
  have hx_pos : 0 < x := Real.exp_pos 3
  have hinv : Real.exp (2 * (4 + (-1 : ℝ) / (2 / 11))) = x⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hinv2 : Real.exp (2 * 4 + 2 * (-1 : ℝ) / (2 / 11)) = x⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hinv, hinv2]
  have hineq : 100 * (x + 19) ^ 2 < 121 * 76 * x := by nlinarith
  have hden : 0 < (1 + (((20 : ℕ) : ℝ) - 1) * x⁻¹) ^ 2 * ((2 / 11 : ℝ) ^ 2) := by positivity
  rw [lt_div_iff₀ hden]
  have hpos : 0 < 121 * x ^ 2 := by positivity
  rw [← mul_lt_mul_iff_left₀ hpos]
  calc
    25 * ((1 + (((20 : ℕ) : ℝ) - 1) * x⁻¹) ^ 2 * (2 / 11 : ℝ) ^ 2) * (121 * x ^ 2)
      = 100 * (x + 19) ^ 2 := by field_simp [hx_pos.ne']; ring
    _ < 121 * 76 * x := hineq
    _ = 4 * x⁻¹ * (-1 : ℝ) ^ 2 * (((20 : ℕ) : ℝ) - 1) * (121 * x ^ 2) := by
      field_simp [hx_pos.ne']; ring

/-- Counterexample refuting the unrestricted claim in Section 4.4 (line 867)
("as $q$ decreases, the value of the peak increases"): at `h = 4, J = -1`, the exact specific-heat
peak strictly *increases* when `q` increases from `2` to `20`. -/
theorem heatCapacity_peak_counterexample :
    ∃ C₂ C₂₀ : ℝ,
      IsGreatest (Set.range fun T : Set.Ioi (0 : ℝ) ↦ heatCapacityTemp T.1 4 (-1) 2) C₂ ∧
      IsGreatest (Set.range fun T : Set.Ioi (0 : ℝ) ↦ heatCapacityTemp T.1 4 (-1) 20) C₂₀ ∧
      C₂ < C₂₀ := by
  obtain ⟨C₂, hC₂⟩ :=
    exists_isGreatest_heatCapacityTemp (by omega : 2 ≤ 2) 4 (by norm_num : (-1 : ℝ) ≠ 0)
  obtain ⟨C₂₀, hC₂₀⟩ :=
    exists_isGreatest_heatCapacityTemp (by omega : 2 ≤ 20) 4 (by norm_num : (-1 : ℝ) ≠ 0)
  refine ⟨C₂, C₂₀, hC₂, hC₂₀, ?_⟩
  obtain ⟨⟨T₂, hT₂⟩, rfl⟩ := hC₂.1
  have hle : heatCapacityTemp T₂ 4 (-1) 2 ≤ 25 := heatCapacityTemp_four_neg_one_two_le hT₂
  have hlt : 25 < heatCapacityTemp (2 / 11) 4 (-1) 20 := heatCapacityTemp_four_neg_one_twenty_gt
  have hC₂₀_ge : heatCapacityTemp (2 / 11) 4 (-1) 20 ≤ C₂₀ :=
    hC₂₀.2 ⟨⟨2 / 11, by norm_num⟩, rfl⟩
  linarith

/-- Valid ferromagnetic regime for line 867: when `0 < J`, `2 ≤ q₁ < q₂`, and
`-(1 / 2) * Real.log (q₁ - 1) ≤ h` (in particular for any `0 ≤ h`), decreasing `q` strictly
increases `heatCapacityTemp T h J q` at every `T > 0`. -/
theorem heatCapacityTemp_strictAnti_q_of_pos_J {q₁ q₂ : ℕ} (hq₁ : 2 ≤ q₁) (hq : q₁ < q₂)
    {T h J : ℝ} (hT : 0 < T) (hJ : 0 < J) (hh : -(1 / 2 : ℝ) * Real.log ((q₁ : ℝ) - 1) ≤ h) :
    heatCapacityTemp T h J q₂ < heatCapacityTemp T h J q₁ := by
  have hq₂ : 2 ≤ q₂ := by omega
  rw [heatCapacityTemp_eq_div_cosh_sq hq₁ hT.ne', heatCapacityTemp_eq_div_cosh_sq hq₂ hT.ne']
  set u₁ := J / T + h + (1 / 2 : ℝ) * Real.log ((q₁ : ℝ) - 1)
  set u₂ := J / T + h + (1 / 2 : ℝ) * Real.log ((q₂ : ℝ) - 1)
  have hu₁ : 0 < u₁ := by
    have hJT : 0 < J / T := div_pos hJ hT
    dsimp only [u₁]; linarith
  have hu₁₂ : u₁ < u₂ := by
    have h1 : (0 : ℝ) < (q₁ : ℝ) - 1 := cast_sub_one_pos hq₁
    have h12 : (q₁ : ℝ) - 1 < (q₂ : ℝ) - 1 := by
      have : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq
      linarith
    have hlog := Real.log_lt_log h1 h12
    dsimp only [u₁, u₂]; linarith
  have hcosh_lt : Real.cosh u₁ < Real.cosh u₂ := cosh_strictMono_nonneg hu₁.le hu₁₂
  have hsq_lt : Real.cosh u₁ ^ 2 < Real.cosh u₂ ^ 2 :=
    pow_lt_pow_left₀ hcosh_lt (Real.cosh_pos u₁).le (by norm_num)
  exact div_lt_div_of_pos_left (sq_pos_of_pos (div_pos hJ hT))
    (sq_pos_of_pos (Real.cosh_pos u₁)) hsq_lt

/-- Consequently, in the ferromagnetic regime `0 < J` (for any external field `h : ℝ`),
the global heat-capacity peak strictly increases as `q` decreases from `q₂` to `q₁`. -/
theorem heatCapacityTemp_peak_strictAnti_q {q₁ q₂ : ℕ} (hq₁ : 2 ≤ q₁) (hq : q₁ < q₂)
    {h J C₁ C₂ : ℝ} (hJ : 0 < J)
    (hC₁ : IsGreatest (Set.range fun T : Set.Ioi (0 : ℝ) ↦ heatCapacityTemp T.1 h J q₁) C₁)
    (hC₂ : IsGreatest (Set.range fun T : Set.Ioi (0 : ℝ) ↦ heatCapacityTemp T.1 h J q₂) C₂) :
    C₂ < C₁ := by
  obtain ⟨⟨T₂, (hT₂ : 0 < T₂)⟩, rfl⟩ := hC₂.1
  have hq₂ : 2 ≤ q₂ := by omega
  have h1 : (0 : ℝ) < (q₁ : ℝ) - 1 := cast_sub_one_pos hq₁
  have h12 : (q₁ : ℝ) - 1 < (q₂ : ℝ) - 1 := by
    have : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq
    linarith
  set Δ : ℝ := (1 / 2 : ℝ) * (Real.log ((q₂ : ℝ) - 1) - Real.log ((q₁ : ℝ) - 1))
  have hΔ : 0 < Δ := mul_pos (by norm_num) (sub_pos.mpr (Real.log_lt_log h1 h12))
  set x₂ : ℝ := J / T₂
  have hx₂ : 0 < x₂ := div_pos hJ hT₂
  set x₁ : ℝ := x₂ + Δ
  have hx₁ : 0 < x₁ := add_pos hx₂ hΔ
  set T₁ : ℝ := J / x₁
  have hT₁ : 0 < T₁ := div_pos hJ hx₁
  have hJT₁ : J / T₁ = x₁ := by
    dsimp only [T₁]
    field_simp [hJ.ne', hx₁.ne']
  have hcosh_arg : J / T₁ + h + (1 / 2 : ℝ) * Real.log ((q₁ : ℝ) - 1) =
      J / T₂ + h + (1 / 2 : ℝ) * Real.log ((q₂ : ℝ) - 1) := by
    rw [hJT₁]
    dsimp only [x₁, x₂, Δ]
    ring
  have hlt : heatCapacityTemp T₂ h J q₂ < heatCapacityTemp T₁ h J q₁ := by
    rw [heatCapacityTemp_eq_div_cosh_sq hq₂ hT₂.ne',
      heatCapacityTemp_eq_div_cosh_sq hq₁ hT₁.ne', hcosh_arg]
    have hsq : (J / T₂) ^ 2 < (J / T₁) ^ 2 := by
      rw [hJT₁]
      exact pow_lt_pow_left₀ (lt_add_of_pos_right x₂ hΔ) hx₂.le (by norm_num)
    exact div_lt_div_of_pos_right hsq (sq_pos_of_pos (Real.cosh_pos _))
  have hle : heatCapacityTemp T₁ h J q₁ ≤ C₁ := hC₁.2 ⟨⟨T₁, hT₁⟩, rfl⟩
  linarith

end HeatCapacityPeakAndErrata

end Papers.arxiv_2504_17616
