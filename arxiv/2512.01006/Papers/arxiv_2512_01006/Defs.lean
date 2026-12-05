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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Threshold Power-Law Reservoir Dynamics and Test Loss

Core definitions, regularity properties, positive homogeneity, integral-curve characterizations,
mean-squared test loss, and unconditional `[0, T]` solution existence for sublinear and ReLU
threshold power-law recurrent neural networks (`0 < k ≤ 1`), formalizing the dynamical framework of
Wilten Nicola, *The Coupling Strength Is a Scale Parameter in Threshold Power-Law Reservoirs and
Does Not Influence Training Accuracy* (`arXiv:2512.01006v1`).

## Main declarations

- **Threshold power-law transfer function**:
  - `Papers.arxiv_2512_01006.thresholdPowerLaw`: scalar transfer function $f_k(z) = z^k$ for
    $z > 0$ and $0$ for $z \le 0$, with specializations
    `Papers.arxiv_2512_01006.thresholdPowerLaw_one` (ReLU) and
    `Papers.arxiv_2512_01006.thresholdPowerLaw_half` (quadratic integrate-and-fire square-root
    rate).
  - `Papers.arxiv_2512_01006.thresholdPowerLaw_mul_of_pos`,
    `Papers.arxiv_2512_01006.thresholdPowerLaw_mul_of_nonneg`: positive homogeneity
    $f_k(c z) = c^k f_k(z)$.
  - `Papers.arxiv_2512_01006.continuous_thresholdPowerLaw`,
    `Papers.arxiv_2512_01006.monotone_thresholdPowerLaw`,
    `Papers.arxiv_2512_01006.lipschitzWith_one_thresholdPowerLaw_one`,
    `Papers.arxiv_2512_01006.hasDerivAt_thresholdPowerLaw_of_pos`,
    `Papers.arxiv_2512_01006.hasDerivAt_thresholdPowerLaw_of_gt_one`,
    `Papers.arxiv_2512_01006.contDiff_one_thresholdPowerLaw`,
    `Papers.arxiv_2512_01006.exists_lipschitzOnWith_thresholdPowerLaw_Icc_pos`,
    `Papers.arxiv_2512_01006.exists_lipschitzOnWith_thresholdPowerLaw_closedBall`,
    `Papers.arxiv_2512_01006.thresholdPowerLaw_le_one_add_abs`: continuity, monotonicity,
    differentiability, $C^1$ regularity for $k > 1$, local Lipschitz bounds, and sublinear growth
    for $0 \le k \le 1$.
- **Vector firing rate and initial reservoir ODE**:
  - `Papers.arxiv_2512_01006.firingRateVec`,
    `Papers.arxiv_2512_01006.firingRateVec_smul_of_pos`,
    `Papers.arxiv_2512_01006.continuous_firingRateVec`.
  - `Papers.arxiv_2512_01006.reservoirVecField`,
    `Papers.arxiv_2512_01006.reservoirVecField_neg_coupling`,
    `Papers.arxiv_2512_01006.continuous_reservoirVecField`.
  - `Papers.arxiv_2512_01006.IsReservoirSolOn`, `Papers.arxiv_2512_01006.IsReservoirSol`,
    `Papers.arxiv_2512_01006.isReservoirSolOn_neg_coupling`,
    `Papers.arxiv_2512_01006.isReservoirSol_neg_coupling`,
    `Papers.arxiv_2512_01006.isReservoirSol_iff_coord`.
- **Trained low-rank perturbed reservoir and test loss**:
  - `Papers.arxiv_2512_01006.perturbedWeights`, `Papers.arxiv_2512_01006.decodedOutput`,
    `Papers.arxiv_2512_01006.trainedReservoirVecField`,
    `Papers.arxiv_2512_01006.trainedReservoirVecField_eq_add_feedback`.
  - `Papers.arxiv_2512_01006.IsTrainedReservoirSolOn`,
    `Papers.arxiv_2512_01006.IsTrainedReservoirSol`.
  - `Papers.arxiv_2512_01006.testLoss`,
    `Papers.arxiv_2512_01006.intervalIntegrable_sq_decodedOutput_sub`,
    `Papers.arxiv_2512_01006.testLoss_nonneg`.
- **Unconditional `[0, T]` solution existence (`0 < k ≤ 1`) and uniqueness (`1 ≤ k`)**:
  - `Papers.arxiv_2512_01006.exists_isReservoirSolOn_Icc`,
    `Papers.arxiv_2512_01006.exists_isTrainedReservoirSolOn_Icc`,
    `Papers.arxiv_2512_01006.isReservoirSolOn_eqOn_Icc_of_one_le`.

## Source correspondence

- Equations `\label{ss1}`–`\label{ss2}` (`openwork.tex`, lines 73–76):
  `Papers.arxiv_2512_01006.thresholdPowerLaw`,
  `Papers.arxiv_2512_01006.thresholdPowerLaw_one`,
  `Papers.arxiv_2512_01006.thresholdPowerLaw_half`, `Papers.arxiv_2512_01006.firingRateVec`,
  `Papers.arxiv_2512_01006.reservoirVecField`,
  `Papers.arxiv_2512_01006.isReservoirSol_iff_coord`.
- Sign absorption for negative coupling $g$ (`openwork.tex`, line 86) and initial reservoir matrix
  ODE `\label{r1}` (line 90): `Papers.arxiv_2512_01006.reservoirVecField_neg_coupling`,
  `Papers.arxiv_2512_01006.IsReservoirSolOn`, `Papers.arxiv_2512_01006.IsReservoirSol`,
  `Papers.arxiv_2512_01006.isReservoirSolOn_neg_coupling`,
  `Papers.arxiv_2512_01006.isReservoirSol_neg_coupling`,
  `Papers.arxiv_2512_01006.exists_isReservoirSolOn_Icc`,
  `Papers.arxiv_2512_01006.isReservoirSolOn_eqOn_Icc_of_one_le`.
- Low-rank trained reservoir `\label{r2}` (`openwork.tex`, lines 94–95):
  `Papers.arxiv_2512_01006.perturbedWeights`, `Papers.arxiv_2512_01006.decodedOutput`,
  `Papers.arxiv_2512_01006.trainedReservoirVecField`,
  `Papers.arxiv_2512_01006.trainedReservoirVecField_eq_add_feedback`,
  `Papers.arxiv_2512_01006.IsTrainedReservoirSolOn`,
  `Papers.arxiv_2512_01006.IsTrainedReservoirSol`,
  `Papers.arxiv_2512_01006.exists_isTrainedReservoirSolOn_Icc`.
- Mean-squared test loss `\label{test_loss}` (`openwork.tex`, lines 98–99):
  `Papers.arxiv_2512_01006.testLoss`,
  `Papers.arxiv_2512_01006.intervalIntegrable_sq_decodedOutput_sub`,
  `Papers.arxiv_2512_01006.testLoss_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2512_01006

/-! ## Threshold Power-Law Transfer Function -/

/-- Threshold power-law transfer function $f_k(z) = z^k$ for $z > 0$ and $0$ for $z \le 0$. -/
noncomputable def thresholdPowerLaw (k z : ℝ) : ℝ :=
  if 0 < z then z ^ k else 0

/-- Defining formula for `Papers.arxiv_2512_01006.thresholdPowerLaw`. -/
theorem thresholdPowerLaw_def (k z : ℝ) :
    thresholdPowerLaw k z = if 0 < z then z ^ k else 0 :=
  rfl

@[simp, grind =]
theorem thresholdPowerLaw_of_pos {k z : ℝ} (hz : 0 < z) :
    thresholdPowerLaw k z = z ^ k :=
  ite_eq_left hz

@[simp, grind =]
theorem thresholdPowerLaw_of_nonpos {k z : ℝ} (hz : z ≤ 0) :
    thresholdPowerLaw k z = 0 :=
  ite_eq_right (not_lt.mpr hz)

/-- At zero input current, the threshold power-law transfer function vanishes. -/
theorem thresholdPowerLaw_zero (k : ℝ) :
    thresholdPowerLaw k 0 = 0 :=
  ite_eq_right (lt_irrefl 0)

/-- The threshold power-law transfer function is everywhere nonnegative for all exponents
$k \in \mathbb{R}$. -/
theorem thresholdPowerLaw_nonneg (k z : ℝ) :
    0 ≤ thresholdPowerLaw k z := by
  by_cases hz : 0 < z
  · rw [thresholdPowerLaw_of_pos hz]
    exact rpow_nonneg hz.le k
  · rw [thresholdPowerLaw_of_nonpos (le_of_not_gt hz)]

/-- For positive exponent $k > 0$, the threshold power-law transfer function equals
$\max(z, 0)^k$. -/
theorem thresholdPowerLaw_eq_max_rpow {k : ℝ} (hk : 0 < k) (z : ℝ) :
    thresholdPowerLaw k z = max z 0 ^ k := by
  by_cases hz : 0 < z
  · rw [thresholdPowerLaw_of_pos hz, max_eq_left hz.le]
  · have hz' : z ≤ 0 := le_of_not_gt hz
    rw [thresholdPowerLaw_of_nonpos hz', max_eq_right hz', zero_rpow hk.ne']

/-- At exponent $k = 1$, `Papers.arxiv_2512_01006.thresholdPowerLaw` specializes to the rectified
linear unit $\max(z, 0)$. -/
theorem thresholdPowerLaw_one (z : ℝ) :
    thresholdPowerLaw 1 z = max z 0 := by
  rw [thresholdPowerLaw_eq_max_rpow zero_lt_one, rpow_one]

/-- At exponent $k = 1 / 2$, `Papers.arxiv_2512_01006.thresholdPowerLaw` specializes to the
quadratic integrate-and-fire square-root transfer function $\sqrt{\max(z, 0)}$. -/
theorem thresholdPowerLaw_half (z : ℝ) :
    thresholdPowerLaw (1 / 2) z = Real.sqrt (max z 0) := by
  rw [thresholdPowerLaw_eq_max_rpow (by positivity), sqrt_eq_rpow]

/-- Positive homogeneity of `Papers.arxiv_2512_01006.thresholdPowerLaw`: for every $c > 0$ and
arbitrary exponent $k \in \mathbb{R}$, $f_k(c z) = c^k f_k(z)$. -/
theorem thresholdPowerLaw_mul_of_pos {c : ℝ} (hc : 0 < c) (k z : ℝ) :
    thresholdPowerLaw k (c * z) = c ^ k * thresholdPowerLaw k z := by
  by_cases hz : 0 < z
  · have hcz : 0 < c * z := mul_pos hc hz
    rw [thresholdPowerLaw_of_pos hcz, thresholdPowerLaw_of_pos hz, mul_rpow hc.le hz.le]
  · have hz' : z ≤ 0 := le_of_not_gt hz
    have hcz : c * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hz'
    rw [thresholdPowerLaw_of_nonpos hcz, thresholdPowerLaw_of_nonpos hz', mul_zero]

/-- Nonnegative homogeneity of `Papers.arxiv_2512_01006.thresholdPowerLaw` for positive exponent
$k > 0$: for every $c \ge 0$, $f_k(c z) = c^k f_k(z)$. -/
theorem thresholdPowerLaw_mul_of_nonneg {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (z : ℝ) :
    thresholdPowerLaw k (c * z) = c ^ k * thresholdPowerLaw k z := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [zero_mul, thresholdPowerLaw_of_nonpos le_rfl, zero_rpow hk.ne', zero_mul]
  · exact thresholdPowerLaw_mul_of_pos hc_pos k z

/-- For positive exponent $k > 0$, `Papers.arxiv_2512_01006.thresholdPowerLaw k` is continuous on
$\mathbb{R}$. -/
theorem continuous_thresholdPowerLaw {k : ℝ} (hk : 0 < k) :
    Continuous (thresholdPowerLaw k) := by
  have heq : thresholdPowerLaw k = fun z ↦ max z 0 ^ k :=
    funext (thresholdPowerLaw_eq_max_rpow hk)
  rw [heq]
  exact (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hk.le

/-- For nonnegative exponent $k \ge 0$, `Papers.arxiv_2512_01006.thresholdPowerLaw k` is monotone
on $\mathbb{R}$. -/
theorem monotone_thresholdPowerLaw {k : ℝ} (hk : 0 ≤ k) :
    Monotone (thresholdPowerLaw k) := by
  intro x y hxy
  by_cases hx : 0 < x
  · have hy : 0 < y := hx.trans_le hxy
    rw [thresholdPowerLaw_of_pos hx, thresholdPowerLaw_of_pos hy]
    exact rpow_le_rpow hx.le hxy hk
  · rw [thresholdPowerLaw_of_nonpos (le_of_not_gt hx)]
    exact thresholdPowerLaw_nonneg k y

/-- The ReLU transfer function `Papers.arxiv_2512_01006.thresholdPowerLaw 1` is globally
$1$-Lipschitz. -/
theorem lipschitzWith_one_thresholdPowerLaw_one :
    LipschitzWith 1 (thresholdPowerLaw 1) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, thresholdPowerLaw_one,
    thresholdPowerLaw_one]
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · rw [max_eq_right hx, max_eq_right hy, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy,
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx,
      abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
    linarith
  · rw [max_eq_left hx, max_eq_left hy]

/-- At any strictly positive input $z > 0$, `Papers.arxiv_2512_01006.thresholdPowerLaw k` has
derivative $k z^{k - 1}$. -/
theorem hasDerivAt_thresholdPowerLaw_of_pos {k z : ℝ} (hz : 0 < z) :
    HasDerivAt (thresholdPowerLaw k) (k * z ^ (k - 1)) z := by
  have hev : thresholdPowerLaw k =ᶠ[𝓝 z] fun w ↦ w ^ k := by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    exact thresholdPowerLaw_of_pos hw
  exact (Real.hasDerivAt_rpow_const (Or.inl hz.ne')).congr_of_eventuallyEq hev

/-- For supralinear exponent $k > 1$, `Papers.arxiv_2512_01006.thresholdPowerLaw k` is everywhere
differentiable on $\mathbb{R}$ with derivative $k f_{k - 1}(z)$. -/
theorem hasDerivAt_thresholdPowerLaw_of_gt_one {k : ℝ} (hk : 1 < k) (z : ℝ) :
    HasDerivAt (thresholdPowerLaw k) (k * thresholdPowerLaw (k - 1) z) z := by
  rcases lt_trichotomy 0 z with hz | rfl | hz
  · rw [thresholdPowerLaw_of_pos hz]
    exact hasDerivAt_thresholdPowerLaw_of_pos hz
  · rw [thresholdPowerLaw_of_nonpos le_rfl, mul_zero]
    have hleft : HasDerivWithinAt (thresholdPowerLaw k) 0 (Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr ?_
        (thresholdPowerLaw_of_nonpos le_rfl)
      intro w hw
      exact thresholdPowerLaw_of_nonpos hw
    have hright : HasDerivWithinAt (thresholdPowerLaw k) 0 (Ici 0) 0 := by
      have hk0 : 0 < k := zero_lt_one.trans hk
      have hk1 : k - 1 ≠ 0 := sub_ne_zero.mpr hk.ne'
      have hd0 : HasDerivAt (fun w : ℝ ↦ w ^ k) 0 0 := by
        simpa [zero_rpow hk1] using Real.hasDerivAt_rpow_const (x := 0) (p := k) (Or.inr hk.le)
      refine hd0.hasDerivWithinAt.congr ?_ (by simp [zero_rpow hk0.ne'])
      intro w hw
      rcases hw.eq_or_lt with rfl | hw_pos
      · simp [zero_rpow hk0.ne']
      · exact thresholdPowerLaw_of_pos hw_pos
    simpa [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  · rw [thresholdPowerLaw_of_nonpos hz.le, mul_zero]
    have hev : thresholdPowerLaw k =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hz] with w hw
      exact thresholdPowerLaw_of_nonpos hw.le
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev

/-- For supralinear exponent $k > 1$,
`Papers.arxiv_2512_01006.thresholdPowerLaw k` is continuously differentiable ($C^1$) on
$\mathbb{R}$. -/
theorem contDiff_one_thresholdPowerLaw {k : ℝ} (hk : 1 < k) :
    ContDiff ℝ 1 (thresholdPowerLaw k) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_thresholdPowerLaw_of_gt_one hk z).differentiableAt, ?_⟩
  have hderiv : deriv (thresholdPowerLaw k) = fun z ↦ k * thresholdPowerLaw (k - 1) z :=
    funext fun z ↦ (hasDerivAt_thresholdPowerLaw_of_gt_one hk z).deriv
  rw [hderiv]
  exact continuous_const.mul (continuous_thresholdPowerLaw (sub_pos.mpr hk))

/-- On any compact interval $[a, b] \subset (0, \infty)$ with $a > 0$,
`Papers.arxiv_2512_01006.thresholdPowerLaw k` is Lipschitz for every real exponent
$k \in \mathbb{R}$. -/
theorem exists_lipschitzOnWith_thresholdPowerLaw_Icc_pos {a : ℝ} (ha : 0 < a) (b k : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K (thresholdPowerLaw k) (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · have hcont : ContinuousOn (fun z : ℝ ↦ ‖k * z ^ (k - 1)‖₊) (Icc a b) := fun z hz ↦ by
      have hz_pos : 0 < z := ha.trans_le hz.1
      exact ((continuousAt_const.mul
        (continuousAt_id.rpow_const (Or.inl hz_pos.ne')))).nnNorm.continuousWithinAt
    obtain ⟨z₀, -, hz₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hcont
    refine ⟨‖k * z₀ ^ (k - 1)‖₊,
      Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc a b)
        (fun z hz ↦ (hasDerivAt_thresholdPowerLaw_of_pos (ha.trans_le hz.1)).hasDerivWithinAt)
        fun z hz ↦ hz₀ hz⟩
  · refine ⟨0, ?_⟩
    rw [Icc_eq_empty hab]
    exact lipschitzOnWith_empty 0 (thresholdPowerLaw k)

/-- For exponent $k \ge 1$,
`Papers.arxiv_2512_01006.thresholdPowerLaw k` is Lipschitz on every closed ball
$\overline{B}(0, R) \subset \mathbb{R}$. -/
theorem exists_lipschitzOnWith_thresholdPowerLaw_closedBall {k : ℝ} (hk : 1 ≤ k) (R : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K (thresholdPowerLaw k) (Metric.closedBall (0 : ℝ) R) := by
  rcases hk.eq_or_lt with rfl | hk_gt
  · exact ⟨1, lipschitzWith_one_thresholdPowerLaw_one.lipschitzOnWith⟩
  · let R' : ℝ := max R 0
    have hR' : 0 ≤ R' := le_max_right R 0
    have hcont : Continuous (fun z : ℝ ↦ ‖k * thresholdPowerLaw (k - 1) z‖₊) :=
      (continuous_const.mul (continuous_thresholdPowerLaw (sub_pos.mpr hk_gt))).nnNorm
    obtain ⟨z₀, -, hz₀⟩ := (isCompact_closedBall (0 : ℝ) R').exists_isMaxOn
      ⟨0, mem_closedBall_self hR'⟩ hcont.continuousOn
    refine ⟨‖k * thresholdPowerLaw (k - 1) z₀‖₊, ?_⟩
    exact (Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_closedBall (0 : ℝ) R')
      (fun z _ ↦ (hasDerivAt_thresholdPowerLaw_of_gt_one hk_gt z).hasDerivWithinAt)
      fun z hz ↦ hz₀ hz).mono (closedBall_subset_closedBall (le_max_left R 0))

/-- Sublinear affine upper bound: for $0 \le k \le 1$ and all $z \in \mathbb{R}$,
$f_k(z) \le 1 + |z|$. -/
theorem thresholdPowerLaw_le_one_add_abs {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1) (z : ℝ) :
    thresholdPowerLaw k z ≤ 1 + |z| := by
  by_cases hz : 0 < z
  · rw [thresholdPowerLaw_of_pos hz]
    rcases le_or_gt z 1 with hz1 | hz1
    · calc z ^ k ≤ 1 ^ k := rpow_le_rpow hz.le hz1 hk₀
        _ = 1 := one_rpow k
        _ ≤ 1 + |z| := le_add_of_nonneg_right (abs_nonneg z)
    · calc z ^ k ≤ z ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hz1.le hk₁
        _ = |z| := by rw [rpow_one, abs_of_pos hz]
        _ ≤ 1 + |z| := by linarith
  · rw [thresholdPowerLaw_of_nonpos (le_of_not_gt hz)]
    positivity

/-! ## Vector Firing Rate -/

/-- Componentwise firing-rate vector $f_k(\bm{z})_j = f_k(z_j)$ on $\mathbb{R}^N$. -/
noncomputable def firingRateVec (k : ℝ) {N : ℕ} (z : Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ thresholdPowerLaw k (z j)

/-- Defining formula for `Papers.arxiv_2512_01006.firingRateVec`. -/
theorem firingRateVec_def (k : ℝ) {N : ℕ} (z : Fin N → ℝ) :
    firingRateVec k z = fun j ↦ thresholdPowerLaw k (z j) :=
  rfl

@[simp, grind =]
theorem firingRateVec_apply (k : ℝ) {N : ℕ} (z : Fin N → ℝ) (j : Fin N) :
    firingRateVec k z j = thresholdPowerLaw k (z j) :=
  rfl

@[simp]
theorem firingRateVec_zero (k : ℝ) {N : ℕ} :
    firingRateVec k (0 : Fin N → ℝ) = 0 := by
  ext j
  simp

/-- Positive scalar homogeneity of the vector firing rate: for $c > 0$,
$f_k(c \bm{z}) = c^k f_k(\bm{z})$. -/
theorem firingRateVec_smul_of_pos {c : ℝ} (hc : 0 < c) (k : ℝ) {N : ℕ} (z : Fin N → ℝ) :
    firingRateVec k (c • z) = (c ^ k) • firingRateVec k z := by
  ext j
  simp [thresholdPowerLaw_mul_of_pos hc]

/-- Continuity of `Papers.arxiv_2512_01006.firingRateVec k` on $\mathbb{R}^N$ for
positive exponent $k > 0$. -/
theorem continuous_firingRateVec {k : ℝ} (hk : 0 < k) {N : ℕ} :
    Continuous (firingRateVec k (N := N)) :=
  continuous_pi fun j ↦ (continuous_thresholdPowerLaw hk).comp (continuous_apply j)

/-! ## Initial (Untrained) Reservoir ODE -/

/-- Autonomous vector field $-\bm{z} + g\,\bm{\omega} f_k(\bm{z})$ of the initial (untrained)
threshold power-law reservoir. -/
noncomputable def reservoirVecField (k g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin N → ℝ) : Fin N → ℝ :=
  -z + g • (ω *ᵥ firingRateVec k z)

/-- Defining formula for `Papers.arxiv_2512_01006.reservoirVecField`. -/
theorem reservoirVecField_def (k g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin N → ℝ) :
    reservoirVecField k g ω z = -z + g • (ω *ᵥ firingRateVec k z) :=
  rfl

@[simp, grind =]
theorem reservoirVecField_apply (k g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin N → ℝ) (i : Fin N) :
    reservoirVecField k g ω z i = -z i + g * ∑ j : Fin N, ω i j * thresholdPowerLaw k (z j) := by
  simp [reservoirVecField, Matrix.mulVec, dotProduct]

@[simp]
theorem reservoirVecField_zero (k g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) :
    reservoirVecField k g ω 0 = 0 := by
  ext i
  simp

/-- Negating the scalar coupling strength $g$ is equivalent to negating the recurrent weight matrix
$\bm{\omega}$. -/
theorem reservoirVecField_neg_coupling (k g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin N → ℝ) :
    reservoirVecField k (-g) ω z = reservoirVecField k g (-ω) z := by
  simp [reservoirVecField, Matrix.neg_mulVec, neg_smul]

/-- Continuity of `Papers.arxiv_2512_01006.reservoirVecField k g ω` for positive exponent
$k > 0$. -/
theorem continuous_reservoirVecField {k : ℝ} (hk : 0 < k) (g : ℝ) {N : ℕ}
    (ω : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (reservoirVecField k g ω) := by
  have hck : Continuous (thresholdPowerLaw k) := continuous_thresholdPowerLaw hk
  refine continuous_pi fun i ↦ ?_
  simp only [reservoirVecField_apply]
  fun_prop

/-- Predicate asserting that `z : ℝ → Fin N → ℝ` solves the initial reservoir ODE
$\dot{\bm{z}} = -\bm{z} + g\,\bm{\omega} f_k(\bm{z})$ within a time subset `s : Set ℝ`. -/
def IsReservoirSolOn (k g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : ℝ → Fin N → ℝ) (s : Set ℝ) : Prop :=
  IsIntegralCurveOn z (fun _ ↦ reservoirVecField k g ω) s

/-- Predicate asserting that `z : ℝ → Fin N → ℝ` globally solves the initial reservoir ODE
$\dot{\bm{z}} = -\bm{z} + g\,\bm{\omega} f_k(\bm{z})$ on all of $\mathbb{R}$. -/
def IsReservoirSol (k g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : ℝ → Fin N → ℝ) : Prop :=
  IsIntegralCurve z (fun _ ↦ reservoirVecField k g ω)

/-- Defining equality for `Papers.arxiv_2512_01006.IsReservoirSolOn`. -/
theorem isReservoirSolOn_def (k g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : ℝ → Fin N → ℝ) (s : Set ℝ) :
    IsReservoirSolOn k g ω z s = IsIntegralCurveOn z (fun _ ↦ reservoirVecField k g ω) s :=
  rfl

/-- Defining equality for `Papers.arxiv_2512_01006.IsReservoirSol`. -/
theorem isReservoirSol_def (k g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : ℝ → Fin N → ℝ) :
    IsReservoirSol k g ω z = IsIntegralCurve z (fun _ ↦ reservoirVecField k g ω) :=
  rfl

@[simp, grind =]
theorem isReservoirSolOn_iff {k g : ℝ} {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {z : ℝ → Fin N → ℝ} {s : Set ℝ} :
    IsReservoirSolOn k g ω z s ↔
      ∀ t ∈ s, HasDerivWithinAt z (reservoirVecField k g ω (z t)) s t :=
  Iff.rfl

@[simp, grind =]
theorem isReservoirSol_iff {k g : ℝ} {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {z : ℝ → Fin N → ℝ} :
    IsReservoirSol k g ω z ↔ ∀ t, HasDerivAt z (reservoirVecField k g ω (z t)) t :=
  Iff.rfl

/-- Negating the scalar coupling strength $g$ is equivalent to negating the recurrent weight matrix
$\bm{\omega}$ for local reservoir solutions on `s`. -/
theorem isReservoirSolOn_neg_coupling (k g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : ℝ → Fin N → ℝ) (s : Set ℝ) :
    IsReservoirSolOn k (-g) ω z s ↔ IsReservoirSolOn k g (-ω) z s := by
  simp only [isReservoirSolOn_iff, reservoirVecField_neg_coupling]

/-- Negating the scalar coupling strength $g$ is equivalent to negating the recurrent weight matrix
$\bm{\omega}$ for global reservoir solutions. -/
theorem isReservoirSol_neg_coupling (k g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : ℝ → Fin N → ℝ) :
    IsReservoirSol k (-g) ω z ↔ IsReservoirSol k g (-ω) z := by
  simp only [isReservoirSol_iff, reservoirVecField_neg_coupling]

/-- Every global initial reservoir solution restricts to a solution on any time subset `s`. -/
theorem IsReservoirSol.isReservoirSolOn {k g : ℝ} {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {z : ℝ → Fin N → ℝ} (h : IsReservoirSol k g ω z) (s : Set ℝ) :
    IsReservoirSolOn k g ω z s :=
  IsIntegralCurve.isIntegralCurveOn h s

/-- Restriction of an initial reservoir solution on `s` to a smaller subset `s' ⊆ s`. -/
theorem IsReservoirSolOn.mono {k g : ℝ} {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {z : ℝ → Fin N → ℝ} {s s' : Set ℝ} (h : IsReservoirSolOn k g ω z s) (hsub : s' ⊆ s) :
    IsReservoirSolOn k g ω z s' :=
  IsIntegralCurveOn.mono h hsub

/-- Every initial reservoir solution on `s` is continuous on `s`. -/
theorem IsReservoirSolOn.continuousOn {k g : ℝ} {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {z : ℝ → Fin N → ℝ} {s : Set ℝ} (h : IsReservoirSolOn k g ω z s) :
    ContinuousOn z s :=
  IsIntegralCurveOn.continuousOn h

/-- Equivalence between the vector-valued initial reservoir ODE and the system of $N$ scalar
component differential equations
$\dot{z}_i(t) = -z_i(t) + g \sum_{j=1}^N \omega_{ij} f_k(z_j(t))$. -/
theorem isReservoirSol_iff_coord {k g : ℝ} {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {z : ℝ → Fin N → ℝ} :
    IsReservoirSol k g ω z ↔
      ∀ i t, HasDerivAt (fun s ↦ z s i)
        (-z t i + g * ∑ j, ω i j * thresholdPowerLaw k (z t j)) t := by
  rw [isReservoirSol_iff]
  simp_rw [hasDerivAt_pi, reservoirVecField_apply]
  exact forall_comm

/-! ## Trained (Low-Rank Perturbed) Reservoir and Test Loss -/

/-- Low-rank perturbed weight matrix $g\bm{\omega} + \bm{\eta}\bm{\phi}^T$ of a trained
threshold power-law reservoir. -/
def perturbedWeights (g : ℝ) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (η ϕ : Matrix (Fin N) (Fin m) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  g • ω + η * ϕ.transpose

/-- Defining formula for `Papers.arxiv_2512_01006.perturbedWeights`. -/
theorem perturbedWeights_def (g : ℝ) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (η ϕ : Matrix (Fin N) (Fin m) ℝ) :
    perturbedWeights g ω η ϕ = g • ω + η * ϕ.transpose :=
  rfl

@[simp, grind =]
theorem perturbedWeights_apply (g : ℝ) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (η ϕ : Matrix (Fin N) (Fin m) ℝ) (i j : Fin N) :
    perturbedWeights g ω η ϕ i j = g * ω i j + ∑ l : Fin m, η i l * ϕ j l := by
  simp [perturbedWeights, Matrix.mul_apply]

/-- Linearly decoded $m$-dimensional reservoir readout $\hat{\bm{x}} = \bm{\phi}^T f_k(\bm{z})$. -/
noncomputable def decodedOutput (k : ℝ) {N m : ℕ} (ϕ : Matrix (Fin N) (Fin m) ℝ)
    (z : Fin N → ℝ) : Fin m → ℝ :=
  ϕ.transpose *ᵥ firingRateVec k z

/-- Defining formula for `Papers.arxiv_2512_01006.decodedOutput`. -/
theorem decodedOutput_def (k : ℝ) {N m : ℕ} (ϕ : Matrix (Fin N) (Fin m) ℝ)
    (z : Fin N → ℝ) :
    decodedOutput k ϕ z = ϕ.transpose *ᵥ firingRateVec k z :=
  rfl

@[simp, grind =]
theorem decodedOutput_apply (k : ℝ) {N m : ℕ} (ϕ : Matrix (Fin N) (Fin m) ℝ)
    (z : Fin N → ℝ) (l : Fin m) :
    decodedOutput k ϕ z l = ∑ j : Fin N, ϕ j l * thresholdPowerLaw k (z j) := by
  simp [decodedOutput, Matrix.mulVec, dotProduct]

/-- Autonomous vector field $-\bm{z} + (g\bm{\omega} + \bm{\eta}\bm{\phi}^T) f_k(\bm{z})$ of a
trained threshold power-law reservoir. -/
noncomputable def trainedReservoirVecField (k g : ℝ) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (η ϕ : Matrix (Fin N) (Fin m) ℝ) (z : Fin N → ℝ) : Fin N → ℝ :=
  reservoirVecField k 1 (perturbedWeights g ω η ϕ) z

/-- Defining formula for `Papers.arxiv_2512_01006.trainedReservoirVecField`. -/
theorem trainedReservoirVecField_def (k g : ℝ) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (η ϕ : Matrix (Fin N) (Fin m) ℝ) (z : Fin N → ℝ) :
    trainedReservoirVecField k g ω η ϕ z =
      reservoirVecField k 1 (perturbedWeights g ω η ϕ) z :=
  rfl

/-- Decomposition of the trained reservoir vector field into the initial reservoir vector field plus
rank-$m$ linear feedback $\bm{\eta}\hat{\bm{x}}$. -/
theorem trainedReservoirVecField_eq_add_feedback (k g : ℝ) {N m : ℕ}
    (ω : Matrix (Fin N) (Fin N) ℝ) (η ϕ : Matrix (Fin N) (Fin m) ℝ) (z : Fin N → ℝ) :
    trainedReservoirVecField k g ω η ϕ z =
      reservoirVecField k g ω z + η *ᵥ decodedOutput k ϕ z := by
  rw [trainedReservoirVecField_def, reservoirVecField_def, reservoirVecField_def,
    perturbedWeights_def, decodedOutput_def, one_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_mulVec, add_assoc]

/-- Continuity of the linear decoder `Papers.arxiv_2512_01006.decodedOutput k ϕ` for positive
exponent $k > 0$. -/
theorem continuous_decodedOutput {k : ℝ} (hk : 0 < k) {N m : ℕ}
    (ϕ : Matrix (Fin N) (Fin m) ℝ) :
    Continuous (decodedOutput k ϕ) := by
  have hck : Continuous (thresholdPowerLaw k) := continuous_thresholdPowerLaw hk
  refine continuous_pi fun l ↦ ?_
  simp only [decodedOutput_apply]
  fun_prop

/-- Continuity of `Papers.arxiv_2512_01006.trainedReservoirVecField k g ω η ϕ` for positive
exponent $k > 0$. -/
theorem continuous_trainedReservoirVecField {k : ℝ} (hk : 0 < k) (g : ℝ) {N m : ℕ}
    (ω : Matrix (Fin N) (Fin N) ℝ) (η ϕ : Matrix (Fin N) (Fin m) ℝ) :
    Continuous (trainedReservoirVecField k g ω η ϕ) :=
  continuous_reservoirVecField hk 1 (perturbedWeights g ω η ϕ)

/-- Predicate asserting that `z : ℝ → Fin N → ℝ` solves the trained reservoir ODE
$\dot{\bm{z}} = -\bm{z} + (g\bm{\omega} + \bm{\eta}\bm{\phi}^T) f_k(\bm{z})$ on `s : Set ℝ`. -/
def IsTrainedReservoirSolOn (k g : ℝ) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (η ϕ : Matrix (Fin N) (Fin m) ℝ) (z : ℝ → Fin N → ℝ) (s : Set ℝ) : Prop :=
  IsReservoirSolOn k 1 (perturbedWeights g ω η ϕ) z s

/-- Predicate asserting that `z : ℝ → Fin N → ℝ` globally solves the trained reservoir ODE
$\dot{\bm{z}} = -\bm{z} + (g\bm{\omega} + \bm{\eta}\bm{\phi}^T) f_k(\bm{z})$ on $\mathbb{R}$. -/
def IsTrainedReservoirSol (k g : ℝ) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (η ϕ : Matrix (Fin N) (Fin m) ℝ) (z : ℝ → Fin N → ℝ) : Prop :=
  IsReservoirSol k 1 (perturbedWeights g ω η ϕ) z

/-- Defining equality for `Papers.arxiv_2512_01006.IsTrainedReservoirSolOn`. -/
theorem isTrainedReservoirSolOn_def (k g : ℝ) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (η ϕ : Matrix (Fin N) (Fin m) ℝ) (z : ℝ → Fin N → ℝ) (s : Set ℝ) :
    IsTrainedReservoirSolOn k g ω η ϕ z s =
      IsReservoirSolOn k 1 (perturbedWeights g ω η ϕ) z s :=
  rfl

/-- Defining equality for `Papers.arxiv_2512_01006.IsTrainedReservoirSol`. -/
theorem isTrainedReservoirSol_def (k g : ℝ) {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (η ϕ : Matrix (Fin N) (Fin m) ℝ) (z : ℝ → Fin N → ℝ) :
    IsTrainedReservoirSol k g ω η ϕ z =
      IsReservoirSol k 1 (perturbedWeights g ω η ϕ) z :=
  rfl

@[simp, grind =]
theorem isTrainedReservoirSolOn_iff {k g : ℝ} {N m : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {η ϕ : Matrix (Fin N) (Fin m) ℝ} {z : ℝ → Fin N → ℝ} {s : Set ℝ} :
    IsTrainedReservoirSolOn k g ω η ϕ z s ↔
      ∀ t ∈ s, HasDerivWithinAt z (trainedReservoirVecField k g ω η ϕ (z t)) s t :=
  Iff.rfl

@[simp, grind =]
theorem isTrainedReservoirSol_iff {k g : ℝ} {N m : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {η ϕ : Matrix (Fin N) (Fin m) ℝ} {z : ℝ → Fin N → ℝ} :
    IsTrainedReservoirSol k g ω η ϕ z ↔
      ∀ t, HasDerivAt z (trainedReservoirVecField k g ω η ϕ (z t)) t :=
  Iff.rfl

/-- Every global trained reservoir solution restricts to a solution on any time subset `s`. -/
theorem IsTrainedReservoirSol.isTrainedReservoirSolOn {k g : ℝ} {N m : ℕ}
    {ω : Matrix (Fin N) (Fin N) ℝ} {η ϕ : Matrix (Fin N) (Fin m) ℝ} {z : ℝ → Fin N → ℝ}
    (h : IsTrainedReservoirSol k g ω η ϕ z) (s : Set ℝ) :
    IsTrainedReservoirSolOn k g ω η ϕ z s :=
  IsReservoirSol.isReservoirSolOn h s

/-- Restriction of a trained reservoir solution on `s` to a smaller subset `s' ⊆ s`. -/
theorem IsTrainedReservoirSolOn.mono {k g : ℝ} {N m : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {η ϕ : Matrix (Fin N) (Fin m) ℝ} {z : ℝ → Fin N → ℝ} {s s' : Set ℝ}
    (h : IsTrainedReservoirSolOn k g ω η ϕ z s) (hsub : s' ⊆ s) :
    IsTrainedReservoirSolOn k g ω η ϕ z s' :=
  IsReservoirSolOn.mono h hsub

/-- Every trained reservoir solution on `s` is continuous on `s`. -/
theorem IsTrainedReservoirSolOn.continuousOn {k g : ℝ} {N m : ℕ}
    {ω : Matrix (Fin N) (Fin N) ℝ} {η ϕ : Matrix (Fin N) (Fin m) ℝ} {z : ℝ → Fin N → ℝ}
    {s : Set ℝ} (h : IsTrainedReservoirSolOn k g ω η ϕ z s) :
    ContinuousOn z s :=
  IsReservoirSolOn.continuousOn h

/-- Mean-squared test loss $\sum_{l=1}^m \int_0^T (\hat{x}_l(t) - x_l(t))^2\,dt$ over `[0, T]`
evaluating the decoded reservoir trajectory against an $m$-dimensional supervisor `x`. -/
noncomputable def testLoss (k T : ℝ) {N m : ℕ} (ϕ : Matrix (Fin N) (Fin m) ℝ)
    (z : ℝ → Fin N → ℝ) (x : ℝ → Fin m → ℝ) : ℝ :=
  ∑ l : Fin m, ∫ t in (0 : ℝ)..T, (decodedOutput k ϕ (z t) l - x t l) ^ 2

/-- Defining formula for `Papers.arxiv_2512_01006.testLoss`. -/
theorem testLoss_def (k T : ℝ) {N m : ℕ} (ϕ : Matrix (Fin N) (Fin m) ℝ)
    (z : ℝ → Fin N → ℝ) (x : ℝ → Fin m → ℝ) :
    testLoss k T ϕ z x =
      ∑ l : Fin m, ∫ t in (0 : ℝ)..T, (decodedOutput k ϕ (z t) l - x t l) ^ 2 :=
  rfl

/-- Interval integrability of each squared readout error component on `[0, T]` for $k > 0$,
$T \ge 0$, and trajectories `z`, `x` continuous on `[0, T]`. -/
theorem intervalIntegrable_sq_decodedOutput_sub {k T : ℝ} (hk : 0 < k) (hT : 0 ≤ T) {N m : ℕ}
    (ϕ : Matrix (Fin N) (Fin m) ℝ) {z : ℝ → Fin N → ℝ} {x : ℝ → Fin m → ℝ}
    (hz : ContinuousOn z (Set.Icc 0 T)) (hx : ContinuousOn x (Set.Icc 0 T)) (l : Fin m) :
    IntervalIntegrable (fun t ↦ (decodedOutput k ϕ (z t) l - x t l) ^ 2)
      MeasureTheory.volume 0 T := by
  have hcont : ContinuousOn (fun t ↦ (decodedOutput k ϕ (z t) l - x t l) ^ 2) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    have hdec : ContinuousOn (fun t ↦ decodedOutput k ϕ (z t) l) (Icc 0 T) :=
      ((continuous_apply l).comp (continuous_decodedOutput hk ϕ)).comp_continuousOn hz
    have hsup : ContinuousOn (fun t ↦ x t l) (Icc 0 T) :=
      (continuous_apply l).comp_continuousOn hx
    exact (hdec.sub hsup).pow 2
  exact hcont.intervalIntegrable

/-- Nonnegativity of `Papers.arxiv_2512_01006.testLoss` on `[0, T]` when $T \ge 0$ and each
component squared error is interval-integrable. -/
theorem testLoss_nonneg {k T : ℝ} (hT : 0 ≤ T) {N m : ℕ} (ϕ : Matrix (Fin N) (Fin m) ℝ)
    {z : ℝ → Fin N → ℝ} {x : ℝ → Fin m → ℝ}
    (hint : ∀ l : Fin m, IntervalIntegrable
      (fun t ↦ (decodedOutput k ϕ (z t) l - x t l) ^ 2) MeasureTheory.volume 0 T) :
    0 ≤ testLoss k T ϕ z x := by
  rw [testLoss_def, ← intervalIntegral.integral_finsetSum (fun l _ ↦ hint l)]
  exact intervalIntegral.integral_nonneg hT fun t _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg _

/-! ## Unconditional `[0, T]` Solution Existence for `0 < k ≤ 1` -/

private lemma norm_reservoirVecField_le {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1) (g : ℝ) {N : ℕ}
    (ω : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℝ) :
    ‖reservoirVecField k g ω z‖ ≤
      (1 + |g| * ∑ i : Fin N, ∑ j : Fin N, |ω i j|) * ‖z‖ +
        |g| * ∑ i : Fin N, ∑ j : Fin N, |ω i j| := by
  let W : ℝ := |g| * ∑ i : Fin N, ∑ j : Fin N, |ω i j|
  have hW_nonneg : 0 ≤ W := by
    dsimp [W]
    positivity
  have hrhs_nonneg : 0 ≤ (1 + W) * ‖z‖ + W := by positivity
  refine (pi_norm_le_iff_of_nonneg hrhs_nonneg).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, reservoirVecField_apply]
  have hzi : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i
  have hsum : |∑ j : Fin N, ω i j * thresholdPowerLaw k (z j)| ≤
      (∑ i' : Fin N, ∑ j : Fin N, |ω i' j|) * (1 + ‖z‖) := by
    calc |∑ j : Fin N, ω i j * thresholdPowerLaw k (z j)|
      _ ≤ ∑ j : Fin N, |ω i j * thresholdPowerLaw k (z j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N, |ω i j| * (1 + ‖z‖) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (thresholdPowerLaw_nonneg k (z j))]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hzj : |z j| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z j
        exact (thresholdPowerLaw_le_one_add_abs hk₀ hk₁ (z j)).trans (by linarith)
      _ = (∑ j : Fin N, |ω i j|) * (1 + ‖z‖) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i' : Fin N, ∑ j : Fin N, |ω i' j|) * (1 + ‖z‖) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact Finset.single_le_sum (f := fun i' ↦ ∑ j : Fin N, |ω i' j|)
          (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (ω i' j)) (Finset.mem_univ i)
  calc |-z i + g * ∑ j : Fin N, ω i j * thresholdPowerLaw k (z j)|
    _ ≤ |-z i| + |g * ∑ j : Fin N, ω i j * thresholdPowerLaw k (z j)| := abs_add_le _ _
    _ = |z i| + |g| * |∑ j : Fin N, ω i j * thresholdPowerLaw k (z j)| := by
      rw [abs_neg, abs_mul]
    _ ≤ ‖z‖ + |g| * ((∑ i' : Fin N, ∑ j : Fin N, |ω i' j|) * (1 + ‖z‖)) := by
      gcongr
    _ = (1 + W) * ‖z‖ + W := by
      dsimp [W]
      ring

/-- Unconditional `[0, T]` solution existence for the initial threshold power-law reservoir ODE
when $0 < k \le 1$: for every coupling strength $g \in \mathbb{R}$, weight matrix
$\bm{\omega} \in \mathbb{R}^{N \times N}$, initial state $\bm{z}_0 \in \mathbb{R}^N$, and horizon
$T \ge 0$, there exists a trajectory `z : ℝ → Fin N → ℝ` with `z 0 = z₀` solving the initial
reservoir ODE on `[0, T]`. -/
theorem exists_isReservoirSolOn_Icc {k : ℝ} (hk₀ : 0 < k) (hk₁ : k ≤ 1) (g : ℝ) {N : ℕ}
    (ω : Matrix (Fin N) (Fin N) ℝ) (z₀ : Fin N → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ z : ℝ → Fin N → ℝ, z 0 = z₀ ∧ IsReservoirSolOn k g ω z (Set.Icc 0 T) := by
  let W : ℝ := |g| * ∑ i : Fin N, ∑ j : Fin N, |ω i j|
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let K : ℝ := 1 + W
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let R : ℝ := gronwallBound ‖z₀‖ K W T + 1
  have hgb_mono : Monotone (gronwallBound ‖z₀‖ K W) :=
    gronwallBound_mono (norm_nonneg z₀) hW hK
  have hR_pos : 0 < R := by
    have h0 : ‖z₀‖ ≤ gronwallBound ‖z₀‖ K W T := by
      simpa [gronwallBound_x0] using hgb_mono hT
    have hnorm : 0 ≤ ‖z₀‖ := norm_nonneg z₀
    dsimp [R]
    linarith
  let F : (Fin N → ℝ) → (Fin N → ℝ) :=
    fun z ↦ reservoirVecField k g ω (TauCeti.radialRetraction R z)
  have hF_cont : Continuous F :=
    (continuous_reservoirVecField hk₀ g ω).comp
      (TauCeti.lipschitzWith_radialRetraction hR_pos.le).continuous
  have hF_le_min (z : Fin N → ℝ) : ‖F z‖ ≤ K * min ‖z‖ R + W := by
    simpa [F, K, W, TauCeti.norm_radialRetraction hR_pos.le] using
      norm_reservoirVecField_le hk₀.le hk₁ g ω (TauCeti.radialRetraction R z)
  let L : ℝ := K * R + W
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let a : ℝ := L * T
  have ha : 0 ≤ a := mul_nonneg hL hT
  have hmul : L * max (T - 0) (0 - 0) ≤ a := by
    rw [sub_zero, sub_self, max_eq_left hT]
  obtain ⟨z, hz_cont, hz0, -, hz_deriv⟩ :=
    ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
      (f := fun _ ↦ F) (x₀ := z₀) ⟨le_rfl, hT⟩ ha hL hmul
      (hF_cont.comp continuous_snd).continuousOn
      (fun _ _ x _ ↦ (hF_le_min x).trans
        (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hK) le_rfl))
  have hz_right : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt z (F (z t)) (Ici t) t := by
    intro t ht
    refine (hz_deriv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, ht.2, fun s hs ↦ ⟨ht.1.trans hs.2, hs.1.le⟩⟩
  have hz_gronwall : ∀ t ∈ Icc (0 : ℝ) T, ‖z t‖ ≤ gronwallBound ‖z₀‖ K W (t - 0) :=
    norm_le_gronwallBound_of_norm_deriv_right_le hz_cont.continuousOn hz_right
      (by simp [hz0])
      (fun t _ ↦ (hF_le_min (z t)).trans (by gcongr; exact min_le_left _ _))
  refine ⟨z, hz0, fun t ht ↦ ?_⟩
  have hzt_le : ‖z t‖ ≤ R := by
    have h1 := hz_gronwall t ht
    rw [sub_zero] at h1
    have h2 : gronwallBound ‖z₀‖ K W t ≤ gronwallBound ‖z₀‖ K W T := hgb_mono ht.2
    dsimp [R]
    linarith
  have hFz : F (z t) = reservoirVecField k g ω (z t) := by
    dsimp [F]
    rw [TauCeti.radialRetraction_of_norm_le hzt_le]
  simpa only [hFz] using hz_deriv t ht

/-- Unconditional `[0, T]` solution existence for the trained (low-rank perturbed) threshold
power-law reservoir ODE when $0 < k \le 1$: for every $g \in \mathbb{R}$, recurrent weight matrix
$\bm{\omega}$, encoder $\bm{\eta}$, decoder $\bm{\phi}$, initial state $\bm{z}_0$, and horizon
$T \ge 0$, there exists a trajectory `z : ℝ → Fin N → ℝ` with `z 0 = z₀` solving the trained
reservoir ODE on `[0, T]`. -/
theorem exists_isTrainedReservoirSolOn_Icc {k : ℝ} (hk₀ : 0 < k) (hk₁ : k ≤ 1) (g : ℝ)
    {N m : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (η ϕ : Matrix (Fin N) (Fin m) ℝ)
    (z₀ : Fin N → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ z : ℝ → Fin N → ℝ, z 0 = z₀ ∧ IsTrainedReservoirSolOn k g ω η ϕ z (Set.Icc 0 T) :=
  exists_isReservoirSolOn_Icc hk₀ hk₁ 1 (perturbedWeights g ω η ϕ) z₀ hT

private lemma exists_lipschitzOnWith_reservoirVecField_closedBall {k : ℝ} (hk : 1 ≤ k) (g : ℝ)
    {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (R : ℝ) :
    ∃ L : NNReal,
      LipschitzOnWith L (reservoirVecField k g ω) (Metric.closedBall (0 : Fin N → ℝ) R) := by
  obtain ⟨Kf, hKf⟩ := exists_lipschitzOnWith_thresholdPowerLaw_closedBall hk R
  let C : ℝ := 1 + |g| * (Kf : ℝ) * ∑ i : Fin N, ∑ j : Fin N, |ω i j|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨⟨C, hC⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg (x - y)))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, Pi.sub_apply, reservoirVecField_apply, reservoirVecField_apply]
  have hsum_diff :
      (∑ j : Fin N, ω i j * thresholdPowerLaw k (x j)) -
        (∑ j : Fin N, ω i j * thresholdPowerLaw k (y j)) =
        ∑ j : Fin N, ω i j * (thresholdPowerLaw k (x j) - thresholdPowerLaw k (y j)) :=
    (Finset.sum_sub_distrib _ _).symm.trans (Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm)
  have hsub :
      (-x i + g * ∑ j : Fin N, ω i j * thresholdPowerLaw k (x j)) -
        (-y i + g * ∑ j : Fin N, ω i j * thresholdPowerLaw k (y j)) =
        -(x i - y i) +
          g * ∑ j : Fin N, ω i j * (thresholdPowerLaw k (x j) - thresholdPowerLaw k (y j)) := by
    have hg_diff :
        g * (∑ j : Fin N, ω i j * thresholdPowerLaw k (x j)) -
          g * (∑ j : Fin N, ω i j * thresholdPowerLaw k (y j)) =
          g * ∑ j : Fin N, ω i j * (thresholdPowerLaw k (x j) - thresholdPowerLaw k (y j)) := by
      rw [← mul_sub, hsum_diff]
    linarith
  rw [hsub]
  have hxi : |x i - y i| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
  have hsum :
      |∑ j : Fin N, ω i j * (thresholdPowerLaw k (x j) - thresholdPowerLaw k (y j))| ≤
        (∑ i' : Fin N, ∑ j : Fin N, |ω i' j|) * ((Kf : ℝ) * ‖x - y‖) := by
    calc |∑ j : Fin N, ω i j * (thresholdPowerLaw k (x j) - thresholdPowerLaw k (y j))|
      _ ≤ ∑ j : Fin N, |ω i j * (thresholdPowerLaw k (x j) - thresholdPowerLaw k (y j))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N, |ω i j| * ((Kf : ℝ) * ‖x - y‖) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hxj : x j ∈ Metric.closedBall (0 : ℝ) R :=
          mem_closedBall_zero_iff.mpr
            ((Real.norm_eq_abs (x j) ▸ norm_le_pi_norm x j).trans
              (mem_closedBall_zero_iff.mp hx))
        have hyj : y j ∈ Metric.closedBall (0 : ℝ) R :=
          mem_closedBall_zero_iff.mpr
            ((Real.norm_eq_abs (y j) ▸ norm_le_pi_norm y j).trans
              (mem_closedBall_zero_iff.mp hy))
        have hfl := hKf.dist_le_mul (x j) hxj (y j) hyj
        rw [Real.dist_eq, Real.dist_eq] at hfl
        have hxyj : |x j - y j| ≤ ‖x - y‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) j
        exact hfl.trans (mul_le_mul_of_nonneg_left hxyj Kf.2)
      _ = (∑ j : Fin N, |ω i j|) * ((Kf : ℝ) * ‖x - y‖) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i' : Fin N, ∑ j : Fin N, |ω i' j|) * ((Kf : ℝ) * ‖x - y‖) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact Finset.single_le_sum (f := fun i' ↦ ∑ j : Fin N, |ω i' j|)
          (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  calc |-(x i - y i) +
        g * ∑ j : Fin N, ω i j * (thresholdPowerLaw k (x j) - thresholdPowerLaw k (y j))|
    _ ≤ |-(x i - y i)| +
        |g * ∑ j : Fin N, ω i j * (thresholdPowerLaw k (x j) - thresholdPowerLaw k (y j))| :=
      abs_add_le _ _
    _ = |x i - y i| +
        |g| * |∑ j : Fin N, ω i j * (thresholdPowerLaw k (x j) - thresholdPowerLaw k (y j))| := by
      rw [abs_neg, abs_mul]
    _ ≤ ‖x - y‖ + |g| * ((∑ i' : Fin N, ∑ j : Fin N, |ω i' j|) * ((Kf : ℝ) * ‖x - y‖)) := by
      gcongr
    _ = C * ‖x - y‖ := by
      dsimp [C]
      ring

/-- Forward uniqueness of initial reservoir trajectories on `[0, T]` when `1 ≤ k`: any two
solutions on `[0, T]` with `z₁ 0 = z₂ 0` agree throughout `[0, T]`. -/
theorem isReservoirSolOn_eqOn_Icc_of_one_le {k : ℝ} (hk : 1 ≤ k) (g : ℝ) {N : ℕ}
    (ω : Matrix (Fin N) (Fin N) ℝ) {T : ℝ} {z₁ z₂ : ℝ → Fin N → ℝ}
    (hz₁ : IsReservoirSolOn k g ω z₁ (Set.Icc 0 T))
    (hz₂ : IsReservoirSolOn k g ω z₂ (Set.Icc 0 T))
    (h0 : z₁ 0 = z₂ 0) : Set.EqOn z₁ z₂ (Set.Icc 0 T) := by
  let S : Set (Fin N → ℝ) := z₁ '' Set.Icc 0 T ∪ z₂ '' Set.Icc 0 T
  have hS_compact : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn hz₁.continuousOn).union
      (isCompact_Icc.image_of_continuousOn hz₂.continuousOn)
  obtain ⟨R, hSR⟩ := hS_compact.isBounded.subset_closedBall (0 : Fin N → ℝ)
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_reservoirVecField_closedBall hk g ω R
  have hnhds : ∀ t ∈ Set.Ico (0 : ℝ) T, Set.Icc 0 T ∈ 𝓝[Set.Ici t] t := fun t ht ↦
    Filter.mem_of_superset
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds ht.2)))
      fun u hu ↦ ⟨ht.1.trans hu.1, hu.2⟩
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ ↦ Metric.closedBall (0 : Fin N → ℝ) R)
    (fun _ _ ↦ hL)
    hz₁.continuousOn
    (fun t ht ↦ (hz₁ t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnhds t ht))
    (fun t ht ↦ hSR (Or.inl (Set.mem_image_of_mem z₁ (Set.Ico_subset_Icc_self ht))))
    hz₂.continuousOn
    (fun t ht ↦ (hz₂ t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hnhds t ht))
    (fun t ht ↦ hSR (Or.inr (Set.mem_image_of_mem z₂ (Set.Ico_subset_Icc_self ht))))
    h0

end Papers.arxiv_2512_01006
