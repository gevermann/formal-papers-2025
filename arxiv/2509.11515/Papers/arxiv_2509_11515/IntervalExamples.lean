module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, "Solvability of some
   integro-differential equations with the bi-Laplacian and transport", arXiv:2509.11515,
   https://arxiv.org/abs/2509.11515, DOI: https://doi.org/10.1007/s44007-026-00194-0. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_11515/README.md.
-/

public import Papers.arxiv_2509_11515.FiniteInterval
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic-Interval Sharpness and Non-Vacuity Witnesses

This module constructs concrete periodic kernels and state-dependent Carathéodory-Lipschitz
nonlinearities on $I = [0, 2\pi]$ (`arXiv:2509.11515`, under standard Lean axioms), establishing:

1. Sharpness of the zero-mean orthogonality condition $(G, 1)_{L^2(I)} = 0$ in the critical
   regime $a = 0$: for the constant periodic kernel $G = 1 \in C(I)$, one has $G(0) = G(2\pi)$,
   $\neg\,\mathrm{HasIntervalZeroMean}(G)$, and $\mathcal{N}_{0,1}(G) = \infty$.
2. Joint non-vacuity with genuinely nonzero solutions ($u \ne 0$, $u_m \ne 0$) for both stationary
   periodic solvability and sequential kernel-approximation convergence in both the noncritical
   regime ($a = 1, b = 1$ on $H^4(I)$) and the critical zero-mean regime ($a = 0, b = 1$ on
   $H^4_0(I)$), using $G(x) = \cos x$, $G_m(x) = (1 + (m + 2)^{-1}) \cos x$, and
   $F_\delta(u, x) = \delta \sin u + \cos x$ at $\delta = 1 / 200$.

## Main declarations

* `Papers.arxiv_2509_11515.not_hasIntervalZeroMean_const_one`,
  `Papers.arxiv_2509_11515.intervalMultiplierNorm_const_one_zero_eq_top`: zero-mean failure and
  divergence $\mathcal{N}_{0,1}(1) = \infty$ for the constant periodic kernel $G = 1$.
* `Papers.arxiv_2509_11515.intervalCosKernel`,
  `Papers.arxiv_2509_11515.intervalCosKernelSeq`,
  `Papers.arxiv_2509_11515.intervalSinCosNonlinearity`: concrete $2\pi$-periodic zero-mean
  cosine kernel, uniformly convergent kernel sequence in $C(I)$, and state-dependent
  Carathéodory-Lipschitz nonlinearity.
* `Papers.arxiv_2509_11515.existsUnique_nonzero_solvesIntervalEquation_cos_pos`,
  `Papers.arxiv_2509_11515.existsUnique_and_tendsto_nonzero_solvesIntervalEquation_cos_pos`,
  `Papers.arxiv_2509_11515.existsUnique_nonzero_solvesIntervalEquation_cos_zero`,
  `Papers.arxiv_2509_11515.existsUnique_and_tendsto_nonzero_solvesIntervalEquation_cos_zero`:
  unconditional periodic non-vacuity witnesses with nonzero solutions in $H^4(I)$ ($a = 1, b = 1$)
  and $H^4_0(I)$ ($a = 0, b = 1$).

## Source correspondence

* Critical periodic multiplier zero-mean necessity (`nfnldbi.tex:1453-1503`, Lemma A3(b)):
  `not_hasIntervalZeroMean_const_one`, `intervalMultiplierNorm_const_one_zero_eq_top`.
* Periodic solvability and kernel convergence (`nfnldbi.tex:470-579`, Theorems 3 and 4):
  `existsUnique_nonzero_solvesIntervalEquation_cos_pos`,
  `existsUnique_and_tendsto_nonzero_solvesIntervalEquation_cos_pos`,
  `existsUnique_nonzero_solvesIntervalEquation_cos_zero`,
  `existsUnique_and_tendsto_nonzero_solvesIntervalEquation_cos_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_11515

open MeasureTheory Filter Topology TopologicalSpace Set TauCeti
open scoped ENNReal NNReal

/-! ### Section 1: Sharpness of Zero-Mean Orthogonality at $a = 0$ -/

/-- The constant kernel $G = 1 \in C(I)$ satisfies the periodic boundary condition
$G(0) = G(2\pi)$. -/
theorem const_one_interval_periodic :
    ContinuousMap.const IntervalI (1 : ℝ) intervalLeft =
      ContinuousMap.const IntervalI (1 : ℝ) intervalRight := by
  simp

/-- The constant periodic kernel $G = 1 \in C(I)$ has mean $2\pi \ne 0$, hence fails
`HasIntervalZeroMean`. -/
theorem not_hasIntervalZeroMean_const_one :
    ¬ HasIntervalZeroMean (ContinuousMap.const IntervalI (1 : ℝ)) := by
  rw [hasIntervalZeroMean_iff]
  have hint :
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        extendZeroIntervalI (ContinuousMap.const IntervalI (1 : ℝ)) x) = 2 * Real.pi := by
    calc (∫ x in (0 : ℝ)..(2 * Real.pi),
            extendZeroIntervalI (ContinuousMap.const IntervalI (1 : ℝ)) x)
        = ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) := by
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [uIcc_of_le Real.two_pi_pos.le] at hx
          rw [extendZeroIntervalI_of_mem _ hx, ContinuousMap.const_apply]
      _ = 2 * Real.pi := by simp [intervalIntegral.integral_const]
  rw [hint]
  exact Real.two_pi_pos.ne'

/-- Sharpness of zero-mean necessity on $I = [0, 2\pi]$: for the constant periodic kernel
$G = 1 \in C(I)$, the critical multiplier norm $\mathcal{N}_{0,1}(G)$ equals $\infty$. -/
theorem intervalMultiplierNorm_const_one_zero_eq_top :
    intervalMultiplierNorm (ContinuousMap.const IntervalI (1 : ℝ)) 0 1 = ⊤ :=
  top_unique <| not_lt.mp <|
    (intervalMultiplierNorm_zero_lt_top_iff (ContinuousMap.const IntervalI (1 : ℝ))
      one_ne_zero).not.mpr not_hasIntervalZeroMean_const_one

/-! ### Section 2: Concrete Periodic Cosine Kernel, Sequence, and Nonlinearity -/

/-- Smooth $2\pi$-periodic zero-mean kernel $G(x) = \cos x$ in $C(I)$. -/
def intervalCosKernel : C(IntervalI, ℝ) :=
  ⟨fun x : IntervalI ↦ Real.cos x, Real.continuous_cos.comp continuous_subtype_val⟩

theorem intervalCosKernel_def :
    intervalCosKernel =
      ⟨fun x : IntervalI ↦ Real.cos x, Real.continuous_cos.comp continuous_subtype_val⟩ :=
  by rfl

@[simp]
theorem intervalCosKernel_apply (x : IntervalI) :
    intervalCosKernel x = Real.cos x := by rfl

/-- Periodic boundary identity $G(0) = G(2\pi)$ for $G(x) = \cos x$. -/
theorem intervalCosKernel_periodic :
    intervalCosKernel intervalLeft = intervalCosKernel intervalRight := by
  simp [intervalCosKernel_apply]

/-- Zero-mean orthogonality $\int_0^{2\pi} \cos x\,dx = 0$ on $I = [0, 2\pi]$. -/
theorem hasIntervalZeroMean_intervalCosKernel :
    HasIntervalZeroMean intervalCosKernel := by
  rw [hasIntervalZeroMean_iff]
  calc (∫ x in (0 : ℝ)..(2 * Real.pi), extendZeroIntervalI intervalCosKernel x)
      = ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le Real.two_pi_pos.le] at hx
        rw [extendZeroIntervalI_of_mem _ hx, intervalCosKernel_apply]
    _ = Real.sin (2 * Real.pi) - Real.sin 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ Real.hasDerivAt_sin x) (Real.continuous_cos.intervalIntegrable _ _)
    _ = 0 := by simp

private lemma norm_intervalCosKernel_le_one : ‖intervalCosKernel‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ by
    rw [Real.norm_eq_abs, intervalCosKernel_apply]
    exact Real.abs_cos_le_one x

/-- Sequence of $2\pi$-periodic zero-mean kernels $G_m(x) = (1 + (m + 2)^{-1}) \cos x$ in
$C(I)$. -/
def intervalCosKernelSeq (m : ℕ) : C(IntervalI, ℝ) :=
  (1 + ((m : ℝ) + 2)⁻¹) • intervalCosKernel

theorem intervalCosKernelSeq_def (m : ℕ) :
    intervalCosKernelSeq m = (1 + ((m : ℝ) + 2)⁻¹) • intervalCosKernel := by rfl

@[simp]
theorem intervalCosKernelSeq_apply (m : ℕ) (x : IntervalI) :
    intervalCosKernelSeq m x = (1 + ((m : ℝ) + 2)⁻¹) * Real.cos x := by rfl

/-- Periodic boundary identity $G_m(0) = G_m(2\pi)$ for each $m \in \mathbb{N}$. -/
theorem intervalCosKernelSeq_periodic (m : ℕ) :
    intervalCosKernelSeq m intervalLeft = intervalCosKernelSeq m intervalRight := by
  simp [intervalCosKernelSeq_apply]

/-- Zero-mean orthogonality $(G_m, 1)_{L^2(I)} = 0$ for each $m \in \mathbb{N}$. -/
theorem hasIntervalZeroMean_intervalCosKernelSeq (m : ℕ) :
    HasIntervalZeroMean (intervalCosKernelSeq m) := by
  rw [hasIntervalZeroMean_iff]
  have hcongr :
      (∫ x in (0 : ℝ)..(2 * Real.pi), extendZeroIntervalI (intervalCosKernelSeq m) x) =
        (1 + ((m : ℝ) + 2)⁻¹) *
          ∫ x in (0 : ℝ)..(2 * Real.pi), extendZeroIntervalI intervalCosKernel x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le Real.two_pi_pos.le] at hx
    rw [extendZeroIntervalI_of_mem _ hx, extendZeroIntervalI_of_mem _ hx,
      intervalCosKernelSeq_apply, intervalCosKernel_apply]
  rw [hcongr, hasIntervalZeroMean_iff.mp hasIntervalZeroMean_intervalCosKernel, mul_zero]

/-- Uniform convergence $G_m \to G$ in $C(I)$ as $m \to \infty$. -/
theorem tendsto_intervalCosKernelSeq :
    Tendsto intervalCosKernelSeq atTop (nhds intervalCosKernel) := by
  have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2 : ℝ)
      tendsto_natCast_atTop_atTop)
  have hcoef : Tendsto (fun m : ℕ ↦ (1 : ℝ) + ((m : ℝ) + 2)⁻¹) atTop (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  rw [show intervalCosKernelSeq = fun m : ℕ ↦ ((1 : ℝ) + ((m : ℝ) + 2)⁻¹) • intervalCosKernel
    from funext intervalCosKernelSeq_def]
  simpa only [one_smul] using hcoef.smul_const intervalCosKernel

private lemma norm_intervalCosKernelSeq_le_two (m : ℕ) : ‖intervalCosKernelSeq m‖ ≤ 2 := by
  rw [intervalCosKernelSeq_def, norm_smul, Real.norm_eq_abs]
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hinv_le : ((m : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hcoef_pos : 0 < (1 : ℝ) + ((m : ℝ) + 2)⁻¹ := by positivity
  rw [abs_of_pos hcoef_pos]
  calc (1 + ((m : ℝ) + 2)⁻¹) * ‖intervalCosKernel‖
      ≤ 2 * 1 :=
        mul_le_mul (by linarith) norm_intervalCosKernel_le_one (norm_nonneg _) zero_le_two
    _ = 2 := mul_one 2

private instance instIsFiniteMeasureIntervalMeasure : IsFiniteMeasure intervalMeasure := by
  refine ⟨?_⟩
  rw [intervalMeasure_def,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    Subtype.coe_image_univ, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

/-- Concrete state-dependent Carathéodory-Lipschitz nonlinearity
$F_\delta(u, x) = \delta \sin u + \cos x$ on $\mathbb{R} \times I$. -/
def intervalSinCosNonlinearity (δ : ℝ) (u : ℝ) (x : IntervalI) : ℝ :=
  δ * Real.sin u + Real.cos x

theorem intervalSinCosNonlinearity_def (δ : ℝ) (u : ℝ) (x : IntervalI) :
    intervalSinCosNonlinearity δ u x = δ * Real.sin u + Real.cos x := by rfl

@[simp]
theorem intervalSinCosNonlinearity_apply (δ : ℝ) (u : ℝ) (x : IntervalI) :
    intervalSinCosNonlinearity δ u x = δ * Real.sin u + Real.cos x := by rfl

/-- For every $\delta > 0$, $F_\delta(u, x) = \delta \sin u + \cos x$ satisfies
`IsCaratheodoryLipschitz` on $(I, \mathrm{intervalMeasure})$ with growth slope $\delta$,
majorant $h \equiv 1 \in L^2(I)$, and state-Lipschitz constant $\delta$. -/
theorem isCaratheodoryLipschitz_intervalSinCosNonlinearity {δ : ℝ} (hδ : 0 < δ) :
    IsCaratheodoryLipschitz intervalMeasure (intervalSinCosNonlinearity δ) δ
      (fun _ : IntervalI ↦ (1 : ℝ)) δ := by
  rw [isCaratheodoryLipschitz_iff]
  refine ⟨fun u ↦ ?_, fun x ↦ ?_, hδ, fun _ ↦ zero_le_one, memLp_const (1 : ℝ),
    fun u x ↦ ?_, hδ, fun u₁ u₂ x ↦ ?_⟩
  · have hcont : Continuous fun x : IntervalI ↦ δ * Real.sin u + Real.cos x := by fun_prop
    exact hcont.aestronglyMeasurable
  · simp only [intervalSinCosNonlinearity_apply]
    fun_prop
  · rw [intervalSinCosNonlinearity_apply]
    have hsin : |Real.sin u| ≤ |u| := by
      simpa only [Real.sin_zero, sub_zero] using Real.abs_sin_sub_sin_le u 0
    calc |δ * Real.sin u + Real.cos x|
        ≤ |δ * Real.sin u| + |Real.cos x| := abs_add_le _ _
      _ = δ * |Real.sin u| + |Real.cos x| := by rw [abs_mul, abs_of_pos hδ]
      _ ≤ δ * |u| + 1 := add_le_add (mul_le_mul_of_nonneg_left hsin hδ.le) (Real.abs_cos_le_one x)
  · rw [intervalSinCosNonlinearity_apply, intervalSinCosNonlinearity_apply,
      show δ * Real.sin u₁ + Real.cos x - (δ * Real.sin u₂ + Real.cos x) =
        δ * (Real.sin u₁ - Real.sin u₂) by ring,
      abs_mul, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le u₁ u₂) hδ.le

/-! ### Section 3: Nonvanishing First Fourier Mode and Multiplier Smallness Bounds -/

private lemma integral_cos_sq_two_pi :
    (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x ^ 2) = Real.pi := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ t / 2 + Real.sin (2 * t) / 4) (Real.cos x ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t) / 4) (Real.cos (2 * x) * 2 / 4) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      exact (hlin.sin).div_const 4
    refine (h1.add h2).congr_deriv ?_
    rw [Real.cos_two_mul]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.pow 2).intervalIntegrable _ _)]
  have hsin4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have h := Real.sin_add_int_mul_two_pi 0 2
    simpa using h
  rw [hsin4pi]
  simp only [mul_zero, Real.sin_zero, zero_div, add_zero, sub_zero]
  ring

/-- Nonvanishing of the $n = 1$ Fourier mode of $G(x) = \cos x$. -/
theorem intervalContFourierCoeff_intervalCosKernel_one_ne_zero :
    intervalContFourierCoeff intervalCosKernel 1 ≠ 0 := by
  intro h0
  have hre : (intervalContFourierCoeff intervalCosKernel 1).re =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.pi := by
    rw [intervalContFourierCoeff_def, intervalFourierCoeffOnI_def, intervalFourierCoeff_def,
      Complex.smul_re, smul_eq_mul]
    simp only [Int.cast_one]
    have hint_int : IntervalIntegrable
        (fun x : ℝ ↦
          Complex.exp (-(Complex.I * (1 : ℂ) * (x : ℂ))) *
            (extendZeroIntervalI intervalCosKernel x : ℂ))
        volume 0 (2 * Real.pi) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le Real.two_pi_pos.le]
      exact (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-(Complex.I * (1 : ℂ) * (x : ℂ)))).continuousOn.mul
          (Complex.continuous_ofReal.comp_continuousOn
            (continuousOn_extendZeroIntervalI intervalCosKernel))
    refine congrArg ((Real.sqrt (2 * Real.pi))⁻¹ * ·) ?_
    change Complex.reCLM
        (∫ x in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(Complex.I * (1 : ℂ) * (x : ℂ))) *
            (extendZeroIntervalI intervalCosKernel x : ℂ)) = Real.pi
    rw [← Complex.reCLM.intervalIntegral_comp_comm hint_int]
    have hcongr :
        (∫ x in (0 : ℝ)..(2 * Real.pi),
          Complex.reCLM (Complex.exp (-(Complex.I * (1 : ℂ) * (x : ℂ))) *
            (extendZeroIntervalI intervalCosKernel x : ℂ))) =
          ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le Real.two_pi_pos.le] at hx
      change (Complex.exp (-(Complex.I * (1 : ℂ) * (x : ℂ))) *
        (extendZeroIntervalI intervalCosKernel x : ℂ)).re = Real.cos x ^ 2
      rw [extendZeroIntervalI_of_mem _ hx, intervalCosKernel_apply,
        show -(Complex.I * (1 : ℂ) * (x : ℂ)) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I, Complex.mul_re]
      simp [Complex.cos_ofReal_re, Real.cos_neg, sq]
    exact hcongr.trans integral_cos_sq_two_pi
  rw [h0, Complex.zero_re] at hre
  have hpos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ * Real.pi :=
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.two_pi_pos)) Real.pi_pos
  linarith

private lemma intervalContFourierCoeff_intervalCosKernelSeq_one (m : ℕ) :
    intervalContFourierCoeff (intervalCosKernelSeq m) 1 =
      ((1 + ((m : ℝ) + 2)⁻¹ : ℝ) : ℂ) * intervalContFourierCoeff intervalCosKernel 1 := by
  rw [intervalContFourierCoeff_def, intervalContFourierCoeff_def,
    intervalFourierCoeffOnI_def, intervalFourierCoeffOnI_def,
    intervalFourierCoeff_def, intervalFourierCoeff_def,
    Complex.real_smul, Complex.real_smul, mul_left_comm]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le Real.two_pi_pos.le] at hx
  rw [extendZeroIntervalI_of_mem _ hx, extendZeroIntervalI_of_mem _ hx,
    intervalCosKernelSeq_apply, intervalCosKernel_apply, Complex.ofReal_mul]
  ring

/-- Nonvanishing of $G_1 \cdot (F_\delta(0, \cdot))_1$ at mode $n = 1$ for every $\delta \in
\mathbb{R}$. -/
theorem intervalCosKernel_fourierProduct_one_ne_zero (δ : ℝ) :
    intervalContFourierCoeff intervalCosKernel 1 *
      intervalFourierCoeffOnI (intervalSinCosNonlinearity δ 0) 1 ≠ 0 := by
  have hF0 : intervalSinCosNonlinearity δ 0 = intervalCosKernel := by
    ext x
    simp [intervalSinCosNonlinearity_apply, intervalCosKernel_apply]
  rw [hF0, ← intervalContFourierCoeff_def]
  exact mul_ne_zero intervalContFourierCoeff_intervalCosKernel_one_ne_zero
    intervalContFourierCoeff_intervalCosKernel_one_ne_zero

/-- Nonvanishing of $(G_m)_1 \cdot (F_\delta(0, \cdot))_1$ at mode $n = 1$ for every
$m \in \mathbb{N}$ and $\delta \in \mathbb{R}$. -/
theorem intervalCosKernelSeq_fourierProduct_one_ne_zero (m : ℕ) (δ : ℝ) :
    intervalContFourierCoeff (intervalCosKernelSeq m) 1 *
      intervalFourierCoeffOnI (intervalSinCosNonlinearity δ 0) 1 ≠ 0 := by
  rw [intervalContFourierCoeff_intervalCosKernelSeq_one, mul_assoc]
  have hc_pos : (0 : ℝ) < 1 + ((m : ℝ) + 2)⁻¹ := by positivity
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc_pos.ne')
    (intervalCosKernel_fourierProduct_one_ne_zero δ)

private lemma pow_four_le_two_mul_norm_intervalSymbol {a : ℝ} (ha : a = 0 ∨ a = 1)
    {n : ℤ} (hn : n ≠ 0) :
    (n : ℝ) ^ 4 ≤ 2 * ‖intervalSymbol a 1 n‖ := by
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [sq_abs (n : ℝ)]
  rw [mul_pow, norm_sq_intervalSymbol]
  rcases ha with rfl | rfl
  · nlinarith [sq_nonneg ((n : ℝ) ^ 4)]
  · nlinarith [sq_nonneg ((n : ℝ) ^ 4 - 4 / 3)]

private lemma toReal_intervalMultiplierNorm_le_of_zeroMean {H : C(IntervalI, ℝ)}
    (hH : HasIntervalZeroMean H) {a : ℝ} (ha : a = 0 ∨ a = 1) :
    (intervalMultiplierNorm H a 1).toReal ≤ 2 * Real.sqrt (2 * Real.pi) * ‖H‖ := by
  have hH0 : intervalContFourierCoeff H 0 = 0 :=
    (intervalContFourierCoeff_zero_eq_zero_iff H).mpr hH
  set C : ℝ := 2 * Real.sqrt (2 * Real.pi) * ‖H‖
  have hC_nn : 0 ≤ C := by positivity
  have hle : intervalMultiplierNorm H a 1 ≤ ENNReal.ofReal C := by
    rw [intervalMultiplierNorm_def, max_le_iff]
    constructor <;> refine iSup_le fun n ↦ ?_ <;> rcases eq_or_ne n 0 with rfl | hn
    · simp [hH0]
    · have hsym1 : 1 ≤ ‖intervalSymbol a 1 n‖ := by
        simpa using abs_le_norm_intervalSymbol_of_ne_zero a (b := 1) hn
      have hsym_pos : 0 < ‖intervalSymbol a 1 n‖ := zero_lt_one.trans_le hsym1
      rw [ENNReal.div_le_iff (eNorm_ne_zero.mpr (norm_ne_zero_iff.mp hsym_pos.ne')) eNorm_ne_top,
        ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖intervalContFourierCoeff H n‖
          ≤ Real.sqrt (2 * Real.pi) * ‖H‖ := norm_intervalContFourierCoeff_le H n
        _ ≤ C * 1 := by dsimp [C]; nlinarith [Real.sqrt_nonneg (2 * Real.pi), norm_nonneg H]
        _ ≤ C * ‖intervalSymbol a 1 n‖ := mul_le_mul_of_nonneg_left hsym1 hC_nn
    · simp [hH0]
    · have hsym1 : 1 ≤ ‖intervalSymbol a 1 n‖ := by
        simpa using abs_le_norm_intervalSymbol_of_ne_zero a (b := 1) hn
      have hsym_pos : 0 < ‖intervalSymbol a 1 n‖ := zero_lt_one.trans_le hsym1
      rw [ENNReal.div_le_iff (eNorm_ne_zero.mpr (norm_ne_zero_iff.mp hsym_pos.ne')) eNorm_ne_top,
        ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hn4_abs : |(n : ℝ)| ^ 4 = (n : ℝ) ^ 4 := by
        rw [show |(n : ℝ)| ^ 4 = (|(n : ℝ)| ^ 2) ^ 2 by ring, sq_abs]; ring
      rw [norm_mul, norm_pow, Complex.norm_intCast, hn4_abs]
      calc (n : ℝ) ^ 4 * ‖intervalContFourierCoeff H n‖
          ≤ (2 * ‖intervalSymbol a 1 n‖) * (Real.sqrt (2 * Real.pi) * ‖H‖) :=
            mul_le_mul (pow_four_le_two_mul_norm_intervalSymbol ha hn)
              (norm_intervalContFourierCoeff_le H n) (norm_nonneg _) (by positivity)
        _ = C * ‖intervalSymbol a 1 n‖ := by dsimp [C]; ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hC_nn)

private lemma contraction_product_le_half_of_zeroMean {H : C(IntervalI, ℝ)}
    (hH : HasIntervalZeroMean H) (hnorm : ‖H‖ ≤ 2) {a : ℝ} (ha : a = 0 ∨ a = 1) :
    2 * Real.sqrt Real.pi * (intervalMultiplierNorm H a 1).toReal * (1 / 200) ≤ 1 - 1 / 2 := by
  have hsqrt : Real.sqrt (2 * Real.pi) ≤ 2 * Real.sqrt Real.pi := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    calc Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt Real.two_pi_pos.le
      _ ≤ 4 * Real.pi := by linarith [Real.pi_pos]
      _ = (2 * Real.sqrt Real.pi) ^ 2 := by rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
  have hN : (intervalMultiplierNorm H a 1).toReal ≤ 8 * Real.sqrt Real.pi := by
    calc (intervalMultiplierNorm H a 1).toReal
        ≤ 2 * Real.sqrt (2 * Real.pi) * ‖H‖ := toReal_intervalMultiplierNorm_le_of_zeroMean hH ha
      _ ≤ 2 * (2 * Real.sqrt Real.pi) * 2 := by
          gcongr
      _ = 8 * Real.sqrt Real.pi := by ring
  calc 2 * Real.sqrt Real.pi * (intervalMultiplierNorm H a 1).toReal * (1 / 200)
      ≤ 2 * Real.sqrt Real.pi * (8 * Real.sqrt Real.pi) * (1 / 200) := by gcongr
    _ = 16 * Real.sqrt Real.pi ^ 2 * (1 / 200) := by ring
    _ = 16 * Real.pi * (1 / 200) := by rw [Real.sq_sqrt Real.pi_pos.le]
    _ ≤ 16 * 4 * (1 / 200) := by linarith [Real.pi_lt_four]
    _ ≤ 1 - 1 / 2 := by norm_num

/-! ### Section 4: Concrete Periodic Non-Vacuity Witnesses in Cases I and II -/

/-- Noncritical periodic stationary non-vacuity witness ($a = 1, b = 1$): the periodic nonlinear
equation on $I = [0, 2\pi]$ with $G(x) = \cos x$ and
$F(u, x) = \frac{1}{200} \sin u + \cos x$ admits a unique solution $u \in H^4(I)$, and this
solution satisfies $u \ne 0$. -/
theorem existsUnique_nonzero_solvesIntervalEquation_cos_pos :
    ∃ u : Wkp (volume : Measure ℝ) openIntervalI 2 4,
      u ∈ periodicH4Submodule ∧
      SolvesIntervalEquation 1 1 intervalCosKernel (intervalSinCosNonlinearity (1 / 200)) u ∧
      (∀ w, w ∈ periodicH4Submodule →
        SolvesIntervalEquation 1 1 intervalCosKernel (intervalSinCosNonlinearity (1 / 200)) w →
          w = u) ∧
      u ≠ 0 := by
  have hF := isCaratheodoryLipschitz_intervalSinCosNonlinearity (by norm_num : (0 : ℝ) < 1 / 200)
  have hsmall :
      2 * Real.sqrt Real.pi * (intervalMultiplierNorm intervalCosKernel 1 1).toReal * (1 / 200) <
        1 :=
    lt_of_le_of_lt
      (contraction_product_le_half_of_zeroMean hasIntervalZeroMean_intervalCosKernel
        (norm_intervalCosKernel_le_one.trans (by norm_num)) (Or.inr rfl))
      (by norm_num)
  obtain ⟨u, ⟨hu_mem, -, -⟩, ⟨hu_sol, hu_uniq⟩, hu_ne⟩ :=
    existsUnique_isFixedPt_and_solvesIntervalEquation_of_pos intervalCosKernel_periodic hF
      zero_lt_one one_ne_zero hsmall
  exact ⟨u, hu_mem, hu_sol, hu_uniq, hu_ne ⟨1, intervalCosKernel_fourierProduct_one_ne_zero _⟩⟩

/-- Noncritical periodic sequential-convergence non-vacuity witness ($a = 1, b = 1,
\varepsilon = 1 / 2$): for $G_m(x) = (1 + (m + 2)^{-1}) \cos x \to \cos x$ in $C(I)$ and
$F(u, x) = \frac{1}{200} \sin u + \cos x$, the unique periodic solutions $u_m \in H^4(I)$
converge to the unique periodic solution $u \in H^4(I)$ both in $W^{4,2}(0, 2\pi)$ and in
`h4IntervalGraphNorm`, with $u_m \ne 0$ for all $m$ and $u \ne 0$. -/
theorem existsUnique_and_tendsto_nonzero_solvesIntervalEquation_cos_pos :
    ∃ (u_seq : ℕ → Wkp (volume : Measure ℝ) openIntervalI 2 4)
      (u : Wkp (volume : Measure ℝ) openIntervalI 2 4),
      (∀ m : ℕ, u_seq m ∈ periodicH4Submodule ∧
        SolvesIntervalEquation 1 1 (intervalCosKernelSeq m)
          (intervalSinCosNonlinearity (1 / 200)) (u_seq m) ∧
        ∀ w, w ∈ periodicH4Submodule →
          SolvesIntervalEquation 1 1 (intervalCosKernelSeq m)
            (intervalSinCosNonlinearity (1 / 200)) w → w = u_seq m) ∧
      (u ∈ periodicH4Submodule ∧
        SolvesIntervalEquation 1 1 intervalCosKernel
          (intervalSinCosNonlinearity (1 / 200)) u ∧
        ∀ w, w ∈ periodicH4Submodule →
          SolvesIntervalEquation 1 1 intervalCosKernel
            (intervalSinCosNonlinearity (1 / 200)) w → w = u) ∧
      Tendsto u_seq atTop (nhds u) ∧
      Tendsto (fun m : ℕ ↦ h4IntervalGraphNorm (u_seq m - u)) atTop (nhds 0) ∧
      (∀ m : ℕ, u_seq m ≠ 0) ∧
      u ≠ 0 := by
  have hF := isCaratheodoryLipschitz_intervalSinCosNonlinearity (by norm_num : (0 : ℝ) < 1 / 200)
  have hsmall : ∀ m : ℕ,
      2 * Real.sqrt Real.pi * (intervalMultiplierNorm (intervalCosKernelSeq m) 1 1).toReal *
        (1 / 200) ≤ 1 - 1 / 2 := fun m ↦
    contraction_product_le_half_of_zeroMean (hasIntervalZeroMean_intervalCosKernelSeq m)
      (norm_intervalCosKernelSeq_le_two m) (Or.inr rfl)
  obtain ⟨u_seq, u, hum, hu, htend, hgn, hum_ne, hu_ne⟩ :=
    existsUnique_and_tendsto_solvesIntervalEquation_of_pos intervalCosKernelSeq_periodic
      tendsto_intervalCosKernelSeq hF zero_lt_one one_ne_zero (by norm_num : (0 : ℝ) < 1 / 2)
      hsmall
  exact ⟨u_seq, u, hum, hu, htend, hgn,
    fun m ↦ hum_ne m ⟨1, intervalCosKernelSeq_fourierProduct_one_ne_zero m _⟩,
    hu_ne ⟨1, intervalCosKernel_fourierProduct_one_ne_zero _⟩⟩

/-- Critical zero-mean periodic stationary non-vacuity witness ($a = 0, b = 1$): the periodic
nonlinear equation on $I = [0, 2\pi]$ with zero-mean kernel $G(x) = \cos x$ and
$F(u, x) = \frac{1}{200} \sin u + \cos x$ admits a unique constrained solution
$u \in H^4_0(I)$, and this solution satisfies $u \ne 0$. -/
theorem existsUnique_nonzero_solvesIntervalEquation_cos_zero :
    ∃ u : Wkp (volume : Measure ℝ) openIntervalI 2 4,
      u ∈ periodicH4ZeroMeanSubmodule ∧
      SolvesIntervalEquation 0 1 intervalCosKernel (intervalSinCosNonlinearity (1 / 200)) u ∧
      (∀ w, w ∈ periodicH4ZeroMeanSubmodule →
        SolvesIntervalEquation 0 1 intervalCosKernel (intervalSinCosNonlinearity (1 / 200)) w →
          w = u) ∧
      u ≠ 0 := by
  have hF := isCaratheodoryLipschitz_intervalSinCosNonlinearity (by norm_num : (0 : ℝ) < 1 / 200)
  have hsmall :
      2 * Real.sqrt Real.pi * (intervalMultiplierNorm intervalCosKernel 0 1).toReal * (1 / 200) <
        1 :=
    lt_of_le_of_lt
      (contraction_product_le_half_of_zeroMean hasIntervalZeroMean_intervalCosKernel
        (norm_intervalCosKernel_le_one.trans (by norm_num)) (Or.inl rfl))
      (by norm_num)
  obtain ⟨u, ⟨hu_mem, -, -⟩, ⟨hu_sol, hu_uniq⟩, hu_ne⟩ :=
    existsUnique_isFixedPt_and_solvesIntervalEquation_of_zero intervalCosKernel_periodic
      hasIntervalZeroMean_intervalCosKernel hF one_ne_zero hsmall
  exact ⟨u, hu_mem, hu_sol, hu_uniq, hu_ne ⟨1, intervalCosKernel_fourierProduct_one_ne_zero _⟩⟩

/-- Critical zero-mean periodic sequential-convergence non-vacuity witness ($a = 0, b = 1,
\varepsilon = 1 / 2$): for the zero-mean periodic sequence
$G_m(x) = (1 + (m + 2)^{-1}) \cos x \to \cos x$ in $C(I)$ and
$F(u, x) = \frac{1}{200} \sin u + \cos x$, the unique constrained solutions
$u_m \in H^4_0(I)$ converge to the unique constrained solution $u \in H^4_0(I)$ both in
$W^{4,2}(0, 2\pi)$ and in `h4IntervalGraphNorm`, with $u_m \ne 0$ for all $m$ and $u \ne 0$. -/
theorem existsUnique_and_tendsto_nonzero_solvesIntervalEquation_cos_zero :
    ∃ (u_seq : ℕ → Wkp (volume : Measure ℝ) openIntervalI 2 4)
      (u : Wkp (volume : Measure ℝ) openIntervalI 2 4),
      (∀ m : ℕ, u_seq m ∈ periodicH4ZeroMeanSubmodule ∧
        SolvesIntervalEquation 0 1 (intervalCosKernelSeq m)
          (intervalSinCosNonlinearity (1 / 200)) (u_seq m) ∧
        ∀ w, w ∈ periodicH4ZeroMeanSubmodule →
          SolvesIntervalEquation 0 1 (intervalCosKernelSeq m)
            (intervalSinCosNonlinearity (1 / 200)) w → w = u_seq m) ∧
      (u ∈ periodicH4ZeroMeanSubmodule ∧
        SolvesIntervalEquation 0 1 intervalCosKernel
          (intervalSinCosNonlinearity (1 / 200)) u ∧
        ∀ w, w ∈ periodicH4ZeroMeanSubmodule →
          SolvesIntervalEquation 0 1 intervalCosKernel
            (intervalSinCosNonlinearity (1 / 200)) w → w = u) ∧
      Tendsto u_seq atTop (nhds u) ∧
      Tendsto (fun m : ℕ ↦ h4IntervalGraphNorm (u_seq m - u)) atTop (nhds 0) ∧
      (∀ m : ℕ, u_seq m ≠ 0) ∧
      u ≠ 0 := by
  have hF := isCaratheodoryLipschitz_intervalSinCosNonlinearity (by norm_num : (0 : ℝ) < 1 / 200)
  have hsmall : ∀ m : ℕ,
      2 * Real.sqrt Real.pi * (intervalMultiplierNorm (intervalCosKernelSeq m) 0 1).toReal *
        (1 / 200) ≤ 1 - 1 / 2 := fun m ↦
    contraction_product_le_half_of_zeroMean (hasIntervalZeroMean_intervalCosKernelSeq m)
      (norm_intervalCosKernelSeq_le_two m) (Or.inl rfl)
  obtain ⟨u_seq, u, hum, hu, htend, hgn, hum_ne, hu_ne⟩ :=
    existsUnique_and_tendsto_solvesIntervalEquation_of_zero intervalCosKernelSeq_periodic
      tendsto_intervalCosKernelSeq hasIntervalZeroMean_intervalCosKernelSeq hF one_ne_zero
      (by norm_num : (0 : ℝ) < 1 / 2) hsmall
  exact ⟨u_seq, u, hum, hu, htend, hgn,
    fun m ↦ hum_ne m ⟨1, intervalCosKernelSeq_fourierProduct_one_ne_zero m _⟩,
    hu_ne ⟨1, intervalCosKernel_fourierProduct_one_ne_zero _⟩⟩

end Papers.arxiv_2509_11515
