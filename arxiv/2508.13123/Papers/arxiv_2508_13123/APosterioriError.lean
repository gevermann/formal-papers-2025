module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Beilina, I. Gainova, G. Bocharov, "A
   time-adaptive optimization approach for reconstructing immune response in a mathematical
   model of acute HIV infection using clinical data", arXiv:2508.13123 (v1),
   https://arxiv.org/abs/2508.13123v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13123.AdaptiveAlgorithms
public import Papers.arxiv_2508_13123.ReducedGradient

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regularized Inverse Problem Setup and A Posteriori Error Estimates

This module formalizes in Lean under standard Lean axioms the noisy observation and Tikhonov
regularization regime of Section 6 of `arXiv:2508.13123v1`, the line-segment Taylor remainder
bound in $L^2(0, T)$, and the repaired a posteriori error estimates for the Tikhonov functional,
the regularized control minimizer, the discrete control residual, and the ACGA tolerance stopping
criterion.

## Main declarations

* `Papers.arxiv_2508_13123.NoisyObservationPair`, `Papers.arxiv_2508_13123.tikhonovRegParam`,
  `Papers.arxiv_2508_13123.IsCloseInitialGuess`,
  `Papers.arxiv_2508_13123.tikhonovFunctional_exact_le_of_isCloseInitialGuess`
* `Papers.arxiv_2508_13123.abs_functional_sub_linearization_le`,
  `Papers.arxiv_2508_13123.abs_tikhonovFunctional_sub_linearization_le`,
  `Papers.arxiv_2508_13123.abs_functional_sub_le_wirtinger_of_contDiffOn`,
  `Papers.arxiv_2508_13123.abs_functional_sub_le_wirtinger_w1p`,
  `Papers.arxiv_2508_13123.abs_tikhonovFunctional_sub_le_wirtinger`
* `Papers.arxiv_2508_13123.l2_error_minimizer_le_interp`,
  `Papers.arxiv_2508_13123.l2_error_minimizer_le_wirtinger_of_contDiffOn`,
  `Papers.arxiv_2508_13123.l2_error_minimizer_le_wirtinger_w1p`,
  `Papers.arxiv_2508_13123.l2_error_tikhonovMinimizer_le_wirtinger`
* `Papers.arxiv_2508_13123.l2_error_le_gradient_div`,
  `Papers.arxiv_2508_13123.l2_error_le_tikhonovGradient_div`,
  `Papers.arxiv_2508_13123.l2_error_le_discreteControlResidual_add_consistency`,
  `Papers.arxiv_2508_13123.TimePartition.intervalL2Norm_le_sqrt_mul_of_isWithinTolerance`,
  `Papers.arxiv_2508_13123.TimePartition.acgaStoppingCriterion_of_isWithinTolerance`,
  `Papers.arxiv_2508_13123.l2_error_le_of_isWithinTolerance_discreteControlResidual`

## Source correspondence

* `HIV_2025_v14.tex`, Section 6 (`\label{6.18}`--`\label{6.20}`) and Section 7 (line 1652).

## Formalization Notes

* In `arXiv:2508.13123v1`, Sections 6.1--6.2, scalar differences and
  inner products carry $\|\cdot\|_{L_2}$ bars, $\frac{D}{2}\|E - E_\tau\|_{L^2}^2$ is dropped in
  `\label{5.37}`, $\|\tau E\|_{H^1}$ is replaced by $\|\tau E_\tau\|_{L_2}$ plus jump terms in
  `\label{5.40}`, $\gamma$ replaces $\gamma - N_2 > 0$, and the $\lambda_2 u_2$ vs.
  $\lambda_{2,\tau} u_{2,\tau}$ consistency term is omitted in `\label{T32}`. Here the sharp bounds
  are proved with $C_I = 1/\pi$, quadratic remainder, $\gamma - N_2 > 0$, and consistency error.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology intervalIntegral
open scoped ENNReal

namespace Papers.arxiv_2508_13123

/-! ### 1. Ill-Posed Inverse Problem Regularization Setup (`\label{6.18}`--`\label{6.20}`) -/

/-- Noisy clinical observation model with $\sigma_1, \sigma_2 \in (0, 1)$. -/
def NoisyObservationPair (T σ₁ σ₂ : ℝ) (g₁Star g₂Star g₁ g₂ : ℝ → ℝ) : Prop :=
  σ₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ σ₂ ∈ Set.Ioo (0 : ℝ) 1 ∧ IsAdmissibleObservation T g₁Star ∧
    IsAdmissibleObservation T g₂Star ∧ IsAdmissibleObservation T g₁ ∧
    IsAdmissibleObservation T g₂ ∧ intervalL2Norm T (fun t ↦ g₁ t - g₁Star t) ≤ σ₁ ∧
    intervalL2Norm T (fun t ↦ g₂ t - g₂Star t) ≤ σ₂
theorem noisyObservationPair_def (T σ₁ σ₂ : ℝ) (g₁Star g₂Star g₁ g₂ : ℝ → ℝ) :
    NoisyObservationPair T σ₁ σ₂ g₁Star g₂Star g₁ g₂ =
      (σ₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ σ₂ ∈ Set.Ioo (0 : ℝ) 1 ∧ IsAdmissibleObservation T g₁Star ∧
        IsAdmissibleObservation T g₂Star ∧ IsAdmissibleObservation T g₁ ∧
        IsAdmissibleObservation T g₂ ∧ intervalL2Norm T (fun t ↦ g₁ t - g₁Star t) ≤ σ₁ ∧
        intervalL2Norm T (fun t ↦ g₂ t - g₂Star t) ≤ σ₂) := by rfl
@[simp] theorem noisyObservationPair_iff (T σ₁ σ₂ : ℝ) (g₁Star g₂Star g₁ g₂ : ℝ → ℝ) :
    NoisyObservationPair T σ₁ σ₂ g₁Star g₂Star g₁ g₂ ↔
      σ₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ σ₂ ∈ Set.Ioo (0 : ℝ) 1 ∧ IsAdmissibleObservation T g₁Star ∧
        IsAdmissibleObservation T g₂Star ∧ IsAdmissibleObservation T g₁ ∧
        IsAdmissibleObservation T g₂ ∧ intervalL2Norm T (fun t ↦ g₁ t - g₁Star t) ≤ σ₁ ∧
        intervalL2Norm T (fun t ↦ g₂ t - g₂Star t) ≤ σ₂ := by rfl
/-- Noiseless admissible observations $(g_1^*, g_2^*)$ satisfy `NoisyObservationPair`. -/
theorem noisyObservationPair_exact (T : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hσ₂ : σ₂ ∈ Set.Ioo (0 : ℝ) 1) {g₁Star g₂Star : ℝ → ℝ}
    (hg₁ : IsAdmissibleObservation T g₁Star) (hg₂ : IsAdmissibleObservation T g₂Star) :
    NoisyObservationPair T σ₁ σ₂ g₁Star g₂Star g₁Star g₂Star := by
  rw [noisyObservationPair_iff]
  refine ⟨hσ₁, hσ₂, hg₁, hg₂, hg₁, hg₂, ?_, ?_⟩ <;> simp [intervalL2Norm_def, hσ₁.1.le, hσ₂.1.le]

/-- Power-law Tikhonov parameter $\gamma = (\sigma_1 + \sigma_2)^{2\mu}$. -/
def tikhonovRegParam (σ₁ σ₂ μ : ℝ) : ℝ := (σ₁ + σ₂) ^ (2 * μ)
theorem tikhonovRegParam_def (σ₁ σ₂ μ : ℝ) :
    tikhonovRegParam σ₁ σ₂ μ = (σ₁ + σ₂) ^ (2 * μ) := by rfl
/-- Strict positivity $\gamma(\sigma_1, \sigma_2) > 0$ whenever $\sigma_1, \sigma_2 > 0$. -/
theorem tikhonovRegParam_pos {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (μ : ℝ) :
    0 < tikhonovRegParam σ₁ σ₂ μ := by
  rw [tikhonovRegParam_def]; exact Real.rpow_pos_of_pos (add_pos hσ₁ hσ₂) (2 * μ)
/-- For $\sigma_1, \sigma_2 \in (0, 1)$ and $\mu \in (0, 1/4)$, `tikhonovRegParam σ₁ σ₂ μ < 2`. -/
theorem tikhonovRegParam_lt_two {σ₁ σ₂ μ : ℝ} (hσ₁ : σ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hσ₂ : σ₂ ∈ Set.Ioo (0 : ℝ) 1) (hμ : μ ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    tikhonovRegParam σ₁ σ₂ μ < 2 := by
  rw [tikhonovRegParam_def]; have hsum_pos : 0 < σ₁ + σ₂ := add_pos hσ₁.1 hσ₂.1
  rcases le_or_gt (σ₁ + σ₂) 1 with hle | hgt
  · exact (Real.rpow_le_one hsum_pos.le hle (by linarith [hμ.1])).trans_lt one_lt_two
  · exact (Real.rpow_lt_rpow_of_exponent_lt hgt (by linarith [hμ.2] : 2 * μ < 1)).trans
      (by rw [Real.rpow_one]; linarith [hσ₁.2, hσ₂.2])

/-- Closeness bound $\|E_0 - E^*\|_{L^2} \le (\sigma_1 + \sigma_2)^{3\mu}/3$. -/
def IsCloseInitialGuess (T σ₁ σ₂ μ : ℝ) (E₀ EStar : ℝ → ℝ) : Prop :=
  intervalL2Norm T (fun t ↦ E₀ t - EStar t) ≤ (σ₁ + σ₂) ^ (3 * μ) / 3
theorem isCloseInitialGuess_def (T σ₁ σ₂ μ : ℝ) (E₀ EStar : ℝ → ℝ) :
    IsCloseInitialGuess T σ₁ σ₂ μ E₀ EStar =
      (intervalL2Norm T (fun t ↦ E₀ t - EStar t) ≤ (σ₁ + σ₂) ^ (3 * μ) / 3) := by rfl
@[simp] theorem isCloseInitialGuess_iff (T σ₁ σ₂ μ : ℝ) (E₀ EStar : ℝ → ℝ) :
    IsCloseInitialGuess T σ₁ σ₂ μ E₀ EStar ↔
      intervalL2Norm T (fun t ↦ E₀ t - EStar t) ≤ (σ₁ + σ₂) ^ (3 * μ) / 3 := by rfl
/-- Exact initial guess $E_0 = E^*$ satisfies `IsCloseInitialGuess` for $\sigma_1, \sigma_2 > 0$. -/
theorem isCloseInitialGuess_self (T : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (μ : ℝ)
    (EStar : ℝ → ℝ) : IsCloseInitialGuess T σ₁ σ₂ μ EStar EStar := by
  rw [isCloseInitialGuess_iff]
  simpa [intervalL2Norm_def] using
    div_nonneg (Real.rpow_nonneg (add_pos hσ₁ hσ₂).le (3 * μ)) (by norm_num : (0 : ℝ) ≤ 3)

/-- A priori upper bound $J(E^*) \le (\sigma_1 + \sigma_2)^{8\mu} / 18$ on `tikhonovFunctional`
at $E^*$ under noiseless observations and `IsCloseInitialGuess` (`\label{6.19}`--`\label{6.20}`). -/
theorem tikhonovFunctional_exact_le_of_isCloseInitialGuess (P : HIVRates) (d : ℝ → ℝ)
    {g₁ g₂ : ℝ → ℝ} (z₁ z₂ : ℝ → ℝ) {E₀ EStar : ℝ → ℝ} (u₀ : StateVec) {T σ₁ σ₂ μ : ℝ}
    (hT : 0 ≤ T) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hg₁ : ∀ t ∈ Set.Icc 0 T,
      g₁ t = forwardTrajectory P d EStar u₀ T t 0 + forwardTrajectory P d EStar u₀ T t 1)
    (hg₂ : ∀ t ∈ Set.Icc 0 T, g₂ t = forwardTrajectory P d EStar u₀ T t 2)
    (hclose : IsCloseInitialGuess T σ₁ σ₂ μ E₀ EStar) :
    tikhonovFunctional P d g₁ g₂ z₁ z₂ E₀ u₀ T (tikhonovRegParam σ₁ σ₂ μ) EStar ≤
      (σ₁ + σ₂) ^ (8 * μ) / 18 := by
  rw [tikhonovFunctional_def, dataMisfitFunctional_eq_zero_of_exact P d z₁ z₂ u₀ hT hg₁ hg₂,
    zero_add, tikhonovRegParam_def]; rw [isCloseInitialGuess_iff, intervalL2Norm_def] at hclose
  have hsum : 0 < σ₁ + σ₂ := add_pos hσ₁ hσ₂
  have hsq : ∫ t in (0 : ℝ)..T, (E₀ t - EStar t) ^ 2 ≤ ((σ₁ + σ₂) ^ (3 * μ) / 3) ^ 2 := by
    rw [← Real.sq_sqrt (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hclose 2
  rw [intervalIntegral.integral_congr (g := fun t ↦ (E₀ t - EStar t) ^ 2) fun _ _ ↦ by ring]
  refine (mul_le_mul_of_nonneg_left hsq (div_nonneg (Real.rpow_nonneg hsum.le _) zero_le_two))
    |>.trans_eq ?_
  rw [div_pow, ← Real.rpow_natCast ((σ₁ + σ₂) ^ (3 * μ)) 2, ← Real.rpow_mul hsum.le,
    show (σ₁ + σ₂) ^ (2 * μ) / 2 * ((σ₁ + σ₂) ^ (3 * μ * (2 : ℕ)) / 3 ^ 2) =
      ((σ₁ + σ₂) ^ (2 * μ) * (σ₁ + σ₂) ^ (6 * μ)) / 18 by norm_num; ring,
    ← Real.rpow_add hsum, show 2 * μ + 6 * μ = 8 * μ by ring]

/-! ### 2. $L^2(0, T)$ Helpers and Line-Segment Taylor Remainder -/

private lemma memLp_two_of_continuousOn {T : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) : MemLp f 2 (volume.restrict (Set.Ioc 0 T)) :=
  (memLp_two_iff_integrable_sq
    ((hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).2
    ((hf.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
private lemma intervalIntegrable_mul_of_memLp {T : ℝ} (hT : 0 ≤ T) {a b : ℝ → ℝ}
    (ha : MemLp a 2 (volume.restrict (Set.Ioc 0 T)))
    (hb : MemLp b 2 (volume.restrict (Set.Ioc 0 T))) :
    IntervalIntegrable (fun t ↦ a t * b t) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 (ha.integrable_mul hb)
private lemma inner_toLp_eq_integral {T : ℝ} (hT : 0 ≤ T) {a b : ℝ → ℝ}
    (ha : MemLp a 2 (volume.restrict (Set.Ioc 0 T)))
    (hb : MemLp b 2 (volume.restrict (Set.Ioc 0 T))) :
    inner ℝ (ha.toLp a) (hb.toLp b) = ∫ t in (0 : ℝ)..T, a t * b t := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hT]; refine integral_congr_ae ?_
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with _ hta htb; simp [hta, htb, mul_comm]
private lemma norm_toLp_eq_intervalL2Norm {T : ℝ} (hT : 0 ≤ T) {a : ℝ → ℝ}
    (ha : MemLp a 2 (volume.restrict (Set.Ioc 0 T))) : ‖ha.toLp a‖ = intervalL2Norm T a := by
  rw [norm_eq_sqrt_real_inner, inner_toLp_eq_integral hT ha ha, intervalL2Norm_def]
  exact congrArg Real.sqrt (intervalIntegral.integral_congr fun _ _ ↦ (sq _).symm)
private lemma abs_integral_mul_le_intervalL2Norm {T : ℝ} (hT : 0 ≤ T) {a b : ℝ → ℝ}
    (ha : MemLp a 2 (volume.restrict (Set.Ioc 0 T)))
    (hb : MemLp b 2 (volume.restrict (Set.Ioc 0 T))) :
    |∫ t in (0 : ℝ)..T, a t * b t| ≤ intervalL2Norm T a * intervalL2Norm T b := by
  rw [← inner_toLp_eq_integral hT ha hb, ← norm_toLp_eq_intervalL2Norm hT ha,
    ← norm_toLp_eq_intervalL2Norm hT hb]; exact abs_real_inner_le_norm _ _
private lemma intervalL2Norm_add_le_of_memLp {T : ℝ} (hT : 0 ≤ T) {a b : ℝ → ℝ}
    (ha : MemLp a 2 (volume.restrict (Set.Ioc 0 T)))
    (hb : MemLp b 2 (volume.restrict (Set.Ioc 0 T))) :
    intervalL2Norm T (fun t ↦ a t + b t) ≤ intervalL2Norm T a + intervalL2Norm T b := by
  change intervalL2Norm T (a + b) ≤ intervalL2Norm T a + intervalL2Norm T b
  rw [← norm_toLp_eq_intervalL2Norm hT (ha.add hb), ← norm_toLp_eq_intervalL2Norm hT ha,
    ← norm_toLp_eq_intervalL2Norm hT hb, ha.toLp_add hb]; exact norm_add_le _ _
private lemma sq_intervalL2Norm {T : ℝ} (hT : 0 ≤ T) (v : ℝ → ℝ) :
    intervalL2Norm T v ^ 2 = ∫ t in (0 : ℝ)..T, v t ^ 2 := by
  rw [intervalL2Norm_def]
  exact Real.sq_sqrt (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)

/-- Fundamental quadratic Taylor remainder inequality along a control line segment
$s \mapsto E_2 + s(E_1 - E_2)$. -/
theorem abs_functional_sub_linearization_le {T D : ℝ} (hT : 0 ≤ T) (hD : 0 ≤ D)
    {J : (ℝ → ℝ) → ℝ} {G : (ℝ → ℝ) → ℝ → ℝ} {E₁ E₂ : ℝ → ℝ}
    (hdE : MemLp (fun t ↦ E₁ t - E₂ t) 2 (volume.restrict (Set.Ioc 0 T)))
    (hG_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      MemLp (G fun t ↦ E₂ t + s * (E₁ t - E₂ t)) 2 (volume.restrict (Set.Ioc 0 T)))
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ J fun t ↦ E₂ t + r * (E₁ t - E₂ t))
        (∫ t in (0 : ℝ)..T, G (fun τ ↦ E₂ τ + s * (E₁ τ - E₂ τ)) t * (E₁ t - E₂ t)) s)
    (hlip : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
      intervalL2Norm T (fun t ↦ G (fun τ ↦ E₂ τ + s₁ * (E₁ τ - E₂ τ)) t -
        G (fun τ ↦ E₂ τ + s₂ * (E₁ τ - E₂ τ)) t) ≤
        D * |s₁ - s₂| * intervalL2Norm T (fun t ↦ E₁ t - E₂ t)) :
    |J E₁ - J E₂ - ∫ t in (0 : ℝ)..T, G E₂ t * (E₁ t - E₂ t)| ≤
      (D / 2) * intervalL2Norm T (fun t ↦ E₁ t - E₂ t) ^ 2 := by
  let φ : ℝ → ℝ := fun r ↦ J fun t ↦ E₂ t + r * (E₁ t - E₂ t)
  let ψ : ℝ → ℝ := fun s ↦
    ∫ t in (0 : ℝ)..T, G (fun τ ↦ E₂ τ + s * (E₁ τ - E₂ τ)) t * (E₁ t - E₂ t)
  let N_E := intervalL2Norm T (fun t ↦ E₁ t - E₂ t)
  have hψ_lip : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
      |ψ s₁ - ψ s₂| ≤ (D * N_E ^ 2) * |s₁ - s₂| := fun s₁ hs₁ s₂ hs₂ ↦ by
    rw [show ψ s₁ - ψ s₂ = ∫ t in (0 : ℝ)..T, (G (fun τ ↦ E₂ τ + s₁ * (E₁ τ - E₂ τ)) t -
        G (fun τ ↦ E₂ τ + s₂ * (E₁ τ - E₂ τ)) t) * (E₁ t - E₂ t) from by
      dsimp only [ψ]; rw [← intervalIntegral.integral_sub
        (intervalIntegrable_mul_of_memLp hT (hG_mem s₁ hs₁) hdE)
        (intervalIntegrable_mul_of_memLp hT (hG_mem s₂ hs₂) hdE)]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
    exact ((abs_integral_mul_le_intervalL2Norm hT ((hG_mem s₁ hs₁).sub (hG_mem s₂ hs₂)) hdE).trans
      (mul_le_mul_of_nonneg_right (hlip s₁ hs₁ s₂ hs₂) (intervalL2Norm_nonneg T _))).trans_eq
      (by dsimp [N_E]; ring)
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) := by
    rw [Metric.continuousOn_iff]; intro s₁ hs₁ ε hε
    let L := D * N_E ^ 2 + 1; have hL : 0 < L := by positivity
    refine ⟨ε / L, div_pos hε hL, fun s₂ hs₂ hdist ↦ ?_⟩; rw [Real.dist_eq] at hdist ⊢
    exact ((hψ_lip s₂ hs₂ s₁ hs₁).trans
      (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (abs_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_left hdist hL).trans_eq (mul_div_cancel₀ ε hL.ne'))
  have hftc : ∫ s in (0 : ℝ)..1, ψ s = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hderiv s (Set.Ioo_subset_Icc_self hs))
      (hψ_cont.intervalIntegrable_of_Icc zero_le_one)
  have hrem : J E₁ - J E₂ - ∫ t in (0 : ℝ)..T, G E₂ t * (E₁ t - E₂ t) =
      ∫ s in (0 : ℝ)..1, (ψ s - ψ 0) := by
    rw [intervalIntegral.integral_sub (hψ_cont.intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const, hftc, show φ 1 = J E₁ from congrArg J (funext fun _ ↦ by ring),
      show φ 0 = J E₂ from congrArg J (funext fun _ ↦ by simp), intervalIntegral.integral_const,
      sub_zero, one_smul, show ψ 0 = ∫ t in (0 : ℝ)..T, G E₂ t * (E₁ t - E₂ t) from by
        dsimp only [ψ]; congr 2; ext; simp]
  have hint_id : ∫ s in (0 : ℝ)..1, s = (1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦
      ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring))
      (continuous_id'.intervalIntegrable 0 1)]; norm_num
  rw [hrem]; exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one
      ((hψ_cont.sub continuousOn_const).abs.intervalIntegrable_of_Icc zero_le_one)
      ((continuous_id'.intervalIntegrable 0 1).const_mul (D * N_E ^ 2)) fun s hs ↦ by
        simpa only [Pi.sub_apply, sub_zero, abs_of_nonneg hs.1] using
          hψ_lip s hs 0 ⟨le_rfl, zero_le_one⟩)
      |>.trans_eq (by rw [intervalIntegral.integral_const_mul, hint_id]; ring))

/-! ### 3. Functional A Posteriori Error Estimates -/

private lemma integral_mul_sub_eq_galerkin {T : ℝ} (Q : TimePartition T) {g E E_a : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 T)))
    (hE : MemLp E 2 (volume.restrict (Set.Ioc 0 T)))
    (hEa : MemLp E_a 2 (volume.restrict (Set.Ioc 0 T)))
    (horth : ∀ v_τ ∈ Q.piecewiseConstSpace, ∫ t in (0 : ℝ)..T, g t * v_τ t = 0) :
    ∫ t in (0 : ℝ)..T, g t * (E t - E_a t) =
      (∫ t in (0 : ℝ)..T, g t * (E t - Q.cellAverageInterp E t)) +
        ∫ t in (0 : ℝ)..T, g t * (Q.cellAverageInterp E_a t - E_a t) := by
  have hT := Q.pos_horizon.le; let v_τ := Q.cellAverageInterp E - Q.cellAverageInterp E_a
  have hv_pc := (Q.isPiecewiseConstOn_cellAverageInterp E).sub
    (Q.isPiecewiseConstOn_cellAverageInterp E_a)
  have hi1 := intervalIntegrable_mul_of_memLp (a := g) (b := fun t ↦ E t - Q.cellAverageInterp E t)
    hT hg (hE.sub ((Q.isPiecewiseConstOn_cellAverageInterp E).memLp 2))
  have hi2 := intervalIntegrable_mul_of_memLp (a := g) (b := v_τ) hT hg (hv_pc.memLp 2)
  have hi3 := intervalIntegrable_mul_of_memLp (a := g)
    (b := fun t ↦ Q.cellAverageInterp E_a t - E_a t) hT hg
    (((Q.isPiecewiseConstOn_cellAverageInterp E_a).memLp 2).sub hEa)
  rw [show (fun t ↦ g t * (E t - E_a t)) = fun t ↦
      (g t * (E t - Q.cellAverageInterp E t) + g t * v_τ t) +
        g t * (Q.cellAverageInterp E_a t - E_a t) from funext fun _ ↦ by
        simp only [v_τ, Pi.sub_apply]; ring,
    intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    horth v_τ (Q.mem_piecewiseConstSpace_iff.2 hv_pc), add_zero]
private lemma integral_mul_cellAverageInterp_sub_eq_zero {T : ℝ} (Q : TimePartition T)
    {g v : ℝ → ℝ} (hv : v ∈ Q.piecewiseConstSpace) :
    ∫ t in (0 : ℝ)..T, g t * (Q.cellAverageInterp v t - v t) = 0 := by
  have hv_pc := Q.mem_piecewiseConstSpace_iff.1 hv
  rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)), intervalIntegral.integral_zero]
  filter_upwards with t ht
  rw [Q.cellAverageInterp_of_isPiecewiseConstOn hv_pc (Set.uIoc_of_le Q.pos_horizon.le ▸ ht),
    sub_self, mul_zero]
private lemma abs_sub_le_of_linearization_and_galerkin {T dJ R : ℝ} (Q : TimePartition T)
    {g E E_a : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 T)))
    (hE : MemLp E 2 (volume.restrict (Set.Ioc 0 T)))
    (hEa : MemLp E_a 2 (volume.restrict (Set.Ioc 0 T)))
    (horth : ∀ v_τ ∈ Q.piecewiseConstSpace, ∫ t in (0 : ℝ)..T, g t * v_τ t = 0)
    (hrem : |dJ - ∫ t in (0 : ℝ)..T, g t * (E t - E_a t)| ≤ R) :
    |dJ| ≤ intervalL2Norm T g * intervalL2Norm T (fun t ↦ E t - Q.cellAverageInterp E t) +
      |∫ t in (0 : ℝ)..T, g t * (Q.cellAverageInterp E_a t - E_a t)| + R := by
  have hgal := integral_mul_sub_eq_galerkin Q hg hE hEa horth
  have hcs := abs_integral_mul_le_intervalL2Norm (a := g)
    (b := fun t ↦ E t - Q.cellAverageInterp E t) Q.pos_horizon.le hg
    (hE.sub ((Q.isPiecewiseConstOn_cellAverageInterp E).memLp 2))
  have htri1 := abs_add_le (dJ - ∫ t in (0 : ℝ)..T, g t * (E t - E_a t))
    (∫ t in (0 : ℝ)..T, g t * (E t - E_a t))
  have htri2 := abs_add_le (∫ t in (0 : ℝ)..T, g t * (E t - Q.cellAverageInterp E t))
    (∫ t in (0 : ℝ)..T, g t * (Q.cellAverageInterp E_a t - E_a t))
  rw [sub_add_cancel] at htri1; rw [hgal] at hrem htri1; linarith

/-- Repaired functional a posteriori error estimate for
$E \in C^1([0, T])$ with sharp Wirtinger constant $C_I = 1 / \pi$ and quadratic Taylor remainder. -/
theorem abs_functional_sub_le_wirtinger_of_contDiffOn {T D : ℝ} (Q : TimePartition T) (hD : 0 ≤ D)
    {J : (ℝ → ℝ) → ℝ} {G : (ℝ → ℝ) → ℝ → ℝ} {E E_τ : ℝ → ℝ}
    (hE : ContDiffOn ℝ 1 E (Set.Icc 0 T)) (hE_τ : E_τ ∈ Q.piecewiseConstSpace)
    (horth : ∀ v_τ ∈ Q.piecewiseConstSpace, ∫ t in (0 : ℝ)..T, G E_τ t * v_τ t = 0)
    (hG_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      MemLp (G fun t ↦ E_τ t + s * (E t - E_τ t)) 2 (volume.restrict (Set.Ioc 0 T)))
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ J fun t ↦ E_τ t + r * (E t - E_τ t))
        (∫ t in (0 : ℝ)..T, G (fun τ ↦ E_τ τ + s * (E τ - E_τ τ)) t * (E t - E_τ t)) s)
    (hlip : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
      intervalL2Norm T (fun t ↦ G (fun τ ↦ E_τ τ + s₁ * (E τ - E_τ τ)) t -
        G (fun τ ↦ E_τ τ + s₂ * (E τ - E_τ τ)) t) ≤
        D * |s₁ - s₂| * intervalL2Norm T (fun t ↦ E t - E_τ t)) :
    |J E - J E_τ| ≤ (1 / Real.pi) * intervalL2Norm T (G E_τ) *
        intervalL2Norm T (fun t ↦ Q.meshStepFun t * deriv E t) +
      (D / 2) * intervalL2Norm T (fun t ↦ E t - E_τ t) ^ 2 := by
  have hE_mem := memLp_two_of_continuousOn hE.continuousOn
  have hEa_mem := (Q.mem_piecewiseConstSpace_iff.1 hE_τ).memLp 2
  have hb := abs_sub_le_of_linearization_and_galerkin Q
    (by simpa using hG_mem 0 ⟨le_rfl, zero_le_one⟩) hE_mem hEa_mem horth
    (abs_functional_sub_linearization_le Q.pos_horizon.le hD (hE_mem.sub hEa_mem) hG_mem hderiv
      hlip)
  rw [integral_mul_cellAverageInterp_sub_eq_zero Q hE_τ, abs_zero, add_zero] at hb
  have hw := Q.sqrt_integral_sub_cellAverageInterp_sq_le_wirtinger_of_contDiffOn hE
  rw [← intervalL2Norm_def, ← intervalL2Norm_def] at hw
  linarith [mul_le_mul_of_nonneg_left hw (intervalL2Norm_nonneg T (G E_τ))]

/-- Repaired functional a posteriori error estimate for any
Sobolev target $u_E \in H^1(0, T)$ with sharp Wirtinger constant $C_I = 1 / \pi$. -/
theorem abs_functional_sub_le_wirtinger_w1p {T D : ℝ} (Q : TimePartition T) (hD : 0 ≤ D)
    {J : (ℝ → ℝ) → ℝ} {G : (ℝ → ℝ) → ℝ → ℝ}
    (uE : TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) {E_τ : ℝ → ℝ}
    (hE_τ : E_τ ∈ Q.piecewiseConstSpace)
    (horth : ∀ v_τ ∈ Q.piecewiseConstSpace, ∫ t in (0 : ℝ)..T, G E_τ t * v_τ t = 0)
    (hG_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, MemLp
      (G fun t ↦ E_τ t + s * (TauCeti.W1p.value uE t - E_τ t)) 2 (volume.restrict (Set.Ioc 0 T)))
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ J fun t ↦ E_τ t + r * (TauCeti.W1p.value uE t - E_τ t))
        (∫ t in (0 : ℝ)..T, G (fun τ ↦ E_τ τ + s * (TauCeti.W1p.value uE τ - E_τ τ)) t *
          (TauCeti.W1p.value uE t - E_τ t)) s)
    (hlip : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
      intervalL2Norm T (fun t ↦ G (fun τ ↦ E_τ τ + s₁ * (TauCeti.W1p.value uE τ - E_τ τ)) t -
        G (fun τ ↦ E_τ τ + s₂ * (TauCeti.W1p.value uE τ - E_τ τ)) t) ≤
        D * |s₁ - s₂| * intervalL2Norm T (fun t ↦ TauCeti.W1p.value uE t - E_τ t)) :
    |J (TauCeti.W1p.value uE) - J E_τ| ≤ (1 / Real.pi) * intervalL2Norm T (G E_τ) *
        intervalL2Norm T (fun t ↦ Q.meshStepFun t * TauCeti.W1p.gradient uE t) +
      (D / 2) * intervalL2Norm T (fun t ↦ TauCeti.W1p.value uE t - E_τ t) ^ 2 := by
  have hE_mem : MemLp (TauCeti.W1p.value uE) 2 (volume.restrict (Set.Ioc 0 T)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]; exact Lp.memLp _
  have hEa_mem := (Q.mem_piecewiseConstSpace_iff.1 hE_τ).memLp 2
  have hb := abs_sub_le_of_linearization_and_galerkin Q
    (by simpa using hG_mem 0 ⟨le_rfl, zero_le_one⟩) hE_mem hEa_mem horth
    (abs_functional_sub_linearization_le Q.pos_horizon.le hD (hE_mem.sub hEa_mem) hG_mem hderiv
      hlip)
  rw [integral_mul_cellAverageInterp_sub_eq_zero Q hE_τ, abs_zero, add_zero] at hb
  have hw := Q.sqrt_integral_sub_cellAverageInterp_sq_le_wirtinger_w1p uE
  rw [← intervalL2Norm_def, ← intervalL2Norm_def] at hw
  linarith [mul_le_mul_of_nonneg_left hw (intervalL2Norm_nonneg T (G E_τ))]

/-! ### 4. Minimizer $L^2$ and Residual Error Estimates -/

private lemma le_of_gamma_mul_sq_le_mul {γ_sc x B : ℝ} (hγ : 0 < γ_sc) (hx : 0 ≤ x) (hB : 0 ≤ B)
    (h : γ_sc * x ^ 2 ≤ x * B) : x ≤ B / γ_sc := by
  rcases hx.eq_or_lt with rfl | hx_pos; · exact div_nonneg hB hγ.le
  · rw [le_div_iff₀ hγ]; nlinarith
private lemma l2_error_minimizer_le_interp_add_defect {T γ_sc D : ℝ} (Q : TimePartition T)
    (hγ_sc : 0 < γ_sc) (hD : 0 ≤ D) {G : (ℝ → ℝ) → ℝ → ℝ} {E E_a : ℝ → ℝ}
    (hE : MemLp E 2 (volume.restrict (Set.Ioc 0 T)))
    (hEa : MemLp E_a 2 (volume.restrict (Set.Ioc 0 T)))
    (hG_diff : MemLp (fun t ↦ G E t - G E_a t) 2 (volume.restrict (Set.Ioc 0 T)))
    (hmono : γ_sc * intervalL2Norm T (fun t ↦ E t - E_a t) ^ 2 ≤
      ∫ t in (0 : ℝ)..T, (G E t - G E_a t) * (E t - E_a t)) (hstat : ∀ t ∈ Set.Icc 0 T, G E t = 0)
    (horth : ∀ v_τ ∈ Q.piecewiseConstSpace, ∫ t in (0 : ℝ)..T, G E_a t * v_τ t = 0)
    (hlip : intervalL2Norm T (fun t ↦ G E t - G E_a t) ≤
      D * intervalL2Norm T (fun t ↦ E t - E_a t)) :
    intervalL2Norm T (fun t ↦ E t - E_a t) ≤
      (D / γ_sc) * intervalL2Norm T (fun t ↦ E t - Q.cellAverageInterp E t) +
        (D / γ_sc) * intervalL2Norm T (fun t ↦ E_a t - Q.cellAverageInterp E_a t) := by
  have hT := Q.pos_horizon.le; let gDiff : ℝ → ℝ := fun t ↦ G E t - G E_a t
  have hgal := integral_mul_sub_eq_galerkin Q hG_diff hE hEa fun v_τ hv_τ ↦ by
    rw [intervalIntegral.integral_congr (g := fun t ↦ -(G E_a t * v_τ t)) fun t ht ↦ by
      rw [Set.uIcc_of_le hT] at ht; dsimp only [gDiff]; rw [hstat t ht]; ring,
      intervalIntegral.integral_neg, horth v_τ hv_τ, neg_zero]
  have hcs1 := (le_abs_self _).trans (abs_integral_mul_le_intervalL2Norm (a := gDiff)
    (b := fun t ↦ E t - Q.cellAverageInterp E t) hT hG_diff
    (hE.sub ((Q.isPiecewiseConstOn_cellAverageInterp E).memLp 2)))
  have hcs2 := (le_abs_self _).trans (abs_integral_mul_le_intervalL2Norm (a := gDiff)
    (b := fun t ↦ Q.cellAverageInterp E_a t - E_a t) hT hG_diff
    (((Q.isPiecewiseConstOn_cellAverageInterp E_a).memLp 2).sub hEa))
  rw [show intervalL2Norm T (fun t ↦ Q.cellAverageInterp E_a t - E_a t) =
      intervalL2Norm T (fun t ↦ E_a t - Q.cellAverageInterp E_a t) from by
    rw [intervalL2Norm_def, intervalL2Norm_def]
    exact congrArg Real.sqrt (intervalIntegral.integral_congr fun _ _ ↦ by ring)] at hcs2
  let x := intervalL2Norm T (fun t ↦ E t - E_a t)
  let e1 := intervalL2Norm T (fun t ↦ E t - Q.cellAverageInterp E t)
  let e2 := intervalL2Norm T (fun t ↦ E_a t - Q.cellAverageInterp E_a t)
  have he_nn : 0 ≤ e1 + e2 := add_nonneg (intervalL2Norm_nonneg T _) (intervalL2Norm_nonneg T _)
  refine (le_of_gamma_mul_sq_le_mul (x := x) (B := D * (e1 + e2)) hγ_sc
    (intervalL2Norm_nonneg T _) (mul_nonneg hD he_nn) ?_).trans_eq (by dsimp only [e1, e2]; ring)
  exact hmono.trans ((by rw [hgal]; dsimp only [e1, e2]; linarith :
    ∫ t in (0 : ℝ)..T, gDiff t * (E t - E_a t) ≤ intervalL2Norm T gDiff * (e1 + e2)).trans
      ((mul_le_mul_of_nonneg_right hlip he_nn).trans_eq (by ring)))

/-- Intermediate quasi-optimality bound:
$\|E - E_\tau\|_{L^2} \le (D / \gamma_{\mathrm{sc}})\|E - E_\tau^I\|_{L^2}$. -/
theorem l2_error_minimizer_le_interp {T γ_sc D : ℝ} (Q : TimePartition T) (hγ_sc : 0 < γ_sc)
    {G : (ℝ → ℝ) → ℝ → ℝ} {E E_τ : ℝ → ℝ} (hE : MemLp E 2 (volume.restrict (Set.Ioc 0 T)))
    (hE_τ : E_τ ∈ Q.piecewiseConstSpace)
    (hG_diff : MemLp (fun t ↦ G E t - G E_τ t) 2 (volume.restrict (Set.Ioc 0 T)))
    (hmono : γ_sc * intervalL2Norm T (fun t ↦ E t - E_τ t) ^ 2 ≤
      ∫ t in (0 : ℝ)..T, (G E t - G E_τ t) * (E t - E_τ t)) (hstat : ∀ t ∈ Set.Icc 0 T, G E t = 0)
    (horth : ∀ v_τ ∈ Q.piecewiseConstSpace, ∫ t in (0 : ℝ)..T, G E_τ t * v_τ t = 0)
    (hlip : intervalL2Norm T (fun t ↦ G E t - G E_τ t) ≤
      D * intervalL2Norm T (fun t ↦ E t - E_τ t)) :
    intervalL2Norm T (fun t ↦ E t - E_τ t) ≤
      (D / γ_sc) * intervalL2Norm T (fun t ↦ E t - Q.cellAverageInterp E t) := by
  have hE_τ_pc := Q.mem_piecewiseConstSpace_iff.1 hE_τ
  rcases (intervalL2Norm_nonneg T (fun t ↦ E t - E_τ t)).eq_or_lt with hx0 | hx_pos
  · have heI_le : intervalL2Norm T (fun t ↦ E t - Q.cellAverageInterp E t) ≤
        intervalL2Norm T (fun t ↦ E t - E_τ t) := by
      rw [intervalL2Norm_def, intervalL2Norm_def]
      exact Real.sqrt_le_sqrt (Q.integral_sub_cellAverageInterp_sq_le hE hE_τ_pc)
    rw [← hx0, le_antisymm (heI_le.trans_eq hx0.symm) (intervalL2Norm_nonneg T _), mul_zero]
  · have hb := l2_error_minimizer_le_interp_add_defect Q hγ_sc
      (by nlinarith [(intervalL2Norm_nonneg T _).trans hlip]) hE (hE_τ_pc.memLp 2) hG_diff hmono
      hstat horth hlip
    have hz : ∫ t in (0 : ℝ)..T, (E_τ t - Q.cellAverageInterp E_τ t) ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)), intervalIntegral.integral_zero]
      filter_upwards with t ht
      rw [Q.cellAverageInterp_of_isPiecewiseConstOn hE_τ_pc (Set.uIoc_of_le Q.pos_horizon.le ▸ ht),
        sub_self, zero_pow two_ne_zero]
    rwa [intervalL2Norm_def (v := fun t ↦ E_τ t - Q.cellAverageInterp E_τ t), hz, Real.sqrt_zero,
      mul_zero, add_zero] at hb

/-- Repaired minimizer a posteriori $L^2$ estimate for
$E \in C^1([0, T])$ with explicit Wirtinger constant $C_I = 1 / \pi$. -/
theorem l2_error_minimizer_le_wirtinger_of_contDiffOn {T γ_sc D : ℝ} (Q : TimePartition T)
    (hγ_sc : 0 < γ_sc) (hD : 0 ≤ D) {G : (ℝ → ℝ) → ℝ → ℝ} {E E_τ : ℝ → ℝ}
    (hE : ContDiffOn ℝ 1 E (Set.Icc 0 T)) (hE_τ : E_τ ∈ Q.piecewiseConstSpace)
    (hG_diff : MemLp (fun t ↦ G E t - G E_τ t) 2 (volume.restrict (Set.Ioc 0 T)))
    (hmono : γ_sc * intervalL2Norm T (fun t ↦ E t - E_τ t) ^ 2 ≤
      ∫ t in (0 : ℝ)..T, (G E t - G E_τ t) * (E t - E_τ t)) (hstat : ∀ t ∈ Set.Icc 0 T, G E t = 0)
    (horth : ∀ v_τ ∈ Q.piecewiseConstSpace, ∫ t in (0 : ℝ)..T, G E_τ t * v_τ t = 0)
    (hlip : intervalL2Norm T (fun t ↦ G E t - G E_τ t) ≤
      D * intervalL2Norm T (fun t ↦ E t - E_τ t)) :
    intervalL2Norm T (fun t ↦ E t - E_τ t) ≤
      (D / (γ_sc * Real.pi)) * intervalL2Norm T (fun t ↦ Q.meshStepFun t * deriv E t) := by
  have h1 := l2_error_minimizer_le_interp Q hγ_sc (memLp_two_of_continuousOn hE.continuousOn)
    hE_τ hG_diff hmono hstat horth hlip
  have hw := Q.sqrt_integral_sub_cellAverageInterp_sq_le_wirtinger_of_contDiffOn hE
  rw [← intervalL2Norm_def, ← intervalL2Norm_def] at hw
  exact (h1.trans (mul_le_mul_of_nonneg_left hw (div_nonneg hD hγ_sc.le))).trans_eq
    (by field_simp [hγ_sc.ne', Real.pi_pos.ne'])

/-- Repaired minimizer a posteriori $L^2$ estimate for any
Sobolev minimizer $u_E \in H^1(0, T)$ with explicit Wirtinger constant $C_I = 1 / \pi$. -/
theorem l2_error_minimizer_le_wirtinger_w1p {T γ_sc D : ℝ} (Q : TimePartition T)
    (hγ_sc : 0 < γ_sc) (hD : 0 ≤ D) {G : (ℝ → ℝ) → ℝ → ℝ}
    (uE : TauCeti.W1p volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) {E_τ : ℝ → ℝ}
    (hE_τ : E_τ ∈ Q.piecewiseConstSpace)
    (hG_diff : MemLp (fun t ↦ G (TauCeti.W1p.value uE) t - G E_τ t) 2
      (volume.restrict (Set.Ioc 0 T)))
    (hmono : γ_sc * intervalL2Norm T (fun t ↦ TauCeti.W1p.value uE t - E_τ t) ^ 2 ≤
      ∫ t in (0 : ℝ)..T, (G (TauCeti.W1p.value uE) t - G E_τ t) *
        (TauCeti.W1p.value uE t - E_τ t))
    (hstat : ∀ t ∈ Set.Icc 0 T, G (TauCeti.W1p.value uE) t = 0)
    (horth : ∀ v_τ ∈ Q.piecewiseConstSpace, ∫ t in (0 : ℝ)..T, G E_τ t * v_τ t = 0)
    (hlip : intervalL2Norm T (fun t ↦ G (TauCeti.W1p.value uE) t - G E_τ t) ≤
      D * intervalL2Norm T (fun t ↦ TauCeti.W1p.value uE t - E_τ t)) :
    intervalL2Norm T (fun t ↦ TauCeti.W1p.value uE t - E_τ t) ≤ (D / (γ_sc * Real.pi)) *
      intervalL2Norm T (fun t ↦ Q.meshStepFun t * TauCeti.W1p.gradient uE t) := by
  have hE_mem : MemLp (TauCeti.W1p.value uE) 2 (volume.restrict (Set.Ioc 0 T)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]; exact Lp.memLp _
  have h1 := l2_error_minimizer_le_interp Q hγ_sc hE_mem hE_τ hG_diff hmono hstat horth hlip
  have hw := Q.sqrt_integral_sub_cellAverageInterp_sq_le_wirtinger_w1p uE
  rw [← intervalL2Norm_def, ← intervalL2Norm_def] at hw
  exact (h1.trans (mul_le_mul_of_nonneg_left hw (div_nonneg hD hγ_sc.le))).trans_eq
    (by field_simp [hγ_sc.ne', Real.pi_pos.ne'])

/-- Abstract residual $L^2$ error bound (`\label{T31}`--`\label{T32}`): under
$\gamma_{\mathrm{sc}}$-strong monotonicity and stationarity $G(E) = 0$ on $[0, T]$,
$\|E - E_{\mathrm{approx}}\|_{L^2} \le \|G(E_{\mathrm{approx}})\|_{L^2} / \gamma_{\mathrm{sc}}$. -/
theorem l2_error_le_gradient_div {T γ_sc : ℝ} (hT : 0 ≤ T) (hγ_sc : 0 < γ_sc)
    {G : (ℝ → ℝ) → ℝ → ℝ} {E E_approx : ℝ → ℝ}
    (hdE : MemLp (fun t ↦ E t - E_approx t) 2 (volume.restrict (Set.Ioc 0 T)))
    (hGa : MemLp (G E_approx) 2 (volume.restrict (Set.Ioc 0 T)))
    (hmono : γ_sc * intervalL2Norm T (fun t ↦ E t - E_approx t) ^ 2 ≤
      ∫ t in (0 : ℝ)..T, (G E t - G E_approx t) * (E t - E_approx t))
    (hstat : ∀ t ∈ Set.Icc 0 T, G E t = 0) :
    intervalL2Norm T (fun t ↦ E t - E_approx t) ≤ intervalL2Norm T (G E_approx) / γ_sc := by
  have hcongr : ∫ t in (0 : ℝ)..T, (G E t - G E_approx t) * (E t - E_approx t) =
      ∫ t in (0 : ℝ)..T, (-G E_approx t) * (E t - E_approx t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hT] at ht; rw [hstat t ht]; ring
  have hcs := (le_abs_self _).trans (abs_integral_mul_le_intervalL2Norm
    (a := fun t ↦ -G E_approx t) (b := fun t ↦ E t - E_approx t) hT hGa.neg hdE)
  rw [hcongr] at hmono; rw [show intervalL2Norm T (fun t ↦ -G E_approx t) =
      intervalL2Norm T (G E_approx) by simp [intervalL2Norm_def]] at hcs
  exact le_of_gamma_mul_sq_le_mul hγ_sc (intervalL2Norm_nonneg T _) (intervalL2Norm_nonneg T _)
    (hmono.trans (hcs.trans_eq (mul_comm _ _)))

/-! ### 5. Tikhonov Instantiations on $V_1(E^*)$ and ACGA Stopping Guarantee -/

namespace TimePartition

/-- Cellwise tolerance stopping bound for ACGA: if $R_\tau \in V_\tau^E$ satisfies
`FiniteElement.IsWithinTolerance Finset.univ (Q.cellResidualMag R_τ) tol` ($\mathrm{tol} \ge 0$),
then $\|R_\tau\|_{L^2(0, T)} \le \sqrt{T}\,\mathrm{tol}$. -/
theorem intervalL2Norm_le_sqrt_mul_of_isWithinTolerance {T : ℝ} (Q : TimePartition T)
    {R_τ : ℝ → ℝ} (hR : R_τ ∈ Q.piecewiseConstSpace) {tol : ℝ} (htol : 0 ≤ tol)
    (hw : FiniteElement.IsWithinTolerance Finset.univ (Q.cellResidualMag R_τ) tol) :
    intervalL2Norm T R_τ ≤ Real.sqrt T * tol := by
  have hR_pc := Q.mem_piecewiseConstSpace_iff.1 hR; rw [FiniteElement.isWithinTolerance_iff] at hw
  have hsum : ∑ k : Fin Q.N, Q.step k * Q.cellValue R_τ k ^ 2 ≤ T * tol ^ 2 :=
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (sq_abs (Q.cellValue R_τ k) ▸ pow_le_pow_left₀ (abs_nonneg _)
        (Q.cellResidualMag_apply R_τ k ▸
          (FiniteElement.le_maxIndicator (Finset.mem_univ k)).trans hw) 2)
      (Q.step_pos k).le).trans_eq (by rw [← Finset.sum_mul, Q.sum_step])
  rw [intervalL2Norm_def, Q.integral_sq_of_isPiecewiseConstOn hR_pc]
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul Q.pos_horizon.le, Real.sqrt_sq htol])

/-- Whenever $R_\tau \in V_\tau^E$ satisfies `IsWithinTolerance` with $\sqrt{T}\,\mathrm{tol} \le
\gamma \theta$ ($\gamma > 0$, $\mathrm{tol} \ge 0$), `ACGAStoppingCriterion` holds. -/
theorem acgaStoppingCriterion_of_isWithinTolerance {T γ θ ε_grad tol : ℝ} (Q : TimePartition T)
    (hγ : 0 < γ) (htol : 0 ≤ tol) (hθ : Real.sqrt T * tol ≤ γ * θ) {R_τ : ℝ → ℝ}
    (hR : R_τ ∈ Q.piecewiseConstSpace)
    (hw : FiniteElement.IsWithinTolerance Finset.univ (Q.cellResidualMag R_τ) tol)
    (G_curr G_prev : ℝ → ℝ) : ACGAStoppingCriterion T γ θ ε_grad R_τ G_curr G_prev := by
  rw [acgaStoppingCriterion_iff]; left; rw [div_le_iff₀ hγ, mul_comm θ γ]
  exact (Q.intervalL2Norm_le_sqrt_mul_of_isWithinTolerance hR htol hw).trans hθ

end TimePartition

section TikhonovInstantiations

variable (P : HIVRates) [IsPhysiologicalRates P] {T : ℝ} {d g₁ g₂ z₁ z₂ E₀ EStar : ℝ → ℝ}
  (hd : IsAdmissibleDeathRate T d) (hg₁ : IsAdmissibleObservation T g₁)
  (hg₂ : IsAdmissibleObservation T g₂) (hz₁ : ContinuousOn z₁ (Set.Icc 0 T))
  (hz₂ : ContinuousOn z₂ (Set.Icc 0 T)) {u₀ : StateVec} (hu₀ : IsAdmissibleInitState u₀)
  (hEStar : ∀ t ∈ Set.Icc 0 T, EStar t ∈ Set.Icc (1 : ℝ) 10)
include hd hg₁ hg₂ hz₁ hz₂ hu₀ hEStar

private lemma memLp_tikhonovGradient_of_supNeighborhood (hT : 0 ≤ T)
    (hE₀ : ContinuousOn E₀ (Set.Icc 0 T)) (γ : ℝ) {E : ℝ → ℝ}
    (hE : E ∈ supNeighborhood T 1 EStar) :
    MemLp (tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E) 2 (volume.restrict (Set.Ioc 0 T)) :=
  memLp_two_of_continuousOn (continuousOn_tikhonovGradient P hT hd hg₁ hg₂ hz₁ hz₂ hE₀ hu₀ γ
    (mem_supNeighborhood_iff.1 hE).1
    fun _ ht ↦ (mem_Ioo_zero_eleven_of_mem_supNeighborhood_one hEStar hE ht).1.le)

/-- Line-segment Taylor remainder inequality for `tikhonovFunctional` on `supNeighborhood T 1 EStar`
(`\label{theorem2_a}` with $D = |\gamma| + N_2$). -/
theorem abs_tikhonovFunctional_sub_linearization_le (hT : 0 ≤ T)
    (hE₀ : ContinuousOn E₀ (Set.Icc 0 T)) (γ : ℝ) {E₁ E₂ : ℝ → ℝ}
    (hE₁ : E₁ ∈ supNeighborhood T 1 EStar) (hE₂ : E₂ ∈ supNeighborhood T 1 EStar) :
    |tikhonovFunctional P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E₁ -
        tikhonovFunctional P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E₂ -
        ∫ t in (0 : ℝ)..T, tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E₂ t * (E₁ t - E₂ t)| ≤
      (tikhonovGradLipConst P d g₁ g₂ z₁ z₂ u₀ T γ / 2) *
        intervalL2Norm T (fun t ↦ E₁ t - E₂ t) ^ 2 := by
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (fun t ↦ E₂ t + s * (E₁ t - E₂ t)) ∈ supNeighborhood T 1 EStar := fun s hs ↦ by
    rw [show (fun t ↦ E₂ t + s * (E₁ t - E₂ t)) = (1 - s) • E₂ + s • E₁ from
      funext fun _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
    exact convex_supNeighborhood T 1 EStar hE₂ hE₁ (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  have hE₁_c := (mem_supNeighborhood_iff.1 hE₁).1; have hE₂_c := (mem_supNeighborhood_iff.1 hE₂).1
  refine abs_functional_sub_linearization_le hT
    (tikhonovGradLipConst_pos P d g₁ g₂ z₁ z₂ u₀ T γ).le
    (memLp_two_of_continuousOn (hE₁_c.sub hE₂_c))
    (fun s hs ↦ memLp_tikhonovGradient_of_supNeighborhood P hd hg₁ hg₂ hz₁ hz₂ hu₀ hEStar hT hE₀ γ
      (hseg s hs)) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ ↦ ?_)
  · have hd0 := hasDerivAt_tikhonovFunctional (EBar := fun t ↦ E₁ t - E₂ t)
      P hT hd hg₁ hg₂ hz₁ hz₂ hE₀ hu₀ γ (mem_supNeighborhood_iff.1 (hseg s hs)).1
      (fun _ ht ↦ Set.Ioo_subset_Ioc_self
        (mem_Ioo_zero_eleven_of_mem_supNeighborhood_one hEStar (hseg s hs) ht)) (hE₁_c.sub hE₂_c)
    let g : ℝ → ℝ := fun r ↦ r - s; rw [show (0 : ℝ) = g s from (sub_self s).symm] at hd0
    simpa only [Function.comp_def, g, sub_self, mul_one,
      show (fun r : ℝ ↦ tikhonovFunctional P d g₁ g₂ z₁ z₂ E₀ u₀ T γ
        (fun t ↦ (E₂ t + s * (E₁ t - E₂ t)) + (r - s) * (E₁ t - E₂ t))) =
      fun r : ℝ ↦ tikhonovFunctional P d g₁ g₂ z₁ z₂ E₀ u₀ T γ
        (fun t ↦ E₂ t + r * (E₁ t - E₂ t)) from funext fun _ ↦
          congrArg _ (funext fun _ ↦ by ring)] using
      HasDerivAt.comp s hd0 ((hasDerivAt_id' s).sub_const s)
  · rw [intervalL2Norm_def, intervalL2Norm_def]
    refine (l2_norm_tikhonovGradient_sub_le (E₀ := E₀) P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ γ hEStar
      (hseg s₁ hs₁) (hseg s₂ hs₂)).trans_eq ?_
    rw [show (fun t ↦ (E₂ t + s₁ * (E₁ t - E₂ t) - (E₂ t + s₂ * (E₁ t - E₂ t))) ^ 2) =
        fun t ↦ (s₁ - s₂) ^ 2 * (E₁ t - E₂ t) ^ 2 from funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]; ring

/-- Functional a posteriori estimate on `tikhonovFunctional` over `supNeighborhood T 1 EStar`. -/
theorem abs_tikhonovFunctional_sub_le_wirtinger (Q : TimePartition T)
    (hE₀ : ContinuousOn E₀ (Set.Icc 0 T)) (γ : ℝ) {E E_approx : ℝ → ℝ}
    (hE : E ∈ supNeighborhood T 1 EStar) (hE_approx : E_approx ∈ supNeighborhood T 1 EStar)
    (hE_c1 : ContDiffOn ℝ 1 E (Set.Icc 0 T)) (horth : ∀ v_τ ∈ Q.piecewiseConstSpace,
      ∫ t in (0 : ℝ)..T, tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E_approx t * v_τ t = 0) :
    |tikhonovFunctional P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E -
        tikhonovFunctional P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E_approx| ≤
      (1 / Real.pi) * intervalL2Norm T (tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E_approx) *
          intervalL2Norm T (fun t ↦ Q.meshStepFun t * deriv E t) +
        |∫ t in (0 : ℝ)..T, tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E_approx t *
          (Q.cellAverageInterp E_approx t - E_approx t)| +
        (tikhonovGradLipConst P d g₁ g₂ z₁ z₂ u₀ T γ / 2) *
          intervalL2Norm T (fun t ↦ E t - E_approx t) ^ 2 := by
  have hT := Q.pos_horizon.le
  have hb := abs_sub_le_of_linearization_and_galerkin Q
    (memLp_tikhonovGradient_of_supNeighborhood P hd hg₁ hg₂ hz₁ hz₂ hu₀ hEStar hT hE₀ γ hE_approx)
    (memLp_two_of_continuousOn (mem_supNeighborhood_iff.1 hE).1)
    (memLp_two_of_continuousOn (mem_supNeighborhood_iff.1 hE_approx).1) horth
    (abs_tikhonovFunctional_sub_linearization_le P hd hg₁ hg₂ hz₁ hz₂ hu₀ hEStar hT hE₀ γ hE
      hE_approx)
  have hw := Q.sqrt_integral_sub_cellAverageInterp_sq_le_wirtinger_of_contDiffOn hE_c1
  rw [← intervalL2Norm_def, ← intervalL2Norm_def] at hw
  linarith [mul_le_mul_of_nonneg_left hw
    (intervalL2Norm_nonneg T (tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E_approx))]

/-- Minimizer $L^2$ error bound on `tikhonovGradient` over `supNeighborhood T 1 EStar` whenever
`misfitGradLipConst P d g₁ g₂ z₁ z₂ u₀ T < γ`. -/
theorem l2_error_tikhonovMinimizer_le_wirtinger (Q : TimePartition T) {γ : ℝ}
    (hγ : misfitGradLipConst P d g₁ g₂ z₁ z₂ u₀ T < γ) {E E_approx : ℝ → ℝ}
    (hE : E ∈ supNeighborhood T 1 EStar) (hE_approx : E_approx ∈ supNeighborhood T 1 EStar)
    (hE_c1 : ContDiffOn ℝ 1 E (Set.Icc 0 T))
    (hstat : ∀ t ∈ Set.Icc 0 T, tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E t = 0)
    (horth : ∀ v_τ ∈ Q.piecewiseConstSpace,
      ∫ t in (0 : ℝ)..T, tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E_approx t * v_τ t = 0) :
    let D := tikhonovGradLipConst P d g₁ g₂ z₁ z₂ u₀ T γ
    let γ_sc := γ - misfitGradLipConst P d g₁ g₂ z₁ z₂ u₀ T
    intervalL2Norm T (fun t ↦ E t - E_approx t) ≤
      (D / (γ_sc * Real.pi)) * intervalL2Norm T (fun t ↦ Q.meshStepFun t * deriv E t) +
        (D / γ_sc) * intervalL2Norm T (fun t ↦ E_approx t - Q.cellAverageInterp E_approx t) := by
  intro D γ_sc; have hT := Q.pos_horizon.le; have hγ_sc : 0 < γ_sc := sub_pos.2 hγ
  have hD_pos : 0 < D := tikhonovGradLipConst_pos P d g₁ g₂ z₁ z₂ u₀ T γ
  have hE_c := (mem_supNeighborhood_iff.1 hE).1
  have hEa_c := (mem_supNeighborhood_iff.1 hE_approx).1
  have hgDiff_c : ContinuousOn (fun t ↦ tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E t -
      tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E_approx t) (Set.Icc 0 T) :=
    (((continuousOn_const (c := γ)).mul (hE_c.sub hEa_c)).add
      ((continuousOn_misfitGradient P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hE_c
          fun _ hs ↦ (mem_Ioo_zero_eleven_of_mem_supNeighborhood_one hEStar hE hs).1.le).sub
        (continuousOn_misfitGradient P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hEa_c
          fun _ hs ↦ (mem_Ioo_zero_eleven_of_mem_supNeighborhood_one hEStar hE_approx hs).1.le)))
      |>.congr fun _ _ ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, tikhonovGradient_apply]; ring
  have hmono := strong_monotonicity_tikhonovGradient_sub (E₀ := E₀) P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ γ
    hEStar hE hE_approx; rw [← sq_intervalL2Norm hT] at hmono
  have hlip := l2_norm_tikhonovGradient_sub_le (E₀ := E₀) P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ γ hEStar
    hE hE_approx; rw [← intervalL2Norm_def, ← intervalL2Norm_def] at hlip
  have hb := l2_error_minimizer_le_interp_add_defect Q hγ_sc hD_pos.le
    (memLp_two_of_continuousOn hE_c) (memLp_two_of_continuousOn hEa_c)
    (memLp_two_of_continuousOn hgDiff_c) hmono hstat horth hlip
  have hw := Q.sqrt_integral_sub_cellAverageInterp_sq_le_wirtinger_of_contDiffOn hE_c1
  rw [← intervalL2Norm_def, ← intervalL2Norm_def] at hw
  have hpi : (D / γ_sc) * ((1 / Real.pi) *
      intervalL2Norm T (fun t ↦ Q.meshStepFun t * deriv E t)) =
      (D / (γ_sc * Real.pi)) * intervalL2Norm T (fun t ↦ Q.meshStepFun t * deriv E t) := by
    field_simp [hγ_sc.ne', Real.pi_pos.ne']
  linarith [mul_le_mul_of_nonneg_left hw (div_nonneg hD_pos.le hγ_sc.le)]

/-- Residual $L^2$ error bound on `tikhonovGradient` over `supNeighborhood T 1 EStar` whenever
`misfitGradLipConst P d g₁ g₂ z₁ z₂ u₀ T < γ`. -/
theorem l2_error_le_tikhonovGradient_div (hT : 0 ≤ T) (hE₀ : ContinuousOn E₀ (Set.Icc 0 T))
    {γ : ℝ} (hγ : misfitGradLipConst P d g₁ g₂ z₁ z₂ u₀ T < γ) {E E_approx : ℝ → ℝ}
    (hE : E ∈ supNeighborhood T 1 EStar) (hE_approx : E_approx ∈ supNeighborhood T 1 EStar)
    (hstat : ∀ t ∈ Set.Icc 0 T, tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E t = 0) :
    intervalL2Norm T (fun t ↦ E t - E_approx t) ≤
      intervalL2Norm T (tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E_approx) /
        (γ - misfitGradLipConst P d g₁ g₂ z₁ z₂ u₀ T) := by
  have hmono := strong_monotonicity_tikhonovGradient_sub (E₀ := E₀) P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ γ
    hEStar hE hE_approx; rw [← sq_intervalL2Norm hT] at hmono
  exact l2_error_le_gradient_div hT (sub_pos.2 hγ)
    (memLp_two_of_continuousOn ((mem_supNeighborhood_iff.1 hE).1.sub
      (mem_supNeighborhood_iff.1 hE_approx).1))
    (memLp_tikhonovGradient_of_supNeighborhood P hd hg₁ hg₂ hz₁ hz₂ hu₀ hEStar hT hE₀ γ hE_approx)
    hmono hstat

/-- Repaired residual a posteriori error estimate decomposing `tikhonovGradient` into
`discreteControlResidual` plus the discrete
state-adjoint consistency error on `u_τ` and `lam_τ`. -/
theorem l2_error_le_discreteControlResidual_add_consistency (hT : 0 ≤ T)
    (hE₀ : ContinuousOn E₀ (Set.Icc 0 T)) {γ : ℝ}
    (hγ : misfitGradLipConst P d g₁ g₂ z₁ z₂ u₀ T < γ) {E E_approx : ℝ → ℝ}
    (hE : E ∈ supNeighborhood T 1 EStar) (hE_approx : E_approx ∈ supNeighborhood T 1 EStar)
    (hstat : ∀ t ∈ Set.Icc 0 T, tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E t = 0)
    {lam_τ u_τ : ℝ → StateVec}
    (hlam_u : MemLp (fun t ↦ lam_τ t 1 * u_τ t 1) 2 (volume.restrict (Set.Ioc 0 T))) :
    let u := forwardTrajectory P d E_approx u₀ T
    let lam := adjointTrajectory P d E_approx g₁ g₂ z₁ z₂ u T
    let γ_sc := γ - misfitGradLipConst P d g₁ g₂ z₁ z₂ u₀ T
    intervalL2Norm T (fun t ↦ E t - E_approx t) ≤
      (intervalL2Norm T (discreteControlResidual d E₀ γ lam_τ u_τ E_approx) +
        intervalL2Norm T (fun t ↦ d t * (lam t 1 * u t 1 - lam_τ t 1 * u_τ t 1))) / γ_sc := by
  intro u lam γ_sc
  have hbase := l2_error_le_tikhonovGradient_div P hd hg₁ hg₂ hz₁ hz₂ hu₀ hEStar hT hE₀ hγ hE
    hE_approx hstat
  have hd_top : MemLp d ⊤ (volume.restrict (Set.Ioc 0 T)) :=
    memLp_top_of_bound ((hd.1.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (supNormIcc T d) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        simpa [Real.norm_eq_abs] using abs_le_supNormIcc hd.1 (Set.Ioc_subset_Icc_self ht))
  have hd_disc : MemLp (fun t ↦ d t * lam_τ t 1 * u_τ t 1) 2 (volume.restrict (Set.Ioc 0 T)) :=
    (hlam_u.mul hd_top).ae_eq (Filter.Eventually.of_forall fun _ ↦ by simp [Pi.mul_apply]; ring)
  have hEa_c := (mem_supNeighborhood_iff.1 hE_approx).1
  have hR_mem : MemLp (discreteControlResidual d E₀ γ lam_τ u_τ E_approx) 2
      (volume.restrict (Set.Ioc 0 T)) := by
    rw [discreteControlResidual_def]
    exact (memLp_two_of_continuousOn (continuousOn_const.mul (hEa_c.sub hE₀))).add hd_disc
  have hcons_mem : MemLp (fun t ↦ d t * (lam t 1 * u t 1 - lam_τ t 1 * u_τ t 1)) 2
      (volume.restrict (Set.Ioc 0 T)) :=
    ((memLp_two_of_continuousOn (continuousOn_misfitGradient P hT hd hg₁ hg₂ hz₁ hz₂ hu₀ hEa_c
      fun _ ht ↦ (mem_Ioo_zero_eleven_of_mem_supNeighborhood_one hEStar hE_approx ht).1.le)).sub
      hd_disc).ae_eq (Filter.Eventually.of_forall fun _ ↦ by
        simp only [Pi.sub_apply, misfitGradient_apply]; dsimp only [u, lam]; ring)
  have hsplit : tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E_approx = fun t ↦
      discreteControlResidual d E₀ γ lam_τ u_τ E_approx t +
        d t * (lam t 1 * u t 1 - lam_τ t 1 * u_τ t 1) := by
    ext t; simp only [tikhonovGradient_eq, discreteControlResidual_apply]; dsimp only [u, lam]; ring
  have htri := intervalL2Norm_add_le_of_memLp hT hR_mem hcons_mem
  rw [← hsplit] at htri; exact hbase.trans (div_le_div_of_nonneg_right htri (sub_pos.2 hγ).le)

/-- End-to-end ACGA tolerance guarantee (Section 7, line 1652): when `discreteControlResidual`
belongs to `Q.piecewiseConstSpace` and satisfies `IsWithinTolerance` at level `tol`, and
$\sqrt{T}\,\mathrm{tol}$ plus the state-adjoint consistency $L^2$ error is at most
$(\gamma - N_2)\theta$, we obtain $\|E - E_{\mathrm{approx}}\|_{L^2(0, T)} \le \theta$. -/
theorem l2_error_le_of_isWithinTolerance_discreteControlResidual
    (Q : TimePartition T) (hE₀ : ContinuousOn E₀ (Set.Icc 0 T)) {γ : ℝ}
    (hγ : misfitGradLipConst P d g₁ g₂ z₁ z₂ u₀ T < γ) {E E_approx : ℝ → ℝ}
    (hE : E ∈ supNeighborhood T 1 EStar) (hE_approx : E_approx ∈ supNeighborhood T 1 EStar)
    (hstat : ∀ t ∈ Set.Icc 0 T, tikhonovGradient P d g₁ g₂ z₁ z₂ E₀ u₀ T γ E t = 0)
    {lam_τ u_τ : ℝ → StateVec} (hlam_τ : Q.IsPiecewiseConstOn (fun t ↦ lam_τ t 1))
    (hu_τ : Q.IsPiecewiseConstOn (fun t ↦ u_τ t 1))
    (hR_pc : discreteControlResidual d E₀ γ lam_τ u_τ E_approx ∈ Q.piecewiseConstSpace)
    {tol θ : ℝ} (htol : 0 ≤ tol)
    (hw : FiniteElement.IsWithinTolerance Finset.univ
      (Q.cellResidualMag (discreteControlResidual d E₀ γ lam_τ u_τ E_approx)) tol)
    (hθ : Real.sqrt T * tol + intervalL2Norm T (fun t ↦ d t *
        (adjointTrajectory P d E_approx g₁ g₂ z₁ z₂ (forwardTrajectory P d E_approx u₀ T) T t 1 *
          forwardTrajectory P d E_approx u₀ T t 1 - lam_τ t 1 * u_τ t 1)) ≤
      (γ - misfitGradLipConst P d g₁ g₂ z₁ z₂ u₀ T) * θ) :
    intervalL2Norm T (fun t ↦ E t - E_approx t) ≤ θ := by
  have hγ_sc : 0 < γ - misfitGradLipConst P d g₁ g₂ z₁ z₂ u₀ T := sub_pos.2 hγ
  have hres := l2_error_le_discreteControlResidual_add_consistency P hd hg₁ hg₂ hz₁ hz₂ hu₀ hEStar
    Q.pos_horizon.le hE₀ hγ hE hE_approx hstat ((hlam_τ.mul hu_τ).memLp 2)
  dsimp only at hres
  have htol_l2 := Q.intervalL2Norm_le_sqrt_mul_of_isWithinTolerance hR_pc htol hw
  refine hres.trans ((div_le_iff₀ hγ_sc).2 ?_)
  rw [mul_comm θ]; exact (add_le_add_left htol_l2 _).trans hθ

end TikhonovInstantiations

end Papers.arxiv_2508_13123
