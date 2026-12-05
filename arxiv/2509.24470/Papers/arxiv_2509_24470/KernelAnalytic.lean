module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Duc Trong, Bui Thanh Duy, Nguyen Dang
   Minh, "A Source Identification Problem for the Bi-Parabolic Equation Containing a
   Poly-harmonic Operator", arXiv:2509.24470 (arXiv:2509.24470v1),
   https://arxiv.org/abs/2509.24470, DOI: https://doi.org/10.1016/j.bulsci.2025.103736.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Analyticity and Moment Injectivity of the Bi-Parabolic Laplace Kernel

This module formalizes the time-domain support set, `L¹(0, T)` distance, real and complex
bi-parabolic Laplace kernels `H_ψ(ν)` and `H_ψ(z)`, entire analyticity, Taylor series expansion,
moment injectivity via Weierstrass polynomial density, and countability of real zeros under
standard Lean axioms for `arXiv:2509.24470v1`.

## Main declarations

- **Time-domain support and `L¹(0, T)` distance**:
  `supportTimeSet`, `l1DistOnIoo`, `measure_supportTimeSet_pos_iff_not_ae_eq_zero`,
  `ofReal_l1DistOnIoo_eq_eLpNorm`, `l1DistOnIoo_eq_toReal_eLpNorm`.
- **Bi-parabolic Laplace kernel**:
  `biParabolicKernel`, `biParabolicKernelComplex`, `IntegrableOn.mul_sub_of_Ioo`,
  `integrableOn_biParabolicKernel_integrand`.
- **Entire analyticity, power series, moment injectivity, and countable zero set**:
  `hasFPowerSeriesOnBall_biParabolicKernelComplex`, `analyticOnNhd_biParabolicKernel`,
  `continuous_biParabolicKernel`, `hasSum_biParabolicKernel`,
  `measure_supportTimeSet_eq_zero_of_forall_biParabolicKernel_eq_zero`,
  `exists_biParabolicKernel_ne_zero_of_measure_pos`, `countable_biParabolicKernel_zero_set`.

## Source correspondence

Formalizes kernel-analytic definitions and moment-injectivity lemmas from `arXiv:2509.24470v1`
(`DDT-source_bulletin-Duy-04-09-20h30.tex`):
- Kernel definition `\label{H-function}` (Section 1, lines 108–114).
- Time-domain support `N_ψ` and moment injectivity / countable zero set (Section 2, lines 217–279).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_24470

open MeasureTheory Set Filter
open scoped Topology ENNReal

section SupportAndL1

/-- The open time-domain support `{s ∈ (0, T) | ψ s ≠ 0}` of a function `ψ : ℝ → ℝ` on `(0, T)`.
-/
def supportTimeSet (T : ℝ) (ψ : ℝ → ℝ) : Set ℝ :=
  {s ∈ Set.Ioo 0 T | ψ s ≠ 0}

/-- Definitional unfolding of `supportTimeSet`. -/
theorem supportTimeSet_def (T : ℝ) (ψ : ℝ → ℝ) :
    supportTimeSet T ψ = {s ∈ Set.Ioo 0 T | ψ s ≠ 0} := by
  rfl

/-- Membership characterization for `supportTimeSet`. -/
@[simp, grind =]
theorem mem_supportTimeSet_iff (T : ℝ) (ψ : ℝ → ℝ) (s : ℝ) :
    s ∈ supportTimeSet T ψ ↔ 0 < s ∧ s < T ∧ ψ s ≠ 0 := by
  simp [supportTimeSet, and_assoc]

/-- The open time-domain support `supportTimeSet T ψ` has positive Lebesgue measure if
and only if `ψ` is not almost everywhere zero on `(0, T)`. -/
theorem measure_supportTimeSet_pos_iff_not_ae_eq_zero (T : ℝ) (ψ : ℝ → ℝ) :
    0 < volume (supportTimeSet T ψ) ↔ ¬ (ψ =ᵐ[volume.restrict (Set.Ioo 0 T)] 0) := by
  have hset : supportTimeSet T ψ = {s | ψ s ≠ 0} ∩ Set.Ioo 0 T := by
    ext s
    simp [supportTimeSet, and_comm]
  rw [hset, ← Measure.restrict_apply' measurableSet_Ioo, pos_iff_ne_zero, ne_eq]
  simp only [Filter.EventuallyEq, ae_iff, Pi.zero_apply]

/-- The $L^1(0, T)$ distance `∫ s in Set.Ioo 0 T, |ψ s - ϑ s|` between two functions
`ψ, ϑ : ℝ → ℝ`. -/
def l1DistOnIoo (T : ℝ) (ψ ϑ : ℝ → ℝ) : ℝ :=
  ∫ s in Set.Ioo 0 T, |ψ s - ϑ s|

/-- Definitional unfolding of `l1DistOnIoo`. -/
theorem l1DistOnIoo_def (T : ℝ) (ψ ϑ : ℝ → ℝ) :
    l1DistOnIoo T ψ ϑ = ∫ s in Set.Ioo 0 T, |ψ s - ϑ s| := by
  rfl

/-- Reflexivity of `l1DistOnIoo`. -/
@[simp]
theorem l1DistOnIoo_self (T : ℝ) (ψ : ℝ → ℝ) :
    l1DistOnIoo T ψ ψ = 0 := by
  simp [l1DistOnIoo]

/-- Symmetry of `l1DistOnIoo`. -/
theorem l1DistOnIoo_comm (T : ℝ) (ψ ϑ : ℝ → ℝ) :
    l1DistOnIoo T ψ ϑ = l1DistOnIoo T ϑ ψ := by
  simp only [l1DistOnIoo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [abs_sub_comm]

/-- Nonnegativity of `l1DistOnIoo`. -/
theorem l1DistOnIoo_nonneg (T : ℝ) (ψ ϑ : ℝ → ℝ) :
    0 ≤ l1DistOnIoo T ψ ϑ :=
  setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _

/-- Triangle inequality for `l1DistOnIoo` when `ψ - ϑ` and `ϑ - χ` are integrable on
`(0, T)`. -/
theorem l1DistOnIoo_triangle_of_sub {T : ℝ} {ψ ϑ χ : ℝ → ℝ}
    (hψϑ : IntegrableOn (ψ - ϑ) (Set.Ioo 0 T) volume)
    (hϑχ : IntegrableOn (ϑ - χ) (Set.Ioo 0 T) volume) :
    l1DistOnIoo T ψ χ ≤ l1DistOnIoo T ψ ϑ + l1DistOnIoo T ϑ χ := by
  simp only [l1DistOnIoo]
  have h1 : IntegrableOn (fun s ↦ |ψ s - ϑ s|) (Set.Ioo 0 T) volume := hψϑ.norm
  have h2 : IntegrableOn (fun s ↦ |ϑ s - χ s|) (Set.Ioo 0 T) volume := hϑχ.norm
  have h12 : IntegrableOn (fun s ↦ |ψ s - χ s|) (Set.Ioo 0 T) volume :=
    Integrable.congr ((hψϑ.add hϑχ).norm)
      (Filter.Eventually.of_forall fun s ↦ by simp [sub_add_sub_cancel])
  calc
    ∫ s in Set.Ioo 0 T, |ψ s - χ s|
        ≤ ∫ s in Set.Ioo 0 T, (|ψ s - ϑ s| + |ϑ s - χ s|) := by
          refine setIntegral_mono_on h12 (h1.add h2) measurableSet_Ioo fun s _ ↦ ?_
          exact abs_sub_le (ψ s) (ϑ s) (χ s)
    _ = (∫ s in Set.Ioo 0 T, |ψ s - ϑ s|) + ∫ s in Set.Ioo 0 T, |ϑ s - χ s| :=
          integral_add h1 h2

/-- Triangle inequality for `l1DistOnIoo` for functions integrable on `(0, T)`. -/
theorem l1DistOnIoo_triangle {T : ℝ} {ψ ϑ χ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hϑ : IntegrableOn ϑ (Set.Ioo 0 T) volume)
    (hχ : IntegrableOn χ (Set.Ioo 0 T) volume) :
    l1DistOnIoo T ψ χ ≤ l1DistOnIoo T ψ ϑ + l1DistOnIoo T ϑ χ :=
  l1DistOnIoo_triangle_of_sub (hψ.sub hϑ) (hϑ.sub hχ)

/-- Bridge between `l1DistOnIoo` and `eLpNorm` of order `1` on `(0, T)` when
`ψ - ϑ` is integrable on `(0, T)`. -/
theorem ofReal_l1DistOnIoo_eq_eLpNorm {T : ℝ} {ψ ϑ : ℝ → ℝ}
    (h : IntegrableOn (ψ - ϑ) (Set.Ioo 0 T) volume) :
    ENNReal.ofReal (l1DistOnIoo T ψ ϑ) = eLpNorm (ψ - ϑ) 1 (volume.restrict (Set.Ioo 0 T)) := by
  rw [l1DistOnIoo]
  have hnorm : ∫ s in Set.Ioo 0 T, |ψ s - ϑ s| =
      ∫ s in Set.Ioo 0 T, ‖(ψ - ϑ) s‖ := rfl
  rw [hnorm, ofReal_integral_norm_eq_lintegral_eNorm h,
    eLpNorm_one_eq_lintegral_eNorm h.aestronglyMeasurable]

/-- Real-valued bridge expressing `l1DistOnIoo` as `.toReal` of `eLpNorm` of order
`1` on `(0, T)` when `ψ - ϑ` is integrable on `(0, T)`. -/
theorem l1DistOnIoo_eq_toReal_eLpNorm {T : ℝ} {ψ ϑ : ℝ → ℝ}
    (h : IntegrableOn (ψ - ϑ) (Set.Ioo 0 T) volume) :
    l1DistOnIoo T ψ ϑ = (eLpNorm (ψ - ϑ) 1 (volume.restrict (Set.Ioo 0 T))).toReal := by
  rw [← ofReal_l1DistOnIoo_eq_eLpNorm h, ENNReal.toReal_ofReal (l1DistOnIoo_nonneg T ψ ϑ)]

end SupportAndL1

section KernelDef

/-- The real bi-parabolic Laplace kernel
$H_\psi(\nu) = \int_0^T e^{-(T - s)\nu}(T - s)\psi(s)\,ds$. -/
def biParabolicKernel (T : ℝ) (ψ : ℝ → ℝ) (ν : ℝ) : ℝ :=
  ∫ s in Set.Ioo 0 T, Real.exp (-(T - s) * ν) * (T - s) * ψ s

/-- Definitional unfolding of `biParabolicKernel`. -/
theorem biParabolicKernel_def (T : ℝ) (ψ : ℝ → ℝ) (ν : ℝ) :
    biParabolicKernel T ψ ν =
      ∫ s in Set.Ioo 0 T, Real.exp (-(T - s) * ν) * (T - s) * ψ s := by
  rfl

/-- For `0 ≤ T`, `biParabolicKernel T ψ ν` equals the interval integral on `0..T`. -/
theorem biParabolicKernel_eq_intervalIntegral {T : ℝ} (hT : 0 ≤ T) (ψ : ℝ → ℝ) (ν : ℝ) :
    biParabolicKernel T ψ ν =
      ∫ s in (0 : ℝ)..T, Real.exp (-(T - s) * ν) * (T - s) * ψ s := by
  rw [biParabolicKernel, intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]

/-- Complexification of the bi-parabolic Laplace kernel
$H_\psi(z) = \int_0^T e^{-(T - s)z}(T - s)\psi(s)\,ds$ for $z \in \mathbb{C}$. -/
def biParabolicKernelComplex (T : ℝ) (ψ : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ s in Set.Ioo 0 T, Complex.exp (-((T - s : ℝ) : ℂ) * z) * ((T - s) * ψ s : ℝ)

/-- Definitional unfolding of `biParabolicKernelComplex`. -/
theorem biParabolicKernelComplex_def (T : ℝ) (ψ : ℝ → ℝ) (z : ℂ) :
    biParabolicKernelComplex T ψ z =
      ∫ s in Set.Ioo 0 T, Complex.exp (-((T - s : ℝ) : ℂ) * z) * ((T - s) * ψ s : ℝ) := by
  rfl

/-- Evaluating `biParabolicKernelComplex` at a real argument `(ν : ℂ)` recovers
`(biParabolicKernel T ψ ν : ℂ)`. -/
@[simp]
theorem biParabolicKernelComplex_ofReal (T : ℝ) (ψ : ℝ → ℝ) (ν : ℝ) :
    biParabolicKernelComplex T ψ (ν : ℂ) = (biParabolicKernel T ψ ν : ℂ) := by
  rw [biParabolicKernelComplex, biParabolicKernel]
  refine (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_).trans (integral_ofReal (𝕜 := ℂ))
  have hexp : Complex.exp (-((T - s : ℝ) : ℂ) * (ν : ℂ)) = (Real.exp (-(T - s) * ν) : ℂ) := by
    rw [show -((T - s : ℝ) : ℂ) * (ν : ℂ) = (((-(T - s) * ν : ℝ) : ℂ)) by push_cast; ring,
      ← Complex.ofReal_exp]
  have hmul : Real.exp (-(T - s) * ν) * ((T - s) * ψ s) =
      Real.exp (-(T - s) * ν) * (T - s) * ψ s := by ring
  rw [hexp, ← Complex.ofReal_mul, hmul]
  rfl

/-- The bi-parabolic kernel of the zero function vanishes identically. -/
@[simp]
theorem biParabolicKernel_zero_fun (T ν : ℝ) :
    biParabolicKernel T 0 ν = 0 := by
  simp [biParabolicKernel]

/-- Scalar homogeneity of `biParabolicKernel`. -/
theorem biParabolicKernel_smul (T c : ℝ) (ψ : ℝ → ℝ) (ν : ℝ) :
    biParabolicKernel T (c • ψ) ν = c * biParabolicKernel T ψ ν := by
  simp only [biParabolicKernel, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  ring

/-- If `ψ` is integrable on `(0, T)`, then `s ↦ (T - s) * ψ s` is integrable on `(0, T)`. -/
theorem IntegrableOn.mul_sub_of_Ioo {T : ℝ} {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume) :
    IntegrableOn (fun s ↦ (T - s) * ψ s) (Set.Ioo 0 T) volume := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Set.Ioo_eq_empty_of_le hT]
    exact integrableOn_empty
  · have hmeas : AEStronglyMeasurable (fun s ↦ (T - s) * ψ s) (volume.restrict (Set.Ioo 0 T)) :=
      ((continuous_const.sub continuous_id).aestronglyMeasurable).fun_mul hψ.aestronglyMeasurable
    refine (hψ.norm.const_mul T).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsub_nonneg : 0 ≤ T - s := sub_nonneg.mpr hs.2.le
    have hsub_le : T - s ≤ T := by linarith [hs.1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsub_nonneg]
    exact mul_le_mul_of_nonneg_right hsub_le (abs_nonneg (ψ s))

/-- For `0 < T` and `(T - s) * ψ s` integrable on `(0, T)`, the real kernel integrand
`s ↦ Real.exp (-(T - s) * ν) * (T - s) * ψ s` is integrable on `(0, T)` for every `ν : ℝ`. -/
theorem integrableOn_biParabolicKernel_integrand {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn (fun s ↦ (T - s) * ψ s) (Set.Ioo 0 T) volume) (ν : ℝ) :
    IntegrableOn (fun s ↦ Real.exp (-(T - s) * ν) * (T - s) * ψ s) (Set.Ioo 0 T) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le] at hψ ⊢
  have h1 : IntervalIntegrable (fun s ↦ Real.exp (-(T - s) * ν) * ((T - s) * ψ s)) volume 0 T :=
    hψ.continuousOn_mul (Continuous.continuousOn (by fun_prop))
  simpa only [mul_assoc] using h1

/-- For `0 < T` and `(T - s) * ψ s` integrable on `(0, T)`, the complex kernel integrand
`s ↦ Complex.exp (-((T - s : ℝ) : ℂ) * z) * ((T - s) * ψ s : ℝ)` is integrable on `(0, T)` for
every `z : ℂ`. -/
theorem integrableOn_biParabolicKernelComplex_integrand {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn (fun s ↦ (T - s) * ψ s) (Set.Ioo 0 T) volume) (z : ℂ) :
    IntegrableOn (fun s ↦ Complex.exp (-((T - s : ℝ) : ℂ) * z) * ((T - s) * ψ s : ℝ))
      (Set.Ioo 0 T) volume := by
  have hψC : IntervalIntegrable (fun s ↦ (((T - s) * ψ s : ℝ) : ℂ)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr (Complex.ofRealCLM.integrable_comp hψ)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
    (hψC.continuousOn_mul (Continuous.continuousOn (by fun_prop)))

/-- Additivity of `biParabolicKernel` in `ψ` for `0 < T` and functions integrable on
`(0, T)`. -/
theorem biParabolicKernel_add {T : ℝ} (hT : 0 < T) {ψ ϑ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hϑ : IntegrableOn ϑ (Set.Ioo 0 T) volume) (ν : ℝ) :
    biParabolicKernel T (ψ + ϑ) ν =
      biParabolicKernel T ψ ν + biParabolicKernel T ϑ ν := by
  have hiψ := integrableOn_biParabolicKernel_integrand hT (IntegrableOn.mul_sub_of_Ioo hψ) ν
  have hiϑ := integrableOn_biParabolicKernel_integrand hT (IntegrableOn.mul_sub_of_Ioo hϑ) ν
  rw [biParabolicKernel, biParabolicKernel, biParabolicKernel, ← integral_add hiψ hiϑ]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  simp only [Pi.add_apply]
  ring

/-- Linearity under subtraction of `biParabolicKernel` for `0 < T` and functions
integrable on `(0, T)`. -/
theorem biParabolicKernel_sub {T : ℝ} (hT : 0 < T) {ψ ϑ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hϑ : IntegrableOn ϑ (Set.Ioo 0 T) volume) (ν : ℝ) :
    biParabolicKernel T (ψ - ϑ) ν =
      biParabolicKernel T ψ ν - biParabolicKernel T ϑ ν := by
  have hiψ := integrableOn_biParabolicKernel_integrand hT (IntegrableOn.mul_sub_of_Ioo hψ) ν
  have hiϑ := integrableOn_biParabolicKernel_integrand hT (IntegrableOn.mul_sub_of_Ioo hϑ) ν
  rw [biParabolicKernel, biParabolicKernel, biParabolicKernel, ← integral_sub hiψ hiϑ]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  simp only [Pi.sub_apply]
  ring

end KernelDef

section AnalyticityAndMoments

private def biParabolicSeriesCoeffComplex (T : ℝ) (ψ : ℝ → ℝ) (n : ℕ) : ℂ :=
  ((-1 : ℂ) ^ n / (n.factorial : ℂ)) *
    ∫ s in Set.Ioo 0 T, ((T - s : ℝ) : ℂ) ^ n * ((T - s) * ψ s : ℝ)

private def biParabolicSeriesCoeffReal (T : ℝ) (ψ : ℝ → ℝ) (n : ℕ) : ℝ :=
  ((-1 : ℝ) ^ n / (n.factorial : ℝ)) *
    ∫ s in Set.Ioo 0 T, (T - s) ^ (n + 1) * ψ s

private lemma biParabolicSeriesCoeffComplex_eq_ofReal (T : ℝ) (ψ : ℝ → ℝ) (n : ℕ) :
    biParabolicSeriesCoeffComplex T ψ n = (biParabolicSeriesCoeffReal T ψ n : ℂ) := by
  rw [biParabolicSeriesCoeffComplex, biParabolicSeriesCoeffReal]
  have hint :
      (∫ s in Set.Ioo 0 T, ((T - s : ℝ) : ℂ) ^ n * ((T - s) * ψ s : ℝ)) =
        ((∫ s in Set.Ioo 0 T, (T - s) ^ (n + 1) * ψ s : ℝ) : ℂ) := by
    refine (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_).trans
      (integral_ofReal (𝕜 := ℂ))
    have hpow : (T - s) ^ n * ((T - s) * ψ s) = (T - s) ^ (n + 1) * ψ s := by
      rw [pow_succ']
      ring
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, hpow]
    rfl
  rw [hint]
  push_cast
  rfl

private lemma integrableOn_pow_mul_sub {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn (fun s ↦ (T - s) * ψ s) (Set.Ioo 0 T) volume) (n : ℕ) :
    IntegrableOn (fun s ↦ (T - s) ^ (n + 1) * ψ s) (Set.Ioo 0 T) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le] at hψ ⊢
  have heq : (fun s ↦ (T - s) ^ (n + 1) * ψ s) = fun s ↦ (T - s) ^ n * ((T - s) * ψ s) := by
    ext s
    rw [pow_succ]
    ring
  rw [heq]
  exact hψ.continuousOn_mul (Continuous.continuousOn (by fun_prop))

/-- For `0 < T` and `(T - s) * ψ s` integrable on `(0, T)`, the complexified bi-parabolic kernel
`biParabolicKernelComplex T ψ` has an everywhere-convergent scalar power series about
`0` with infinite radius of convergence. -/
theorem hasFPowerSeriesOnBall_biParabolicKernelComplex {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn (fun s ↦ (T - s) * ψ s) (Set.Ioo 0 T) volume) :
    HasFPowerSeriesOnBall (biParabolicKernelComplex T ψ)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ ((-1 : ℂ) ^ n / (n.factorial : ℂ)) *
          ∫ s in Set.Ioo 0 T, ((T - s : ℝ) : ℂ) ^ n * ((T - s) * ψ s : ℝ)))
      0 ⊤ := by
  let M : ℝ := ∫ s in Set.Ioo 0 T, |(T - s) * ψ s|
  have hM_nonneg : 0 ≤ M := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
  have hcoeff_bound : ∀ n : ℕ,
      ‖biParabolicSeriesCoeffComplex T ψ n‖ ≤ (T ^ n / (n.factorial : ℝ)) * M := by
    intro n
    rw [biParabolicSeriesCoeffComplex, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
      Complex.norm_natCast, one_div]
    have hint_le :
        ‖∫ s in Set.Ioo 0 T, ((T - s : ℝ) : ℂ) ^ n * ((T - s) * ψ s : ℝ)‖ ≤ T ^ n * M := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine setIntegral_mono_on ?_ (hψ.norm.const_mul (T ^ n)) measurableSet_Ioo fun s hs ↦ ?_
      · have h_int := integrableOn_pow_mul_sub hT hψ n
        have heq : (fun s ↦ ‖((T - s : ℝ) : ℂ) ^ n * ((T - s) * ψ s : ℝ)‖) =
            fun s ↦ ‖(T - s) ^ (n + 1) * ψ s‖ := by
          ext s
          simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_succ, mul_assoc]
        rw [heq]
        exact h_int.norm
      · have hsub_nonneg : 0 ≤ T - s := sub_nonneg.mpr hs.2.le
        have hsub_le : T - s ≤ T := by linarith [hs.1]
        rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg hsub_nonneg]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsub_nonneg hsub_le n) (abs_nonneg _)
    calc
      (n.factorial : ℝ)⁻¹ * ‖∫ s in Set.Ioo 0 T, ((T - s : ℝ) : ℂ) ^ n * ((T - s) * ψ s : ℝ)‖
          ≤ (n.factorial : ℝ)⁻¹ * (T ^ n * M) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (T ^ n / (n.factorial : ℝ)) * M := by ring
  have hradius : (FormalMultilinearSeries.ofScalars ℂ
      (biParabolicSeriesCoeffComplex T ψ)).radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (T * (r : ℝ))).mul_left M)
    rw [FormalMultilinearSeries.ofScalars_norm]
    calc
      ‖biParabolicSeriesCoeffComplex T ψ n‖ * (r : ℝ) ^ n
          ≤ ((T ^ n / (n.factorial : ℝ)) * M) * (r : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right (hcoeff_bound n) (by positivity)
      _ = M * ((T * (r : ℝ)) ^ n / (n.factorial : ℝ)) := by
            rw [mul_pow]; ring
  change HasFPowerSeriesOnBall (biParabolicKernelComplex T ψ)
    (FormalMultilinearSeries.ofScalars ℂ (biParabolicSeriesCoeffComplex T ψ)) 0 ⊤
  refine ⟨hradius.symm.le, WithTop.top_pos, fun {z} _ ↦ ?_⟩
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  let F : ℕ → ℝ → ℂ := fun n s ↦
    ((-((T - s : ℝ) : ℂ) * z) ^ n / (n.factorial : ℂ)) * ((T - s) * ψ s : ℝ)
  let bound : ℕ → ℝ → ℝ := fun n s ↦
    ((T * ‖z‖) ^ n / (n.factorial : ℝ)) * |(T - s) * ψ s|
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict (Set.Ioo 0 T)) := by
    have h1 : Continuous fun s : ℝ ↦ (-((T - s : ℝ) : ℂ) * z) ^ n / (n.factorial : ℂ) := by
      fun_prop
    have h2 : AEStronglyMeasurable (fun s ↦ (((T - s) * ψ s : ℝ) : ℂ))
        (volume.restrict (Set.Ioo 0 T)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hψ.aestronglyMeasurable
    exact h1.aestronglyMeasurable.fun_mul h2
  have hF_bound (n : ℕ) :
      ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), ‖F n s‖ ≤ bound n s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsub_nonneg : 0 ≤ T - s := sub_nonneg.mpr hs.2.le
    have hsub_le : T - s ≤ T := by linarith [hs.1]
    simp only [F, bound]
    rw [norm_mul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_real,
      Complex.norm_natCast, Real.norm_eq_abs, abs_of_nonneg hsub_nonneg, Complex.norm_real,
      Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hsub_le (norm_nonneg z)) n
  have hbound_sum : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), Summable fun n ↦ bound n s := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    exact (Real.summable_pow_div_factorial (T * ‖z‖)).mul_right _
  have hbound_int :
      Integrable (fun s ↦ ∑' n, bound n s) (volume.restrict (Set.Ioo 0 T)) := by
    have htsum_eq : (fun s ↦ ∑' n, bound n s) =
        fun s ↦ Real.exp (T * ‖z‖) * |(T - s) * ψ s| := by
      ext s
      rw [tsum_mul_right, Real.exp_eq_exp_ℝ]
      congr 1
      exact (NormedSpace.expSeries_div_hasSum_exp (T * ‖z‖)).tsum_eq
    rw [htsum_eq]
    exact hψ.norm.const_mul _
  have hF_lim : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
      HasSum (fun n ↦ F n s)
        (Complex.exp (-((T - s : ℝ) : ℂ) * z) * ((T - s) * ψ s : ℝ)) := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    have hexp := (NormedSpace.expSeries_div_hasSum_exp (-((T - s : ℝ) : ℂ) * z))
    rw [← Complex.exp_eq_exp_ℂ] at hexp
    exact hexp.mul_right (((T - s) * ψ s : ℝ) : ℂ)
  have hsum := hasSum_integral_of_dominated_convergence bound hF_meas hF_bound hbound_sum
    hbound_int hF_lim
  rw [biParabolicKernelComplex]
  convert hsum using 2 with n
  have hF_eq : (fun s ↦ F n s) = fun s ↦
      ((-1 : ℂ) ^ n * z ^ n / (n.factorial : ℂ)) *
        (((T - s : ℝ) : ℂ) ^ n * ((T - s) * ψ s : ℝ)) := by
    ext s
    simp only [F]
    rw [show -((T - s : ℝ) : ℂ) * z = (-1 : ℂ) * z * ((T - s : ℝ) : ℂ) by ring,
      mul_pow, mul_pow]
    ring
  rw [hF_eq, integral_const_mul, biParabolicSeriesCoeffComplex]
  ring

/-- For `0 < T` and `(T - s) * ψ s` integrable on `(0, T)`, `biParabolicKernelComplex`
is entire analytic on `ℂ`. -/
theorem analyticOnNhd_biParabolicKernelComplex {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn (fun s ↦ (T - s) * ψ s) (Set.Ioo 0 T) volume) :
    AnalyticOnNhd ℂ (biParabolicKernelComplex T ψ) Set.univ := by
  have hp := hasFPowerSeriesOnBall_biParabolicKernelComplex hT hψ
  intro z _
  exact hp.analyticAt_of_mem (Metric.mem_eball.mpr (edist_lt_top z 0))

/-- For `0 < T` and `ψ` integrable on `(0, T)`, `biParabolicKernelComplex` is entire
analytic on `ℂ`. -/
theorem analyticOnNhd_biParabolicKernelComplex_of_integrableOn {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume) :
    AnalyticOnNhd ℂ (biParabolicKernelComplex T ψ) Set.univ :=
  analyticOnNhd_biParabolicKernelComplex hT (IntegrableOn.mul_sub_of_Ioo hψ)

/-- For `0 < T` and `(T - s) * ψ s` integrable on `(0, T)`, `biParabolicKernel T ψ`
is real-analytic everywhere on `ℝ`. -/
theorem analyticOnNhd_biParabolicKernel {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn (fun s ↦ (T - s) * ψ s) (Set.Ioo 0 T) volume) :
    AnalyticOnNhd ℝ (biParabolicKernel T ψ) Set.univ := by
  have hC : AnalyticOnNhd ℝ (biParabolicKernelComplex T ψ) Set.univ :=
    (analyticOnNhd_biParabolicKernelComplex hT hψ).restrictScalars
  have heq : biParabolicKernel T ψ =
      (Complex.reCLM : ℂ → ℝ) ∘ ((biParabolicKernelComplex T ψ) ∘ (Complex.ofRealCLM : ℝ → ℂ)) := by
    ext ν
    simp [Complex.ofRealCLM_apply]
  rw [heq]
  intro ν _
  have h2 : AnalyticAt ℝ (biParabolicKernelComplex T ψ) (Complex.ofRealCLM ν) := hC _ trivial
  have h3 : AnalyticAt ℝ (Complex.ofRealCLM : ℝ → ℂ) ν := Complex.ofRealCLM.analyticAt ν
  exact (Complex.reCLM.analyticAt _).comp (h2.comp h3)

/-- For `0 < T` and `ψ` integrable on `(0, T)`, `biParabolicKernel T ψ` is
real-analytic everywhere on `ℝ`. -/
theorem analyticOnNhd_biParabolicKernel_of_integrableOn {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume) :
    AnalyticOnNhd ℝ (biParabolicKernel T ψ) Set.univ :=
  analyticOnNhd_biParabolicKernel hT (IntegrableOn.mul_sub_of_Ioo hψ)

/-- For `0 < T` and `(T - s) * ψ s` integrable on `(0, T)`, `biParabolicKernel T ψ` is
continuous on `ℝ`. -/
theorem continuous_biParabolicKernel {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn (fun s ↦ (T - s) * ψ s) (Set.Ioo 0 T) volume) :
    Continuous (biParabolicKernel T ψ) :=
  continuousOn_univ.mp (analyticOnNhd_biParabolicKernel hT hψ).continuousOn

/-- For `0 < T` and `ψ` integrable on `(0, T)`, `biParabolicKernel T ψ` is continuous
on `ℝ`. -/
theorem continuous_biParabolicKernel_of_integrableOn {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume) :
    Continuous (biParabolicKernel T ψ) :=
  continuous_biParabolicKernel hT (IntegrableOn.mul_sub_of_Ioo hψ)

/-- Power series expansion of `biParabolicKernel T ψ ν` valid for all `ν : ℝ` when
`0 < T` and `(T - s) * ψ s` is integrable on `(0, T)`. -/
theorem hasSum_biParabolicKernel {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn (fun s ↦ (T - s) * ψ s) (Set.Ioo 0 T) volume) (ν : ℝ) :
    HasSum
      (fun n : ℕ ↦ ((-1 : ℝ) ^ n * ν ^ n / (n.factorial : ℝ)) *
        ∫ s in Set.Ioo 0 T, (T - s) ^ (n + 1) * ψ s)
      (biParabolicKernel T ψ ν) := by
  have hp := (hasFPowerSeriesOnBall_biParabolicKernelComplex hT hψ).hasSum
    (Metric.mem_eball.mpr (edist_lt_top (ν : ℂ) 0))
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    biParabolicKernelComplex_ofReal] at hp
  have hre : HasSum
      (fun n : ℕ ↦ Complex.reCLM
        ((((-1 : ℂ) ^ n / (n.factorial : ℂ)) *
          ∫ s in Set.Ioo 0 T, ((T - s : ℝ) : ℂ) ^ n * ((T - s) * ψ s : ℝ)) * (ν : ℂ) ^ n))
      (Complex.reCLM (biParabolicKernel T ψ ν : ℂ)) :=
    hp.map Complex.reCLM Complex.reCLM.continuous
  convert hre using 2 with n
  · change _ = Complex.reCLM (biParabolicSeriesCoeffComplex T ψ n * (ν : ℂ) ^ n)
    rw [biParabolicSeriesCoeffComplex_eq_ofReal]
    rw [show (biParabolicSeriesCoeffReal T ψ n : ℂ) * (ν : ℂ) ^ n =
        ((biParabolicSeriesCoeffReal T ψ n * ν ^ n : ℝ) : ℂ) by push_cast; rfl]
    rw [Complex.reCLM_apply, Complex.ofReal_re, biParabolicSeriesCoeffReal]
    ring
  · simp

/-- Power series expansion of `biParabolicKernel T ψ ν` valid for all `ν : ℝ` when
`0 < T` and `ψ` is integrable on `(0, T)`. -/
theorem hasSum_biParabolicKernel_of_integrableOn {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume) (ν : ℝ) :
    HasSum
      (fun n : ℕ ↦ ((-1 : ℝ) ^ n * ν ^ n / (n.factorial : ℝ)) *
        ∫ s in Set.Ioo 0 T, (T - s) ^ (n + 1) * ψ s)
      (biParabolicKernel T ψ ν) :=
  hasSum_biParabolicKernel hT (IntegrableOn.mul_sub_of_Ioo hψ) ν

private lemma forall_moment_eq_zero_of_forall_biParabolicKernel_eq_zero {T : ℝ} (hT : 0 < T)
    {ψ : ℝ → ℝ} (hφ : IntegrableOn (fun s ↦ (T - s) * ψ s) (Set.Ioo 0 T) volume)
    (hH : ∀ ν, 0 ≤ ν → biParabolicKernel T ψ ν = 0) :
    ∀ n : ℕ, ∫ s in Set.Ioo 0 T, (T - s) ^ (n + 1) * ψ s = 0 := by
  have hpC := hasFPowerSeriesOnBall_biParabolicKernelComplex hT hφ
  change HasFPowerSeriesOnBall (biParabolicKernelComplex T ψ)
    (FormalMultilinearSeries.ofScalars ℂ (biParabolicSeriesCoeffComplex T ψ)) 0 ⊤ at hpC
  have han : AnalyticOnNhd ℝ (biParabolicKernel T ψ) Set.univ :=
    analyticOnNhd_biParabolicKernel hT hφ
  have hfreq : ∃ᶠ ν in 𝓝[≠] (1 : ℝ), biParabolicKernel T ψ ν = 0 := by
    refine Filter.Eventually.frequently ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with ν hν
    exact hH ν (le_of_lt hν)
  have hzero_all : ∀ ν : ℝ, biParabolicKernel T ψ ν = 0 := fun ν ↦
    han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 1)
      hfreq (Set.mem_univ ν)
  have hzeroC : ∀ ν : ℝ, biParabolicKernelComplex T ψ (ν : ℂ) = 0 := fun ν ↦ by
    rw [biParabolicKernelComplex_ofReal, hzero_all ν, Complex.ofReal_zero]
  have hC_an : AnalyticOnNhd ℂ (biParabolicKernelComplex T ψ) Set.univ :=
    analyticOnNhd_biParabolicKernelComplex hT hφ
  have hC_freq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), biParabolicKernelComplex T ψ z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨r, hr, hrV⟩ :=
      Metric.isOpen_iff.mp isOpen_interior _ (mem_interior_iff_mem_nhds.mpr hV)
    refine ⟨((min (r / 2) 1 : ℝ) : ℂ), hVU ⟨interior_subset (hrV ?_), ?_⟩, hzeroC _⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (lt_min (half_pos hr) zero_lt_one)]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    · simp [(lt_min (half_pos hr) zero_lt_one).ne']
  have hC_zero : ∀ z : ℂ, biParabolicKernelComplex T ψ z = 0 := fun z ↦
    hC_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0)
      hC_freq (Set.mem_univ z)
  have hser_zero :
      FormalMultilinearSeries.ofScalars ℂ (biParabolicSeriesCoeffComplex T ψ) = 0 :=
    hpC.hasFPowerSeriesAt.eq_zero_of_eventually (Filter.Eventually.of_forall hC_zero)
  intro n
  have hc : biParabolicSeriesCoeffComplex T ψ n = 0 := by
    have := (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp hser_zero
    exact congrFun this n
  rw [biParabolicSeriesCoeffComplex_eq_ofReal, Complex.ofReal_eq_zero,
    biParabolicSeriesCoeffReal, mul_eq_zero] at hc
  refine hc.resolve_left ?_
  exact div_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

private lemma forall_continuousOn_integral_mul_eq_zero {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hφ : IntegrableOn (fun s ↦ (T - s) * ψ s) (Set.Ioo 0 T) volume)
    (hmom : ∀ n : ℕ, ∫ s in Set.Ioo 0 T, (T - s) ^ (n + 1) * ψ s = 0) :
    ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 T) →
      ∫ s in Set.Ioo 0 T, g s * ((T - s) * ψ s) = 0 := by
  let φ : ℝ → ℝ := fun s ↦ (T - s) * ψ s
  have hpow_φ : ∀ n : ℕ, ∫ s in Set.Ioo 0 T, (T - s) ^ n * φ s = 0 := fun n ↦ by
    convert hmom n using 1
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    simp only [φ, pow_succ]
    ring
  have hpow_int : ∀ n : ℕ, IntegrableOn (fun s ↦ (T - s) ^ n * φ s) (Set.Ioo 0 T) volume :=
    fun n ↦ by
      have heq : (fun s ↦ (T - s) ^ n * φ s) = fun s ↦ (T - s) ^ (n + 1) * ψ s := by
        ext s
        simp only [φ, pow_succ]
        ring
      rw [heq]
      exact integrableOn_pow_mul_sub hT hφ n
  have hpoly_sub : ∀ P : Polynomial ℝ,
      ∫ s in Set.Ioo 0 T, Polynomial.eval (T - s) P * φ s = 0 := fun P ↦ by
    have heval : (fun s ↦ Polynomial.eval (T - s) P * φ s) =
        fun s ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * ((T - s) ^ i * φ s) := by
      ext s
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [heval, integral_finsetSum]
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_const_mul, hpow_φ i, mul_zero]
    · intro i _
      exact (hpow_int i).const_mul _
  have hpoly : ∀ Q : Polynomial ℝ, ∫ s in Set.Ioo 0 T, Polynomial.eval s Q * φ s = 0 := fun Q ↦ by
    let P : Polynomial ℝ := Q.comp (Polynomial.C T - Polynomial.X)
    have hPQ : ∀ s : ℝ, Polynomial.eval s Q = Polynomial.eval (T - s) P := fun s ↦ by
      simp [P, Polynomial.eval_comp]
    simp_rw [hPQ]
    exact hpoly_sub P
  intro g hg
  by_contra hne
  let val : ℝ := ∫ s in Set.Ioo 0 T, g s * φ s
  have hval_pos : 0 < |val| := abs_pos.mpr hne
  let ε : ℝ := |val| / 2
  have hε : 0 < ε := half_pos hval_pos
  let M : ℝ := ∫ s in Set.Ioo 0 T, |φ s|
  have hM_nonneg : 0 ≤ M := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
  have hδ : 0 < ε / (M + 1) := div_pos hε (by linarith)
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn 0 T g hg (ε / (M + 1)) hδ
  have hg_int : IntegrableOn (fun s ↦ g s * φ s) (Set.Ioo 0 T) volume := by
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg.norm
    have hmeas : AEStronglyMeasurable (fun s ↦ g s * φ s) (volume.restrict (Set.Ioo 0 T)) :=
      (hg.mono Ioo_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioo).fun_mul
        hφ.aestronglyMeasurable
    refine (hφ.norm.const_mul (max C 0)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      ((hC ⟨s, Ioo_subset_Icc_self hs, rfl⟩).trans (le_max_left _ _)) (abs_nonneg _)
  have hQ_int : IntegrableOn (fun s ↦ Polynomial.eval s Q * φ s) (Set.Ioo 0 T) volume := by
    have hmeas : AEStronglyMeasurable (fun s ↦ Polynomial.eval s Q * φ s)
        (volume.restrict (Set.Ioo 0 T)) :=
      Q.continuous.aestronglyMeasurable.fun_mul hφ.aestronglyMeasurable
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image Q.continuous.continuousOn.norm
    refine (hφ.norm.const_mul (max C 0)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      ((hC ⟨s, Ioo_subset_Icc_self hs, rfl⟩).trans (le_max_left _ _)) (abs_nonneg _)
  have hdiff : ∫ s in Set.Ioo 0 T, g s * φ s =
      ∫ s in Set.Ioo 0 T, (g s - Polynomial.eval s Q) * φ s := by
    rw [show (fun s ↦ (g s - Polynomial.eval s Q) * φ s) =
        fun s ↦ g s * φ s - Polynomial.eval s Q * φ s by ext s; ring]
    rw [integral_sub hg_int hQ_int, hpoly Q, sub_zero]
  have hle : |val| ≤ |val| / 2 := by
    change |∫ s in Set.Ioo 0 T, g s * φ s| ≤ ε
    rw [hdiff]
    have hsub_int : IntegrableOn (fun s ↦ |(g s - Polynomial.eval s Q) * φ s|)
        (Set.Ioo 0 T) volume :=
      Integrable.congr (hg_int.sub hQ_int).norm
        (Filter.Eventually.of_forall fun s ↦ by simp [sub_mul])
    calc
      |∫ s in Set.Ioo 0 T, (g s - Polynomial.eval s Q) * φ s|
          ≤ ∫ s in Set.Ioo 0 T, |(g s - Polynomial.eval s Q) * φ s| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun s ↦ (g s - Polynomial.eval s Q) * φ s)
      _ ≤ ∫ s in Set.Ioo 0 T, (ε / (M + 1)) * |φ s| := by
          refine setIntegral_mono_on hsub_int (hφ.norm.const_mul _)
            measurableSet_Ioo fun s hs ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [abs_sub_comm]
          exact (hQ s (Ioo_subset_Icc_self hs)).le
      _ = (ε / (M + 1)) * M := integral_const_mul _ _
      _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
  linarith

private lemma ae_eq_zero_of_forall_continuousOn_integral_mul_eq_zero {T : ℝ} {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Set.Ioo 0 T) volume)
    (hcont : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 T) →
      ∫ s in Set.Ioo 0 T, g s * φ s = 0) :
    φ =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 := by
  refine ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hφ fun K hK ↦ ?_
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  let g : ℕ → ℝ → ℝ := fun n x ↦ max 0 (1 - (n : ℝ) * Metric.infDist x K)
  have hg_cont (n : ℕ) : Continuous (g n) :=
    continuous_const.max
      (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt K)))
  have hg_bound (n : ℕ) (x : ℝ) : |g n x * φ x| ≤ |φ x| := by
    rw [abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one
      (sub_le_self 1 (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg))
  have hg_lim : ∀ x, Tendsto (fun n ↦ g n x * φ x) atTop (𝓝 (K.indicator φ x)) := by
    intro x
    by_cases hx : x ∈ K
    · simp only [g, Metric.infDist_zero_of_mem hx, mul_zero, sub_zero,
        max_eq_right zero_le_one, one_mul, Set.indicator_of_mem hx]
      exact tendsto_const_nhds
    · have hpos : 0 < Metric.infDist x K := (hK.notMem_iff_infDist_pos hKne).mp hx
      simp only [Set.indicator_of_notMem hx]
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x K)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn1 : 1 ≤ (n : ℝ) * Metric.infDist x K :=
        ((div_lt_iff₀ hpos).mp (hN.trans_le (Nat.cast_le.mpr hn))).le
      simp only [g, max_eq_left (sub_nonpos.mpr hn1), zero_mul]
  have htend := tendsto_integral_of_dominated_convergence (fun x ↦ |φ x|)
    (fun n ↦ (hg_cont n).aestronglyMeasurable.fun_mul hφ.aestronglyMeasurable)
    hφ.norm (fun n ↦ Filter.Eventually.of_forall fun x ↦ hg_bound n x)
    (Filter.Eventually.of_forall hg_lim)
  have hzero_n (n : ℕ) : ∫ x, g n x * φ x ∂(volume.restrict (Set.Ioo 0 T)) = 0 :=
    hcont (g n) (hg_cont n).continuousOn
  have htend0 :
      Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop
        (𝓝 (∫ x, K.indicator φ x ∂(volume.restrict (Set.Ioo 0 T)))) :=
    htend.congr hzero_n
  rw [← integral_indicator hK.measurableSet]
  exact (tendsto_const_nhds_iff.mp htend0).symm

/-- Moment injectivity: if `0 < T`, `ψ` is integrable on `(0, T)`, and
`biParabolicKernel T ψ ν = 0` for all `ν ≥ 0`, then
`supportTimeSet T ψ` has Lebesgue measure zero. -/
theorem measure_supportTimeSet_eq_zero_of_forall_biParabolicKernel_eq_zero {T : ℝ} (hT : 0 < T)
    {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hH : ∀ ν, 0 ≤ ν → biParabolicKernel T ψ ν = 0) :
    volume (supportTimeSet T ψ) = 0 := by
  have hφ : IntegrableOn (fun s ↦ (T - s) * ψ s) (Set.Ioo 0 T) volume :=
    IntegrableOn.mul_sub_of_Ioo hψ
  have hmom := forall_moment_eq_zero_of_forall_biParabolicKernel_eq_zero hT hφ hH
  have hcont := forall_continuousOn_integral_mul_eq_zero hT hφ hmom
  have hφ_ae := ae_eq_zero_of_forall_continuousOn_integral_mul_eq_zero hφ hcont
  have hψ_ae : ψ =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 := by
    filter_upwards [hφ_ae, ae_restrict_mem measurableSet_Ioo] with s hs_eq hs_mem
    exact (mul_eq_zero.mp hs_eq).resolve_left (sub_pos.mpr hs_mem.2).ne'
  by_contra hne
  exact (measure_supportTimeSet_pos_iff_not_ae_eq_zero T ψ).mp (pos_iff_ne_zero.mpr hne) hψ_ae

/-- Contrapositive of moment injectivity: if `0 < T`, `ψ` is integrable on `(0, T)`, and
`supportTimeSet T ψ` has positive Lebesgue measure, then there exists `ν ≥ 0` with
`biParabolicKernel T ψ ν ≠ 0`. -/
theorem exists_biParabolicKernel_ne_zero_of_measure_pos {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hpos : 0 < volume (supportTimeSet T ψ)) :
    ∃ ν ≥ 0, biParabolicKernel T ψ ν ≠ 0 := by
  by_contra! hzero
  exact hpos.ne' (measure_supportTimeSet_eq_zero_of_forall_biParabolicKernel_eq_zero hT hψ hzero)

/-- For `0 < T`, `ψ` integrable on `(0, T)`, and `supportTimeSet T ψ` of positive
measure, the nonnegative zero set `{ν : ℝ | 0 ≤ ν ∧ biParabolicKernel T ψ ν = 0}` is countable. -/
theorem countable_biParabolicKernel_zero_set {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hpos : 0 < volume (supportTimeSet T ψ)) :
    {ν : ℝ | 0 ≤ ν ∧ biParabolicKernel T ψ ν = 0}.Countable := by
  obtain ⟨ν₀, _, hν₀⟩ := exists_biParabolicKernel_ne_zero_of_measure_pos hT hψ hpos
  have han : AnalyticOnNhd ℝ (biParabolicKernel T ψ) Set.univ :=
    analyticOnNhd_biParabolicKernel hT (IntegrableOn.mul_sub_of_Ioo hψ)
  have hsub : {ν : ℝ | 0 ≤ ν ∧ biParabolicKernel T ψ ν = 0} ⊆
      ⋃ n : ℕ, {ν ∈ Set.Icc (0 : ℝ) n | biParabolicKernel T ψ ν = 0} := by
    intro ν ⟨h0, hν⟩
    obtain ⟨n, hn⟩ := exists_nat_ge ν
    exact Set.mem_iUnion.mpr ⟨n, ⟨h0, hn⟩, hν⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun n ↦ ?_)
  exact (han.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (Set.mem_univ ν₀) hν₀
    isCompact_Icc (Set.subset_univ _)).countable

end AnalyticityAndMoments

end Papers.arxiv_2509_24470

end
