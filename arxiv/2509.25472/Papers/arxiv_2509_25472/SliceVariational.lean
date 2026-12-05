module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Dolinsky, "Exponential hedging for the
   Ornstein–Uhlenbeck process in the presence of linear price impact", arXiv:2509.25472,
   https://arxiv.org/abs/2509.25472, DOI: https://doi.org/10.1017/jpr.2026.10124. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2509_25472.HarmonicSlice
public import Papers.arxiv_2509_25472.RiccatiHJB
public import Papers.arxiv_2509_25472.VariationalKernel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Deterministic $L^2[s, T]$ Dual Slice Variational Problem

This module formalizes in Lean with standard axioms the deterministic $L^2[s, T]$ dual slice
variational problem arising in the entropy-duality decomposition for exponential hedging of an
Ornstein–Uhlenbeck asset under linear price impact (Lemma 3.2 of `arXiv:2509.25472`).

## Main declarations

* `Papers.«arxiv-2509.25472».dualSliceFunctional`, `Papers.«arxiv-2509.25472».dualSliceMinimizer`,
  `Papers.«arxiv-2509.25472».dualSliceMinValue`: the deterministic $L^2[s, T]$ slice variational
  functional, its unique smooth minimizer, pointwise Euler–Lagrange integral equation, exact $L^2$
  quadratic decomposition, optimizer integral formula, and value kernel evaluation.

## Source correspondence

* Deterministic $L^2[s, T]$ dual slice variational problem, optimizer integral identity
  `\eqref{property}`, and zero-initial-holding value identity `\eqref{number}`: `arxiv.tex`,
  Section 3, Lemma 3.2 (`\label{lem3}`), lines 528–604, together with Section 2, lines 480–490.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_25472

open Filter MeasureTheory Set
open scoped Topology

/-! ### Calculus, Measure-Theoretic, and Interval-Integral Helpers -/

private lemma hasDerivAt_mul_sub_right (α T t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ α * (T - u)) (-α) t :=
  (((hasDerivAt_id' t).const_sub T).const_mul α).congr_deriv (by ring)

private lemma hasDerivAt_mul_sub_left (α s t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ α * (u - s)) α t :=
  (((hasDerivAt_id' t).sub_const s).const_mul α).congr_deriv (by ring)

private lemma memLp_two_of_continuousOn_Icc {s T : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc s T)) :
    MemLp f 2 (volume.restrict (Icc s T)) :=
  (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable measurableSet_Icc)).mpr
    (hf.pow 2).integrableOn_Icc

private lemma intervalIntegrable_of_memLp_two {s T : ℝ} (hsT : s ≤ T) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc s T))) :
    IntervalIntegrable f volume s T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hsT).mpr
    ((hf.integrable one_le_two).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))

private lemma intervalIntegrable_sq_of_memLp_two {s T : ℝ} (hsT : s ≤ T) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc s T))) :
    IntervalIntegrable (fun t ↦ f t ^ 2) volume s T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hsT).mpr
    (hf.integrable_sq.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))

private lemma intervalIntegrable_mul_of_memLp_two {s T : ℝ} (hsT : s ≤ T) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc s T)))
    (hg : MemLp g 2 (volume.restrict (Icc s T))) :
    IntervalIntegrable (fun t ↦ f t * g t) volume s T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hsT).mpr
    ((hf.integrable_mul hg).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))

private lemma intervalIntegrable_subintervals {s T : ℝ} (hsT : s ≤ T) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume s T) {t : ℝ} (ht : t ∈ Icc s T) :
    IntervalIntegrable f volume s t ∧ IntervalIntegrable f volume t T := by
  refine ⟨hf.mono_set ?_, hf.mono_set ?_⟩
  · rw [uIcc_of_le ht.1, uIcc_of_le hsT]
    exact fun x hx ↦ ⟨hx.1, hx.2.trans ht.2⟩
  · rw [uIcc_of_le ht.2, uIcc_of_le hsT]
    exact fun x hx ↦ ⟨ht.1.trans hx.1, hx.2⟩

private lemma ae_eq_zero_Icc_of_integral_sq_eq_zero {s T : ℝ} (hsT : s ≤ T) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc s T))) (hint0 : ∫ t in s..T, f t ^ 2 = 0) :
    f =ᵐ[volume.restrict (Icc s T)] 0 := by
  have hIcc : ∫ t in Icc s T, f t ^ 2 = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hsT]
    exact hint0
  have hsq0 : (fun t ↦ f t ^ 2) =ᵐ[volume.restrict (Icc s T)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf.integrable_sq).mp hIcc
  filter_upwards [hsq0] with t ht using sq_eq_zero_iff.mp ht

/-! ### Deterministic $L^2[s, T]$ Dual Slice Variational Problem -/

/-- Deterministic slice variational functional on $L^2[s, T]$ arising from the Föllmer–Schweizer /
entropy-duality representation:
$$(\Phi_0 - \theta)\int_s^T h_t\,dt + \frac{1}{2}\left(\int_s^T h_t\,dt\right)^2
  + \frac{1}{2}\int_s^T h_t^2\,dt + \frac{1}{2}\int_s^T \left(\int_s^t h_v\,dv - \theta\right)^2 dt
  + \frac{\delta}{2}\int_s^T \left(\int_t^T h_v\,dv\right)^2 dt.$$ -/
noncomputable def dualSliceFunctional (δ Φ₀ θ s T : ℝ) (h : ℝ → ℝ) : ℝ :=
  (Φ₀ - θ) * (∫ t in s..T, h t) +
    (1 / 2 : ℝ) * (∫ t in s..T, h t) ^ 2 +
    (1 / 2 : ℝ) * (∫ t in s..T, (h t) ^ 2) +
    (1 / 2 : ℝ) * (∫ t in s..T, ((∫ v in s..t, h v) - θ) ^ 2) +
    (δ / 2) * (∫ t in s..T, (∫ v in t..T, h v) ^ 2)

/-- Unfolding equation for `dualSliceFunctional`. -/
theorem dualSliceFunctional_def (δ Φ₀ θ s T : ℝ) (h : ℝ → ℝ) :
    dualSliceFunctional δ Φ₀ θ s T h =
      (Φ₀ - θ) * (∫ t in s..T, h t) +
        (1 / 2 : ℝ) * (∫ t in s..T, h t) ^ 2 +
        (1 / 2 : ℝ) * (∫ t in s..T, (h t) ^ 2) +
        (1 / 2 : ℝ) * (∫ t in s..T, ((∫ v in s..t, h v) - θ) ^ 2) +
        (δ / 2) * (∫ t in s..T, (∫ v in t..T, h v) ^ 2) := by
  rfl

/-- Pointwise evaluation rule for `dualSliceFunctional`. -/
@[simp, grind =]
theorem dualSliceFunctional_apply (δ Φ₀ θ s T : ℝ) (h : ℝ → ℝ) :
    dualSliceFunctional δ Φ₀ θ s T h =
      (Φ₀ - θ) * (∫ t in s..T, h t) +
        (1 / 2 : ℝ) * (∫ t in s..T, h t) ^ 2 +
        (1 / 2 : ℝ) * (∫ t in s..T, (h t) ^ 2) +
        (1 / 2 : ℝ) * (∫ t in s..T, ((∫ v in s..t, h v) - θ) ^ 2) +
        (δ / 2) * (∫ t in s..T, (∫ v in t..T, h v) ^ 2) := by
  rfl

/-- Unique smooth minimizer $\hat{h}$ of `dualSliceFunctional δ Φ₀ θ s T` on $[s, T]$. -/
noncomputable def dualSliceMinimizer (δ Φ₀ θ s T t : ℝ) : ℝ :=
  let u := T - s
  let z := (feedbackNumerCoeff δ u * θ - Φ₀) / feedbackDenomCoeff δ u - θ
  let α := Real.sqrt (1 + δ)
  let x := -θ - δ * z / (1 + δ)
  let y := z / (1 + δ)
  α * (-x * Real.cosh (α * (T - t)) + y * Real.cosh (α * (t - s))) /
    Real.sinh (α * u)

/-- Unfolding equation for `dualSliceMinimizer`. -/
theorem dualSliceMinimizer_def (δ Φ₀ θ s T t : ℝ) :
    dualSliceMinimizer δ Φ₀ θ s T t =
      let u := T - s
      let z := (feedbackNumerCoeff δ u * θ - Φ₀) / feedbackDenomCoeff δ u - θ
      let α := Real.sqrt (1 + δ)
      let x := -θ - δ * z / (1 + δ)
      let y := z / (1 + δ)
      α * (-x * Real.cosh (α * (T - t)) + y * Real.cosh (α * (t - s))) /
        Real.sinh (α * u) := by
  rfl

/-- Pointwise evaluation rule for `dualSliceMinimizer`. -/
@[simp, grind =]
theorem dualSliceMinimizer_apply (δ Φ₀ θ s T t : ℝ) :
    dualSliceMinimizer δ Φ₀ θ s T t =
      let u := T - s
      let z := (feedbackNumerCoeff δ u * θ - Φ₀) / feedbackDenomCoeff δ u - θ
      let α := Real.sqrt (1 + δ)
      let x := -θ - δ * z / (1 + δ)
      let y := z / (1 + δ)
      α * (-x * Real.cosh (α * (T - t)) + y * Real.cosh (α * (t - s))) /
        Real.sinh (α * u) := by
  rfl

/-- Closed-form minimum value of `dualSliceFunctional δ Φ₀ θ s T` at horizon length $u = T - s$. -/
noncomputable def dualSliceMinValue (δ Φ₀ θ u : ℝ) : ℝ :=
  riccatiQuadForm δ u θ Φ₀

/-- Unfolding equation for `dualSliceMinValue`. -/
theorem dualSliceMinValue_def (δ Φ₀ θ u : ℝ) :
    dualSliceMinValue δ Φ₀ θ u = riccatiQuadForm δ u θ Φ₀ := by
  rfl

/-- Pointwise evaluation rule for `dualSliceMinValue`. -/
@[simp, grind =]
theorem dualSliceMinValue_apply (δ Φ₀ θ u : ℝ) :
    dualSliceMinValue δ Φ₀ θ u = riccatiQuadForm δ u θ Φ₀ := by
  rfl

/-- Smoothness (`C^∞`) of `dualSliceMinimizer δ Φ₀ θ s T`. -/
theorem contDiff_dualSliceMinimizer (δ Φ₀ θ s T : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (dualSliceMinimizer δ Φ₀ θ s T) := by
  unfold dualSliceMinimizer
  dsimp only
  fun_prop

/-- Square-integrability `MemLp (dualSliceMinimizer δ Φ₀ θ s T) 2 (volume.restrict (Icc s T))`. -/
theorem memLp_dualSliceMinimizer (δ Φ₀ θ s T : ℝ) :
    MemLp (dualSliceMinimizer δ Φ₀ θ s T) 2 (volume.restrict (Icc s T)) :=
  memLp_two_of_continuousOn_Icc
    (contDiff_dualSliceMinimizer δ Φ₀ θ s T (n := 0)).continuous.continuousOn

private noncomputable def dualSliceAntideriv (δ Φ₀ θ s T : ℝ) : ℝ → ℝ :=
  let u := T - s
  let z := (feedbackNumerCoeff δ u * θ - Φ₀) / feedbackDenomCoeff δ u - θ
  let α := Real.sqrt (1 + δ)
  let x := -θ - δ * z / (1 + δ)
  let y := z / (1 + δ)
  harmonicMinimizer α s T x y

private lemma hasDerivAt_dualSliceAntideriv (δ Φ₀ θ s T t : ℝ) :
    HasDerivAt (dualSliceAntideriv δ Φ₀ θ s T) (dualSliceMinimizer δ Φ₀ θ s T t) t :=
  hasDerivAt_harmonicMinimizer _ _ _ _ _ t

private lemma integral_dualSliceMinimizer_sub (δ Φ₀ θ s T a b : ℝ) :
    ∫ v in a..b, dualSliceMinimizer δ Φ₀ θ s T v =
      dualSliceAntideriv δ Φ₀ θ s T b - dualSliceAntideriv δ Φ₀ θ s T a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ ↦ hasDerivAt_dualSliceAntideriv δ Φ₀ θ s T v)
    ((contDiff_dualSliceMinimizer δ Φ₀ θ s T (n := 0)).continuous.intervalIntegrable a b)

/-- Closed-form total integral of `dualSliceMinimizer` (`0 < δ`, `s < T`). -/
theorem integral_dualSliceMinimizer {δ : ℝ} (hδ : 0 < δ) (Φ₀ θ : ℝ) {s T : ℝ} (hsT : s < T) :
    ∫ t in s..T, dualSliceMinimizer δ Φ₀ θ s T t =
      (feedbackNumerCoeff δ (T - s) * θ - Φ₀) / feedbackDenomCoeff δ (T - s) := by
  have h1 : 0 < 1 + δ := by linarith
  have hα : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.mpr h1
  rw [integral_dualSliceMinimizer_sub]
  dsimp only [dualSliceAntideriv]
  rw [harmonicMinimizer_right hα hsT, harmonicMinimizer_left hα hsT]
  set z := (feedbackNumerCoeff δ (T - s) * θ - Φ₀) / feedbackDenomCoeff δ (T - s) - θ
  have hz : z + θ = (feedbackNumerCoeff δ (T - s) * θ - Φ₀) / feedbackDenomCoeff δ (T - s) := by
    dsimp only [z]; ring
  rw [← hz]
  field_simp [h1.ne']
  ring

/-- Pointwise Euler–Lagrange integral equation satisfied by `dualSliceMinimizer` for all `t : ℝ`
(in particular for all `t ∈ Icc s T`) when `0 < δ` and `s < T`. -/
theorem eulerLagrange_dualSliceMinimizer {δ : ℝ} (hδ : 0 < δ) (Φ₀ θ : ℝ) {s T : ℝ}
    (hsT : s < T) (t : ℝ) :
    dualSliceMinimizer δ Φ₀ θ s T t +
      (Φ₀ - θ + ∫ v in s..T, dualSliceMinimizer δ Φ₀ θ s T v) +
      (∫ u in t..T, ((∫ v in s..u, dualSliceMinimizer δ Φ₀ θ s T v) - θ)) +
      δ * (∫ u in s..t, (∫ v in u..T, dualSliceMinimizer δ Φ₀ θ s T v)) = 0 := by
  let h₀ := dualSliceMinimizer δ Φ₀ θ s T
  let g₀ := dualSliceAntideriv δ Φ₀ θ s T
  let w := T - s
  have hw : 0 < w := sub_pos.mpr hsT
  have h1 : 0 < 1 + δ := by linarith
  let α := Real.sqrt (1 + δ)
  have hα : 0 < α := Real.sqrt_pos.mpr h1
  have hα2 : α ^ 2 = 1 + δ := Real.sq_sqrt h1.le
  obtain ⟨I₀, hI₀_def⟩ : ∃ I₀,
      (feedbackNumerCoeff δ w * θ - Φ₀) / feedbackDenomCoeff δ w = I₀ := ⟨_, rfl⟩
  let z := I₀ - θ
  let x := -θ - δ * z / (1 + δ)
  let y := z / (1 + δ)
  have hg₀_eq : g₀ = harmonicMinimizer α s T x y := by
    dsimp only [g₀, dualSliceAntideriv, w, α, x, y, z]
    rw [hI₀_def]
  have hg₀s : g₀ s = x := by rw [hg₀_eq]; exact harmonicMinimizer_left hα hsT
  have hg₀T : g₀ T = y := by rw [hg₀_eq]; exact harmonicMinimizer_right hα hsT
  have hh₀_eq : ∀ u : ℝ, h₀ u = deriv g₀ u := fun u ↦
    (hasDerivAt_dualSliceAntideriv δ Φ₀ θ s T u).deriv.symm
  have hg₀_antideriv : ∀ u : ℝ, HasDerivAt (fun r ↦ deriv g₀ r / (1 + δ)) (g₀ u) u := by
    intro u
    rw [hg₀_eq]
    have hd2 := hasDerivAt_deriv_harmonicMinimizer α s T x y u
    rw [hα2] at hd2
    exact (hd2.div_const (1 + δ)).congr_deriv (by field_simp [h1.ne'])
  have hg₀_cont : Continuous g₀ := by
    rw [hg₀_eq]; exact (contDiff_harmonicMinimizer α s T x y (n := 0)).continuous
  have hint_g₀ : ∀ a b : ℝ, ∫ u in a..b, g₀ u = (deriv g₀ b - deriv g₀ a) / (1 + δ) := by
    intro a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hg₀_antideriv u)
      (hg₀_cont.intervalIntegrable a b)]
    ring
  have hterm3 : ∫ u in t..T, ((∫ v in s..u, h₀ v) - θ) =
      (deriv g₀ T - deriv g₀ t) / (1 + δ) + δ * z / (1 + δ) * (T - t) := by
    have hcongr : ∀ u : ℝ, (∫ v in s..u, h₀ v) - θ = g₀ u + δ * z / (1 + δ) := by
      intro u
      dsimp only [h₀]
      rw [integral_dualSliceMinimizer_sub]
      change g₀ u - g₀ s - θ = _
      rw [hg₀s]
      dsimp only [x]; ring
    simp_rw [hcongr]
    rw [intervalIntegral.integral_add (hg₀_cont.intervalIntegrable t T) intervalIntegrable_const,
      hint_g₀ t T, intervalIntegral.integral_const, smul_eq_mul, mul_comm (T - t)]
  have hterm4 : ∫ u in s..t, (∫ v in u..T, h₀ v) =
      z / (1 + δ) * (t - s) - (deriv g₀ t - deriv g₀ s) / (1 + δ) := by
    have hcongr : ∀ u : ℝ, ∫ v in u..T, h₀ v = z / (1 + δ) - g₀ u := by
      intro u
      dsimp only [h₀]
      rw [integral_dualSliceMinimizer_sub]
      change g₀ T - g₀ u = _
      rw [hg₀T]
    simp_rw [hcongr]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hg₀_cont.intervalIntegrable s t),
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s), hint_g₀ s t]
  change h₀ t + (Φ₀ - θ + ∫ v in s..T, h₀ v) +
      (∫ u in t..T, ((∫ v in s..u, h₀ v) - θ)) +
      δ * (∫ u in s..t, (∫ v in u..T, h₀ v)) = 0
  rw [hh₀_eq t, integral_dualSliceMinimizer hδ Φ₀ θ hsT, hI₀_def, hterm3, hterm4]
  have ht_cancel :
      deriv g₀ t + (Φ₀ - θ + I₀) +
        ((deriv g₀ T - deriv g₀ t) / (1 + δ) + δ * z / (1 + δ) * (T - t)) +
        δ * (z / (1 + δ) * (t - s) - (deriv g₀ t - deriv g₀ s) / (1 + δ)) =
      Φ₀ + z + (deriv g₀ T + δ * deriv g₀ s) / (1 + δ) + δ * z * w / (1 + δ) := by
    dsimp only [z, w]; field_simp [h1.ne']; ring
  rw [ht_cancel]
  set S := Real.sinh (α * w)
  set C := Real.cosh (α * w)
  have hS_pos : 0 < S := Real.sinh_pos_iff.mpr (mul_pos hα hw)
  have hfac_ne : (1 + δ) * α * S ≠ 0 := by positivity
  suffices hmul : (Φ₀ + z + (deriv g₀ T + δ * deriv g₀ s) / (1 + δ) + δ * z * w / (1 + δ)) *
      ((1 + δ) * α * S) = 0 from (mul_eq_zero.mp hmul).resolve_right hfac_ne
  have hd_comb : (deriv g₀ T + δ * deriv g₀ s) / (1 + δ) * ((1 + δ) * α * S) =
      ((1 + δ) * θ + δ * z + z * C) + δ * (((1 + δ) * θ + δ * z) * C + z) := by
    rw [hg₀_eq, deriv_harmonicMinimizer, deriv_harmonicMinimizer]
    have hTT : α * (T - T) = 0 := by ring
    have hss : α * (s - s) = 0 := by ring
    have hTs : α * (T - s) = α * w := rfl
    rw [hTT, hss, hTs, Real.cosh_zero]
    simp only [mul_one]
    change (α * (-x + y * C) / S + δ * (α * (-x * C + y) / S)) / (1 + δ) *
        ((1 + δ) * α * S) = _
    have hstep : (α * (-x + y * C) / S + δ * (α * (-x * C + y) / S)) / (1 + δ) *
        ((1 + δ) * α * S) = α ^ 2 * ((-x + y * C) + δ * (-x * C + y)) := by
      field_simp [h1.ne', hS_pos.ne']
    rw [hstep, hα2]
    dsimp only [x, y]
    field_simp [h1.ne']; ring
  have hlin_comb : (Φ₀ + z + δ * z * w / (1 + δ)) * ((1 + δ) * α * S) =
      ((1 + δ) * Φ₀ + (1 + δ + δ * w) * z) * α * S := by
    field_simp [h1.ne']; ring
  have hsplit_mul : (Φ₀ + z + (deriv g₀ T + δ * deriv g₀ s) / (1 + δ) + δ * z * w / (1 + δ)) *
      ((1 + δ) * α * S) =
      (Φ₀ + z + δ * z * w / (1 + δ)) * ((1 + δ) * α * S) +
        (deriv g₀ T + δ * deriv g₀ s) / (1 + δ) * ((1 + δ) * α * S) := by ring
  rw [hsplit_mul, hlin_comb, hd_comb]
  have hden_ne := feedbackDenomCoeff_ne_zero hδ hw
  have hI₀_eq : feedbackDenomCoeff δ w * I₀ = feedbackNumerCoeff δ w * θ - Φ₀ := by
    rw [← hI₀_def]; exact mul_div_cancel₀ _ hden_ne
  have hnum_sinh := feedbackNumerCoeff_mul_sinh hδ w
  have hden_sinh := feedbackDenomCoeff_mul_sinh hδ hw.ne'
  rw [hedgingValueKernelDenom_def] at hden_sinh
  change feedbackNumerCoeff δ w * ((1 + δ) * α * S) =
      (1 + δ + δ * w) * α * S + (1 - δ) * (C - 1) at hnum_sinh
  change feedbackDenomCoeff δ w * ((1 + δ) * α * S) =
      α * (1 + δ + δ * w) * S + (1 + δ ^ 2) * C + 2 * δ at hden_sinh
  dsimp only [z]
  linear_combination (1 + δ) * α * S * hI₀_eq - I₀ * hden_sinh + θ * hnum_sinh

/-- Exact $L^2[s, T]$ quadratic decomposition of `dualSliceFunctional`: for any $h \in L^2[s, T]$,
`dualSliceFunctional δ Φ₀ θ s T h = dualSliceFunctional δ Φ₀ θ s T ĥ +
  dualSliceFunctional δ 0 0 s T (h - ĥ)`. -/
theorem dualSliceFunctional_eq_add_sub {δ : ℝ} (hδ : 0 < δ) (Φ₀ θ : ℝ) {s T : ℝ}
    (hsT : s < T) {h : ℝ → ℝ} (hh : MemLp h 2 (volume.restrict (Icc s T))) :
    dualSliceFunctional δ Φ₀ θ s T h =
      dualSliceFunctional δ Φ₀ θ s T (dualSliceMinimizer δ Φ₀ θ s T) +
        dualSliceFunctional δ 0 0 s T (fun t ↦ h t - dualSliceMinimizer δ Φ₀ θ s T t) := by
  let h₀ := dualSliceMinimizer δ Φ₀ θ s T
  let η : ℝ → ℝ := fun t ↦ h t - h₀ t
  have hh₀_lp : MemLp h₀ 2 (volume.restrict (Icc s T)) := memLp_dualSliceMinimizer δ Φ₀ θ s T
  have hη_lp : MemLp η 2 (volume.restrict (Icc s T)) := hh.sub hh₀_lp
  have hh₀_cont : Continuous h₀ := (contDiff_dualSliceMinimizer δ Φ₀ θ s T (n := 0)).continuous
  have hint_h₀ : IntervalIntegrable h₀ volume s T := hh₀_cont.intervalIntegrable s T
  have hint_η : IntervalIntegrable η volume s T := intervalIntegrable_of_memLp_two hsT.le hη_lp
  let E : ℝ → ℝ := fun t ↦ ∫ v in s..t, η v
  have hE_ac : AbsolutelyContinuousOnInterval E s T :=
    hint_η.absolutelyContinuousOnInterval_intervalIntegral (c := s) (by simp)
  have hEs : E s = 0 := by simp [E]
  have hE_cont : ContinuousOn E (Icc s T) := by
    simpa [uIcc_of_le hsT.le] using hE_ac.continuousOn
  have hdE_ae : ∀ᵐ t, t ∈ uIcc s T → deriv E t = η t := by
    filter_upwards [hint_η.ae_hasDerivAt_integral] with t ht ht_mem
    exact (ht ht_mem s (by simp)).deriv
  have htot_split : ∫ t in s..T, h t = (∫ t in s..T, h₀ t) + E T := by
    have heq : h = fun t ↦ h₀ t + η t := by ext t; simp [η]
    rw [heq, intervalIntegral.integral_add hint_h₀ hint_η]
  have hint_h₀2 := intervalIntegrable_sq_of_memLp_two hsT.le hh₀_lp
  have hint_η2 := intervalIntegrable_sq_of_memLp_two hsT.le hη_lp
  have hint_h₀η := intervalIntegrable_mul_of_memLp_two hsT.le hh₀_lp hη_lp
  have hsq_split : ∫ t in s..T, (h t) ^ 2 =
      (∫ t in s..T, (h₀ t) ^ 2) + 2 * (∫ t in s..T, h₀ t * η t) + (∫ t in s..T, (η t) ^ 2) := by
    have hpt : ∀ t ∈ uIcc s T, (h t) ^ 2 = (h₀ t) ^ 2 + 2 * (h₀ t * η t) + (η t) ^ 2 :=
      fun _ _ ↦ by dsimp only [η]; ring
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_add (hint_h₀2.add (hint_h₀η.const_mul 2)) hint_η2,
      intervalIntegral.integral_add hint_h₀2 (hint_h₀η.const_mul 2),
      intervalIntegral.integral_const_mul]
  let f₀ : ℝ → ℝ := fun t ↦ (∫ v in s..t, h₀ v) - θ
  have hf₀_cd : ContDiff ℝ 1 f₀ := by
    have heq : f₀ = fun t ↦ dualSliceAntideriv δ Φ₀ θ s T t -
        dualSliceAntideriv δ Φ₀ θ s T s - θ := by
      ext t; dsimp only [f₀, h₀]; rw [integral_dualSliceMinimizer_sub]
    rw [heq]
    exact ((contDiff_harmonicMinimizer _ _ _ _ _).sub contDiff_const).sub contDiff_const
  let G : ℝ → ℝ := fun t ↦ ∫ u in t..T, f₀ u
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (-f₀ t) t := by
    intro t
    have h := intervalIntegral.integral_hasStrictDerivAt_right
      (hf₀_cd.continuous.intervalIntegrable T t)
      (hf₀_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
      hf₀_cd.continuous.continuousAt
    have heq : G = fun x ↦ -(∫ u in T..x, f₀ u) := by
      ext x; exact intervalIntegral.integral_symm T x
    rw [heq]; exact h.hasDerivAt.neg
  have hG_cd : ContDiff ℝ 1 G := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hG_deriv t).differentiableAt, ?_⟩
    have heq : deriv G = fun t ↦ -f₀ t := by ext t; exact (hG_deriv t).deriv
    rw [heq]; exact hf₀_cd.continuous.neg
  have hG_ac : AbsolutelyContinuousOnInterval G s T :=
    hG_cd.contDiffOn.absolutelyContinuousOnInterval
  have hGT : G T = 0 := by simp [G]
  have hfwd_ibp : ∫ t in s..T, f₀ t * E t = ∫ t in s..T, G t * η t := by
    have hibp := hG_ac.integral_mul_deriv_eq_deriv_mul hE_ac
    rw [hGT, hEs, zero_mul, mul_zero, sub_self, zero_sub] at hibp
    have hderiv_congr : ∫ t in s..T, deriv G t * E t = -(∫ t in s..T, f₀ t * E t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [(hG_deriv t).deriv, neg_mul]
    have hae_congr : ∫ t in s..T, G t * deriv E t = ∫ t in s..T, G t * η t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hdE_ae] with t ht ht_mem
      rw [ht (uIoc_subset_uIcc ht_mem)]
    linarith
  have hfwd_split : ∫ t in s..T, ((∫ v in s..t, h v) - θ) ^ 2 =
      (∫ t in s..T, f₀ t ^ 2) + 2 * (∫ t in s..T, G t * η t) + (∫ t in s..T, E t ^ 2) := by
    have hpt : ∀ t ∈ uIcc s T, ((∫ v in s..t, h v) - θ) ^ 2 =
        f₀ t ^ 2 + 2 * (f₀ t * E t) + E t ^ 2 := by
      intro t ht
      rw [uIcc_of_le hsT.le] at ht
      have hint_η_st := (intervalIntegrable_subintervals hsT.le hint_η ht).1
      have heq : ∫ v in s..t, h v = (∫ v in s..t, h₀ v) + E t := by
        have hh_sum : h = fun v ↦ h₀ v + η v := by ext v; simp [η]
        rw [hh_sum, intervalIntegral.integral_add (hh₀_cont.intervalIntegrable s t) hint_η_st]
      rw [heq]; dsimp only [f₀]; ring
    have hf₀_cont : ContinuousOn f₀ (Icc s T) := hf₀_cd.continuous.continuousOn
    have hint1 : IntervalIntegrable (fun t ↦ f₀ t ^ 2) volume s T :=
      (hf₀_cont.pow 2).intervalIntegrable_of_Icc hsT.le
    have hint2 : IntervalIntegrable (fun t ↦ f₀ t * E t) volume s T :=
      (hf₀_cont.mul hE_cont).intervalIntegrable_of_Icc hsT.le
    have hint3 : IntervalIntegrable (fun t ↦ E t ^ 2) volume s T :=
      (hE_cont.pow 2).intervalIntegrable_of_Icc hsT.le
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_add (hint1.add (hint2.const_mul 2)) hint3,
      intervalIntegral.integral_add hint1 (hint2.const_mul 2),
      intervalIntegral.integral_const_mul, hfwd_ibp]
  let b₀ : ℝ → ℝ := fun t ↦ ∫ v in t..T, h₀ v
  have hb₀_cd : ContDiff ℝ 1 b₀ := by
    have heq : b₀ = fun t ↦ dualSliceAntideriv δ Φ₀ θ s T T -
        dualSliceAntideriv δ Φ₀ θ s T t := by
      ext t; dsimp only [b₀, h₀]; rw [integral_dualSliceMinimizer_sub]
    rw [heq]; exact contDiff_const.sub (contDiff_harmonicMinimizer _ _ _ _ _)
  let H : ℝ → ℝ := fun t ↦ ∫ u in s..t, b₀ u
  have hH_deriv : ∀ t : ℝ, HasDerivAt H (b₀ t) t := fun t ↦
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hb₀_cd.continuous.intervalIntegrable s t)
      (hb₀_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
      hb₀_cd.continuous.continuousAt).hasDerivAt
  have hH_cd : ContDiff ℝ 1 H := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hH_deriv t).differentiableAt, ?_⟩
    have heq : deriv H = b₀ := by ext t; exact (hH_deriv t).deriv
    rw [heq]; exact hb₀_cd.continuous
  have hH_ac : AbsolutelyContinuousOnInterval H s T :=
    hH_cd.contDiffOn.absolutelyContinuousOnInterval
  have hHs : H s = 0 := by simp [H]
  have hbwd_ibp : ∫ t in s..T, b₀ t * (E T - E t) = ∫ t in s..T, H t * η t := by
    have hibp := hH_ac.integral_mul_deriv_eq_deriv_mul hE_ac
    rw [hHs, zero_mul, sub_zero] at hibp
    have hae_congr : ∫ t in s..T, H t * deriv E t = ∫ t in s..T, H t * η t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hdE_ae] with t ht ht_mem
      rw [ht (uIoc_subset_uIcc ht_mem)]
    have hb₀_cont : ContinuousOn b₀ (Icc s T) := hb₀_cd.continuous.continuousOn
    have hint_b₀ : IntervalIntegrable b₀ volume s T := hb₀_cont.intervalIntegrable_of_Icc hsT.le
    have hint_b₀E : IntervalIntegrable (fun t ↦ b₀ t * E t) volume s T :=
      (hb₀_cont.mul hE_cont).intervalIntegrable_of_Icc hsT.le
    have hsplit : ∫ t in s..T, b₀ t * (E T - E t) =
        H T * E T - ∫ t in s..T, deriv H t * E t := by
      have hpt : ∀ t ∈ uIcc s T, b₀ t * (E T - E t) = b₀ t * E T - deriv H t * E t := fun t _ ↦ by
        rw [(hH_deriv t).deriv]; ring
      rw [intervalIntegral.integral_congr hpt,
        intervalIntegral.integral_sub (hint_b₀.mul_const (E T))
          (by simpa [show deriv H = b₀ by ext x; exact (hH_deriv x).deriv] using hint_b₀E),
        intervalIntegral.integral_mul_const]
    linarith
  have hbwd_split : ∫ t in s..T, (∫ v in t..T, h v) ^ 2 =
      (∫ t in s..T, b₀ t ^ 2) + 2 * (∫ t in s..T, H t * η t) +
        (∫ t in s..T, (∫ v in t..T, η v) ^ 2) := by
    have hF_eq : ∀ t ∈ Icc s T, ∫ v in t..T, η v = E T - E t := by
      intro t ht
      obtain ⟨hint_st, hint_tT⟩ := intervalIntegrable_subintervals hsT.le hint_η ht
      have hadj := intervalIntegral.integral_add_adjacent_intervals hint_st hint_tT
      dsimp only [E]; linarith
    have hpt : ∀ t ∈ uIcc s T, (∫ v in t..T, h v) ^ 2 =
        b₀ t ^ 2 + 2 * (b₀ t * (E T - E t)) + (E T - E t) ^ 2 := by
      intro t ht
      rw [uIcc_of_le hsT.le] at ht
      have hint_tT := (intervalIntegrable_subintervals hsT.le hint_η ht).2
      have heq : ∫ v in t..T, h v = b₀ t + (E T - E t) := by
        have hh_sum : h = fun v ↦ h₀ v + η v := by ext v; simp [η]
        rw [hh_sum, intervalIntegral.integral_add (hh₀_cont.intervalIntegrable t T) hint_tT,
          hF_eq t ht]
      rw [heq]; ring
    have hb₀_cont : ContinuousOn b₀ (Icc s T) := hb₀_cd.continuous.continuousOn
    have hF_cont : ContinuousOn (fun t ↦ E T - E t) (Icc s T) := continuousOn_const.sub hE_cont
    have hint1 : IntervalIntegrable (fun t ↦ b₀ t ^ 2) volume s T :=
      (hb₀_cont.pow 2).intervalIntegrable_of_Icc hsT.le
    have hint2 : IntervalIntegrable (fun t ↦ b₀ t * (E T - E t)) volume s T :=
      (hb₀_cont.mul hF_cont).intervalIntegrable_of_Icc hsT.le
    have hint3 : IntervalIntegrable (fun t ↦ (E T - E t) ^ 2) volume s T :=
      (hF_cont.pow 2).intervalIntegrable_of_Icc hsT.le
    have hF2_congr : ∫ t in s..T, (E T - E t) ^ 2 = ∫ t in s..T, (∫ v in t..T, η v) ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hsT.le] at ht; rw [hF_eq t ht]
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_add (hint1.add (hint2.const_mul 2)) hint3,
      intervalIntegral.integral_add hint1 (hint2.const_mul 2),
      intervalIntegral.integral_const_mul, hbwd_ibp, hF2_congr]
  have hcross_zero :
      (Φ₀ - θ + ∫ t in s..T, h₀ t) * E T + (∫ t in s..T, h₀ t * η t) +
        (∫ t in s..T, G t * η t) + δ * (∫ t in s..T, H t * η t) = 0 := by
    have hE_tot : (Φ₀ - θ + ∫ t in s..T, h₀ t) * E T =
        ∫ t in s..T, (Φ₀ - θ + ∫ v in s..T, h₀ v) * η t := by
      rw [intervalIntegral.integral_const_mul]
    have hint_c : IntervalIntegrable (fun t ↦ (Φ₀ - θ + ∫ v in s..T, h₀ v) * η t) volume s T :=
      hint_η.const_mul _
    have hint_Gη := intervalIntegrable_mul_of_memLp_two hsT.le
      (memLp_two_of_continuousOn_Icc hG_cd.continuous.continuousOn) hη_lp
    have hint_Hη := intervalIntegrable_mul_of_memLp_two hsT.le
      (memLp_two_of_continuousOn_Icc hH_cd.continuous.continuousOn) hη_lp
    rw [hE_tot, ← intervalIntegral.integral_const_mul δ,
      ← intervalIntegral.integral_add hint_c hint_h₀η,
      ← intervalIntegral.integral_add (hint_c.add hint_h₀η) hint_Gη,
      ← intervalIntegral.integral_add ((hint_c.add hint_h₀η).add hint_Gη) (hint_Hη.const_mul δ)]
    have hzero_integrand : ∀ t ∈ uIcc s T,
        ((Φ₀ - θ + ∫ v in s..T, h₀ v) * η t + h₀ t * η t + G t * η t + δ * (H t * η t)) = 0 := by
      intro t _
      have hel := eulerLagrange_dualSliceMinimizer hδ Φ₀ θ hsT t
      have hfactor : (Φ₀ - θ + ∫ v in s..T, h₀ v) * η t + h₀ t * η t + G t * η t +
          δ * (H t * η t) =
          (h₀ t + (Φ₀ - θ + ∫ v in s..T, h₀ v) + G t + δ * H t) * η t := by ring
      rw [hfactor, hel, zero_mul]
    rw [intervalIntegral.integral_congr hzero_integrand, intervalIntegral.integral_zero]
  change dualSliceFunctional δ Φ₀ θ s T h =
    dualSliceFunctional δ Φ₀ θ s T h₀ + dualSliceFunctional δ 0 0 s T η
  rw [dualSliceFunctional_def δ Φ₀ θ s T h, dualSliceFunctional_def δ Φ₀ θ s T h₀,
    dualSliceFunctional_def δ 0 0 s T η]
  simp only [sub_zero, sub_self, zero_mul, zero_add]
  change (Φ₀ - θ) * (∫ t in s..T, h t) + 1 / 2 * (∫ t in s..T, h t) ^ 2 +
      1 / 2 * (∫ t in s..T, h t ^ 2) + 1 / 2 * (∫ t in s..T, ((∫ v in s..t, h v) - θ) ^ 2) +
      δ / 2 * (∫ t in s..T, (∫ v in t..T, h v) ^ 2) =
    ((Φ₀ - θ) * (∫ t in s..T, h₀ t) + 1 / 2 * (∫ t in s..T, h₀ t) ^ 2 +
      1 / 2 * (∫ t in s..T, h₀ t ^ 2) + 1 / 2 * (∫ t in s..T, f₀ t ^ 2) +
      δ / 2 * (∫ t in s..T, b₀ t ^ 2)) +
      (1 / 2 * E T ^ 2 + 1 / 2 * (∫ t in s..T, η t ^ 2) + 1 / 2 * (∫ t in s..T, E t ^ 2) +
        δ / 2 * (∫ t in s..T, (∫ v in t..T, η v) ^ 2))
  rw [htot_split, hsq_split, hfwd_split, hbwd_split]
  linear_combination hcross_zero

/-- Nonnegativity of the homogeneous quadratic part `dualSliceFunctional δ 0 0 s T η` (`0 ≤ δ`,
`s ≤ T`). -/
theorem dualSliceFunctional_zero_zero_nonneg {δ : ℝ} (hδ : 0 ≤ δ) {s T : ℝ} (hsT : s ≤ T)
    (η : ℝ → ℝ) :
    0 ≤ dualSliceFunctional δ 0 0 s T η := by
  rw [dualSliceFunctional_def]
  simp only [sub_self, sub_zero, zero_mul, zero_add]
  have h0 : 0 ≤ (1 / 2 : ℝ) * (∫ t in s..T, η t) ^ 2 := by positivity
  have h1 : 0 ≤ (1 / 2 : ℝ) * ∫ t in s..T, (η t) ^ 2 :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hsT fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ (1 / 2 : ℝ) * ∫ t in s..T, (∫ v in s..t, η v) ^ 2 :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hsT fun _ _ ↦ sq_nonneg _)
  have h3 : 0 ≤ (δ / 2) * ∫ t in s..T, (∫ v in t..T, η v) ^ 2 :=
    mul_nonneg (by linarith) (intervalIntegral.integral_nonneg hsT fun _ _ ↦ sq_nonneg _)
  linarith

/-- Exact evaluation of `dualSliceFunctional` at `dualSliceMinimizer` (`0 < δ`, `s < T`). -/
theorem dualSliceFunctional_dualSliceMinimizer {δ : ℝ} (hδ : 0 < δ) (Φ₀ θ : ℝ) {s T : ℝ}
    (hsT : s < T) :
    dualSliceFunctional δ Φ₀ θ s T (dualSliceMinimizer δ Φ₀ θ s T) =
      dualSliceMinValue δ Φ₀ θ (T - s) := by
  let h₀ := dualSliceMinimizer δ Φ₀ θ s T
  have h0_mem : MemLp (fun _ : ℝ ↦ (0 : ℝ)) 2 (volume.restrict (Icc s T)) :=
    memLp_two_of_continuousOn_Icc continuousOn_const
  have horth := dualSliceFunctional_eq_add_sub hδ Φ₀ θ hsT h0_mem
  have hval0 : dualSliceFunctional δ Φ₀ θ s T (fun _ ↦ 0) = (1 / 2 : ℝ) * (T - s) * θ ^ 2 := by
    rw [dualSliceFunctional_def]
    simp only [intervalIntegral.integral_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_sub, even_two, Even.neg_pow,
      intervalIntegral.integral_const, smul_eq_mul, add_zero, zero_add]
    ring
  have hneg_even : dualSliceFunctional δ 0 0 s T (fun t ↦ 0 - h₀ t) =
      dualSliceFunctional δ 0 0 s T h₀ := by
    rw [dualSliceFunctional_def, dualSliceFunctional_def]
    simp only [zero_sub, sub_zero, zero_mul, zero_add, intervalIntegral.integral_neg, even_two,
      Even.neg_pow]
  have hlin_formula : dualSliceFunctional δ Φ₀ θ s T h₀ =
      (1 / 2 : ℝ) * (T - s) * θ ^ 2 +
        (1 / 2 : ℝ) * ((Φ₀ - θ) * (∫ t in s..T, h₀ t) -
          θ * ∫ t in s..T, (∫ v in s..t, h₀ v)) := by
    have hint_run : IntervalIntegrable (fun t ↦ ∫ v in s..t, h₀ v) volume s T := by
      have heq : (fun t ↦ ∫ v in s..t, h₀ v) =
          fun t ↦ dualSliceAntideriv δ Φ₀ θ s T t - dualSliceAntideriv δ Φ₀ θ s T s := by
        ext t; exact integral_dualSliceMinimizer_sub δ Φ₀ θ s T s t
      rw [heq]
      exact ((contDiff_harmonicMinimizer _ _ _ _ _ (n := 0)).continuous.sub
        continuous_const).intervalIntegrable s T
    have hint_run2 : IntervalIntegrable (fun t ↦ (∫ v in s..t, h₀ v) ^ 2) volume s T := by
      have heq : (fun t ↦ (∫ v in s..t, h₀ v) ^ 2) =
          fun t ↦ (dualSliceAntideriv δ Φ₀ θ s T t - dualSliceAntideriv δ Φ₀ θ s T s) ^ 2 := by
        ext t; dsimp only [h₀]; rw [integral_dualSliceMinimizer_sub]
      rw [heq]
      exact (((contDiff_harmonicMinimizer _ _ _ _ _ (n := 0)).continuous.sub
        continuous_const).pow 2).intervalIntegrable s T
    have hexp_f : ∫ t in s..T, ((∫ v in s..t, h₀ v) - θ) ^ 2 =
        (∫ t in s..T, (∫ v in s..t, h₀ v) ^ 2) -
          2 * θ * (∫ t in s..T, (∫ v in s..t, h₀ v)) + (T - s) * θ ^ 2 := by
      have hpt : ∀ t ∈ uIcc s T, ((∫ v in s..t, h₀ v) - θ) ^ 2 =
          (∫ v in s..t, h₀ v) ^ 2 - 2 * θ * (∫ v in s..t, h₀ v) + θ ^ 2 := fun _ _ ↦ by ring
      rw [intervalIntegral.integral_congr hpt,
        intervalIntegral.integral_add (hint_run2.sub (hint_run.const_mul (2 * θ)))
          intervalIntegrable_const,
        intervalIntegral.integral_sub hint_run2 (hint_run.const_mul (2 * θ)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    change (dualSliceFunctional δ Φ₀ θ s T fun _ ↦ 0) =
      dualSliceFunctional δ Φ₀ θ s T h₀ + dualSliceFunctional δ 0 0 s T (fun t ↦ 0 - h₀ t) at horth
    rw [hval0, hneg_even] at horth
    rw [dualSliceFunctional_def δ Φ₀ θ s T h₀] at horth ⊢
    rw [dualSliceFunctional_def δ 0 0 s T h₀] at horth
    simp only [sub_self, sub_zero, zero_mul, zero_add] at horth
    rw [hexp_f] at horth ⊢
    linarith
  let u := T - s
  have hu : 0 < u := sub_pos.mpr hsT
  have h1 : 0 < 1 + δ := by linarith
  let α := Real.sqrt (1 + δ)
  have hα : 0 < α := Real.sqrt_pos.mpr h1
  have hα2 : α ^ 2 = 1 + δ := Real.sq_sqrt h1.le
  obtain ⟨I₀, hI₀_def⟩ : ∃ I₀,
      (feedbackNumerCoeff δ u * θ - Φ₀) / feedbackDenomCoeff δ u = I₀ := ⟨_, rfl⟩
  let z := I₀ - θ
  let x := -θ - δ * z / (1 + δ)
  let y := z / (1 + δ)
  have hint_g₀_total : ∫ t in s..T, harmonicMinimizer α s T x y t =
      (x + y) * (Real.cosh (α * u) - 1) / (α * Real.sinh (α * u)) := by
    have hs_ne : Real.sinh (α * u) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hα hu)).ne'
    have hderiv_g : ∀ t : ℝ, HasDerivAt
        (fun r ↦ (-x * Real.cosh (α * (T - r)) + y * Real.cosh (α * (r - s))) /
          (α * Real.sinh (α * u)))
        (harmonicMinimizer α s T x y t) t := by
      intro t
      have hnum := ((hasDerivAt_mul_sub_right α T t).cosh.const_mul (-x)).add
        ((hasDerivAt_mul_sub_left α s t).cosh.const_mul y)
      rw [harmonicMinimizer_def]
      exact (hnum.div_const (α * Real.sinh (α * u))).congr_deriv (by
        change _ = (x * Real.sinh (α * (T - t)) + y * Real.sinh (α * (t - s))) / Real.sinh (α * u)
        field_simp [hα.ne', hs_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv_g t)
      ((contDiff_harmonicMinimizer α s T x y (n := 0)).continuous.intervalIntegrable s T)]
    have hTT : α * (T - T) = 0 := by ring
    have hss : α * (s - s) = 0 := by ring
    have hTs : α * (T - s) = α * u := rfl
    rw [hTT, hss, hTs, Real.cosh_zero]
    field_simp [hα.ne', hs_ne]; ring
  have hint_run_val : ∫ t in s..T, (∫ v in s..t, h₀ v) =
      u * (θ + δ * z / (1 + δ)) +
        (x + y) * (Real.cosh (α * u) - 1) / (α * Real.sinh (α * u)) := by
    have hpt : ∀ t : ℝ, ∫ v in s..t, h₀ v =
        (θ + δ * z / (1 + δ)) + harmonicMinimizer α s T x y t := by
      intro t
      dsimp only [h₀]
      rw [integral_dualSliceMinimizer_sub]
      dsimp only [dualSliceAntideriv]
      change harmonicMinimizer α s T _ _ t - harmonicMinimizer α s T _ _ s = _
      rw [show (feedbackNumerCoeff δ (T - s) * θ - Φ₀) / feedbackDenomCoeff δ (T - s) = I₀
        from hI₀_def]
      change harmonicMinimizer α s T x y t - harmonicMinimizer α s T x y s = _
      rw [harmonicMinimizer_left hα hsT]
      dsimp only [x]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((contDiff_harmonicMinimizer α s T x y (n := 0)).continuous.intervalIntegrable s T),
      intervalIntegral.integral_const, smul_eq_mul, hint_g₀_total]
  change dualSliceFunctional δ Φ₀ θ s T h₀ = dualSliceMinValue δ Φ₀ θ u
  rw [hlin_formula, show ∫ t in s..T, h₀ t = I₀ by
      dsimp only [h₀]; rw [integral_dualSliceMinimizer hδ Φ₀ θ hsT]; exact hI₀_def,
    hint_run_val]
  rw [dualSliceMinValue_def, riccatiQuadForm_def, riccatiP11_def, hedgingValueKernel_def,
    riccatiP12_def, riccatiP22_def]
  have hden_ne := feedbackDenomCoeff_ne_zero hδ hu
  have hD_ne := hedgingValueKernelDenom_ne_zero hδ hu.le
  have hI₀_eq : feedbackDenomCoeff δ u * I₀ = feedbackNumerCoeff δ u * θ - Φ₀ := by
    rw [← hI₀_def]; exact mul_div_cancel₀ _ hden_ne
  have hnum_sinh := feedbackNumerCoeff_mul_sinh hδ u
  have hden_sinh := feedbackDenomCoeff_mul_sinh hδ hu.ne'
  set D := hedgingValueKernelDenom δ u
  have hD_def : D = α * (1 + δ + δ * u) * Real.sinh (α * u) +
      (1 + δ ^ 2) * Real.cosh (α * u) + 2 * δ := hedgingValueKernelDenom_def δ u
  change _ =
    (1 / 2 : ℝ) * (α * (Real.sinh (α * u) + α * (1 + δ + δ * u) * Real.cosh (α * u)) / D - 1) *
        θ ^ 2 +
      ((1 + δ + δ * u) * α * Real.sinh (α * u) + (1 - δ) * (Real.cosh (α * u) - 1)) / D * θ * Φ₀ +
      (1 / 2 : ℝ) * (-((1 + δ) * α * Real.sinh (α * u)) / D) * Φ₀ ^ 2
  set S := Real.sinh (α * u)
  set C := Real.cosh (α * u)
  have hcs : C ^ 2 - S ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (α * u)
  have hS_ne : S ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hα hu)).ne'
  have hI₀_D : D * I₀ =
      ((1 + δ + δ * u) * α * S + (1 - δ) * (C - 1)) * θ - (1 + δ) * α * S * Φ₀ := by
    change feedbackNumerCoeff δ u * ((1 + δ) * α * S) =
      (1 + δ + δ * u) * α * S + (1 - δ) * (C - 1) at hnum_sinh
    change feedbackDenomCoeff δ u * ((1 + δ) * α * S) = D at hden_sinh
    calc D * I₀
        = feedbackDenomCoeff δ u * ((1 + δ) * α * S) * I₀ := by rw [← hden_sinh]
      _ = (feedbackDenomCoeff δ u * I₀) * ((1 + δ) * α * S) := by ring
      _ = (feedbackNumerCoeff δ u * θ - Φ₀) * ((1 + δ) * α * S) := by rw [hI₀_eq]
      _ = feedbackNumerCoeff δ u * ((1 + δ) * α * S) * θ - (1 + δ) * α * S * Φ₀ := by ring
      _ = ((1 + δ + δ * u) * α * S + (1 - δ) * (C - 1)) * θ - (1 + δ) * α * S * Φ₀ := by
          rw [hnum_sinh]
  dsimp only [x, y, z]
  change (1 / 2 : ℝ) * u * θ ^ 2 +
      (1 / 2 : ℝ) * ((Φ₀ - θ) * I₀ -
        θ * (u * (θ + δ * (I₀ - θ) / (1 + δ)) +
          (-θ - δ * (I₀ - θ) / (1 + δ) + (I₀ - θ) / (1 + δ)) * (C - 1) / (α * S))) = _
  field_simp [h1.ne', hα.ne', hS_ne, hD_ne]
  rw [hD_def] at hI₀_D ⊢
  linear_combination
    (-(1 + δ + δ * u) * α * S * θ - (1 - δ) * (C - 1) * θ + (1 + δ) * α * S * Φ₀) * hI₀_D +
      θ ^ 2 * ((-S ^ 2 - α * S * C - δ * S ^ 2 - 2 * δ * α * S * C - δ * u * α * S * C -
        δ ^ 2 * α * S * C - δ ^ 2 * u * α * S * C) * hα2 +
        (1 + 2 * δ + δ ^ 2) * hcs)

/-- Exact equality `riccatiQuadForm δ (T - s) θ Φ₀ = dualSliceFunctional δ Φ₀ θ s T ĥ` (`0 < δ`,
`s < T`). -/
theorem riccatiQuadForm_eq_dualSliceFunctional_minimizer {δ : ℝ} (hδ : 0 < δ) (Φ₀ θ : ℝ)
    {s T : ℝ} (hsT : s < T) :
    riccatiQuadForm δ (T - s) θ Φ₀ =
      dualSliceFunctional δ Φ₀ θ s T (dualSliceMinimizer δ Φ₀ θ s T) :=
  (dualSliceFunctional_dualSliceMinimizer hδ Φ₀ θ hsT).symm

/-- Global minimality of `dualSliceMinValue δ Φ₀ θ (T - s)` over all $h \in L^2[s, T]$ (`0 < δ`,
`s < T`). -/
theorem dualSliceMinValue_le_dualSliceFunctional {δ : ℝ} (hδ : 0 < δ) (Φ₀ θ : ℝ) {s T : ℝ}
    (hsT : s < T) {h : ℝ → ℝ} (hh : MemLp h 2 (volume.restrict (Icc s T))) :
    dualSliceMinValue δ Φ₀ θ (T - s) ≤ dualSliceFunctional δ Φ₀ θ s T h := by
  rw [dualSliceFunctional_eq_add_sub hδ Φ₀ θ hsT hh,
    dualSliceFunctional_dualSliceMinimizer hδ Φ₀ θ hsT]
  linarith [dualSliceFunctional_zero_zero_nonneg hδ.le hsT.le
    (fun t ↦ h t - dualSliceMinimizer δ Φ₀ θ s T t)]

/-- Almost-everywhere uniqueness on $[s, T]$ of the $L^2[s, T]$ minimizer of
`dualSliceFunctional δ Φ₀ θ s T` (`0 < δ`, `s < T`). -/
theorem ae_eq_dualSliceMinimizer_of_dualSliceFunctional_eq {δ : ℝ} (hδ : 0 < δ) (Φ₀ θ : ℝ)
    {s T : ℝ} (hsT : s < T) {h : ℝ → ℝ} (hh : MemLp h 2 (volume.restrict (Icc s T)))
    (heq : dualSliceFunctional δ Φ₀ θ s T h = dualSliceMinValue δ Φ₀ θ (T - s)) :
    h =ᵐ[volume.restrict (Icc s T)] dualSliceMinimizer δ Φ₀ θ s T := by
  let η : ℝ → ℝ := fun t ↦ h t - dualSliceMinimizer δ Φ₀ θ s T t
  have horth := dualSliceFunctional_eq_add_sub hδ Φ₀ θ hsT hh
  rw [dualSliceFunctional_dualSliceMinimizer hδ Φ₀ θ hsT] at horth
  have hq0 : dualSliceFunctional δ 0 0 s T η = 0 := by linarith
  rw [dualSliceFunctional_def] at hq0
  simp only [sub_self, sub_zero, zero_mul, zero_add] at hq0
  have h1 : 0 ≤ (1 / 2 : ℝ) * (∫ t in s..T, η t) ^ 2 := by positivity
  have h2 : 0 ≤ ∫ t in s..T, (η t) ^ 2 :=
    intervalIntegral.integral_nonneg hsT.le fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ (1 / 2 : ℝ) * ∫ t in s..T, (∫ v in s..t, η v) ^ 2 :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hsT.le fun _ _ ↦ sq_nonneg _)
  have h4 : 0 ≤ (δ / 2) * ∫ t in s..T, (∫ v in t..T, η v) ^ 2 :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hsT.le fun _ _ ↦ sq_nonneg _)
  have hint0 : ∫ t in s..T, (η t) ^ 2 = 0 := by linarith
  have hη_lp : MemLp η 2 (volume.restrict (Icc s T)) :=
    hh.sub (memLp_dualSliceMinimizer δ Φ₀ θ s T)
  filter_upwards [ae_eq_zero_Icc_of_integral_sq_eq_zero hsT.le hη_lp hint0] with t ht
  exact sub_eq_zero.mp ht

/-- Exact infimum identity for the deterministic $L^2[s, T]$ slice variational problem (`0 < δ`,
`s < T`). -/
theorem csInf_dualSliceFunctional {δ : ℝ} (hδ : 0 < δ) (Φ₀ θ : ℝ) {s T : ℝ} (hsT : s < T) :
    sInf (dualSliceFunctional δ Φ₀ θ s T '' {h | MemLp h 2 (volume.restrict (Icc s T))}) =
      dualSliceMinValue δ Φ₀ θ (T - s) := by
  have hmem : dualSliceMinValue δ Φ₀ θ (T - s) ∈
      dualSliceFunctional δ Φ₀ θ s T '' {h | MemLp h 2 (volume.restrict (Icc s T))} :=
    ⟨dualSliceMinimizer δ Φ₀ θ s T, memLp_dualSliceMinimizer δ Φ₀ θ s T,
      dualSliceFunctional_dualSliceMinimizer hδ Φ₀ θ hsT⟩
  refine le_antisymm (csInf_le ⟨dualSliceMinValue δ Φ₀ θ (T - s), ?_⟩ hmem)
    (le_csInf ⟨dualSliceMinValue δ Φ₀ θ (T - s), hmem⟩ ?_) <;>
  · rintro _ ⟨h, hh, rfl⟩
    exact dualSliceMinValue_le_dualSliceFunctional hδ Φ₀ θ hsT hh

/-- Zero-initial-share value formula: for `0 < δ` and `s ≤ T`,
`dualSliceFunctional δ 0 θ s T ĥ = (1 / 2) * hedgingValueKernel δ (T - s) * θ ^ 2`. -/
theorem dualSliceFunctional_zero_dualSliceMinimizer {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) {s T : ℝ}
    (hsT : s ≤ T) :
    dualSliceFunctional δ 0 θ s T (dualSliceMinimizer δ 0 θ s T) =
      (1 / 2 : ℝ) * hedgingValueKernel δ (T - s) * θ ^ 2 := by
  rcases hsT.eq_or_lt with rfl | hlt
  · rw [sub_self, hedgingValueKernel_zero hδ.le, dualSliceFunctional_def]
    simp
  · rw [dualSliceFunctional_dualSliceMinimizer hδ 0 θ hlt, dualSliceMinValue_def,
      riccatiQuadForm_def, riccatiP11_def]
    ring

/-- Zero-initial-share $L^2[s, T]$ infimum formula (`0 < δ`, `s < T`). -/
theorem csInf_dualSliceFunctional_zero {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) {s T : ℝ} (hsT : s < T) :
    sInf (dualSliceFunctional δ 0 θ s T '' {h | MemLp h 2 (volume.restrict (Icc s T))}) =
      (1 / 2 : ℝ) * hedgingValueKernel δ (T - s) * θ ^ 2 := by
  rw [csInf_dualSliceFunctional hδ 0 θ hsT, dualSliceMinValue_def, riccatiQuadForm_def,
    riccatiP11_def]
  ring

/-- Shifted $\theta = -1$ slice value identity on $s \le T$ (`0 < δ`) used for the volatility
integrand $\hat{l}_{\cdot, s}$ in the dual representation. -/
theorem add_half_dualSliceFunctional_zero_neg_one_dualSliceMinimizer {δ : ℝ} (hδ : 0 < δ)
    {s T : ℝ} (hsT : s ≤ T) :
    (1 / 2 : ℝ) + dualSliceFunctional δ 0 (-1) s T (dualSliceMinimizer δ 0 (-1) s T) =
      (1 / 2 : ℝ) * (hedgingValueKernel δ (T - s) + 1) := by
  rw [dualSliceFunctional_zero_dualSliceMinimizer hδ (-1) hsT]
  ring

end Papers.arxiv_2509_25472
