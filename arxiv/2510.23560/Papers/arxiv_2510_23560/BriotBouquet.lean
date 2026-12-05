module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asena Çetinkaya and Şahsene Altınkaya,
   "Briot-Bouquet differential subordinations of analytic functions involving the Mittag-Leffler
   function defined in Cardioid domain", arXiv:2510.23560 (v1), https://arxiv.org/abs/2510.23560.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2510_23560.Operators
public import PaperLib.Analysis.UnivalentFunctions.BriotBouquetExt

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cardioid Briot–Bouquet Solution and Half-Disc Subordination Theorems

Formalizes the cardioid Briot–Bouquet solution $q_c(z)$ and its half-disc rescaling
$q_c(z / 2)$, proves holomorphy, nonvanishing, the Briot–Bouquet ODE, strict derivative real-part
positivity, and Noshiro–Warschawski univalence of $q_c(z / 2)$ on $\mathbb{D}$ for every real
$c \ge 1$, and establishes the repaired Section 3 subordination theorems (Theorems 3.1, 3.2, and
3.3) on the convexity disc $|z| < 1 / 2$ from Asena Çetinkaya and Şahsene Altınkaya,
*"Briot-Bouquet differential subordinations of analytic functions involving the Mittag-Leffler
function defined in Cardioid domain"* (`arXiv:2510.23560v1`).

## Main declarations

- `cardioidBriotBouquetDenom`, `cardioidBriotBouquet`, `cardioidBriotBouquetHalf`: integral
  denominator, closed-form cardioid Briot–Bouquet solution, and half-disc rescaling.
- `briotBouquetExpKernel_cardioidMap`, `cardioidBriotBouquet_eq_briotBouquetSolution`,
  `cardioidBriotBouquetHalf_eq_briotBouquetSolution`, `cardioidBriotBouquet_ofReal_pos`,
  `hasDerivAt_cardioidBriotBouquetDenom`, `hasDerivAt_cardioidBriotBouquet_zero`: exact
  correspondence with `Complex.briotBouquetSolution`, real-axis integral formula, and derivatives.
- `re_cardioidBriotBouquetDenom_half_pos`, `differentiableOn_cardioidBriotBouquetHalf`,
  `cardioidBriotBouquetHalf_ode`, `re_deriv_cardioidBriotBouquetHalf_pos`,
  `injOn_cardioidBriotBouquetHalf_ball`: holomorphy, ODE, and Noshiro–Warschawski univalence.
- `theorem_3_1_repaired_halfDisc`, `theorem_3_2_repaired_halfDisc`,
  `theorem_3_3_repaired_halfDisc`, `exists_ne_id_theorem_3_3_hypotheses`: repaired Section 3
  theorems on $|z| < 1 / 2$ and joint non-identity inhabitation witness.

## Source correspondence

In `arXiv:2510.23560v1`:
- Section 3 (`\label{eq:q}`, `\label{eq:q22}`, `\label{eq:QQQq}`): `cardioidBriotBouquetDenom`,
  `cardioidBriotBouquet`, `cardioidBriotBouquetHalf`, `briotBouquetExpKernel_cardioidMap`,
  `cardioidBriotBouquet_eq_briotBouquetSolution`, `cardioidBriotBouquet_ofReal_pos`.
- Section 3 (`\label{thm1}`, `\label{eq:subclass22}`, `\label{thm4}`):
  `theorem_3_1_repaired_halfDisc`, `theorem_3_2_repaired_halfDisc`,
  `theorem_3_3_repaired_halfDisc`, `exists_ne_id_theorem_3_3_hypotheses`.
-/

public section

namespace Papers.arxiv_2510_23560

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval

/-! ### Private integration, derivative, and analytic helpers -/

private lemma hasDerivAt_ofReal_sq (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (u : ℂ)) u := by
  simpa using (hasDerivAt_pow 2 u).ofReal_comp
private lemma hasDerivAt_ofReal_cpow_const {u : ℝ} (hu : 0 < u) (s : ℂ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ s) (s * (u : ℂ) ^ (s - 1)) u := by
  have h1 := (Complex.hasStrictDerivAt_cpow_const (c := s) (x := (u : ℂ))
    (Or.inl (by simpa using hu))).hasDerivAt
  exact (h1.scomp u (hasDerivAt_id' u).ofReal_comp).congr_deriv (by simp [smul_eq_mul])
private lemma tendsto_cpow_zero_right {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun u : ℝ ↦ (u : ℂ) ^ s) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  simpa [Complex.zero_cpow hs_ne] using
    ((Complex.continuous_ofReal_cpow_const hs).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
private lemma intervalIntegrable_cpow_sub_one_mul {s : ℂ} (hs : 0 < s.re) {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Set.Icc 0 1)) :
    IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * φ u) volume 0 1 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hφ.norm).bddAbove
  refine ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re - 1)).mul_const
    M).mono_fun' ?_ ?_
  · have hcont : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1)) (Set.Ioo (0 : ℝ) 1) :=
      fun u hu ↦ (Complex.continuousAt_ofReal_cpow_const u (s - 1)
        (Or.inr hu.1.ne')).continuousWithinAt
    rw [uIoc_of_le zero_le_one]
    exact ((Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1))).symm ▸
      hcont.aestronglyMeasurable isOpen_Ioo.measurableSet).mul
      ((hφ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le zero_le_one] at hu
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1, sub_re, one_re]
    exact mul_le_mul_of_nonneg_left (hM ⟨u, Ioc_subset_Icc_self hu, rfl⟩)
      (Real.rpow_nonneg hu.1.le _)
private lemma intervalIntegrable_rpow_sub_one_mul {c : ℝ} (hc : 0 < c) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc 0 1)) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (c - 1) * φ u) volume 0 1 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hφ.norm).bddAbove
  refine ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < c - 1)).mul_const
    M).mono_fun' ?_ ?_
  · have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (c - 1)) (Set.Ioo (0 : ℝ) 1) :=
      fun u hu ↦ (Real.continuousAt_rpow_const u (c - 1) (Or.inl hu.1.ne')).continuousWithinAt
    rw [uIoc_of_le zero_le_one]
    exact ((Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1))).symm ▸
      hcont.aestronglyMeasurable isOpen_Ioo.measurableSet).mul
      ((hφ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le zero_le_one] at hu
    have hMu : |φ u| ≤ M := by simpa [Real.norm_eq_abs] using hM ⟨u, Ioc_subset_Icc_self hu, rfl⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.1.le _)]
    exact mul_le_mul_of_nonneg_left hMu (Real.rpow_nonneg hu.1.le _)
private lemma integral_cpow_sub_one_zero_one {s : ℂ} (hs : 0 < s.re) :
    ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (s - 1) = s⁻¹ := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  let F : ℝ → ℂ := fun u ↦ (u : ℂ) ^ s / s
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun u hu ↦ ((hasDerivAt_ofReal_cpow_const hu.1 s).div_const s).congr_deriv
      (by rw [mul_div_cancel_left₀ _ hs_ne]))
    (by simpa using intervalIntegrable_cpow_sub_one_mul hs (φ := fun _ ↦ 1) continuousOn_const)
    (by simpa [F] using (tendsto_cpow_zero_right hs).div_const s)
    (by simpa [F] using ((Complex.continuousAt_ofReal_cpow_const 1 s
      (Or.inr one_ne_zero)).div_const s).tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [sub_zero] using h
private lemma re_integral_cpow_mul {c : ℝ} (hc : 0 < c) {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Set.Icc 0 1)) :
    (∫ u in (0 : ℝ)..1, (u : ℂ) ^ ((c : ℂ) - 1) * φ u).re =
      ∫ u in (0 : ℝ)..1, u ^ (c - 1) * (φ u).re := by
  have hint := intervalIntegrable_cpow_sub_one_mul (s := (c : ℂ)) (by simpa using hc) hφ
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Complex.reCLM_apply, show (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hu.1.le, Complex.re_ofReal_mul]
private lemma im_integral_cpow_mul {c : ℝ} (hc : 0 < c) {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Set.Icc 0 1)) :
    (∫ u in (0 : ℝ)..1, (u : ℂ) ^ ((c : ℂ) - 1) * φ u).im =
      ∫ u in (0 : ℝ)..1, u ^ (c - 1) * (φ u).im := by
  have hint := intervalIntegrable_cpow_sub_one_mul (s := (c : ℂ)) (by simpa using hc) hφ
  rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Complex.imCLM_apply, show (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hu.1.le, Complex.im_ofReal_mul]
private lemma conj_integral_cpow_mul (c : ℝ) {φ₁ φ₂ : ℝ → ℂ}
    (hconj : ∀ u ∈ Set.Ioc (0 : ℝ) 1, φ₁ u = starRingEnd ℂ (φ₂ u)) :
    ∫ u in (0 : ℝ)..1, (u : ℂ) ^ ((c : ℂ) - 1) * φ₁ u =
      starRingEnd ℂ (∫ u in (0 : ℝ)..1, (u : ℂ) ^ ((c : ℂ) - 1) * φ₂ u) := by
  change _ = Complex.conjLIE.toLinearIsometry _
  rw [← Complex.conjLIE.toLinearIsometry.intervalIntegral_comp_comm]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
  rw [uIoc_of_le zero_le_one] at hu
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, Complex.conjLIE_apply, map_mul, hconj u hu]
  rw [show (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hu.1.le,
    Complex.conj_ofReal]
private lemma integral_nonpos_of_forall {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, f x ≤ 0) : ∫ x in a..b, f x ≤ 0 := by
  have h : 0 ≤ ∫ x in a..b, -f x :=
    intervalIntegral.integral_nonneg hab fun x hx ↦ neg_nonneg.mpr (hf x hx)
  rw [intervalIntegral.integral_neg] at h; linarith
private lemma dslope_cardioidMap_sub_one (w : ℂ) :
    dslope (fun v : ℂ ↦ cardioidMap v - 1) 0 w = 4 / 3 + 2 * w / 3 := by
  by_cases hw : w = 0
  · subst hw; rw [dslope_same, (by simpa using (hasDerivAt_cardioidMap 0).sub_const 1 :
      HasDerivAt (fun v : ℂ ↦ cardioidMap v - 1) (4 / 3) 0).deriv]; ring
  · rw [dslope_of_ne _ hw, slope_def_field, cardioidMap_apply, cardioidMap_zero]
    field_simp [hw]; ring
private lemma integral_cardioid_dslope (u : ℝ) (z : ℂ) :
    -z * ∫ s in u..1, dslope (fun w ↦ cardioidMap w - 1) 0 ((s : ℂ) * z) =
      -(4 * z / 3) * (1 - (u : ℂ)) - (z ^ 2 / 3) * (1 - (u : ℂ) ^ 2) := by
  have hfn : (fun s : ℝ ↦ dslope (fun w ↦ cardioidMap w - 1) 0 ((s : ℂ) * z)) =
      fun s : ℝ ↦ (4 / 3 : ℂ) + (2 * z / 3) * (s : ℂ) :=
    funext fun s ↦ by rw [dslope_cardioidMap_sub_one]; ring
  let F : ℝ → ℂ := fun s ↦ (4 / 3 : ℂ) * (s : ℂ) + (z / 3) * (s : ℂ) ^ 2
  rw [hfn, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun s _ ↦
      (((hasDerivAt_id' s).ofReal_comp.const_mul (4 / 3 : ℂ)).add
        ((hasDerivAt_ofReal_sq s).const_mul (z / 3))).congr_deriv (by push_cast; ring))
    ((by fun_prop : Continuous fun s : ℝ ↦ (4 / 3 : ℂ) + (2 * z / 3) * (s : ℂ)).intervalIntegrable
      u 1)]
  dsimp only [F]; push_cast; ring

/-! ### Part 1: Cardioid Briot–Bouquet Solution and Integral Representation -/

section CardioidBriotBouquetDefs

/-- The integral denominator of the cardioid Briot–Bouquet solution $q_c$:
`∫ u in 0..1, u ^ (c - 1) * exp (-(4 * z / 3) * (1 - u) - (z ^ 2 / 3) * (1 - u ^ 2))`. -/
noncomputable def cardioidBriotBouquetDenom (c z : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (c - 1) *
    Complex.exp (-(4 * z / 3) * (1 - (u : ℂ)) - (z ^ 2 / 3) * (1 - (u : ℂ) ^ 2))
/-- Definitional formula for `cardioidBriotBouquetDenom`. -/
theorem cardioidBriotBouquetDenom_def (c : ℂ) :
    cardioidBriotBouquetDenom c = fun z ↦
      ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (c - 1) *
        Complex.exp (-(4 * z / 3) * (1 - (u : ℂ)) - (z ^ 2 / 3) * (1 - (u : ℂ) ^ 2)) := by rfl
/-- Pointwise evaluation formula for `cardioidBriotBouquetDenom`. -/
@[grind =] theorem cardioidBriotBouquetDenom_apply (c z : ℂ) :
    cardioidBriotBouquetDenom c z =
      ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (c - 1) *
        Complex.exp (-(4 * z / 3) * (1 - (u : ℂ)) - (z ^ 2 / 3) * (1 - (u : ℂ) ^ 2)) := by rfl
/-- Evaluation at `0`: for `0 < c.re`, `cardioidBriotBouquetDenom c 0 = c⁻¹`. -/
@[simp] theorem cardioidBriotBouquetDenom_zero {c : ℂ} (hc : 0 < c.re) :
    cardioidBriotBouquetDenom c 0 = c⁻¹ := by
  simp only [cardioidBriotBouquetDenom_apply, mul_zero, zero_div, neg_zero, zero_mul,
    zero_pow two_ne_zero, sub_zero, Complex.exp_zero, mul_one]
  exact integral_cpow_sub_one_zero_one hc
/-- The closed-form cardioid Briot–Bouquet solution
$q_c(z) = z^c e^{4z/3 + z^2/3} \left(\int_0^z t^{c-1} e^{4t/3 + t^2/3}\,dt\right)^{-1} - (c - 1)$,
written globally via `cardioidBriotBouquetDenom`. -/
noncomputable def cardioidBriotBouquet (c z : ℂ) : ℂ :=
  (cardioidBriotBouquetDenom c z)⁻¹ - (c - 1)
/-- Definitional formula for `cardioidBriotBouquet`. -/
theorem cardioidBriotBouquet_def (c : ℂ) :
    cardioidBriotBouquet c = fun z ↦ (cardioidBriotBouquetDenom c z)⁻¹ - (c - 1) := by rfl
/-- Pointwise evaluation formula for `cardioidBriotBouquet`. -/
@[grind =] theorem cardioidBriotBouquet_apply (c z : ℂ) :
    cardioidBriotBouquet c z = (cardioidBriotBouquetDenom c z)⁻¹ - (c - 1) := by rfl
/-- Evaluation at `0`: for `0 < c.re`, `cardioidBriotBouquet c 0 = 1`. -/
@[simp] theorem cardioidBriotBouquet_zero {c : ℂ} (hc : 0 < c.re) :
    cardioidBriotBouquet c 0 = 1 := by
  rw [cardioidBriotBouquet_apply, cardioidBriotBouquetDenom_zero hc, inv_inv]; ring
/-- Half-disc rescaling $q_c(z / 2)$ of the cardioid Briot–Bouquet solution. -/
noncomputable def cardioidBriotBouquetHalf (c z : ℂ) : ℂ := cardioidBriotBouquet c (z / 2)
/-- Definitional formula for `cardioidBriotBouquetHalf`. -/
theorem cardioidBriotBouquetHalf_def (c : ℂ) :
    cardioidBriotBouquetHalf c = fun z ↦ cardioidBriotBouquet c (z / 2) := by rfl
/-- Pointwise evaluation formula for `cardioidBriotBouquetHalf`. -/
@[grind =] theorem cardioidBriotBouquetHalf_apply (c z : ℂ) :
    cardioidBriotBouquetHalf c z = cardioidBriotBouquet c (z / 2) := by rfl
/-- Evaluation at `0`: for `0 < c.re`, `cardioidBriotBouquetHalf c 0 = 1`. -/
@[simp] theorem cardioidBriotBouquetHalf_zero {c : ℂ} (hc : 0 < c.re) :
    cardioidBriotBouquetHalf c 0 = 1 := by
  rw [cardioidBriotBouquetHalf_apply, zero_div, cardioidBriotBouquet_zero hc]
/-- Exact exponential kernel $H(z) = z e^{4 z / 3 + z ^ 2 / 3}$ for `cardioidMap`. -/
theorem briotBouquetExpKernel_cardioidMap (z : ℂ) :
    briotBouquetExpKernel cardioidMap z = z * Complex.exp (4 * z / 3 + z ^ 2 / 3) := by
  rw [briotBouquetExpKernel_apply]
  have h0 := integral_cardioid_dslope 0 z; push_cast at h0
  rw [show z * ∫ s in (0 : ℝ)..1, dslope (fun w ↦ cardioidMap w - 1) 0 ((s : ℂ) * z) =
    4 * z / 3 + z ^ 2 / 3 by linear_combination -h0]
/-- Exact identification of `cardioidBriotBouquet c` with `Complex.briotBouquetSolution`. -/
theorem cardioidBriotBouquet_eq_briotBouquetSolution (c z : ℂ) :
    cardioidBriotBouquet c z = briotBouquetSolution 1 (c - 1) cardioidMap z := by
  rw [cardioidBriotBouquet_apply, briotBouquetSolution_apply, briotBouquetDenom_apply,
    cardioidBriotBouquetDenom_apply, div_one, one_mul,
    show (1 : ℂ) + (c - 1) - 1 = c - 1 by ring]
  congr 2; refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [show -(1 : ℂ) * z * ∫ s in u..1, dslope (fun w ↦ cardioidMap w - 1) 0 ((s : ℂ) * z) =
    -z * ∫ s in u..1, dslope (fun w ↦ cardioidMap w - 1) 0 ((s : ℂ) * z) by ring,
    integral_cardioid_dslope]
/-- Exact identification of `cardioidBriotBouquetHalf c` with `Complex.briotBouquetSolution`. -/
theorem cardioidBriotBouquetHalf_eq_briotBouquetSolution (c z : ℂ) :
    cardioidBriotBouquetHalf c z = briotBouquetSolution 1 (c - 1) cardioidHalfMap z := by
  rw [cardioidBriotBouquetHalf_apply, cardioidBriotBouquet_apply, briotBouquetSolution_apply,
    briotBouquetDenom_apply, cardioidBriotBouquetDenom_apply, div_one, one_mul,
    show (1 : ℂ) + (c - 1) - 1 = c - 1 by ring]
  have hd : ∀ w : ℂ, dslope (fun v ↦ cardioidHalfMap v - 1) 0 w =
      (1 / 2 : ℂ) * dslope (fun v ↦ cardioidMap v - 1) 0 (w / 2) := fun w ↦ by
    by_cases hw : w = 0
    · subst hw; rw [dslope_cardioidMap_sub_one, dslope_same,
        (by simpa using (hasDerivAt_cardioidHalfMap 0).sub_const 1 :
          HasDerivAt (fun v : ℂ ↦ cardioidHalfMap v - 1) (2 / 3) 0).deriv]; ring
    · rw [dslope_of_ne _ hw, slope_def_field, cardioidHalfMap_eq_poly, cardioidHalfMap_zero,
        dslope_cardioidMap_sub_one]; field_simp [hw]; ring
  congr 2; refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hint : ∫ s in u..1, dslope (fun w ↦ cardioidHalfMap w - 1) 0 ((s : ℂ) * z) =
      (1 / 2 : ℂ) * ∫ s in u..1, dslope (fun w ↦ cardioidMap w - 1) 0 ((s : ℂ) * (z / 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [hd, mul_div_assoc]
  rw [hint, show -(1 : ℂ) * z * ((1 / 2 : ℂ) *
      ∫ s in u..1, dslope (fun w ↦ cardioidMap w - 1) 0 ((s : ℂ) * (z / 2))) =
      -(z / 2) * ∫ s in u..1, dslope (fun w ↦ cardioidMap w - 1) 0 ((s : ℂ) * (z / 2)) by ring,
    integral_cardioid_dslope]
/-- Positive real-axis integral representation matching the paper's explicit formula
$q_c(x) = x^c e^{4x/3 + x^2/3} \left(\int_0^x t^{c-1} e^{4t/3 + t^2/3}\,dt\right)^{-1} - c + 1$
for `0 < x < 1`. -/
theorem cardioidBriotBouquet_ofReal_pos {c : ℂ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    cardioidBriotBouquet c x =
      (x : ℂ) ^ c * Complex.exp (4 * (x : ℂ) / 3 + (x : ℂ) ^ 2 / 3) *
        (∫ t in (0 : ℝ)..x, (t : ℂ) ^ (c - 1) *
          Complex.exp (4 * (t : ℂ) / 3 + (t : ℂ) ^ 2 / 3))⁻¹ - c + 1 := by
  rw [cardioidBriotBouquet_eq_briotBouquetSolution,
    briotBouquetSolution_one_ofReal_pos differentiableOn_cardioidMap hx0 hx1,
    briotBouquetExpKernel_cardioidMap]
  have hpow : (x : ℂ) ^ (c - 1) * ((x : ℂ) * Complex.exp (4 * (x : ℂ) / 3 + (x : ℂ) ^ 2 / 3)) =
      (x : ℂ) ^ c * Complex.exp (4 * (x : ℂ) / 3 + (x : ℂ) ^ 2 / 3) := by
    have hc : (x : ℂ) ^ c = (x : ℂ) ^ (c - 1) * (x : ℂ) := by
      conv_lhs => rw [show c = (c - 1) + 1 by ring]
      rw [cpow_add _ _ (ofReal_ne_zero.mpr hx0.ne'), cpow_one]
    rw [hc]; ring
  have hint : (∫ t in (0 : ℝ)..x, briotBouquetExpKernel cardioidMap t * (t : ℂ) ^ (c - 1 - 1)) =
      ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (c - 1) * Complex.exp (4 * (t : ℂ) / 3 + (t : ℂ) ^ 2 / 3) := by
    rw [intervalIntegral.integral_of_le hx0.le, intervalIntegral.integral_of_le hx0.le]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htp : (t : ℂ) ^ (c - 1) = (t : ℂ) * (t : ℂ) ^ (c - 1 - 1) := by
      conv_lhs => rw [show c - 1 = 1 + (c - 1 - 1) by ring]
      rw [cpow_add _ _ (ofReal_ne_zero.mpr ht.1.ne'), cpow_one]
    rw [briotBouquetExpKernel_cardioidMap, htp]; ring
  rw [hpow, hint]; ring
/-- Differentiation under the integral sign for `cardioidBriotBouquetDenom c` (`0 < c.re`). -/
theorem hasDerivAt_cardioidBriotBouquetDenom {c : ℂ} (hc : 0 < c.re) (z : ℂ) :
    HasDerivAt (cardioidBriotBouquetDenom c)
      (-∫ u in (0 : ℝ)..1, (u : ℂ) ^ (c - 1) *
        ((4 / 3 : ℂ) * (1 - (u : ℂ)) + (2 * z / 3) * (1 - (u : ℂ) ^ 2)) *
        Complex.exp (-(4 * z / 3) * (1 - (u : ℂ)) - (z ^ 2 / 3) * (1 - (u : ℂ) ^ 2))) z := by
  let A : ℂ → ℝ → ℂ := fun w u ↦ -(4 * w / 3) * (1 - (u : ℂ)) - (w ^ 2 / 3) * (1 - (u : ℂ) ^ 2)
  let dA : ℂ → ℝ → ℂ := fun w u ↦ -((4 / 3 : ℂ) * (1 - (u : ℂ)) + (2 * w / 3) * (1 - (u : ℂ) ^ 2))
  let F : ℂ → ℝ → ℂ := fun w u ↦ (u : ℂ) ^ (c - 1) * Complex.exp (A w u)
  let F' : ℂ → ℝ → ℂ := fun w u ↦ (u : ℂ) ^ (c - 1) * (dA w u * Complex.exp (A w u))
  set R : ℝ := ‖z‖ + 1
  set M : ℝ := (4 / 3 + 2 * R / 3) * Real.exp (4 * R / 3 + R ^ 2 / 3)
  have hF_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) (volume.restrict (uIoc (0 : ℝ) 1)) :=
    Eventually.of_forall fun w ↦ by
      rw [uIoc_of_le zero_le_one]
      exact (intervalIntegrable_cpow_sub_one_mul hc
        (by fun_prop : Continuous fun u : ℝ ↦
          Complex.exp (A w u)).continuousOn).1.aestronglyMeasurable
  have hF_int : IntervalIntegrable (F z) volume 0 1 :=
    intervalIntegrable_cpow_sub_one_mul hc
      (by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (A z u)).continuousOn
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    rw [uIoc_of_le zero_le_one]
    exact (intervalIntegrable_cpow_sub_one_mul hc
      (by fun_prop : Continuous fun u : ℝ ↦
        dA z u * Complex.exp (A z u)).continuousOn).1.aestronglyMeasurable
  have hbound_le : ∀ᵐ u ∂volume, u ∈ uIoc (0 : ℝ) 1 →
      ∀ w ∈ Metric.ball z 1, ‖F' w u‖ ≤ u ^ (c.re - 1) * M :=
    Eventually.of_forall fun u hu w hw ↦ by
      rw [uIoc_of_le zero_le_one] at hu
      have hwR : ‖w‖ ≤ R := by
        have hd : ‖w - z‖ < 1 := by simpa [dist_eq_norm] using mem_ball.mp hw
        linarith [show ‖w‖ ≤ ‖w - z‖ + ‖z‖ by simpa [sub_add_cancel] using norm_add_le (w - z) z]
      have h1u : ‖(1 : ℂ) - (u : ℂ)‖ ≤ 1 := by
        rw [show (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) by push_cast; ring, norm_real,
          Real.norm_of_nonneg (by linarith [hu.2])]; linarith [hu.1]
      have h1u2 : ‖(1 : ℂ) - (u : ℂ) ^ 2‖ ≤ 1 := by
        rw [show (1 : ℂ) - (u : ℂ) ^ 2 = ((1 - u ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_real,
          Real.norm_of_nonneg (by nlinarith [hu.1, hu.2])]; nlinarith [hu.1, hu.2]
      have hA_re : (A w u).re ≤ 4 * R / 3 + R ^ 2 / 3 := (re_le_norm _).trans <| by
        dsimp only [A]
        calc ‖-(4 * w / 3) * (1 - (u : ℂ)) - (w ^ 2 / 3) * (1 - (u : ℂ) ^ 2)‖
            ≤ ‖-(4 * w / 3) * (1 - (u : ℂ))‖ + ‖(w ^ 2 / 3) * (1 - (u : ℂ) ^ 2)‖ := norm_sub_le _ _
          _ = (4 * ‖w‖ / 3) * ‖(1 : ℂ) - (u : ℂ)‖ + (‖w‖ ^ 2 / 3) * ‖(1 : ℂ) - (u : ℂ) ^ 2‖ := by
              simp [norm_pow]
          _ ≤ (4 * R / 3) * 1 + (R ^ 2 / 3) * 1 := by gcongr
          _ = 4 * R / 3 + R ^ 2 / 3 := by ring
      have hdA_norm : ‖dA w u‖ ≤ 4 / 3 + 2 * R / 3 := by
        dsimp only [dA]; rw [norm_neg]
        calc ‖(4 / 3 : ℂ) * (1 - (u : ℂ)) + (2 * w / 3) * (1 - (u : ℂ) ^ 2)‖
            ≤ ‖(4 / 3 : ℂ) * (1 - (u : ℂ))‖ + ‖(2 * w / 3) * (1 - (u : ℂ) ^ 2)‖ := norm_add_le _ _
          _ = (4 / 3 : ℝ) * ‖(1 : ℂ) - (u : ℂ)‖ + (2 * ‖w‖ / 3) * ‖(1 : ℂ) - (u : ℂ) ^ 2‖ := by simp
          _ ≤ (4 / 3 : ℝ) * 1 + (2 * R / 3) * 1 := by gcongr
          _ = 4 / 3 + 2 * R / 3 := by ring
      dsimp only [F', M]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1, sub_re, one_re,
        Complex.norm_exp]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hdA_norm (Real.exp_le_exp.mpr hA_re) (Real.exp_nonneg _) (by positivity))
        (Real.rpow_nonneg hu.1.le _)
  have hderiv : ∀ᵐ u ∂volume, u ∈ uIoc (0 : ℝ) 1 →
      ∀ w ∈ Metric.ball z 1, HasDerivAt (fun v ↦ F v u) (F' w u) w :=
    Eventually.of_forall fun u _ w _ ↦ by
      have h1 : HasDerivAt (fun v : ℂ ↦ -(4 * v / 3) * (1 - (u : ℂ)))
          (-(4 / 3 : ℂ) * (1 - (u : ℂ))) w :=
        ((((hasDerivAt_id' w).const_mul (4 : ℂ)).div_const (3 : ℂ)).neg.mul_const
          (1 - (u : ℂ))).congr_deriv (by ring)
      have h2 : HasDerivAt (fun v : ℂ ↦ (v ^ 2 / 3) * (1 - (u : ℂ) ^ 2))
          ((2 * w / 3) * (1 - (u : ℂ) ^ 2)) w :=
        (((hasDerivAt_pow 2 w).div_const (3 : ℂ)).mul_const
          (1 - (u : ℂ) ^ 2)).congr_deriv (by push_cast; ring)
      have hA : HasDerivAt (fun v : ℂ ↦ A v u) (dA w u) w :=
        (h1.fun_sub h2).congr_deriv (by dsimp only [dA]; ring)
      exact (hA.cexp.const_mul ((u : ℂ) ^ (c - 1))).congr_deriv (by dsimp only [F']; ring)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hF_meas hF_int hF'_meas hbound_le
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < c.re - 1)).mul_const M)
    hderiv).2.congr_deriv ?_
  rw [← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [F', dA]; ring
/-- Derivative of `cardioidBriotBouquetDenom c` at `0` (`0 < c.re`): `-4 / (3 * c * (c + 1))`. -/
theorem hasDerivAt_cardioidBriotBouquetDenom_zero {c : ℂ} (hc : 0 < c.re) :
    HasDerivAt (cardioidBriotBouquetDenom c) (-4 / (3 * c * (c + 1))) 0 := by
  refine (hasDerivAt_cardioidBriotBouquetDenom hc 0).congr_deriv ?_
  have hc_ne : c ≠ 0 := fun h ↦ by simp [h] at hc
  have hc1_re : 0 < (c + 1).re := by simp only [add_re, one_re]; linarith
  have hc1_ne : c + 1 ≠ 0 := fun h ↦ by simp [h] at hc1_re
  have hfn : (∫ u in (0 : ℝ)..1, (u : ℂ) ^ (c - 1) *
      ((4 / 3 : ℂ) * (1 - (u : ℂ)) + (2 * 0 / 3) * (1 - (u : ℂ) ^ 2)) *
      Complex.exp (-(4 * 0 / 3) * (1 - (u : ℂ)) - (0 ^ 2 / 3) * (1 - (u : ℂ) ^ 2))) =
      (4 / 3 : ℂ) * ((∫ u in (0 : ℝ)..1, (u : ℂ) ^ (c - 1)) -
        ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (c + 1 - 1)) := by
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ (c - 1)) volume 0 1 := by
      simpa only [mul_one] using
        intervalIntegrable_cpow_sub_one_mul hc (φ := fun _ ↦ 1) continuousOn_const
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ (c + 1 - 1)) volume 0 1 := by
      simpa only [mul_one] using
        intervalIntegrable_cpow_sub_one_mul hc1_re (φ := fun _ ↦ 1) continuousOn_const
    rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hpow : (u : ℂ) ^ (c - 1) * (u : ℂ) = (u : ℂ) ^ (c + 1 - 1) := by
      rw [show c + 1 - 1 = (c - 1) + 1 by ring,
        cpow_add _ _ (ofReal_ne_zero.mpr hu.1.ne'), cpow_one]
    simp only [mul_zero, zero_div, zero_mul, add_zero, neg_zero, zero_pow two_ne_zero, sub_zero,
      Complex.exp_zero, mul_one]
    linear_combination -(4 / 3 : ℂ) * hpow
  rw [hfn, integral_cpow_sub_one_zero_one hc, integral_cpow_sub_one_zero_one hc1_re]
  field_simp [hc_ne, hc1_ne]; ring
/-- Derivative of `cardioidBriotBouquet c` at `0` (`0 < c.re`): `4 * c / (3 * (c + 1))`. -/
theorem hasDerivAt_cardioidBriotBouquet_zero {c : ℂ} (hc : 0 < c.re) :
    HasDerivAt (cardioidBriotBouquet c) (4 * c / (3 * (c + 1))) 0 := by
  have hc_ne : c ≠ 0 := fun h ↦ by simp [h] at hc
  have hc1_ne : c + 1 ≠ 0 := fun h ↦ by
    have hre := congrArg re h; simp only [add_re, one_re, zero_re] at hre; linarith
  have hden0 : cardioidBriotBouquetDenom c 0 ≠ 0 := by
    rw [cardioidBriotBouquetDenom_zero hc]; exact inv_ne_zero hc_ne
  rw [cardioidBriotBouquet_def]
  refine (((hasDerivAt_cardioidBriotBouquetDenom_zero hc).inv hden0).sub_const (c - 1)).congr_deriv
    ?_
  rw [cardioidBriotBouquetDenom_zero hc]; field_simp [hc_ne, hc1_ne]
/-- Value `deriv (cardioidBriotBouquet c) 0 = 4 * c / (3 * (c + 1))` for `0 < c.re`. -/
theorem deriv_cardioidBriotBouquet_zero {c : ℂ} (hc : 0 < c.re) :
    deriv (cardioidBriotBouquet c) 0 = 4 * c / (3 * (c + 1)) :=
  (hasDerivAt_cardioidBriotBouquet_zero hc).deriv

end CardioidBriotBouquetDefs

/-! ### Part 2: Holomorphy, ODE, Derivative Cone Bounds, and Univalence on `Metric.ball 0 1` -/

section HalfDiscUnivalence

private noncomputable def halfExpArg (u : ℝ) (z : ℂ) : ℂ :=
  -(2 * z / 3) * (1 - (u : ℂ)) - (z ^ 2 / 12) * (1 - (u : ℂ) ^ 2)
private lemma continuous_halfExpArg (z : ℂ) : Continuous (fun u : ℝ ↦ halfExpArg u z) := by
  dsimp only [halfExpArg]; fun_prop
private lemma halfExpArg_eq_full (u : ℝ) (z : ℂ) :
    halfExpArg u z = -(4 * (z / 2) / 3) * (1 - (u : ℂ)) -
      ((z / 2) ^ 2 / 3) * (1 - (u : ℂ) ^ 2) := by
  dsimp only [halfExpArg]; ring
private lemma halfExpArg_re (u : ℝ) (z : ℂ) :
    (halfExpArg u z).re =
      -(1 - u) * ((2 / 3 : ℝ) * z.re + (1 / 12 : ℝ) * (1 + u) * (z.re ^ 2 - z.im ^ 2)) := by
  dsimp only [halfExpArg]
  simp only [sq, sub_re, mul_re, neg_re, div_ofNat_re, ofReal_re, one_re, sub_im, mul_im, neg_im,
    div_ofNat_im, ofReal_im, one_im, re_ofNat, im_ofNat]; ring
private lemma halfExpArg_im (u : ℝ) (z : ℂ) :
    (halfExpArg u z).im = -((1 - u) / 6) * z.im * (4 + (1 + u) * z.re) := by
  dsimp only [halfExpArg]
  simp only [sq, sub_im, mul_im, neg_im, div_ofNat_im, ofReal_im, one_im, sub_re, mul_re, neg_re,
    div_ofNat_re, ofReal_re, one_re, re_ofNat, im_ofNat]; ring
private lemma halfExpArg_conj (u : ℝ) (z : ℂ) :
    halfExpArg u (starRingEnd ℂ z) = starRingEnd ℂ (halfExpArg u z) := by
  dsimp only [halfExpArg]; simp [map_ofNat]
private lemma cardioidBriotBouquetDenom_half_eq (c z : ℂ) :
    cardioidBriotBouquetDenom c (z / 2) =
      ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (c - 1) * Complex.exp (halfExpArg u z) := by
  rw [cardioidBriotBouquetDenom_apply]
  exact intervalIntegral.integral_congr fun u _ ↦ by rw [halfExpArg_eq_full]
private lemma cardioidBriotBouquetDenom_half_conj (c : ℝ) (z : ℂ) :
    cardioidBriotBouquetDenom (c : ℂ) (starRingEnd ℂ z / 2) =
      starRingEnd ℂ (cardioidBriotBouquetDenom (c : ℂ) (z / 2)) := by
  rw [cardioidBriotBouquetDenom_half_eq, cardioidBriotBouquetDenom_half_eq]
  exact conj_integral_cpow_mul c fun u _ ↦ by rw [← Complex.exp_conj, halfExpArg_conj]
private lemma hasDerivAt_cardioidBriotBouquetDenom_half {c : ℂ} (hc : 0 < c.re) (z : ℂ) :
    HasDerivAt (fun w ↦ cardioidBriotBouquetDenom c (w / 2))
      (-∫ u in (0 : ℝ)..1, (u : ℂ) ^ (c - 1) * (((1 - (u : ℂ)) / 6) *
        ((4 + (1 + (u : ℂ)) * z) * Complex.exp (halfExpArg u z)))) z := by
  refine ((hasDerivAt_cardioidBriotBouquetDenom hc (z / 2)).comp z
    ((hasDerivAt_id' z).div_const (2 : ℂ))).congr_deriv ?_
  rw [show (-∫ u in (0 : ℝ)..1, (u : ℂ) ^ (c - 1) *
      ((4 / 3 : ℂ) * (1 - (u : ℂ)) + (2 * (z / 2) / 3) * (1 - (u : ℂ) ^ 2)) *
      Complex.exp (-(4 * (z / 2) / 3) * (1 - (u : ℂ)) -
        ((z / 2) ^ 2 / 3) * (1 - (u : ℂ) ^ 2))) * (1 / 2 : ℂ) =
      -∫ u in (0 : ℝ)..1, (1 / 2 : ℂ) * ((u : ℂ) ^ (c - 1) *
        ((4 / 3 : ℂ) * (1 - (u : ℂ)) + (2 * (z / 2) / 3) * (1 - (u : ℂ) ^ 2)) *
        Complex.exp (-(4 * (z / 2) / 3) * (1 - (u : ℂ)) -
          ((z / 2) ^ 2 / 3) * (1 - (u : ℂ) ^ 2))) by
    rw [intervalIntegral.integral_const_mul]; ring]
  congr 1; exact intervalIntegral.integral_congr fun u _ ↦ by rw [← halfExpArg_eq_full]; ring
private lemma re_sq_add_im_sq_lt_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z.re ^ 2 + z.im ^ 2 < 1 := by
  have hns : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
private lemma abs_halfExpArg_im_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hy : 0 ≤ z.im) :
    0 ≤ -(halfExpArg u z).im ∧ -(halfExpArg u z).im ≤ (3 / 4 : ℝ) * (1 - u) := by
  have hsq := re_sq_add_im_sq_lt_one hz
  have hx_ge : -1 < z.re := by nlinarith
  have hfac_pos : 0 < 4 + (1 + u) * z.re := by nlinarith
  rw [show -(halfExpArg u z).im = (1 - u) / 6 * (z.im * (4 + (1 + u) * z.re)) by
    rw [halfExpArg_im]; ring]
  refine ⟨mul_nonneg (by linarith) (mul_nonneg hy hfac_pos.le), ?_⟩
  have hy_bound : z.im * (4 + (1 + u) * z.re) ≤ 9 / 2 := by
    by_cases hx0 : z.re ≤ 0
    · nlinarith [show 4 + (1 + u) * z.re ≤ 4 by nlinarith, show z.im ≤ 1 by nlinarith]
    · push Not at hx0
      have h2 : (z.im * (4 + 2 * z.re)) ^ 2 ≤ 20 := by
        have hsos : 20 - (4 + 2 * z.re) ^ 2 * (1 - z.re ^ 2) =
            4 * (z.re ^ 2 + 2 * z.re - 1) ^ 2 + 4 * z.re ^ 2 := by ring
        nlinarith [sq_nonneg (4 + 2 * z.re), sq_nonneg (z.re ^ 2 + 2 * z.re - 1), sq_nonneg z.re]
      have h3 : z.im * (4 + 2 * z.re) ≤ 9 / 2 := by nlinarith [mul_nonneg hy hfac_pos.le]
      nlinarith [show 4 + (1 + u) * z.re ≤ 4 + 2 * z.re by nlinarith]
  nlinarith
private lemma halfExpArg_re_sub_le {s₁ s₂ : ℝ} (h0 : 0 ≤ s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (halfExpArg s₁ z).re - (halfExpArg s₂ z).re ≤ 7 / 12 := by
  have hsq := re_sq_add_im_sq_lt_one hz
  set d : ℝ := s₂ - s₁
  have hd0 : 0 ≤ d := sub_nonneg.mpr h12
  have hd1 : d ≤ 1 := by linarith
  have hdiff : (halfExpArg s₁ z).re - (halfExpArg s₂ z).re =
      -(2 / 3 : ℝ) * z.re * d - (1 / 12 : ℝ) * d * (s₁ + s₂) * (z.re ^ 2 - z.im ^ 2) := by
    rw [halfExpArg_re, halfExpArg_re]; dsimp only [d]; ring
  have hstep : (halfExpArg s₁ z).re - (halfExpArg s₂ z).re ≤
      -(2 / 3 : ℝ) * z.re * d + (1 / 12 : ℝ) * d * (s₁ + s₂) * (1 - 2 * z.re ^ 2) := by
    rw [hdiff]
    nlinarith [mul_nonneg (by positivity : 0 ≤ (1 / 12 : ℝ) * d) (by linarith : 0 ≤ s₁ + s₂)]
  by_cases hx : 2 * z.re ^ 2 ≤ 1
  · have h1 : (1 / 12 : ℝ) * d * (s₁ + s₂) * (1 - 2 * z.re ^ 2) ≤
        (1 / 6 : ℝ) * d * (1 - 2 * z.re ^ 2) := by
      nlinarith [mul_nonneg hd0 (show 0 ≤ 1 - 2 * z.re ^ 2 by linarith)]
    have h2 : -(2 / 3 : ℝ) * z.re + (1 / 6 : ℝ) * (1 - 2 * z.re ^ 2) =
        1 / 2 - (1 / 3 : ℝ) * (z.re + 1) ^ 2 := by ring
    nlinarith [sq_nonneg (z.re + 1)]
  · push Not at hx
    have h1 : (1 / 12 : ℝ) * d * (s₁ + s₂) * (1 - 2 * z.re ^ 2) ≤
        (1 / 12 : ℝ) * d ^ 2 * (1 - 2 * z.re ^ 2) := by
      have hgap : 0 ≤ (1 / 12 : ℝ) * d * (s₁ + s₂ - d) * (2 * z.re ^ 2 - 1) :=
        mul_nonneg (mul_nonneg (by positivity) (by dsimp only [d]; linarith)) (by linarith)
      linarith
    by_cases hx0 : 0 ≤ z.re
    · nlinarith
    · push Not at hx0
      set t : ℝ := -z.re
      have htd1 : t * d ≤ 1 := by nlinarith [show 0 ≤ t by linarith, show t ≤ 1 by nlinarith]
      have hid : 7 / 12 - (-(2 / 3 : ℝ) * z.re * d + (1 / 12 : ℝ) * d ^ 2 * (1 - 2 * z.re ^ 2)) =
          (1 / 12 : ℝ) * (2 * (1 - t * d) * (3 - t * d) + (1 - d ^ 2)) := by dsimp only [t]; ring
      nlinarith [mul_nonneg (show 0 ≤ 1 - t * d by linarith) (show 0 ≤ 3 - t * d by linarith),
        show 0 ≤ 1 - d ^ 2 by nlinarith]
private lemma exp_seven_twelfths_le : Real.exp (7 / 12 : ℝ) ≤ 19 / 10 := by
  have hpow : (Real.exp (7 / 12 : ℝ)) ^ (12 : ℕ) ≤ (19 / 10 : ℝ) ^ (12 : ℕ) := by
    rw [← Real.exp_nat_mul, show (12 : ℕ) * (7 / 12 : ℝ) = (7 : ℕ) * (1 : ℝ) by norm_num,
      Real.exp_nat_mul]
    have he : Real.exp 1 ≤ 272 / 100 := Real.exp_one_lt_d9.le.trans (by norm_num)
    exact (pow_le_pow_left₀ (Real.exp_nonneg 1) he 7).trans (by norm_num)
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
private lemma pointwise_cone_halfExp_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hy : 0 ≤ z.im) :
    let g := (4 + (1 + (u : ℂ)) * z) * Complex.exp (halfExpArg u z)
    0 < g.re ∧ |g.im| ≤ (65 / 100 : ℝ) * g.re := by
  intro g
  have hsq := re_sq_add_im_sq_lt_one hz
  have hx_gt : -1 < z.re := by nlinarith
  set w₁ : ℂ := 4 + (1 + (u : ℂ)) * z
  have hw₁_re : w₁.re = 4 + (1 + u) * z.re := by
    dsimp only [w₁]; simp only [add_re, mul_re, one_re, ofReal_re, add_im, one_im, ofReal_im,
      re_ofNat]; ring
  have hw₁_im : w₁.im = (1 + u) * z.im := by
    dsimp only [w₁]; simp only [add_im, mul_im, add_re, one_re, ofReal_re, one_im, ofReal_im,
      im_ofNat]; ring
  have hw₁_re_pos : 2 < w₁.re := by rw [hw₁_re]; nlinarith
  have hw₁_im_nn : 0 ≤ w₁.im := by rw [hw₁_im]; positivity
  have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hw₁_re_pos; linarith
  have hw₁_norm_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr hw₁_ne
  have hw₁_norm_le : ‖w₁‖ ≤ 6 := by
    have h1 : ‖w₁‖ ≤ ‖(4 : ℂ)‖ + ‖(1 + (u : ℂ)) * z‖ := norm_add_le _ _
    have h2 : ‖(1 : ℂ) + (u : ℂ)‖ = 1 + u := by
      rw [show (1 : ℂ) + (u : ℂ) = ((1 + u : ℝ) : ℂ) by push_cast; ring, norm_real,
        Real.norm_of_nonneg (by linarith)]
    rw [norm_mul, h2, norm_ofNat] at h1; nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  set θ₁ : ℝ := Complex.arg w₁
  set θ₂ : ℝ := (halfExpArg u z).im
  have hθ₁_nn : 0 ≤ θ₁ := Complex.arg_nonneg_iff.mpr hw₁_im_nn
  have hθ₁_lt : θ₁ < Real.pi / 2 :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith)))).2
  have hsin_le_half : Real.sin θ₁ ≤ 1 / 2 := by
    rw [Complex.sin_arg, div_le_iff₀ hw₁_norm_pos]
    have hns : w₁.re ^ 2 + w₁.im ^ 2 = ‖w₁‖ ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
    have hsos : (4 + (1 + u) * z.re) ^ 2 - 3 * (1 + u) ^ 2 * (1 - z.re ^ 2) =
        (2 * (1 + u) * z.re + 2) ^ 2 + 3 * (4 - (1 + u) ^ 2) := by ring
    have h3 : 3 * w₁.im ^ 2 ≤ w₁.re ^ 2 := by
      rw [hw₁_re, hw₁_im]; nlinarith [sq_nonneg (2 * (1 + u) * z.re + 2), sq_nonneg (1 + u)]
    nlinarith
  have hθ₁_le : θ₁ ≤ Real.pi / 6 := by
    by_contra hgt; push Not at hgt
    have hlt := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hθ₁_lt.le⟩ hgt
    rw [Real.sin_pi_div_six] at hlt; linarith
  have hθ_upper : θ₁ + θ₂ ≤ 55 / 100 := by
    linarith [Real.pi_lt_d2, (abs_halfExpArg_im_le hu0 hu1 hz hy).1]
  have hθ₁_ge : (1 + u) * z.im / 6 ≤ θ₁ := by
    have hge : (1 + u) * z.im / 6 ≤ w₁.im / ‖w₁‖ := by
      rw [hw₁_im]; exact div_le_div_of_nonneg_left (by positivity) hw₁_norm_pos hw₁_norm_le
    linarith [Real.sin_le hθ₁_nn, Complex.sin_arg w₁]
  have hθ_lower : -(55 / 100 : ℝ) ≤ θ₁ + θ₂ := by
    have hcomb : ((1 + u) - (1 - u) * (4 + (1 + u) * z.re)) + (3 + z.re) = u * (5 + u * z.re) := by
      ring
    have h1 : -(z.im * (3 + z.re) / 6) ≤ θ₁ + θ₂ := by
      have hθ₂_eq : θ₂ = -((1 - u) / 6) * z.im * (4 + (1 + u) * z.re) := halfExpArg_im u z
      rw [hθ₂_eq]; nlinarith [mul_nonneg hu0 (show 0 ≤ 5 + u * z.re by nlinarith)]
    have h2 : (z.im * (3 + z.re)) ^ 2 ≤ 10 := by
      have hsos : 10 - (3 + z.re) ^ 2 * (1 - z.re ^ 2) =
          (z.re ^ 2 + 3 * z.re - 1) ^ 2 + z.re ^ 2 := by ring
      nlinarith [sq_nonneg (3 + z.re), sq_nonneg (z.re ^ 2 + 3 * z.re - 1), sq_nonneg z.re]
    have h3 : z.im * (3 + z.re) ≤ 33 / 10 := by
      nlinarith [mul_nonneg hy (show 0 ≤ 3 + z.re by linarith)]
    linarith
  have habs_θ : |θ₁ + θ₂| ≤ 55 / 100 := abs_le.mpr ⟨hθ_lower, hθ_upper⟩
  have hcos_ge : 848 / 1000 ≤ Real.cos (θ₁ + θ₂) := by
    have hsqθ : (θ₁ + θ₂) ^ 2 ≤ (55 / 100 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (θ₁ + θ₂)]
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ₁ + θ₂)]
  have hsin_abs : |Real.sin (θ₁ + θ₂)| ≤ 55 / 100 := Real.abs_sin_le_abs.trans habs_θ
  have hw₁_polar : w₁.re = ‖w₁‖ * Real.cos θ₁ ∧ w₁.im = ‖w₁‖ * Real.sin θ₁ := by
    rw [Complex.cos_arg hw₁_ne, Complex.sin_arg, mul_div_cancel₀ _ hw₁_norm_pos.ne',
      mul_div_cancel₀ _ hw₁_norm_pos.ne']; exact ⟨rfl, rfl⟩
  have hg_re : g.re = ‖w₁‖ * Real.exp (halfExpArg u z).re * Real.cos (θ₁ + θ₂) := by
    dsimp only [g]; rw [mul_re, Complex.exp_re, Complex.exp_im, hw₁_polar.1, hw₁_polar.2,
      Real.cos_add]; dsimp only [θ₂]; ring
  have hg_im : g.im = ‖w₁‖ * Real.exp (halfExpArg u z).re * Real.sin (θ₁ + θ₂) := by
    dsimp only [g]; rw [mul_im, Complex.exp_re, Complex.exp_im, hw₁_polar.1, hw₁_polar.2,
      Real.sin_add]; dsimp only [θ₂]; ring
  have hfac_pos : 0 < ‖w₁‖ * Real.exp (halfExpArg u z).re := mul_pos hw₁_norm_pos (Real.exp_pos _)
  refine ⟨by rw [hg_re]; exact mul_pos hfac_pos (by linarith), ?_⟩
  rw [hg_im, hg_re, abs_mul, abs_of_pos hfac_pos]; nlinarith
private lemma tail_integral_halfExp_le_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hy : 0 ≤ z.im) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∫ s in u..1, (|(Complex.exp (halfExpArg s z)).im| -
      (1 / 2 : ℝ) * (Complex.exp (halfExpArg s z)).re) ≤ 0 := by
  let f : ℝ → ℝ := fun s ↦ |(Complex.exp (halfExpArg s z)).im| -
    (1 / 2 : ℝ) * (Complex.exp (halfExpArg s z)).re
  let P : ℝ → ℝ := fun s ↦ (3 / 4 : ℝ) * (1 - s) - 1 / 2 + (9 / 64 : ℝ) * (1 - s) ^ 2
  let L : ℝ → ℝ := fun s ↦ (25 / 64 : ℝ) * (1 - (100 / 41 : ℝ) * s)
  set s₀ : ℝ := 41 / 100
  have hf_cont : Continuous f :=
    (Complex.continuous_im.comp (Complex.continuous_exp.comp (continuous_halfExpArg z))).abs.sub
      (continuous_const.mul
        (Complex.continuous_re.comp (Complex.continuous_exp.comp (continuous_halfExpArg z))))
  have hf_le_P : ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ≤ Real.exp (halfExpArg s z).re * P s := fun s hs ↦ by
    have hθ := abs_halfExpArg_im_le hs.1 hs.2 hz hy
    have habs_θ : |(halfExpArg s z).im| ≤ (3 / 4 : ℝ) * (1 - s) := by
      rw [abs_of_nonpos (by linarith : (halfExpArg s z).im ≤ 0)]; exact hθ.2
    have hsin : |Real.sin (halfExpArg s z).im| ≤ (3 / 4 : ℝ) * (1 - s) :=
      Real.abs_sin_le_abs.trans habs_θ
    have hcos : 1 - ((3 / 4 : ℝ) * (1 - s)) ^ 2 / 2 ≤ Real.cos (halfExpArg s z).im := by
      have hsqθ : (halfExpArg s z).im ^ 2 ≤ ((3 / 4 : ℝ) * (1 - s)) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (halfExpArg s z).im]
      linarith [Real.one_sub_sq_div_two_le_cos (x := (halfExpArg s z).im)]
    dsimp only [f, P]; rw [Complex.exp_im, Complex.exp_re, abs_mul, abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.exp_pos (halfExpArg s z).re]
  have hP_nonpos : ∀ s ∈ Set.Icc s₀ 1, P s ≤ 0 := fun s hs ↦ by
    dsimp only [P, s₀] at hs ⊢; nlinarith [hs.1, hs.2]
  have hP_le_L : ∀ s ∈ Set.Icc (0 : ℝ) s₀, P s ≤ L s ∧ 0 ≤ L s := fun s hs ↦ by
    dsimp only [P, L, s₀] at hs ⊢
    have hid : (25 / 64 : ℝ) * (1 - (100 / 41 : ℝ) * s) -
        ((3 / 4 : ℝ) * (1 - s) - 1 / 2 + (9 / 64 : ℝ) * (1 - s) ^ 2) =
        s * (103 / 1312 - (9 / 64 : ℝ) * s) := by ring
    exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.2]⟩
  by_cases hu_ge : s₀ ≤ u
  · refine integral_nonpos_of_forall hu1 fun s hs ↦ ?_
    have h1 := hf_le_P s ⟨by linarith [hs.1], hs.2⟩
    have h2 := hP_nonpos s ⟨by linarith [hs.1], hs.2⟩
    dsimp only [f] at h1; nlinarith [Real.exp_pos (halfExpArg s z).re]
  · push Not at hu_ge
    obtain ⟨smin, hsmin_mem, hsmin_le⟩ := isCompact_Icc.exists_isMinOn (s := Set.Icc s₀ 1)
      ⟨s₀, left_mem_Icc.mpr (by norm_num [s₀])⟩
      (Complex.continuous_re.comp (continuous_halfExpArg z)).continuousOn
    set E0 : ℝ := Real.exp (halfExpArg smin z).re
    have hE0_pos : 0 < E0 := Real.exp_pos _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable u s₀) (hf_cont.intervalIntegrable s₀ 1)]
    have hpart2 : ∫ s in s₀..1, f s ≤ E0 * ∫ s in s₀..1, P s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num [s₀]) (hf_cont.intervalIntegrable s₀ 1)
        ((continuous_const.mul (by fun_prop : Continuous P)).intervalIntegrable s₀ 1) fun s hs ↦ ?_
      have h1 := hf_le_P s ⟨by dsimp only [s₀] at hs; linarith [hs.1], hs.2⟩
      have h2 := hP_nonpos s hs
      have h3 : E0 ≤ Real.exp (halfExpArg s z).re := Real.exp_le_exp.mpr (hsmin_le hs)
      nlinarith
    have hpart1 : ∫ s in u..s₀, f s ≤ ((19 / 10 : ℝ) * E0) * ∫ s in (0 : ℝ)..s₀, L s := by
      have hL_cont : Continuous (fun s ↦ ((19 / 10 : ℝ) * E0) * L s) :=
        continuous_const.mul (by fun_prop : Continuous L)
      have hmono1 : ∫ s in u..s₀, f s ≤ ∫ s in u..s₀, ((19 / 10 : ℝ) * E0) * L s := by
        refine intervalIntegral.integral_mono_on hu_ge.le (hf_cont.intervalIntegrable u s₀)
          (hL_cont.intervalIntegrable u s₀) fun s hs ↦ ?_
        have hs01 : s ∈ Set.Icc (0 : ℝ) s₀ := ⟨by linarith [hs.1], hs.2⟩
        have h2 := hP_le_L s hs01
        have hexp_le : Real.exp (halfExpArg s z).re ≤ (19 / 10 : ℝ) * E0 := by
          rw [show Real.exp (halfExpArg s z).re =
              Real.exp ((halfExpArg s z).re - (halfExpArg smin z).re) * E0 by
            dsimp only [E0]; rw [← Real.exp_add]; congr 1; ring]
          exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr
            (halfExpArg_re_sub_le hs01.1 (hs01.2.trans hsmin_mem.1) hsmin_mem.2 hz)).trans
            exp_seven_twelfths_le) hE0_pos.le
        exact ((hf_le_P s ⟨hs01.1, by dsimp only [s₀] at hs01; linarith [hs01.2]⟩).trans
          (mul_le_mul_of_nonneg_left h2.1 (Real.exp_nonneg _))).trans
          (mul_le_mul_of_nonneg_right hexp_le h2.2)
      have hL_nn : 0 ≤ ∫ s in (0 : ℝ)..u, ((19 / 10 : ℝ) * E0) * L s :=
        intervalIntegral.integral_nonneg hu0 fun s hs ↦
          mul_nonneg (by positivity) (hP_le_L s ⟨hs.1, hs.2.trans hu_ge.le⟩).2
      have hL_split := intervalIntegral.integral_add_adjacent_intervals
        (hL_cont.intervalIntegrable (μ := volume) 0 u)
        (hL_cont.intervalIntegrable (μ := volume) u s₀)
      simp only [intervalIntegral.integral_const_mul] at hL_split hL_nn hmono1; linarith
    have hint_L : ∫ s in (0 : ℝ)..s₀, L s = 41 / 512 := by
      let FL : ℝ → ℝ := fun s ↦ (25 / 64 : ℝ) * (s - (50 / 41 : ℝ) * s ^ 2)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := FL) (fun s _ ↦
          (((hasDerivAt_id' s).sub ((hasDerivAt_pow 2 s).const_mul (50 / 41 : ℝ))).const_mul
            (25 / 64 : ℝ)).congr_deriv (by dsimp only [L]; ring))
        ((by fun_prop : Continuous L).intervalIntegrable 0 s₀)]
      dsimp only [FL, s₀]; norm_num
    have hint_P : ∫ s in s₀..1, P s ≤ -(1548 / 10000 : ℝ) := by
      let FP : ℝ → ℝ := fun s ↦
        -(3 / 8 : ℝ) * (1 - s) ^ 2 - (1 / 2 : ℝ) * s - (3 / 64 : ℝ) * (1 - s) ^ 3
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := FP) (fun s _ ↦ by
          have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := by
            simpa using (hasDerivAt_id' s).const_sub (1 : ℝ)
          exact ((((hasDerivAt_pow 2 (1 - s)).comp s hsub).const_mul (-(3 / 8 : ℝ))).sub
            ((hasDerivAt_id' s).const_mul (1 / 2 : ℝ)) |>.sub
            (((hasDerivAt_pow 3 (1 - s)).comp s hsub).const_mul (3 / 64 : ℝ))).congr_deriv
            (by dsimp only [P]; ring))
        ((by fun_prop : Continuous P).intervalIntegrable s₀ 1)]
      dsimp only [FP, s₀]; norm_num
    rw [hint_L] at hpart1; nlinarith

/-- Strict positivity of the real part of `cardioidBriotBouquetDenom c (z / 2)` for all real
`0 < c` and `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem re_cardioidBriotBouquetDenom_half_pos {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (cardioidBriotBouquetDenom (c : ℂ) (z / 2)).re := by
  suffices h : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 ≤ w.im →
      0 < (cardioidBriotBouquetDenom (c : ℂ) (w / 2)).re by
    by_cases hy : 0 ≤ z.im
    · exact h z hz hy
    · have hpos := h (starRingEnd ℂ z) (by simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hz)
        (by simp; linarith)
      rwa [cardioidBriotBouquetDenom_half_conj, conj_re] at hpos
  intro w hw hy
  have hcont_E : Continuous (fun u : ℝ ↦ Complex.exp (halfExpArg u w)) :=
    Complex.continuous_exp.comp (continuous_halfExpArg w)
  rw [cardioidBriotBouquetDenom_half_eq, re_integral_cpow_mul hc hcont_E.continuousOn]
  have hre_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < (Complex.exp (halfExpArg u w)).re := fun u hu ↦ by
    rw [Complex.exp_re]
    have hθ := abs_halfExpArg_im_le hu.1 hu.2 hw hy
    have habs : |(halfExpArg u w).im| ≤ 3 / 4 := by
      rw [abs_of_nonpos (by linarith)]; nlinarith [hu.1]
    have hsqθ : (halfExpArg u w).im ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (halfExpArg u w).im]
    exact mul_pos (Real.exp_pos _)
      (by linarith [Real.one_sub_sq_div_two_le_cos (x := (halfExpArg u w).im)])
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (Complex.continuous_re.comp hcont_E).continuousOn
  set m : ℝ := (Complex.exp (halfExpArg u₀ w)).re
  have hmono : ∫ u in (0 : ℝ)..1, u ^ (c - 1) * m ≤
      ∫ u in (0 : ℝ)..1, u ^ (c - 1) * (Complex.exp (halfExpArg u w)).re := by
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < c - 1)).mul_const m)
      (intervalIntegrable_rpow_sub_one_mul hc (Complex.continuous_re.comp hcont_E).continuousOn) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact mul_le_mul_of_nonneg_left (hmin hu) (Real.rpow_nonneg hu.1 _)
  have hlhs : ∫ u in (0 : ℝ)..1, u ^ (c - 1) * m = m / c := by
    rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith : -1 < c - 1)),
      Real.one_rpow, Real.zero_rpow (by linarith : c - 1 + 1 ≠ 0), sub_zero,
      show c - 1 + 1 = c by ring, one_div, mul_comm, div_eq_mul_inv]
  linarith [div_pos (hre_pos u₀ hu₀) hc]
/-- Nonvanishing of `cardioidBriotBouquetDenom c (z / 2)` for real `0 < c` and `z ∈ ball 0 1`. -/
theorem cardioidBriotBouquetDenom_half_ne_zero {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    cardioidBriotBouquetDenom (c : ℂ) (z / 2) ≠ 0 := fun h0 ↦ by
  have hpos := re_cardioidBriotBouquetDenom_half_pos hc hz
  rw [h0, zero_re] at hpos; exact lt_irrefl 0 hpos
/-- Holomorphy of `cardioidBriotBouquetHalf (c : ℂ)` on `Metric.ball (0 : ℂ) 1` for real `0 < c`. -/
theorem differentiableOn_cardioidBriotBouquetHalf {c : ℝ} (hc : 0 < c) :
    DifferentiableOn ℂ (cardioidBriotBouquetHalf (c : ℂ)) (Metric.ball 0 1) := fun z hz ↦ by
  have hfn : cardioidBriotBouquetHalf (c : ℂ) =
      fun w ↦ (cardioidBriotBouquetDenom (c : ℂ) (w / 2))⁻¹ - ((c : ℂ) - 1) :=
    funext fun w ↦ by rw [cardioidBriotBouquetHalf_apply, cardioidBriotBouquet_apply]
  rw [hfn]
  exact (((hasDerivAt_cardioidBriotBouquetDenom_half (by simpa using hc) z).inv
    (cardioidBriotBouquetDenom_half_ne_zero hc hz)).sub_const
    ((c : ℂ) - 1)).differentiableAt.differentiableWithinAt
/-- Nonvanishing of the ODE denominator `cardioidBriotBouquetHalf c z + c - 1` on `ball 0 1`. -/
theorem cardioidBriotBouquetHalf_add_sub_one_ne_zero {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    cardioidBriotBouquetHalf (c : ℂ) z + (c : ℂ) - 1 ≠ 0 := by
  rw [cardioidBriotBouquetHalf_apply, cardioidBriotBouquet_apply,
    show (cardioidBriotBouquetDenom (c : ℂ) (z / 2))⁻¹ - ((c : ℂ) - 1) + (c : ℂ) - 1 =
      (cardioidBriotBouquetDenom (c : ℂ) (z / 2))⁻¹ by ring]
  exact inv_ne_zero (cardioidBriotBouquetDenom_half_ne_zero hc hz)
/-- **Briot–Bouquet ODE for `cardioidBriotBouquetHalf`** on `Metric.ball (0 : ℂ) 1` (`0 < c`). -/
theorem cardioidBriotBouquetHalf_ode {c : ℝ} (hc : 0 < c) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    cardioidBriotBouquetHalf (c : ℂ) z +
        z * deriv (cardioidBriotBouquetHalf (c : ℂ)) z /
          (cardioidBriotBouquetHalf (c : ℂ) z + (c : ℂ) - 1) =
      cardioidHalfMap z := by
  have hc_re : 0 < ((c : ℂ)).re := by simpa using hc
  set D : ℂ := cardioidBriotBouquetDenom (c : ℂ) (z / 2)
  have hD_ne : D ≠ 0 := cardioidBriotBouquetDenom_half_ne_zero hc hz
  set D' : ℂ := -∫ u in (0 : ℝ)..1, (u : ℂ) ^ ((c : ℂ) - 1) * (((1 - (u : ℂ)) / 6) *
    ((4 + (1 + (u : ℂ)) * z) * Complex.exp (halfExpArg u z)))
  have hq_d : deriv (cardioidBriotBouquetHalf (c : ℂ)) z = -D' / D ^ 2 := by
    have hfn : cardioidBriotBouquetHalf (c : ℂ) =
        fun w ↦ (cardioidBriotBouquetDenom (c : ℂ) (w / 2))⁻¹ - ((c : ℂ) - 1) :=
      funext fun w ↦ by rw [cardioidBriotBouquetHalf_apply, cardioidBriotBouquet_apply]
    rw [hfn]
    exact (((hasDerivAt_cardioidBriotBouquetDenom_half hc_re z).inv hD_ne).sub_const
      ((c : ℂ) - 1)).deriv
  have hcont_E : Continuous (fun u : ℝ ↦ Complex.exp (halfExpArg u z)) :=
    Complex.continuous_exp.comp (continuous_halfExpArg z)
  have hlin : z * D' + (cardioidHalfMap z + (c : ℂ) - 1) * D = 1 := by
    let F : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (c : ℂ) * Complex.exp (halfExpArg u z)
    let φ : ℝ → ℂ := fun u ↦
      ((c : ℂ) + 2 * z / 3 * (u : ℂ) + z ^ 2 / 6 * (u : ℂ) ^ 2) * Complex.exp (halfExpArg u z)
    have hF_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F ((u : ℂ) ^ ((c : ℂ) - 1) * φ u) u := by
      intro u hu
      have hA_d : HasDerivAt (fun t : ℝ ↦ halfExpArg t z) (2 * z / 3 + z ^ 2 / 6 * (u : ℂ)) u :=
        ((((hasDerivAt_id' u).ofReal_comp.const_sub (1 : ℂ)).const_mul (-(2 * z / 3))).sub
          (((hasDerivAt_ofReal_sq u).const_sub (1 : ℂ)).const_mul (z ^ 2 / 12))).congr_deriv
          (by push_cast; ring)
      refine ((hasDerivAt_ofReal_cpow_const hu.1 (c : ℂ)).fun_mul hA_d.cexp).congr_deriv ?_
      have hpow : (u : ℂ) ^ (c : ℂ) = (u : ℂ) ^ ((c : ℂ) - 1) * (u : ℂ) := by
        conv_lhs => rw [show (c : ℂ) = ((c : ℂ) - 1) + 1 by ring]
        rw [cpow_add _ _ (ofReal_ne_zero.mpr hu.1.ne'), cpow_one]
      rw [hpow]; dsimp only [φ]; ring
    have hF0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      simpa [F] using (tendsto_cpow_zero_right hc_re).mul
        ((hcont_E.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    have hF1 : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
      have hpow1 : Tendsto (fun u : ℝ ↦ (u : ℂ) ^ (c : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
        simpa using (Complex.continuousAt_ofReal_cpow_const 1 (c : ℂ)
          (Or.inr one_ne_zero)).tendsto.mono_left nhdsWithin_le_nhds
      have hE1 : Tendsto (fun u : ℝ ↦ Complex.exp (halfExpArg u z)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
        have h1 : Complex.exp (halfExpArg 1 z) = 1 := by simp [halfExpArg]
        simpa [h1] using (hcont_E.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa [F] using hpow1.mul hE1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hF_deriv
      (intervalIntegrable_cpow_sub_one_mul hc_re
        (by fun_prop : Continuous φ).continuousOn) hF0 hF1
    rw [sub_zero] at hftc
    refine Eq.trans ?_ hftc
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ -(z * ((u : ℂ) ^ ((c : ℂ) - 1) *
        (((1 - (u : ℂ)) / 6) * ((4 + (1 + (u : ℂ)) * z) * Complex.exp (halfExpArg u z))))))
        volume 0 1 :=
      ((intervalIntegrable_cpow_sub_one_mul hc_re
        (by fun_prop : Continuous fun u : ℝ ↦ ((1 - (u : ℂ)) / 6) *
          ((4 + (1 + (u : ℂ)) * z) * Complex.exp (halfExpArg u z))).continuousOn).const_mul z).neg
    have hint2 : IntervalIntegrable (fun u : ℝ ↦ (cardioidHalfMap z + (c : ℂ) - 1) *
        ((u : ℂ) ^ ((c : ℂ) - 1) * Complex.exp (halfExpArg u z))) volume 0 1 :=
      (intervalIntegrable_cpow_sub_one_mul hc_re hcont_E.continuousOn).const_mul _
    dsimp only [D', D]
    rw [cardioidBriotBouquetDenom_half_eq, mul_neg, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_add hint1 hint2]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [cardioidHalfMap_eq_poly]; dsimp [φ]; ring
  rw [hq_d, cardioidBriotBouquetHalf_apply, cardioidBriotBouquet_apply]
  change D⁻¹ - ((c : ℂ) - 1) + z * (-D' / D ^ 2) / (D⁻¹ - ((c : ℂ) - 1) + (c : ℂ) - 1) =
    cardioidHalfMap z
  rw [show D⁻¹ - ((c : ℂ) - 1) + (c : ℂ) - 1 = D⁻¹ by ring]
  field_simp [hD_ne]; linear_combination -hlin
private lemma cone_denom_half {c : ℝ} (hc : 1 ≤ c) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hy : 0 ≤ z.im) :
    |(cardioidBriotBouquetDenom (c : ℂ) (z / 2)).im| ≤
      (1 / 2 : ℝ) * (cardioidBriotBouquetDenom (c : ℂ) (z / 2)).re := by
  have hc_pos : 0 < c := by linarith
  have hcont_E : Continuous (fun u : ℝ ↦ Complex.exp (halfExpArg u z)) :=
    Complex.continuous_exp.comp (continuous_halfExpArg z)
  let f : ℝ → ℝ := fun s ↦ |(Complex.exp (halfExpArg s z)).im| -
    (1 / 2 : ℝ) * (Complex.exp (halfExpArg s z)).re
  have hf_cont : Continuous f :=
    (Complex.continuous_im.comp hcont_E).abs.sub
      (continuous_const.mul (Complex.continuous_re.comp hcont_E))
  have habs_le : |(cardioidBriotBouquetDenom (c : ℂ) (z / 2)).im| ≤
      ∫ u in (0 : ℝ)..1, u ^ (c - 1) * |(Complex.exp (halfExpArg u z)).im| := by
    rw [cardioidBriotBouquetDenom_half_eq, im_integral_cpow_mul hc_pos hcont_E.continuousOn]
    calc |∫ u in (0 : ℝ)..1, u ^ (c - 1) * (Complex.exp (halfExpArg u z)).im|
        ≤ ∫ u in (0 : ℝ)..1, |u ^ (c - 1) * (Complex.exp (halfExpArg u z)).im| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ = ∫ u in (0 : ℝ)..1, u ^ (c - 1) * |(Complex.exp (halfExpArg u z)).im| :=
          intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ by
            rw [uIoc_of_le zero_le_one] at hu
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.1.le _)])
  have hwf_nonpos : ∫ u in (0 : ℝ)..1, u ^ (c - 1) * f u ≤ 0 := by
    rcases eq_or_lt_of_le hc with rfl | hc_gt
    · simpa [f] using tail_integral_halfExp_le_zero hz hy le_rfl zero_le_one
    · let G : ℝ → ℝ := fun u ↦ ∫ s in u..1, f s
      let H : ℝ → ℝ := fun u ↦ u ^ (c - 1) * G u
      have hG_cont : ContinuousOn G (Set.Icc 0 1) := by
        have h := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
          (by rw [uIcc_of_le zero_le_one]; exact hf_cont.integrableOn_Icc)
        rwa [uIcc_of_le zero_le_one] at h
      have hH_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt H ((c - 1) * u ^ (c - 2) * G u - u ^ (c - 1) * f u) u := fun u hu ↦
        ((by simpa [show c - 1 - 1 = c - 2 by ring] using
            Real.hasDerivAt_rpow_const (p := c - 1) (Or.inl hu.1.ne') :
            HasDerivAt (fun t : ℝ ↦ t ^ (c - 1)) ((c - 1) * u ^ (c - 2)) u).mul
          (intervalIntegral.integral_hasDerivAt_left (hf_cont.intervalIntegrable u 1)
            (hf_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hf_cont.continuousAt)).congr_deriv
          (by ring)
      have hH0 : Tendsto H (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [H, Real.zero_rpow (by linarith : c - 1 ≠ 0)] using
          (((Real.continuous_rpow_const (by linarith : 0 ≤ c - 1)).continuousAt
            (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).mul
            ((hG_cont 0 (left_mem_Icc.mpr zero_le_one)).mono_left
              (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
                (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self))))
      have hH1 : Tendsto H (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        simpa [H, G] using
          (((Real.continuous_rpow_const (by linarith : 0 ≤ c - 1)).continuousAt
            (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).mul
            ((hG_cont 1 (right_mem_Icc.mpr zero_le_one)).mono_left
              (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
                (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))))
      have hint_G : IntervalIntegrable (fun u : ℝ ↦ (c - 1) * u ^ (c - 2) * G u) volume 0 1 :=
        ((intervalIntegrable_rpow_sub_one_mul (c := c - 1) (by linarith) hG_cont).const_mul
          (c - 1)).congr_ae (Eventually.of_forall fun u ↦ by
            rw [show c - 1 - 1 = c - 2 by ring]; ring)
      have hint_uf : IntervalIntegrable (fun u : ℝ ↦ u ^ (c - 1) * f u) volume 0 1 :=
        ((Real.continuous_rpow_const (by linarith : 0 ≤ c - 1)).mul hf_cont).intervalIntegrable 0 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hH_deriv
        (hint_G.sub hint_uf) hH0 hH1
      rw [sub_self, intervalIntegral.integral_sub hint_G hint_uf, sub_eq_zero] at hftc
      rw [← hftc]
      exact integral_nonpos_of_forall zero_le_one fun u hu ↦ mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by linarith) (Real.rpow_nonneg hu.1 _))
        (tail_integral_halfExp_le_zero hz hy hu.1 hu.2)
  have hsub_eq : (∫ u in (0 : ℝ)..1, u ^ (c - 1) * |(Complex.exp (halfExpArg u z)).im|) -
      (1 / 2 : ℝ) * (∫ u in (0 : ℝ)..1, u ^ (c - 1) * (Complex.exp (halfExpArg u z)).re) =
      ∫ u in (0 : ℝ)..1, u ^ (c - 1) * f u := by
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (c - 1) * |(Complex.exp (halfExpArg u z)).im|)
        volume 0 1 :=
      intervalIntegrable_rpow_sub_one_mul hc_pos
        (Complex.continuous_im.comp hcont_E).abs.continuousOn
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ u ^ (c - 1) * (Complex.exp (halfExpArg u z)).re)
        volume 0 1 :=
      intervalIntegrable_rpow_sub_one_mul hc_pos (Complex.continuous_re.comp hcont_E).continuousOn
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi1 (hi2.const_mul _)]
    exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [f]; ring
  have hre_eq : (cardioidBriotBouquetDenom (c : ℂ) (z / 2)).re =
      ∫ u in (0 : ℝ)..1, u ^ (c - 1) * (Complex.exp (halfExpArg u z)).re := by
    rw [cardioidBriotBouquetDenom_half_eq, re_integral_cpow_mul hc_pos hcont_E.continuousOn]
  linarith
private lemma cone_neg_deriv_denom_half {c : ℝ} (hc : 1 ≤ c) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hy : 0 ≤ z.im) :
    let N := ∫ u in (0 : ℝ)..1, (u : ℂ) ^ ((c : ℂ) - 1) * (((1 - (u : ℂ)) / 6) *
      ((4 + (1 + (u : ℂ)) * z) * Complex.exp (halfExpArg u z)))
    0 < N.re ∧ |N.im| ≤ (65 / 100 : ℝ) * N.re := by
  intro N
  have hc_pos : 0 < c := by linarith
  let g : ℝ → ℂ := fun u ↦ (4 + (1 + (u : ℂ)) * z) * Complex.exp (halfExpArg u z)
  have hg_cont : Continuous g :=
    (by fun_prop : Continuous fun u : ℝ ↦ 4 + (1 + (u : ℂ)) * z).mul
      (Complex.continuous_exp.comp (continuous_halfExpArg z))
  have hφ_cont : ContinuousOn (fun u : ℝ ↦ ((1 - (u : ℂ)) / 6) * g u) (Set.Icc 0 1) :=
    (((continuous_const.sub continuous_ofReal).div_const 6).mul hg_cont).continuousOn
  let w : ℝ → ℝ := fun u ↦ u ^ (c - 1) * ((1 - u) / 6)
  have hw_cont : Continuous w :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ c - 1)).mul
      ((continuous_const.sub continuous_id).div_const 6)
  have hre_eq : N.re = ∫ u in (0 : ℝ)..1, w u * (g u).re := by
    dsimp only [N]; rw [re_integral_cpow_mul hc_pos hφ_cont]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [show ((1 - (u : ℂ)) / 6) = (((1 - u) / 6 : ℝ) : ℂ) by push_cast; ring,
        Complex.re_ofReal_mul]; dsimp only [w]; ring
  have him_eq : N.im = ∫ u in (0 : ℝ)..1, w u * (g u).im := by
    dsimp only [N]; rw [im_integral_cpow_mul hc_pos hφ_cont]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [show ((1 - (u : ℂ)) / 6) = (((1 - u) / 6 : ℝ) : ℂ) by push_cast; ring,
        Complex.im_ofReal_mul]; dsimp only [w]; ring
  have hw_nn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w u := fun u hu ↦
    mul_nonneg (Real.rpow_nonneg hu.1 _) (by linarith [hu.2])
  refine ⟨?_, ?_⟩
  · rw [hre_eq]
    refine intervalIntegral.integral_pos zero_lt_one
      (hw_cont.mul (Complex.continuous_re.comp hg_cont)).continuousOn
      (fun u hu ↦ mul_nonneg (hw_nn u (Ioc_subset_Icc_self hu))
        (pointwise_cone_halfExp_mul hu.1.le hu.2 hz hy).1.le)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
        mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num))
          (pointwise_cone_halfExp_mul (by norm_num) (by norm_num) hz hy).1⟩
  · rw [him_eq, hre_eq]
    calc |∫ u in (0 : ℝ)..1, w u * (g u).im|
        ≤ ∫ u in (0 : ℝ)..1, |w u * (g u).im| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ u in (0 : ℝ)..1, (65 / 100 : ℝ) * (w u * (g u).re) :=
          intervalIntegral.integral_mono_on zero_le_one
            ((hw_cont.mul (Complex.continuous_im.comp hg_cont)).abs.intervalIntegrable 0 1)
            ((continuous_const.mul (hw_cont.mul
              (Complex.continuous_re.comp hg_cont))).intervalIntegrable 0 1) fun u hu ↦ by
            rw [abs_mul, abs_of_nonneg (hw_nn u hu)]
            nlinarith [(pointwise_cone_halfExp_mul hu.1 hu.2 hz hy).2, hw_nn u hu]
      _ = (65 / 100 : ℝ) * ∫ u in (0 : ℝ)..1, w u * (g u).re :=
          intervalIntegral.integral_const_mul _ _
/-- **Strict positivity of `Re(deriv (cardioidBriotBouquetHalf c) z)`** on `Metric.ball 0 1`
for every real `1 ≤ c`. -/
theorem re_deriv_cardioidBriotBouquetHalf_pos {c : ℝ} (hc : 1 ≤ c) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (deriv (cardioidBriotBouquetHalf (c : ℂ)) z).re := by
  have hc_pos : 0 < c := by linarith
  set D : ℂ := cardioidBriotBouquetDenom (c : ℂ) (z / 2)
  set N : ℂ := ∫ u in (0 : ℝ)..1, (u : ℂ) ^ ((c : ℂ) - 1) * (((1 - (u : ℂ)) / 6) *
    ((4 + (1 + (u : ℂ)) * z) * Complex.exp (halfExpArg u z)))
  have hD_ne : D ≠ 0 := cardioidBriotBouquetDenom_half_ne_zero hc_pos hz
  have hq_d : deriv (cardioidBriotBouquetHalf (c : ℂ)) z = N / D ^ 2 := by
    have hfn : cardioidBriotBouquetHalf (c : ℂ) =
        fun w ↦ (cardioidBriotBouquetDenom (c : ℂ) (w / 2))⁻¹ - ((c : ℂ) - 1) :=
      funext fun w ↦ by rw [cardioidBriotBouquetHalf_apply, cardioidBriotBouquet_apply]
    rw [hfn]
    simpa [D, N, neg_neg] using (((hasDerivAt_cardioidBriotBouquetDenom_half (by simpa using hc_pos)
      z).inv hD_ne).sub_const ((c : ℂ) - 1)).deriv
  have hD_pos : 0 < D.re := re_cardioidBriotBouquetDenom_half_pos hc_pos hz
  have hcones : |D.im| ≤ (1 / 2 : ℝ) * D.re ∧ 0 < N.re ∧ |N.im| ≤ (65 / 100 : ℝ) * N.re := by
    by_cases hy : 0 ≤ z.im
    · exact ⟨cone_denom_half hc hz hy, cone_neg_deriv_denom_half hc hz hy⟩
    · have hcz : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 := by
        simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hz
      have hcy : 0 ≤ (starRingEnd ℂ z).im := by simp; linarith
      have hNc := conj_integral_cpow_mul c (φ₁ := fun u ↦ ((1 - (u : ℂ)) / 6) *
          ((4 + (1 + (u : ℂ)) * starRingEnd ℂ z) * Complex.exp (halfExpArg u (starRingEnd ℂ z))))
        (φ₂ := fun u ↦ ((1 - (u : ℂ)) / 6) *
          ((4 + (1 + (u : ℂ)) * z) * Complex.exp (halfExpArg u z)))
        fun u _ ↦ by simp only [map_mul, map_div₀, map_sub, map_add, map_one, map_ofNat,
          Complex.conj_ofReal, ← Complex.exp_conj, halfExpArg_conj]
      have h1 := cone_denom_half hc hcz hcy
      have h2 := cone_neg_deriv_denom_half hc hcz hcy; dsimp only at h2
      rw [cardioidBriotBouquetDenom_half_conj, conj_im, conj_re, abs_neg] at h1
      rw [hNc, conj_im, conj_re, abs_neg] at h2
      exact ⟨h1, h2⟩
  rw [hq_d, div_eq_mul_inv, inv_def, ← mul_assoc, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  refine mul_pos ?_ (inv_pos.mpr (normSq_pos.mpr (pow_ne_zero 2 hD_ne)))
  have hnum : (N * starRingEnd ℂ (D ^ 2)).re =
      N.re * (D.re ^ 2 - D.im ^ 2) + 2 * N.im * D.re * D.im := by
    rw [map_pow, sq, mul_re, mul_re, mul_im, conj_re, conj_im]; ring
  rw [hnum]
  have hD_sq : D.im ^ 2 ≤ (1 / 4 : ℝ) * D.re ^ 2 := by
    rw [← sq_abs]; nlinarith [hcones.1, abs_nonneg D.im]
  have hcross : -(65 / 100 : ℝ) * N.re * D.re ^ 2 ≤ 2 * N.im * D.re * D.im := by
    have habs : |2 * N.im * D.re * D.im| ≤ (65 / 100 : ℝ) * N.re * D.re ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hD_pos]
      nlinarith [mul_le_mul hcones.2.2 hcones.1 (abs_nonneg D.im) (by linarith [hcones.2.1])]
    linarith [(abs_le.mp habs).1]
  nlinarith [hcones.2.1, sq_pos_of_pos hD_pos]
/-- **Noshiro–Warschawski univalence** of `cardioidBriotBouquetHalf c` on `Metric.ball 0 1`
for every real `1 ≤ c`. -/
theorem injOn_cardioidBriotBouquetHalf_ball {c : ℝ} (hc : 1 ≤ c) :
    Set.InjOn (cardioidBriotBouquetHalf (c : ℂ)) (Metric.ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
  by_contra hne
  have hpos := re_div_sub_pos_of_convex_of_deriv_re_pos (convex_ball (0 : ℂ) 1)
    (fun w hw ↦ re_deriv_cardioidBriotBouquetHalf_pos hc hw) hz₁ hz₂ hne
  simp [heq] at hpos

end HalfDiscUnivalence

/-! ### Part 3: Repaired Section 3 Subordination Theorems on the Half-Disc `|z| < 1 / 2` -/

section SectionThreeRepaired

private lemma half_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z / 2 ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_div, norm_ofNat]; linarith [mem_ball_zero_iff.mp hz]
private lemma briotBouquet_halfDisc_core {c : ℝ} (hc : 1 ≤ c) {g₁ g₂ : ℂ → ℂ}
    (hg₁ : IsNormalizedAnalytic g₁)
    (hg₁_dslope : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope g₁ 0 z ≠ 0)
    (hg₂_sub : IsSubordinate (logDerivNormalized g₂) cardioidMap)
    (hbb : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      logDerivNormalized g₂ z =
        logDerivNormalized g₁ z +
          z * deriv (logDerivNormalized g₁) z / (logDerivNormalized g₁ z + (c : ℂ) - 1)) :
    IsSubordinate (fun z ↦ logDerivNormalized g₁ (z / 2)) (cardioidBriotBouquetHalf (c : ℂ)) ∧
      IsSubordinate (cardioidBriotBouquetHalf (c : ℂ)) cardioidHalfMap ∧
      ∀ q' : ℂ → ℂ,
        (∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ (Metric.ball 0 1) → φ 0 = 1 →
          (∀ z ∈ Metric.ball (0 : ℂ) 1, φ z + (c : ℂ) - 1 ≠ 0) →
          IsSubordinate (fun z ↦ φ z + z * deriv φ z / (φ z + (c : ℂ) - 1)) cardioidHalfMap →
          IsSubordinate φ q') →
        IsSubordinate (cardioidBriotBouquetHalf (c : ℂ)) q' := by
  have hc_pos : 0 < c := by linarith
  have hc_re : 0 < ((c : ℂ)).re := by simpa using hc_pos
  have hlog₁_diff : DifferentiableOn ℂ (logDerivNormalized g₁) (Metric.ball 0 1) :=
    Complex.differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
      hg₁.differentiableOn hg₁_dslope
  let φ : ℂ → ℂ := fun z ↦ logDerivNormalized g₁ (z / 2)
  have hφ_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      z * deriv φ z = (z / 2) * deriv (logDerivNormalized g₁) (z / 2) := fun z hz ↦ by
    have hd1 := (hlog₁_diff.differentiableAt (isOpen_ball.mem_nhds (half_mem_ball hz))).hasDerivAt
    have hd2 := hd1.comp z ((hasDerivAt_id' z).div_const (2 : ℂ))
    change z * deriv (logDerivNormalized g₁ ∘ fun x : ℂ ↦ x / 2) z = _
    rw [hd2.deriv]; ring
  have hφ_sub : IsSubordinate
      (fun z ↦ φ z + z * deriv φ z / (1 * φ z + ((c : ℂ) - 1))) cardioidHalfMap := by
    refine (isSubordinate_half_of_isSubordinate_cardioid hg₂_sub).congr_left fun z hz ↦ ?_
    dsimp only; rw [hbb (z / 2) (half_mem_ball hz), ← hφ_deriv z hz]; dsimp only [φ]; ring_nf
  have hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < ((1 : ℂ) * cardioidHalfMap z + ((c : ℂ) - 1)).re :=
    fun z hz ↦ by
      simp only [one_mul, add_re, sub_re, ofReal_re, one_re]
      linarith [re_cardioidHalfMap_gt_half hz]
  have hq_ode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      cardioidBriotBouquetHalf (c : ℂ) z +
        z * deriv (cardioidBriotBouquetHalf (c : ℂ)) z /
          ((1 : ℂ) * cardioidBriotBouquetHalf (c : ℂ) z + ((c : ℂ) - 1)) = cardioidHalfMap z :=
    fun z hz ↦ by simpa only [one_mul, add_sub_assoc] using cardioidBriotBouquetHalf_ode hc_pos hz
  have hsub := briotBouquet_subordination differentiableOn_cardioidHalfMap
    injOn_cardioidHalfMap_ball convex_image_cardioidHalfMap_ball cardioidHalfMap_zero hre
    (hlog₁_diff.comp (differentiableOn_id.div_const (2 : ℂ)) fun _ hz ↦ half_mem_ball hz)
    (by simp) hφ_sub (differentiableOn_cardioidBriotBouquetHalf hc_pos)
    (injOn_cardioidBriotBouquetHalf_ball hc) (cardioidBriotBouquetHalf_zero hc_re) hq_ode
  refine ⟨hsub.1, hsub.2, fun q' hq'_dom ↦ briotBouquet_bestDominant (η := 1) (μ := (c : ℂ) - 1)
    (differentiableOn_cardioidBriotBouquetHalf hc_pos) (cardioidBriotBouquetHalf_zero hc_re)
    (fun z hz ↦ by simpa only [one_mul, add_sub_assoc] using
      cardioidBriotBouquetHalf_add_sub_one_ne_zero hc_pos hz)
    hq_ode fun ψ hψ hψ0 hψ_ne hψ_sub ↦ hq'_dom ψ hψ hψ0
      (fun z hz ↦ by simpa only [one_mul, add_sub_assoc] using hψ_ne z hz)
      (by simpa only [one_mul, add_sub_assoc] using hψ_sub)⟩
/-- **Repaired Theorem 3.1 on the half-disc `|z| < 1 / 2`** (with `f ∈ S^{γ+1}_{α,β}(h_c)`):
for real `0 < α`, `0 < β`, `1 ≤ γ`, if `IsCardioidMittagLefflerStarlike α β (γ + 1) f` and
`mittagLefflerOp α β γ f` has no nonzero zeros in `Metric.ball 0 1`, then
`z ↦ logDerivNormalized (mittagLefflerOp α β γ f) (z / 2)` is subordinate to
`cardioidBriotBouquetHalf γ`, which is subordinate to `cardioidHalfMap` and is the best
dominant. -/
theorem theorem_3_1_repaired_halfDisc {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 1 ≤ γ)
    {f : ℂ → ℂ} (hf : IsCardioidMittagLefflerStarlike (α : ℂ) (β : ℂ) ((γ : ℂ) + 1) f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      mittagLefflerOp (α : ℂ) (β : ℂ) (γ : ℂ) f z ≠ 0) :
    IsSubordinate (fun z ↦ logDerivNormalized (mittagLefflerOp (α : ℂ) (β : ℂ) (γ : ℂ) f) (z / 2))
        (cardioidBriotBouquetHalf (γ : ℂ)) ∧
      IsSubordinate (cardioidBriotBouquetHalf (γ : ℂ)) cardioidHalfMap ∧
      ∀ q' : ℂ → ℂ,
        (∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ (Metric.ball 0 1) → φ 0 = 1 →
          (∀ z ∈ Metric.ball (0 : ℂ) 1, φ z + (γ : ℂ) - 1 ≠ 0) →
          IsSubordinate (fun z ↦ φ z + z * deriv φ z / (φ z + (γ : ℂ) - 1)) cardioidHalfMap →
          IsSubordinate φ q') →
        IsSubordinate (cardioidBriotBouquetHalf (γ : ℂ)) q' := by
  obtain ⟨hf_norm, hf_dslope, hf_sub⟩ := isCardioidMittagLefflerStarlike_iff.mp hf
  have hα_re : 0 < ((α : ℂ)).re := by simpa using hα
  have hβ_re : 0 < ((β : ℂ)).re := by simpa using hβ
  have hγ_ne : (γ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hg₁ := isNormalizedAnalytic_mittagLefflerOp hα_re hβ_re (γ : ℂ) hf_norm
  have hg₁_dslope := (forall_dslope_ne_zero_iff hg₁).mpr hne
  refine briotBouquet_halfDisc_core hγ hg₁ hg₁_dslope hf_sub fun z hz ↦ ?_
  have hden : logDerivNormalized (mittagLefflerOp (α : ℂ) (β : ℂ) (γ : ℂ) f) z +
      (γ : ℂ) - 1 ≠ 0 := by
    have hdrel := dslope_mittagLefflerOp_add_one_gamma_eq hα_re (β : ℂ) (γ : ℂ)
      hf_norm.differentiableOn hz
    have hmul : (logDerivNormalized (mittagLefflerOp (α : ℂ) (β : ℂ) (γ : ℂ) f) z + (γ : ℂ) - 1) *
        dslope (mittagLefflerOp (α : ℂ) (β : ℂ) (γ : ℂ) f) 0 z =
        (γ : ℂ) * dslope (mittagLefflerOp (α : ℂ) (β : ℂ) ((γ : ℂ) + 1) f) 0 z := by
      rw [hdrel, logDerivNormalized_def]; field_simp [hg₁_dslope z hz]; ring
    intro h0; rw [h0, zero_mul] at hmul; exact mul_ne_zero hγ_ne (hf_dslope z hz) hmul.symm
  exact (logDerivNormalized_mittagLefflerOp_add_one_gamma_eq hα_re (β : ℂ) hγ_ne
    hf_norm.differentiableOn hz (hg₁_dslope z hz) hden).2
/-- **Repaired Theorem 3.2 on the half-disc `|z| < 1 / 2`**:
for real `0 < α`, `0 < β` with `1 ≤ β / α` and `γ : ℂ`, if
`IsCardioidMittagLefflerStarlike α β γ f` and `mittagLefflerOp α (β + 1) γ f` has no nonzero zeros
in `Metric.ball 0 1`, then `z ↦ logDerivNormalized (mittagLefflerOp α (β + 1) γ f) (z / 2)` is
subordinate to `cardioidBriotBouquetHalf (β / α)`, which is subordinate to `cardioidHalfMap` and
is the best dominant. -/
theorem theorem_3_2_repaired_halfDisc {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβα : 1 ≤ β / α)
    {γ : ℂ} {f : ℂ → ℂ} (hf : IsCardioidMittagLefflerStarlike (α : ℂ) (β : ℂ) γ f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      mittagLefflerOp (α : ℂ) ((β : ℂ) + 1) γ f z ≠ 0) :
    IsSubordinate
        (fun z ↦ logDerivNormalized (mittagLefflerOp (α : ℂ) ((β : ℂ) + 1) γ f) (z / 2))
        (cardioidBriotBouquetHalf ((β : ℂ) / (α : ℂ))) ∧
      IsSubordinate (cardioidBriotBouquetHalf ((β : ℂ) / (α : ℂ))) cardioidHalfMap ∧
      ∀ q' : ℂ → ℂ,
        (∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ (Metric.ball 0 1) → φ 0 = 1 →
          (∀ z ∈ Metric.ball (0 : ℂ) 1, φ z + (β : ℂ) / (α : ℂ) - 1 ≠ 0) →
          IsSubordinate (fun z ↦ φ z + z * deriv φ z / (φ z + (β : ℂ) / (α : ℂ) - 1))
            cardioidHalfMap →
          IsSubordinate φ q') →
        IsSubordinate (cardioidBriotBouquetHalf ((β : ℂ) / (α : ℂ))) q' := by
  obtain ⟨hf_norm, hf_dslope, hf_sub⟩ := isCardioidMittagLefflerStarlike_iff.mp hf
  have hα_re : 0 < ((α : ℂ)).re := by simpa using hα
  have hα_ne : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα.ne'
  have hβ_ne : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.ne'
  have hβ1_re : 0 < ((β : ℂ) + 1).re := by simp only [add_re, ofReal_re, one_re]; linarith
  have hg₁ := isNormalizedAnalytic_mittagLefflerOp hα_re hβ1_re γ hf_norm
  have hg₁_dslope := (forall_dslope_ne_zero_iff hg₁).mpr hne
  have hcast : (((β / α : ℝ) : ℂ)) = (β : ℂ) / (α : ℂ) := by push_cast; rfl
  rw [← hcast]
  refine briotBouquet_halfDisc_core hβα hg₁ hg₁_dslope hf_sub fun z hz ↦ ?_
  rw [hcast]
  have hden : logDerivNormalized (mittagLefflerOp (α : ℂ) ((β : ℂ) + 1) γ f) z +
      (β : ℂ) / (α : ℂ) - 1 ≠ 0 := by
    have hdrel := dslope_mittagLefflerOp_add_one_beta_eq hα_re hβ_ne γ hf_norm.differentiableOn hz
    have hmul : (α : ℂ) * ((logDerivNormalized (mittagLefflerOp (α : ℂ) ((β : ℂ) + 1) γ f) z +
          (β : ℂ) / (α : ℂ) - 1) * dslope (mittagLefflerOp (α : ℂ) ((β : ℂ) + 1) γ f) 0 z) =
        (β : ℂ) * dslope (mittagLefflerOp (α : ℂ) (β : ℂ) γ f) 0 z := by
      rw [hdrel, logDerivNormalized_def]; field_simp [hα_ne, hg₁_dslope z hz]; ring
    intro h0; rw [h0, zero_mul, mul_zero] at hmul
    exact mul_ne_zero hβ_ne (hf_dslope z hz) hmul.symm
  exact (logDerivNormalized_mittagLefflerOp_eq_of_add_one_beta hα_re hβ_ne γ
    hf_norm.differentiableOn hz (hg₁_dslope z hz) hden).2
/-- **Repaired Theorem 3.3 on the half-disc `|z| < 1 / 2`**:
for real `0 < α`, `0 < β`, `0 ≤ σ` and `γ : ℂ`, if `IsCardioidMittagLefflerStarlike α β γ f` and
`mittagLefflerOp α β γ (bernardiOp σ f)` has no nonzero zeros in `Metric.ball 0 1`, then
`z ↦ logDerivNormalized (mittagLefflerOp α β γ (bernardiOp σ f)) (z / 2)` is subordinate to
`cardioidBriotBouquetHalf (σ + 1)`, which is subordinate to `cardioidHalfMap` (yielding half-disc
cardioid preservation) and is the best dominant. -/
theorem theorem_3_3_repaired_halfDisc {α β σ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hσ : 0 ≤ σ)
    {γ : ℂ} {f : ℂ → ℂ} (hf : IsCardioidMittagLefflerStarlike (α : ℂ) (β : ℂ) γ f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      mittagLefflerOp (α : ℂ) (β : ℂ) γ (bernardiOp (σ : ℂ) f) z ≠ 0) :
    IsSubordinate
        (fun z ↦ logDerivNormalized
          (mittagLefflerOp (α : ℂ) (β : ℂ) γ (bernardiOp (σ : ℂ) f)) (z / 2))
        (cardioidBriotBouquetHalf ((σ : ℂ) + 1)) ∧
      IsSubordinate (cardioidBriotBouquetHalf ((σ : ℂ) + 1)) cardioidHalfMap ∧
      IsSubordinate
        (fun z ↦ logDerivNormalized
          (mittagLefflerOp (α : ℂ) (β : ℂ) γ (bernardiOp (σ : ℂ) f)) (z / 2))
        cardioidHalfMap ∧
      ∀ q' : ℂ → ℂ,
        (∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ (Metric.ball 0 1) → φ 0 = 1 →
          (∀ z ∈ Metric.ball (0 : ℂ) 1, φ z + (σ : ℂ) ≠ 0) →
          IsSubordinate (fun z ↦ φ z + z * deriv φ z / (φ z + (σ : ℂ))) cardioidHalfMap →
          IsSubordinate φ q') →
        IsSubordinate (cardioidBriotBouquetHalf ((σ : ℂ) + 1)) q' := by
  obtain ⟨hf_norm, hf_dslope, hf_sub⟩ := isCardioidMittagLefflerStarlike_iff.mp hf
  have hα_re : 0 < ((α : ℂ)).re := by simpa using hα
  have hβ_re : 0 < ((β : ℂ)).re := by simpa using hβ
  have hσ_re : -1 < ((σ : ℂ)).re := by simp only [ofReal_re]; linarith
  have hσ1_ne : (σ : ℂ) + 1 ≠ 0 := fun h0 ↦ by
    have hre := congrArg re h0; simp only [add_re, ofReal_re, one_re, zero_re] at hre; linarith
  have hg₁ := isNormalizedAnalytic_mittagLefflerOp hα_re hβ_re γ
    (isNormalizedAnalytic_bernardiOp hσ_re hf_norm)
  have hg₁_dslope := (forall_dslope_ne_zero_iff hg₁).mpr hne
  have hcast : (((σ + 1 : ℝ) : ℂ)) = (σ : ℂ) + 1 := by push_cast; rfl
  have hcore := briotBouquet_halfDisc_core (c := σ + 1) (by linarith) hg₁ hg₁_dslope hf_sub
    fun z hz ↦ by
      rw [hcast, show logDerivNormalized
          (mittagLefflerOp (α : ℂ) (β : ℂ) γ (bernardiOp (σ : ℂ) f)) z + ((σ : ℂ) + 1) - 1 =
          logDerivNormalized (mittagLefflerOp (α : ℂ) (β : ℂ) γ (bernardiOp (σ : ℂ) f)) z +
            (σ : ℂ) by ring]
      have hden : logDerivNormalized
          (mittagLefflerOp (α : ℂ) (β : ℂ) γ (bernardiOp (σ : ℂ) f)) z + (σ : ℂ) ≠ 0 := by
        have hdrel := dslope_mittagLefflerOp_bernardiOp_eq hα_re (β : ℂ) γ hσ_re
          hf_norm.differentiableOn hz
        have hmul : (logDerivNormalized
            (mittagLefflerOp (α : ℂ) (β : ℂ) γ (bernardiOp (σ : ℂ) f)) z + (σ : ℂ)) *
            dslope (mittagLefflerOp (α : ℂ) (β : ℂ) γ (bernardiOp (σ : ℂ) f)) 0 z =
            ((σ : ℂ) + 1) * dslope (mittagLefflerOp (α : ℂ) (β : ℂ) γ f) 0 z := by
          rw [hdrel, logDerivNormalized_def]; field_simp [hg₁_dslope z hz]; ring
        intro h0; rw [h0, zero_mul] at hmul; exact mul_ne_zero hσ1_ne (hf_dslope z hz) hmul.symm
      exact (logDerivNormalized_mittagLefflerOp_eq_of_bernardiOp hα_re (β : ℂ) γ hσ_re
        hf_norm.differentiableOn hz (hg₁_dslope z hz) hden).2
  rw [hcast] at hcore
  refine ⟨hcore.1, hcore.2.1, hcore.1.trans hcore.2.1, fun q' hq'_dom ↦ hcore.2.2 q'
    fun φ hφ hφ0 hφ_ne hφ_sub ↦ hq'_dom φ hφ hφ0
      (fun z hz ↦ by simpa [show φ z + ((σ : ℂ) + 1) - 1 = φ z + (σ : ℂ) by ring] using hφ_ne z hz)
      (hφ_sub.congr_left fun z _ ↦ by
        dsimp only; rw [show φ z + ((σ : ℂ) + 1) - 1 = φ z + (σ : ℂ) by ring])⟩
private lemma isCardioidStarlike_add_mul_sq_of_norm_le {a : ℂ} (ha : ‖a‖ ≤ 1 / 4) :
    IsCardioidStarlike (fun z : ℂ ↦ z + a * z ^ 2) := by
  set g : ℂ → ℂ := fun z ↦ z + a * z ^ 2
  have hg_norm : IsNormalizedAnalytic g := isNormalizedAnalytic_iff.mpr
    ⟨(differentiable_id.add ((differentiable_pow 2).const_mul a)).differentiableOn, by simp [g],
      by simpa [g] using ((hasDerivAt_id' (0 : ℂ)).fun_add
        ((hasDerivAt_pow 2 (0 : ℂ)).const_mul a)).deriv⟩
  have hdslope : dslope g 0 = fun z ↦ 1 + a * z := funext fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hg_norm.dslope_zero]; simp
    · rw [hg_norm.dslope_eq_div hz0]; dsimp only [g]; field_simp [hz0]
  have hdslope_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope g 0 z ≠ 0 := fun z hz ↦ by
    rw [hdslope]
    have hlt : ‖-a * z‖ < 1 := by
      rw [norm_mul, norm_neg]; nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z, norm_nonneg a]
    simpa [sub_eq_add_neg] using (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
  rw [isCardioidStarlike_iff, isMaMindaStarlike_iff]; refine ⟨hg_norm, hdslope_ne, ?_⟩
  refine isSubordinate_of_injOn (Complex.differentiableOn_logDerivNormalized isOpen_ball
    (mem_ball_self one_pos) hg_norm.differentiableOn hdslope_ne) differentiableOn_cardioidMap
    injOn_cardioidMap_ball (by simp) ?_
  rintro _ ⟨z, hz, rfl⟩; refine ball_one_two_thirds_subset_image_cardioidMap ?_
  rw [mem_ball, logDerivNormalized_def, hdslope,
    show deriv (fun w : ℂ ↦ 1 + a * w) z = a by simp, dist_eq_norm, add_sub_cancel_left,
    norm_div, norm_mul]
  have hden_ge : 3 / 4 < ‖(1 : ℂ) + a * z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-a * z)
    have hnz : ‖-a * z‖ < 1 / 4 := by
      rw [norm_mul, norm_neg]; nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg a, norm_nonneg z]
    rw [norm_one, show (1 : ℂ) - -a * z = 1 + a * z by ring] at htri; linarith
  rw [div_lt_iff₀ (by linarith)]; nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg a, norm_nonneg z]
private lemma mittagLefflerOp_add_mul_sq {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) (γ c z : ℂ) :
    mittagLefflerOp α β γ (fun w ↦ w + c * w ^ 2) z =
      z + c * (Complex.Gamma β * γ / Complex.Gamma (α + β)) * z ^ 2 := by
  have hfun : (fun w : ℂ ↦ w + c * w ^ 2) =
      fun w ↦ ∑ n ∈ Finset.range 2, (if n = 0 then (1 : ℂ) else c) * w ^ (n + 1) := by
    ext w; simp [Finset.sum_range_succ]
  rw [hfun, mittagLefflerOp_finset_sum hα β γ 2, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  simp only [↓reduceIte, Nat.one_ne_zero, mul_one]
  rw [mittagLefflerCoeff_zero hβ γ, mittagLefflerCoeff_apply]
  simp only [ascPochhammer_one, Polynomial.eval_X, Nat.factorial_one, Nat.cast_one, mul_one,
    one_mul]; ring
private lemma bernardiOp_add_mul_sq {σ : ℂ} (hσ : -1 < σ.re) (a z : ℂ) :
    bernardiOp σ (fun w ↦ w + a * w ^ 2) z = z + ((σ + 1) / (σ + 2)) * a * z ^ 2 := by
  rw [bernardiOp_apply]
  have hdslope : ∀ w : ℂ, dslope (fun v : ℂ ↦ v + a * v ^ 2) 0 w = 1 + a * w := fun w ↦ by
    by_cases hw : w = 0
    · subst hw; rw [dslope_same]
      simpa using ((hasDerivAt_id' (0 : ℂ)).fun_add ((hasDerivAt_pow 2 (0 : ℂ)).const_mul a)).deriv
    · rw [dslope_of_ne _ hw, slope_def_field]; field_simp [hw]; ring
  have hσ1_re : 0 < (σ + 1).re := by simp only [add_re, one_re]; linarith
  have hσ2_re : 0 < (σ + 2).re := by simp only [add_re, re_ofNat]; linarith
  have hsplit : (∫ u in (0 : ℝ)..1, (u : ℂ) ^ σ * dslope (fun v ↦ v + a * v ^ 2) 0 ((u : ℂ) * z)) =
      (∫ u in (0 : ℝ)..1, (u : ℂ) ^ (σ + 1 - 1)) +
      (a * z) * ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (σ + 2 - 1) := by
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ (σ + 1 - 1)) volume 0 1 := by
      simpa only [mul_one] using
        intervalIntegrable_cpow_sub_one_mul hσ1_re (φ := fun _ ↦ 1) continuousOn_const
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ (σ + 2 - 1)) volume 0 1 := by
      simpa only [mul_one] using
        intervalIntegrable_cpow_sub_one_mul hσ2_re (φ := fun _ ↦ 1) continuousOn_const
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1
        (hi2.const_mul (a * z)),
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [hdslope, add_sub_cancel_right, show σ + 2 - 1 = σ + 1 by ring,
      cpow_add _ _ (ofReal_ne_zero.mpr hu.1.ne'), cpow_one]; ring
  have hσ1_ne : σ + 1 ≠ 0 := fun h0 ↦ by simp [h0] at hσ1_re
  have hσ2_ne : σ + 2 ≠ 0 := fun h0 ↦ by simp [h0] at hσ2_re
  rw [hsplit, integral_cpow_sub_one_zero_one hσ1_re, integral_cpow_sub_one_zero_one hσ2_re]
  field_simp [hσ1_ne, hσ2_ne]
/-- **Joint non-identity inhabitation witness for Theorems 3.1, 3.2, and 3.3:** for every real
`0 < α`, `0 < β`, `1 ≤ γ`, `0 ≤ σ`, there exists a non-identity function `f` simultaneously
satisfying all hypotheses of `theorem_3_1_repaired_halfDisc`, `theorem_3_2_repaired_halfDisc`,
and `theorem_3_3_repaired_halfDisc`. -/
theorem exists_ne_id_theorem_3_3_hypotheses {α β γ σ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 1 ≤ γ)
    (hσ : 0 ≤ σ) :
    ∃ f : ℂ → ℂ, ¬ Set.EqOn f id (Metric.ball 0 1) ∧
      IsCardioidMittagLefflerStarlike (α : ℂ) (β : ℂ) ((γ : ℂ) + 1) f ∧
      IsCardioidMittagLefflerStarlike (α : ℂ) (β : ℂ) (γ : ℂ) f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        mittagLefflerOp (α : ℂ) (β : ℂ) (γ : ℂ) f z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        mittagLefflerOp (α : ℂ) ((β : ℂ) + 1) (γ : ℂ) f z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        mittagLefflerOp (α : ℂ) (β : ℂ) (γ : ℂ) (bernardiOp (σ : ℂ) f) z ≠ 0) := by
  have hα_re : 0 < ((α : ℂ)).re := by simpa using hα
  have hβ_re : 0 < ((β : ℂ)).re := by simpa using hβ
  have hβ1_re : 0 < ((β : ℂ) + 1).re := by simp only [add_re, ofReal_re, one_re]; linarith
  have hσ_re : -1 < ((σ : ℂ)).re := by simp only [ofReal_re]; linarith
  have hGβ_pos : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hGαβ_pos : 0 < Real.Gamma (α + β) := Real.Gamma_pos_of_pos (by linarith)
  set c₁ : ℝ := Real.Gamma β * (γ + 1) / Real.Gamma (α + β)
  have hc₁_pos : 0 < c₁ := by positivity
  set κ : ℝ := (4 * c₁)⁻¹
  let f : ℂ → ℂ := fun z ↦ z + (κ : ℂ) * z ^ 2
  have hf_norm : IsNormalizedAnalytic f := isNormalizedAnalytic_iff.mpr
    ⟨(differentiable_id.add ((differentiable_pow 2).const_mul (κ : ℂ))).differentiableOn,
      by simp [f], by simpa [f] using ((hasDerivAt_id' (0 : ℂ)).fun_add
        ((hasDerivAt_pow 2 (0 : ℂ)).const_mul (κ : ℂ))).deriv⟩
  have hf_ne_id : ¬ Set.EqOn f id (Metric.ball 0 1) := fun heq ↦ by
    have hval := heq (show (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 by rw [mem_ball_zero_iff]; norm_num)
    dsimp only [f, id] at hval
    have hκ0 : (κ : ℂ) = 0 := (mul_eq_zero.mp (show (κ : ℂ) * (1 / 2 : ℂ) ^ 2 = 0 by
      linear_combination hval)).resolve_right (by norm_num)
    exact (inv_pos.mpr (by positivity) : 0 < κ).ne' (ofReal_eq_zero.mp hκ0)
  have hML_g1 : ∀ z : ℂ, mittagLefflerOp (α : ℂ) (β : ℂ) ((γ : ℂ) + 1) f z =
      z + (1 / 4 : ℂ) * z ^ 2 := fun z ↦ by
    rw [mittagLefflerOp_add_mul_sq hα_re hβ_re ((γ : ℂ) + 1) (κ : ℂ) z,
      show (α : ℂ) + (β : ℂ) = ((α + β : ℝ) : ℂ) by push_cast; rfl,
      show (γ : ℂ) + 1 = ((γ + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    have hr : κ * (Real.Gamma β * (γ + 1) / Real.Gamma (α + β)) = 1 / 4 := by
      dsimp only [κ, c₁]; field_simp [hc₁_pos.ne']
    rw [show (κ : ℂ) * ((Real.Gamma β : ℂ) * ((γ + 1 : ℝ) : ℂ) / (Real.Gamma (α + β) : ℂ)) =
        (1 / 4 : ℂ) by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_mul, ← ofReal_div,
        ← ofReal_mul]; exact congrArg ((↑) : ℝ → ℂ) hr]
  set a₀ : ℝ := κ * (Real.Gamma β * γ / Real.Gamma (α + β))
  have ha₀_nn : 0 ≤ a₀ := by positivity
  have ha₀_le : a₀ ≤ 1 / 4 := by
    have hle : Real.Gamma β * γ / Real.Gamma (α + β) ≤ c₁ := by dsimp only [c₁]; gcongr; linarith
    have hr : κ * c₁ = 1 / 4 := by dsimp only [κ]; field_simp [hc₁_pos.ne']
    nlinarith [show 0 < κ from inv_pos.mpr (by positivity)]
  have hML_g : ∀ z : ℂ, mittagLefflerOp (α : ℂ) (β : ℂ) (γ : ℂ) f z = z + (a₀ : ℂ) * z ^ 2 :=
    fun z ↦ by
      rw [mittagLefflerOp_add_mul_sq hα_re hβ_re (γ : ℂ) (κ : ℂ) z,
        show (α : ℂ) + (β : ℂ) = ((α + β : ℝ) : ℂ) by push_cast; rfl,
        Complex.Gamma_ofReal, Complex.Gamma_ofReal]
      dsimp only [a₀]; push_cast; rfl
  have hne_quad : ∀ (r : ℝ), 0 ≤ r → r ≤ 1 / 4 → ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      z + (r : ℂ) * z ^ 2 ≠ 0 := fun r hr0 hr4 z hz hz0 h0 ↦ by
    have h1 : 1 + (r : ℂ) * z = 0 :=
      (mul_eq_zero.mp (show z * (1 + (r : ℂ) * z) = 0 by linear_combination h0)).resolve_left hz0
    have hlt : ‖-(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hr0]
      nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    exact (isUnit_one_sub_of_norm_lt_one hlt).ne_zero (by linear_combination h1)
  refine ⟨f, hf_ne_id,
    (isCardioidMittagLefflerStarlike_iff_isCardioidStarlike hα_re hβ_re _).mpr
      ⟨hf_norm, isCardioidStarlike_add_quarter_sq.congr_right fun z _ ↦ (hML_g1 z).symm⟩,
    (isCardioidMittagLefflerStarlike_iff_isCardioidStarlike hα_re hβ_re _).mpr
      ⟨hf_norm, (isCardioidStarlike_add_mul_sq_of_norm_le
        (by rw [norm_real, Real.norm_of_nonneg ha₀_nn]; exact ha₀_le)).congr_right
        fun z _ ↦ (hML_g z).symm⟩,
    fun z hz hz0 ↦ by rw [hML_g z]; exact hne_quad a₀ ha₀_nn ha₀_le z hz hz0, ?_, ?_⟩
  · set a₁ : ℝ := κ * (Real.Gamma (β + 1) * γ / Real.Gamma (α + (β + 1)))
    have ha₁_eq : a₁ = (β / (α + β)) * a₀ := by
      dsimp only [a₁, a₀]
      rw [Real.Gamma_add_one hβ.ne', ← add_assoc, Real.Gamma_add_one (by linarith)]
      field_simp [hGαβ_pos.ne', (show α + β ≠ 0 by linarith)]
    intro z hz hz0
    rw [mittagLefflerOp_add_mul_sq hα_re hβ1_re (γ : ℂ) (κ : ℂ) z,
      show (β : ℂ) + 1 = ((β + 1 : ℝ) : ℂ) by push_cast; rfl,
      show (α : ℂ) + ((β + 1 : ℝ) : ℂ) = ((α + (β + 1) : ℝ) : ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      show (κ : ℂ) * ((Real.Gamma (β + 1) : ℂ) * (γ : ℂ) /
        (Real.Gamma (α + (β + 1)) : ℂ)) = (a₁ : ℂ) by dsimp only [a₁]; push_cast; rfl]
    exact hne_quad a₁ (by rw [ha₁_eq]; positivity)
      (by
        rw [ha₁_eq]
        nlinarith [(div_le_one (by linarith : 0 < α + β)).mpr (by linarith : β ≤ α + β)])
      z hz hz0
  · set a₂ : ℝ := ((σ + 1) / (σ + 2)) * a₀
    intro z hz hz0
    rw [mittagLefflerOp_bernardiOp_eqOn hα_re (β : ℂ) (γ : ℂ) hσ_re hf_norm.differentiableOn hz,
      show mittagLefflerOp (α : ℂ) (β : ℂ) (γ : ℂ) f = fun w ↦ w + (a₀ : ℂ) * w ^ 2 from
        funext hML_g, bernardiOp_add_mul_sq hσ_re (a₀ : ℂ) z,
      show (((σ : ℂ) + 1) / ((σ : ℂ) + 2)) * (a₀ : ℂ) = (a₂ : ℂ) by dsimp only [a₂]; push_cast; rfl]
    exact hne_quad a₂ (by positivity)
      (by
        dsimp only [a₂]
        nlinarith [(div_le_one (by linarith : 0 < σ + 2)).mpr (by linarith : σ + 1 ≤ σ + 2)])
      z hz hz0

end SectionThreeRepaired

end Papers.arxiv_2510_23560
