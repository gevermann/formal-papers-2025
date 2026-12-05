module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takumi Fujiyama, Yoshihiro Kanno,
   "Second-order cone programming for distributionally robust compliance optimization of trusses
   considering input distribution uncertainty", arXiv:2504.01678,
   https://arxiv.org/abs/2504.01678, DOI: https://doi.org/10.1007/s11081-025-10049-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01678.KernelDRO
public import PaperLib.Optimization.Conic.SecondOrderCone

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Triangular Smoothing Kernel and SOCP Decomposition of `\Upsilon_k`

This module formalizes Section 5 (`\eqref{Triangular_kernel}` and Proposition
`Triangular_decomp`) and Appendix A.4 of Fujiyama and Kanno (arXiv:2504.01678) under standard
Lean axioms:

1. **Literal source kernel erratum (`\eqref{Triangular_kernel}`)**: the literal formula
   `triangularKernelPaper` (which writes `y - 1` instead of `1 - y` on `[0, 1]`) takes negative
   values such as `-1 / 2` at `y = 1 / 2`, fails `IsAssumption1Kernel`, `IsAssumption2Kernel`,
   and `IsPaperKernel`, and fails the Proposition `Triangular_decomp` SOCP equivalence at
   `h = 1, c = 1` (`upsilonKernel triangularKernelPaper 1 1 = 1 / 3 ≠ 1`).
2. **Repaired triangular kernel**: `triangularKernel y = max (1 - |y|) 0` satisfies
   `IsAssumption1Kernel`, `IsAssumption2Kernel`, and `IsPaperKernel`, and yields the piecewise
   cubic-linear formula `\eqref{Upsilon_Triangular}` for `upsilonKernel triangularKernel h c`.
3. **SOCP representation (Proposition `Triangular_decomp`)**: for every `h > 0` and `c : ℝ`,
   `upsilonKernel triangularKernel h c` is the least objective value `triangularUpsilonObj h v`
   over all `v : TriangularUpsilonVariables` satisfying `TriangularUpsilonFeasible h c v`.

## Main declarations

- `Papers.arxiv_2504_01678.triangularKernelPaper`,
  `Papers.arxiv_2504_01678.not_isAssumption1Kernel_triangularKernelPaper`,
  `Papers.arxiv_2504_01678.not_isAssumption2Kernel_triangularKernelPaper`,
  `Papers.arxiv_2504_01678.not_isPaperKernel_triangularKernelPaper`,
  `Papers.arxiv_2504_01678.upsilonKernel_triangularKernelPaper_one_one`,
  `Papers.arxiv_2504_01678.not_triangular_decomp_paper`: literal `\eqref{Triangular_kernel}`
  kernel and refutations.
- `Papers.arxiv_2504_01678.triangularKernel`,
  `Papers.arxiv_2504_01678.isAssumption1Kernel_triangularKernel`,
  `Papers.arxiv_2504_01678.isAssumption2Kernel_triangularKernel`,
  `Papers.arxiv_2504_01678.isPaperKernel_triangularKernel`,
  `Papers.arxiv_2504_01678.upsilonKernel_triangularKernel_eq`: repaired triangular kernel,
  kernel assumptions, and closed-form `\Upsilon_k`.
- `Papers.arxiv_2504_01678.TriangularUpsilonVariables`,
  `Papers.arxiv_2504_01678.TriangularUpsilonFeasible`,
  `Papers.arxiv_2504_01678.triangularUpsilonObj`,
  `Papers.arxiv_2504_01678.upsilonKernel_triangularKernel_le_triangularUpsilonObj`,
  `Papers.arxiv_2504_01678.exists_triangularUpsilon_eq_upsilonKernel`,
  `Papers.arxiv_2504_01678.isLeast_triangularUpsilonObj`,
  `Papers.arxiv_2504_01678.upsilonKernel_triangularKernel_eq_sInf_socp`: Proposition
  `Triangular_decomp` SOCP weak duality, attainment, and optimal-value equality.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_01678

open MeasureTheory

/-! ### Literal source triangular kernel erratum (`5.tex:9-14`) -/

/-- Literal triangular kernel formula written in Eq. `(Triangular_kernel)`, which writes
`y - 1` instead of `1 - y` on `[0, 1]`. -/
def triangularKernelPaper (y : ℝ) : ℝ :=
  if -1 ≤ y ∧ y ≤ 0 then y + 1 else if 0 ≤ y ∧ y ≤ 1 then y - 1 else 0

/-- Unfolding formula for `triangularKernelPaper`. -/
lemma triangularKernelPaper_def :
    triangularKernelPaper = fun y : ℝ ↦
      if -1 ≤ y ∧ y ≤ 0 then y + 1 else if 0 ≤ y ∧ y ≤ 1 then y - 1 else 0 := by
  rfl

/-- Pointwise evaluation of `triangularKernelPaper`. -/
@[simp, grind =]
lemma triangularKernelPaper_apply (y : ℝ) :
    triangularKernelPaper y =
      if -1 ≤ y ∧ y ≤ 0 then y + 1 else if 0 ≤ y ∧ y ≤ 1 then y - 1 else 0 := by
  rfl

/-- At `y = 1 / 2`, the literal source kernel `triangularKernelPaper` evaluates to `-(1 / 2)`. -/
theorem triangularKernelPaper_at_half : triangularKernelPaper (1 / 2) = -(1 / 2) := by
  rw [triangularKernelPaper_apply]
  split_ifs <;> norm_num at *

/-- The literal source kernel `triangularKernelPaper` violates Assumption 1 (nonnegativity). -/
theorem not_isAssumption1Kernel_triangularKernelPaper :
    ¬ IsAssumption1Kernel triangularKernelPaper := by
  intro hk
  have h := hk.nonneg (1 / 2)
  rw [triangularKernelPaper_at_half] at h
  norm_num at h

/-- The literal source kernel `triangularKernelPaper` violates Assumption 2 (evenness). -/
theorem not_isAssumption2Kernel_triangularKernelPaper :
    ¬ IsAssumption2Kernel triangularKernelPaper := by
  intro hk
  have hev := hk.even (1 / 2)
  rw [triangularKernelPaper_at_half, triangularKernelPaper_apply] at hev
  split_ifs at hev <;> linarith

/-- The literal source kernel `triangularKernelPaper` violates `IsPaperKernel`. -/
theorem not_isPaperKernel_triangularKernelPaper : ¬ IsPaperKernel triangularKernelPaper :=
  fun hk ↦ not_isAssumption1Kernel_triangularKernelPaper hk.isAssumption1Kernel

private lemma integral_poly2 (a b c₀ c₁ c₂ : ℝ) :
    ∫ y in a..b, (c₀ + c₁ * y + c₂ * y ^ 2) =
      c₀ * (b - a) + c₁ * (b ^ 2 - a ^ 2) / 2 + c₂ * (b ^ 3 - a ^ 3) / 3 := by
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume a b :=
    continuous_const.intervalIntegrable a b
  have hi1 : IntervalIntegrable (fun y : ℝ ↦ c₁ * y) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun y : ℝ ↦ c₂ * y ^ 2) volume a b :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable a b
  rw [intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  simp only [smul_eq_mul]
  ring

private lemma integral_Iic_split_Ioc {f g₁ g₂ : ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hc1 : Continuous g₁) (hc2 : Continuous g₂)
    (hf0 : ∀ y ≤ a, f y = 0) (hf1 : ∀ y ∈ Set.Ioc a b, f y = g₁ y)
    (hf2 : ∀ y ∈ Set.Ioc b c, f y = g₂ y) (hf3 : ∀ y ∈ Set.Ioc c d, f y = 0) :
    ∫ y in Set.Iic d, f y = (∫ y in a..b, g₁ y) + ∫ y in b..c, g₂ y := by
  have hind : (Set.Iic d).indicator f =
      fun y ↦ (Set.Ioc a b).indicator g₁ y + (Set.Ioc b c).indicator g₂ y := by
    ext y
    by_cases hy : y ≤ d
    · rw [Set.indicator_of_mem hy]
      by_cases hya : y ≤ a
      · have hnot1 : y ∉ Set.Ioc a b := fun h ↦ by linarith [h.1]
        have hnot2 : y ∉ Set.Ioc b c := fun h ↦ by linarith [h.1]
        rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2, add_zero, hf0 y hya]
      · by_cases hyb : y ≤ b
        · have hmem1 : y ∈ Set.Ioc a b := ⟨by linarith, hyb⟩
          have hnot2 : y ∉ Set.Ioc b c := fun h ↦ by linarith [h.1]
          rw [Set.indicator_of_mem hmem1, Set.indicator_of_notMem hnot2, add_zero, hf1 y hmem1]
        · by_cases hyc : y ≤ c
          · have hnot1 : y ∉ Set.Ioc a b := fun h ↦ by linarith [h.2]
            have hmem2 : y ∈ Set.Ioc b c := ⟨by linarith, hyc⟩
            rw [Set.indicator_of_notMem hnot1, Set.indicator_of_mem hmem2, zero_add, hf2 y hmem2]
          · have hnot1 : y ∉ Set.Ioc a b := fun h ↦ by linarith [h.2]
            have hnot2 : y ∉ Set.Ioc b c := fun h ↦ by linarith [h.2]
            rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2, add_zero,
              hf3 y ⟨by linarith, hy⟩]
    · have hnot1 : y ∉ Set.Ioc a b := fun h ↦ by linarith [h.2]
      have hnot2 : y ∉ Set.Ioc b c := fun h ↦ by linarith [h.2]
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hnot1,
        Set.indicator_of_notMem hnot2, add_zero]
  have hi1 : Integrable ((Set.Ioc a b).indicator g₁) volume :=
    hc1.integrableOn_Ioc.integrable_indicator measurableSet_Ioc
  have hi2 : Integrable ((Set.Ioc b c).indicator g₂) volume :=
    hc2.integrableOn_Ioc.integrable_indicator measurableSet_Ioc
  rw [← integral_indicator measurableSet_Iic, hind, integral_add hi1 hi2,
    integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hbc]

private lemma triangularKernelPaper_of_Ioc_left {y : ℝ} (hy : y ∈ Set.Ioc (-1 : ℝ) 0) :
    triangularKernelPaper y = y + 1 := by
  rw [triangularKernelPaper_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hy.1.le, hy.2⟩ h]

private lemma triangularKernelPaper_of_Ioc_right {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    triangularKernelPaper y = y - 1 := by
  rw [triangularKernelPaper_apply, ite_eq_right_iff.mpr fun h ↦ by linarith [hy.1, h.2],
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hy.1.le, hy.2⟩ h]

private lemma triangularKernelPaper_of_le_neg_one {y : ℝ} (hy : y ≤ -1) :
    triangularKernelPaper y = 0 := by
  rw [triangularKernelPaper_apply]
  split_ifs with h1 h2
  · linarith [h1.1]
  · linarith [h2.1]
  · rfl

/-- Exact value of `\Upsilon_k(1)` for the literal source kernel `triangularKernelPaper` at
bandwidth `h = 1`: `upsilonKernel triangularKernelPaper 1 1 = 1 / 3`. -/
theorem upsilonKernel_triangularKernelPaper_one_one :
    upsilonKernel triangularKernelPaper 1 1 = 1 / 3 := by
  have hcdf : kernelCdf triangularKernelPaper 1 = 0 := by
    rw [kernelCdf_apply, integral_Iic_split_Ioc (a := -1) (b := 0) (c := 1) (d := 1)
      (g₁ := fun u ↦ u + 1) (g₂ := fun u ↦ u - 1) (by norm_num) (by norm_num) le_rfl
      (by fun_prop) (by fun_prop) (fun _ ↦ triangularKernelPaper_of_le_neg_one)
      (fun _ ↦ triangularKernelPaper_of_Ioc_left) (fun _ ↦ triangularKernelPaper_of_Ioc_right)
      (fun _ hy ↦ absurd hy.2 (not_le_of_gt hy.1))]
    have hL : ∫ u in (-1 : ℝ)..0, (u + 1) = 1 / 2 := by
      have hcongr : (fun u : ℝ ↦ u + 1) = fun u ↦ 1 + 1 * u + 0 * u ^ 2 := funext fun u ↦ by ring
      rw [hcongr, integral_poly2]; norm_num
    have hR : ∫ u in (0 : ℝ)..1, (u - 1) = -(1 / 2) := by
      have hcongr : (fun u : ℝ ↦ u - 1) = fun u ↦ (-1) + 1 * u + 0 * u ^ 2 :=
        funext fun u ↦ by ring
      rw [hcongr, integral_poly2]; norm_num
    rw [hL, hR]; ring
  have hmom : kernelFirstMoment triangularKernelPaper 1 = -(1 / 3) := by
    rw [kernelFirstMoment_apply, integral_Iic_split_Ioc (a := -1) (b := 0) (c := 1) (d := 1)
      (g₁ := fun u ↦ u * (u + 1)) (g₂ := fun u ↦ u * (u - 1)) (by norm_num) (by norm_num) le_rfl
      (by fun_prop) (by fun_prop)
      (fun y hy ↦ by rw [triangularKernelPaper_of_le_neg_one hy, mul_zero])
      (fun y hy ↦ by rw [triangularKernelPaper_of_Ioc_left hy])
      (fun y hy ↦ by rw [triangularKernelPaper_of_Ioc_right hy])
      (fun _ hy ↦ absurd hy.2 (not_le_of_gt hy.1))]
    have hL : ∫ u in (-1 : ℝ)..0, u * (u + 1) = -(1 / 6) := by
      have hcongr : (fun u : ℝ ↦ u * (u + 1)) = fun u ↦ 0 + 1 * u + 1 * u ^ 2 :=
        funext fun u ↦ by ring
      rw [hcongr, integral_poly2]; norm_num
    have hR : ∫ u in (0 : ℝ)..1, u * (u - 1) = -(1 / 6) := by
      have hcongr : (fun u : ℝ ↦ u * (u - 1)) = fun u ↦ 0 + (-1) * u + 1 * u ^ 2 :=
        funext fun u ↦ by ring
      rw [hcongr, integral_poly2]; norm_num
    rw [hL, hR]; ring
  rw [upsilonKernel_apply, kernelPsi_apply, div_one, hcdf, hmom]
  ring

/-! ### Repaired triangular kernel and piecewise `\Upsilon_k` (`9_appendix.tex:126-137`) -/

/-- The standard symmetric triangular smoothing kernel `k(y) = max (1 - |y|) 0`
(`(1 - |y|) 1_{|y| ≤ 1}` in `9_appendix.tex:126`). -/
def triangularKernel (y : ℝ) : ℝ :=
  max (1 - |y|) 0

/-- Unfolding formula for `triangularKernel`. -/
lemma triangularKernel_def : triangularKernel = fun y : ℝ ↦ max (1 - |y|) 0 := by
  rfl

/-- Pointwise evaluation of `triangularKernel`. -/
@[simp, grind =]
lemma triangularKernel_apply (y : ℝ) : triangularKernel y = max (1 - |y|) 0 := by
  rfl

/-- Indicator-style piecewise representation of `triangularKernel`. -/
theorem triangularKernel_eq_ite (y : ℝ) :
    triangularKernel y = if |y| ≤ 1 then 1 - |y| else 0 := by
  rw [triangularKernel_apply]
  split_ifs with h
  · exact max_eq_left (sub_nonneg.mpr h)
  · exact max_eq_right (sub_nonpos.mpr (le_of_not_ge h))

private lemma triangularKernel_eq_indicator :
    triangularKernel = (Set.Icc (-1 : ℝ) 1).indicator (fun y ↦ 1 - |y|) := by
  ext y
  rw [triangularKernel_eq_ite]
  by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
  · have habs : |y| ≤ 1 := abs_le.mpr hy
    rw [Set.indicator_of_mem hy, ite_eq_left_iff.mpr fun h ↦ absurd habs h]
  · have habs : ¬ |y| ≤ 1 := fun h ↦ hy (abs_le.mp h)
    rw [Set.indicator_of_notMem hy, ite_eq_right_iff.mpr fun h ↦ absurd h habs]

private lemma triangularKernel_of_le_neg_one {y : ℝ} (hy : y ≤ -1) :
    triangularKernel y = 0 := by
  rw [triangularKernel_apply, max_eq_right_iff, sub_nonpos]
  exact (neg_le_abs y).trans' (by linarith)

private lemma triangularKernel_of_one_lt {y : ℝ} (hy : 1 < y) :
    triangularKernel y = 0 := by
  rw [triangularKernel_apply, max_eq_right_iff, sub_nonpos]
  exact (le_abs_self y).trans' hy.le

private lemma triangularKernel_of_Ioc_left {y : ℝ} (hy : y ∈ Set.Ioc (-1 : ℝ) 0) :
    triangularKernel y = 1 + y := by
  rw [triangularKernel_apply, abs_of_nonpos hy.2, max_eq_left (by linarith [hy.1])]
  ring

private lemma triangularKernel_of_Ioc_right {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    triangularKernel y = 1 - y := by
  rw [triangularKernel_apply, abs_of_nonneg hy.1.le, max_eq_left (by linarith [hy.2])]

/-- The repaired triangular kernel `triangularKernel` satisfies Assumption 1
(`IsAssumption1Kernel`). -/
theorem isAssumption1Kernel_triangularKernel : IsAssumption1Kernel triangularKernel := by
  rw [isAssumption1Kernel_iff]
  have hint : Integrable triangularKernel volume := by
    rw [triangularKernel_eq_indicator]
    exact (continuous_const.sub continuous_abs).integrableOn_Icc.integrable_indicator
      measurableSet_Icc
  refine ⟨hint, fun y ↦ le_max_right _ _, ⟨1, fun y ↦ ?_⟩, ?_⟩
  · rw [triangularKernel_apply]
    exact max_le (by linarith [abs_nonneg y]) zero_le_one
  · have hind_iic : (Set.Iic (1 : ℝ)).indicator triangularKernel = triangularKernel := by
      ext y
      by_cases hy : y ≤ 1
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, triangularKernel_of_one_lt (lt_of_not_ge hy)]
    rw [← hind_iic, integral_indicator measurableSet_Iic,
      integral_Iic_split_Ioc (a := -1) (b := 0) (c := 1) (d := 1)
        (g₁ := fun u ↦ 1 + u) (g₂ := fun u ↦ 1 - u) (by norm_num) (by norm_num) le_rfl
        (by fun_prop) (by fun_prop) (fun _ ↦ triangularKernel_of_le_neg_one)
        (fun _ ↦ triangularKernel_of_Ioc_left) (fun _ ↦ triangularKernel_of_Ioc_right)
        (fun _ hy ↦ absurd hy.2 (not_le_of_gt hy.1))]
    have hL : ∫ u in (-1 : ℝ)..0, (1 + u) = 1 / 2 := by
      have hcongr : (fun u : ℝ ↦ 1 + u) = fun u ↦ 1 + 1 * u + 0 * u ^ 2 := funext fun u ↦ by ring
      rw [hcongr, integral_poly2]; norm_num
    have hR : ∫ u in (0 : ℝ)..1, (1 - u) = 1 / 2 := by
      have hcongr : (fun u : ℝ ↦ 1 - u) = fun u ↦ 1 + (-1) * u + 0 * u ^ 2 :=
        funext fun u ↦ by ring
      rw [hcongr, integral_poly2]; norm_num
    rw [hL, hR]; norm_num

/-- The repaired triangular kernel `triangularKernel` satisfies Assumption 2
(`IsAssumption2Kernel`). -/
theorem isAssumption2Kernel_triangularKernel : IsAssumption2Kernel triangularKernel := by
  rw [isAssumption2Kernel_iff]
  refine ⟨fun y ↦ by simp [triangularKernel_apply, abs_neg], ?_⟩
  have heq : (fun y : ℝ ↦ y ^ 2 * triangularKernel y) =
      (Set.Icc (-1 : ℝ) 1).indicator (fun y ↦ y ^ 2 * (1 - |y|)) := by
    ext y
    rw [triangularKernel_eq_indicator]
    by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hy]
  rw [heq]
  exact ((continuous_pow 2).mul
    (continuous_const.sub continuous_abs)).integrableOn_Icc.integrable_indicator
    measurableSet_Icc

/-- The repaired triangular kernel `triangularKernel` satisfies `IsPaperKernel` (Assumptions 1
and 2). -/
theorem isPaperKernel_triangularKernel : IsPaperKernel triangularKernel :=
  isPaperKernel_of_assumption1_and_assumption2 isAssumption1Kernel_triangularKernel
    isAssumption2Kernel_triangularKernel

private lemma integral_sub_mul_one_add (t b : ℝ) :
    ∫ y in (-1 : ℝ)..b, (t - y) * (1 + y) =
      (t + 1) * (1 + b) ^ 2 / 2 - (1 + b) ^ 3 / 3 := by
  have hcongr : (fun y : ℝ ↦ (t - y) * (1 + y)) = fun y ↦ t + (t - 1) * y + (-1) * y ^ 2 :=
    funext fun y ↦ by ring
  rw [hcongr, integral_poly2]
  ring

private lemma integral_sub_mul_one_sub (t b : ℝ) :
    ∫ y in (0 : ℝ)..b, (t - y) * (1 - y) =
      (-(t - 1) * (1 - b) ^ 2 / 2 - (1 - b) ^ 3 / 3) - (-(t - 1) / 2 - 1 / 3) := by
  have hcongr : (fun y : ℝ ↦ (t - y) * (1 - y)) = fun y ↦ t + (-(t + 1)) * y + 1 * y ^ 2 :=
    funext fun y ↦ by ring
  rw [hcongr, integral_poly2]
  ring

private lemma kernelPsi_triangularKernel_eq (t : ℝ) :
    kernelPsi triangularKernel t =
      if t < -1 then 0
      else if t < 0 then (t + 1) ^ 3 / 6
      else if t < 1 then (1 - t) ^ 3 / 6 + t
      else t := by
  have hpsi : kernelPsi triangularKernel t =
      ∫ y in Set.Iic t, (t - y) * triangularKernel y := by
    have h := upsilonKernel_eq_setIntegral isPaperKernel_triangularKernel one_ne_zero t
    simpa [upsilonKernel_apply] using h
  rw [hpsi]
  split_ifs with h1 h2 h3
  · refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    rw [triangularKernel_of_le_neg_one (le_trans hy h1.le), mul_zero]
  · have ht1 : -1 ≤ t := le_of_not_gt h1
    rw [integral_Iic_split_Ioc (g₁ := fun y ↦ (t - y) * (1 + y))
      (g₂ := fun y ↦ (t - y) * (1 - y)) ht1 le_rfl le_rfl (by fun_prop) (by fun_prop)
      (fun y hy ↦ by rw [triangularKernel_of_le_neg_one hy, mul_zero])
      (fun y hy ↦ by rw [triangularKernel_of_Ioc_left ⟨hy.1, hy.2.trans h2.le⟩])
      (fun _ hy ↦ absurd hy.2 (not_le_of_gt hy.1))
      (fun _ hy ↦ absurd hy.2 (not_le_of_gt hy.1)),
      intervalIntegral.integral_same, add_zero, integral_sub_mul_one_add t t]
    ring
  · have ht0 : 0 ≤ t := le_of_not_gt h2
    rw [integral_Iic_split_Ioc (a := -1) (b := 0) (c := t) (d := t)
      (g₁ := fun y ↦ (t - y) * (1 + y)) (g₂ := fun y ↦ (t - y) * (1 - y))
      (by norm_num) ht0 le_rfl (by fun_prop) (by fun_prop)
      (fun y hy ↦ by rw [triangularKernel_of_le_neg_one hy, mul_zero])
      (fun y hy ↦ by rw [triangularKernel_of_Ioc_left hy])
      (fun y hy ↦ by rw [triangularKernel_of_Ioc_right ⟨hy.1, hy.2.trans h3.le⟩])
      (fun _ hy ↦ absurd hy.2 (not_le_of_gt hy.1)),
      integral_sub_mul_one_add t 0, integral_sub_mul_one_sub t t]
    ring
  · have ht1 : 1 ≤ t := le_of_not_gt h3
    rw [integral_Iic_split_Ioc (a := -1) (b := 0) (c := 1) (d := t)
      (g₁ := fun y ↦ (t - y) * (1 + y)) (g₂ := fun y ↦ (t - y) * (1 - y))
      (by norm_num) (by norm_num) ht1 (by fun_prop) (by fun_prop)
      (fun y hy ↦ by rw [triangularKernel_of_le_neg_one hy, mul_zero])
      (fun y hy ↦ by rw [triangularKernel_of_Ioc_left hy])
      (fun y hy ↦ by rw [triangularKernel_of_Ioc_right hy])
      (fun y hy ↦ by rw [triangularKernel_of_one_lt hy.1, mul_zero]),
      integral_sub_mul_one_add t 0, integral_sub_mul_one_sub t 1]
    ring

/-- Piecewise closed form `\eqref{Upsilon_Triangular}` for `upsilonKernel triangularKernel h c`
when `0 < h` (`9_appendix.tex:129-137`). -/
theorem upsilonKernel_triangularKernel_eq {h : ℝ} (hh : 0 < h) (c : ℝ) :
    upsilonKernel triangularKernel h c =
      if c < -h then 0
      else if c < 0 then (c + h) ^ 3 / (6 * h ^ 2)
      else if c < h then (h - c) ^ 3 / (6 * h ^ 2) + c
      else c := by
  rw [upsilonKernel_apply, kernelPsi_triangularKernel_eq]
  have h1 : c / h < -1 ↔ c < -h := by rw [div_lt_iff₀ hh, neg_one_mul]
  have h2 : c / h < 0 ↔ c < 0 := by rw [div_lt_iff₀ hh, zero_mul]
  have h3 : c / h < 1 ↔ c < h := by rw [div_lt_one hh]
  simp only [h1, h2, h3]
  split_ifs
  · ring
  · field_simp [hh.ne']
  · field_simp [hh.ne']
  · rw [mul_div_cancel₀ c hh.ne']

/-! ### SOCP reformulation of `\Upsilon_k` (Proposition `Triangular_decomp`, `5.tex:16-61`) -/

/-- Optimization variables `(c_{c1}, c_{c2}, c_a, s_1, s_2, s_3, r_1, r_2)` for the
second-order cone programming reformulation of `\Upsilon_k(c)` with the triangular kernel. -/
@[ext]
structure TriangularUpsilonVariables where
  /-- First cubic decomposition variable `c_{c1}`. -/
  cc₁ : ℝ
  /-- Second cubic decomposition variable `c_{c2}`. -/
  cc₂ : ℝ
  /-- Linear decomposition variable `c_a`. -/
  ca : ℝ
  /-- Epigraph variable `s_1` bounding `c_{c1}^3`. -/
  s₁ : ℝ
  /-- Epigraph variable `s_2` bounding `c_{c2}^3`. -/
  s₂ : ℝ
  /-- Epigraph variable `s_3` bounding `5h / 6 - c_{c2}`. -/
  s₃ : ℝ
  /-- Auxiliary epigraph variable `r_1` bounding `c_{c1}^2`. -/
  r₁ : ℝ
  /-- Auxiliary epigraph variable `r_2` bounding `c_{c2}^2`. -/
  r₂ : ℝ

/-- Second-order cone programming constraints `\eqref{Triangular Upsilon}` in Proposition
`Triangular_decomp` (`5.tex:24-55`). -/
def TriangularUpsilonFeasible (h c : ℝ) (v : TriangularUpsilonVariables) : Prop :=
  WithLp.toLp 2 (v.s₁ + v.cc₁, (!₂[v.s₁ - v.cc₁, 2 * v.r₁] : EuclideanSpace ℝ (Fin 2))) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
    WithLp.toLp 2 (v.r₁ + 1 / 4, (!₂[v.r₁ - 1 / 4, v.cc₁] : EuclideanSpace ℝ (Fin 2))) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
    WithLp.toLp 2 (v.s₂ + v.cc₂, (!₂[v.s₂ - v.cc₂, 2 * v.r₂] : EuclideanSpace ℝ (Fin 2))) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
    WithLp.toLp 2 (v.r₂ + 1 / 4, (!₂[v.r₂ - 1 / 4, v.cc₂] : EuclideanSpace ℝ (Fin 2))) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
    5 * h / 6 ≤ v.s₃ + v.cc₂ ∧
    c ≤ v.ca + v.cc₁ - v.cc₂ ∧
    0 ≤ v.cc₁ ∧ v.cc₁ ≤ h ∧ 0 ≤ v.cc₂ ∧ v.cc₂ ≤ h ∧ 0 ≤ v.ca

/-- Unfolding formula for `TriangularUpsilonFeasible`. -/
lemma triangularUpsilonFeasible_def (h c : ℝ) (v : TriangularUpsilonVariables) :
    TriangularUpsilonFeasible h c v =
      (WithLp.toLp 2 (v.s₁ + v.cc₁, (!₂[v.s₁ - v.cc₁, 2 * v.r₁] : EuclideanSpace ℝ (Fin 2))) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
        WithLp.toLp 2 (v.r₁ + 1 / 4, (!₂[v.r₁ - 1 / 4, v.cc₁] : EuclideanSpace ℝ (Fin 2))) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
        WithLp.toLp 2 (v.s₂ + v.cc₂, (!₂[v.s₂ - v.cc₂, 2 * v.r₂] : EuclideanSpace ℝ (Fin 2))) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
        WithLp.toLp 2 (v.r₂ + 1 / 4, (!₂[v.r₂ - 1 / 4, v.cc₂] : EuclideanSpace ℝ (Fin 2))) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
        5 * h / 6 ≤ v.s₃ + v.cc₂ ∧
        c ≤ v.ca + v.cc₁ - v.cc₂ ∧
        0 ≤ v.cc₁ ∧ v.cc₁ ≤ h ∧ 0 ≤ v.cc₂ ∧ v.cc₂ ≤ h ∧ 0 ≤ v.ca) := by
  rfl

/-- Characterization of `TriangularUpsilonFeasible`. -/
@[simp, grind =]
lemma triangularUpsilonFeasible_iff {h c : ℝ} {v : TriangularUpsilonVariables} :
    TriangularUpsilonFeasible h c v ↔
      WithLp.toLp 2 (v.s₁ + v.cc₁, (!₂[v.s₁ - v.cc₁, 2 * v.r₁] : EuclideanSpace ℝ (Fin 2))) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
        WithLp.toLp 2 (v.r₁ + 1 / 4, (!₂[v.r₁ - 1 / 4, v.cc₁] : EuclideanSpace ℝ (Fin 2))) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
        WithLp.toLp 2 (v.s₂ + v.cc₂, (!₂[v.s₂ - v.cc₂, 2 * v.r₂] : EuclideanSpace ℝ (Fin 2))) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
        WithLp.toLp 2 (v.r₂ + 1 / 4, (!₂[v.r₂ - 1 / 4, v.cc₂] : EuclideanSpace ℝ (Fin 2))) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
        5 * h / 6 ≤ v.s₃ + v.cc₂ ∧
        c ≤ v.ca + v.cc₁ - v.cc₂ ∧
        0 ≤ v.cc₁ ∧ v.cc₁ ≤ h ∧ 0 ≤ v.cc₂ ∧ v.cc₂ ≤ h ∧ 0 ≤ v.ca := by
  exact Iff.rfl

/-- Objective function `c_a + (s_1 + s_2) / (6h^2) + s_3` of `\eqref{Triangular Upsilon}`. -/
def triangularUpsilonObj (h : ℝ) (v : TriangularUpsilonVariables) : ℝ :=
  v.ca + (v.s₁ + v.s₂) / (6 * h ^ 2) + v.s₃

/-- Unfolding formula for `triangularUpsilonObj`. -/
lemma triangularUpsilonObj_def (h : ℝ) :
    triangularUpsilonObj h = fun v : TriangularUpsilonVariables ↦
      v.ca + (v.s₁ + v.s₂) / (6 * h ^ 2) + v.s₃ := by
  rfl

/-- Pointwise evaluation of `triangularUpsilonObj`. -/
@[simp, grind =]
lemma triangularUpsilonObj_apply (h : ℝ) (v : TriangularUpsilonVariables) :
    triangularUpsilonObj h v = v.ca + (v.s₁ + v.s₂) / (6 * h ^ 2) + v.s₃ := by
  rfl

private lemma norm_fin2_sq (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two]

private lemma soc_cubic_le {c s r : ℝ} (hc : 0 ≤ c)
    (hs : WithLp.toLp 2 (s + c, (!₂[s - c, 2 * r] : EuclideanSpace ℝ (Fin 2))) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)))
    (hr : WithLp.toLp 2 (r + 1 / 4, (!₂[r - 1 / 4, c] : EuclideanSpace ℝ (Fin 2))) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) :
    c ^ 3 ≤ s := by
  rw [ProperCone.mem_secondOrderCone_iff] at hs hr
  simp only [WithLp.toLp_snd, WithLp.toLp_fst] at hs hr
  have hs_nonneg : 0 ≤ s + c := (norm_nonneg _).trans hs
  have hs_sq : (s - c) ^ 2 + (2 * r) ^ 2 ≤ (s + c) ^ 2 := by
    rw [← norm_fin2_sq (s - c) (2 * r)]
    exact pow_le_pow_left₀ (norm_nonneg _) hs 2
  have hr_sq : (r - 1 / 4) ^ 2 + c ^ 2 ≤ (r + 1 / 4) ^ 2 := by
    rw [← norm_fin2_sq (r - 1 / 4) c]
    exact pow_le_pow_left₀ (norm_nonneg _) hr 2
  have hcr : c ^ 2 ≤ r := by linarith
  have hrs : r ^ 2 ≤ s * c := by linarith
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · linarith
  · have hc4 : c ^ 4 ≤ r ^ 2 := by
      have h1 : (c ^ 2) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (sq_nonneg c) hcr 2
      linarith
    have hmul : c ^ 3 * c ≤ s * c := by linarith [show c ^ 4 = c ^ 3 * c by ring]
    exact le_of_mul_le_mul_right hmul hcpos

private lemma mem_soc_of_cubic_witness {c : ℝ} (hc : 0 ≤ c) :
    WithLp.toLp 2 (c ^ 3 + c, (!₂[c ^ 3 - c, 2 * c ^ 2] : EuclideanSpace ℝ (Fin 2))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
      WithLp.toLp 2 (c ^ 2 + 1 / 4, (!₂[c ^ 2 - 1 / 4, c] : EuclideanSpace ℝ (Fin 2))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  rw [ProperCone.mem_secondOrderCone_iff, ProperCone.mem_secondOrderCone_iff]
  simp only [WithLp.toLp_snd, WithLp.toLp_fst]
  refine ⟨?_, ?_⟩
  · have hsum : 0 ≤ c ^ 3 + c := add_nonneg (pow_nonneg hc 3) hc
    have hsq : ‖(!₂[c ^ 3 - c, 2 * c ^ 2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ (c ^ 3 + c) ^ 2 := by
      rw [norm_fin2_sq]
      linarith [show (c ^ 3 - c) ^ 2 + (2 * c ^ 2) ^ 2 = (c ^ 3 + c) ^ 2 by ring]
    exact (sq_le_sq₀ (norm_nonneg _) hsum).mp hsq
  · have hsum : 0 ≤ c ^ 2 + 1 / 4 := by positivity
    have hsq : ‖(!₂[c ^ 2 - 1 / 4, c] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ (c ^ 2 + 1 / 4) ^ 2 := by
      rw [norm_fin2_sq]
      linarith [show (c ^ 2 - 1 / 4) ^ 2 + c ^ 2 = (c ^ 2 + 1 / 4) ^ 2 by ring]
    exact (sq_le_sq₀ (norm_nonneg _) hsum).mp hsq

/-- Weak duality for Proposition `Triangular_decomp`: for any `h > 0`, `c : ℝ`, and
feasible `v : TriangularUpsilonVariables`,
`upsilonKernel triangularKernel h c ≤ triangularUpsilonObj h v`. -/
theorem upsilonKernel_triangularKernel_le_triangularUpsilonObj {h : ℝ} (hh : 0 < h) {c : ℝ}
    {v : TriangularUpsilonVariables} (hv : TriangularUpsilonFeasible h c v) :
    upsilonKernel triangularKernel h c ≤ triangularUpsilonObj h v := by
  rw [triangularUpsilonFeasible_iff] at hv
  rcases hv with ⟨hs1, hr1, hs2, hr2, hs3, hc_con, hcc1_nn, hcc1_le, hcc2_nn, hcc2_le, hca_nn⟩
  have h1 : v.cc₁ ^ 3 ≤ v.s₁ := soc_cubic_le hcc1_nn hs1 hr1
  have h2 : v.cc₂ ^ 3 ≤ v.s₂ := soc_cubic_le hcc2_nn hs2 hr2
  have hden : 0 < 6 * h ^ 2 := by positivity
  have hobj_ge : v.ca + (v.cc₁ ^ 3 + v.cc₂ ^ 3) / (6 * h ^ 2) + (5 * h / 6 - v.cc₂) ≤
      triangularUpsilonObj h v := by
    rw [triangularUpsilonObj_apply]
    have hdiv : (v.cc₁ ^ 3 + v.cc₂ ^ 3) / (6 * h ^ 2) ≤ (v.s₁ + v.s₂) / (6 * h ^ 2) :=
      div_le_div_of_nonneg_right (add_le_add h1 h2) hden.le
    linarith
  refine le_trans ?_ hobj_ge
  have hmul_rhs :
      6 * h ^ 2 * (v.ca + (v.cc₁ ^ 3 + v.cc₂ ^ 3) / (6 * h ^ 2) + (5 * h / 6 - v.cc₂)) =
        6 * h ^ 2 * v.ca + v.cc₁ ^ 3 + v.cc₂ ^ 3 - 6 * h ^ 2 * v.cc₂ + 5 * h ^ 3 := by
    field_simp [hh.ne']
    ring
  refine le_of_mul_le_mul_left ?_ hden
  rw [hmul_rhs, upsilonKernel_triangularKernel_eq hh c]
  split_ifs with ha hb hc
  · rw [mul_zero]
    have hid :
        6 * h ^ 2 * v.ca + v.cc₁ ^ 3 + v.cc₂ ^ 3 - 6 * h ^ 2 * v.cc₂ + 5 * h ^ 3 =
          6 * h ^ 2 * v.ca + v.cc₁ ^ 3 +
            (h - v.cc₂) * ((h ^ 2 - h * v.cc₂) + (h ^ 2 - v.cc₂ ^ 2) + 3 * h ^ 2) := by
      ring
    rw [hid]
    have ht1 : 0 ≤ 6 * h ^ 2 * v.ca := by positivity
    have ht2 : 0 ≤ v.cc₁ ^ 3 := pow_nonneg hcc1_nn 3
    have ht3 : 0 ≤ h - v.cc₂ := sub_nonneg.mpr hcc2_le
    have ht4 : 0 ≤ (h ^ 2 - h * v.cc₂) + (h ^ 2 - v.cc₂ ^ 2) + 3 * h ^ 2 := by nlinarith
    linarith [mul_nonneg ht3 ht4]
  · have hmul_lhs : 6 * h ^ 2 * ((c + h) ^ 3 / (6 * h ^ 2)) = (c + h) ^ 3 := by
      field_simp [hh.ne']
    rw [hmul_lhs, ← sub_nonneg]
    set d : ℝ := c + h
    have hd_nn : 0 ≤ d := by dsimp [d]; linarith
    have hd_le : d ≤ h := by dsimp [d]; linarith
    have hid :
        6 * h ^ 2 * v.ca + v.cc₁ ^ 3 + v.cc₂ ^ 3 - 6 * h ^ 2 * v.cc₂ + 5 * h ^ 3 - d ^ 3 =
          3 * d ^ 2 * (v.ca + v.cc₁ - v.cc₂ - c) +
            3 * (2 * h ^ 2 - d ^ 2) * v.ca +
            (v.cc₁ - d) ^ 2 * (v.cc₁ + 2 * d) +
            (h - v.cc₂) * ((h ^ 2 - h * v.cc₂) + (h ^ 2 - v.cc₂ ^ 2) + 3 * (h ^ 2 - d ^ 2)) := by
      dsimp [d]; ring
    rw [hid]
    have ht1 : 0 ≤ 3 * d ^ 2 * (v.ca + v.cc₁ - v.cc₂ - c) :=
      mul_nonneg (by positivity) (by linarith)
    have ht2 : 0 ≤ 3 * (2 * h ^ 2 - d ^ 2) * v.ca :=
      mul_nonneg (by nlinarith) hca_nn
    have ht3 : 0 ≤ (v.cc₁ - d) ^ 2 * (v.cc₁ + 2 * d) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have ht4 : 0 ≤ (h - v.cc₂) *
        ((h ^ 2 - h * v.cc₂) + (h ^ 2 - v.cc₂ ^ 2) + 3 * (h ^ 2 - d ^ 2)) :=
      mul_nonneg (sub_nonneg.mpr hcc2_le) (by nlinarith)
    linarith
  · have hmul_lhs :
        6 * h ^ 2 * ((h - c) ^ 3 / (6 * h ^ 2) + c) = (h - c) ^ 3 + 6 * h ^ 2 * c := by
      field_simp [hh.ne']
    rw [hmul_lhs, ← sub_nonneg]
    set e : ℝ := h - c
    have he_nn : 0 ≤ e := by dsimp [e]; linarith
    have he_le : e ≤ h := by dsimp [e]; linarith
    have hid :
        6 * h ^ 2 * v.ca + v.cc₁ ^ 3 + v.cc₂ ^ 3 - 6 * h ^ 2 * v.cc₂ + 5 * h ^ 3 -
            (e ^ 3 + 6 * h ^ 2 * c) =
          3 * (2 * h ^ 2 - e ^ 2) * (v.ca + v.cc₁ - v.cc₂ - c) +
            3 * e ^ 2 * v.ca +
            (v.cc₂ - e) ^ 2 * (v.cc₂ + 2 * e) +
            (h - v.cc₁) * ((h ^ 2 - h * v.cc₁) + (h ^ 2 - v.cc₁ ^ 2) + 3 * (h ^ 2 - e ^ 2)) := by
      dsimp [e]; ring
    rw [hid]
    have ht1 : 0 ≤ 3 * (2 * h ^ 2 - e ^ 2) * (v.ca + v.cc₁ - v.cc₂ - c) :=
      mul_nonneg (by nlinarith) (by linarith)
    have ht2 : 0 ≤ 3 * e ^ 2 * v.ca := mul_nonneg (by positivity) hca_nn
    have ht3 : 0 ≤ (v.cc₂ - e) ^ 2 * (v.cc₂ + 2 * e) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have ht4 : 0 ≤ (h - v.cc₁) *
        ((h ^ 2 - h * v.cc₁) + (h ^ 2 - v.cc₁ ^ 2) + 3 * (h ^ 2 - e ^ 2)) :=
      mul_nonneg (sub_nonneg.mpr hcc1_le) (by nlinarith)
    linarith
  · rw [← sub_nonneg]
    have hid :
        6 * h ^ 2 * v.ca + v.cc₁ ^ 3 + v.cc₂ ^ 3 - 6 * h ^ 2 * v.cc₂ + 5 * h ^ 3 -
            6 * h ^ 2 * c =
          6 * h ^ 2 * (v.ca + v.cc₁ - v.cc₂ - c) + v.cc₂ ^ 3 +
            (h - v.cc₁) * ((h ^ 2 - h * v.cc₁) + (h ^ 2 - v.cc₁ ^ 2) + 3 * h ^ 2) := by
      ring
    rw [hid]
    have ht1 : 0 ≤ 6 * h ^ 2 * (v.ca + v.cc₁ - v.cc₂ - c) :=
      mul_nonneg (by positivity) (by linarith)
    have ht2 : 0 ≤ v.cc₂ ^ 3 := pow_nonneg hcc2_nn 3
    have ht3 : 0 ≤ (h - v.cc₁) * ((h ^ 2 - h * v.cc₁) + (h ^ 2 - v.cc₁ ^ 2) + 3 * h ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hcc1_le) (by nlinarith)
    linarith

private def mkTriangularUpsilon (h cc₁ cc₂ ca : ℝ) : TriangularUpsilonVariables where
  cc₁ := cc₁
  cc₂ := cc₂
  ca := ca
  s₁ := cc₁ ^ 3
  s₂ := cc₂ ^ 3
  s₃ := 5 * h / 6 - cc₂
  r₁ := cc₁ ^ 2
  r₂ := cc₂ ^ 2

private lemma mkTriangularUpsilon_feasible {h c cc₁ cc₂ ca : ℝ}
    (h1 : 0 ≤ cc₁) (h1' : cc₁ ≤ h) (h2 : 0 ≤ cc₂) (h2' : cc₂ ≤ h) (ha : 0 ≤ ca)
    (hc : c ≤ ca + cc₁ - cc₂) :
    TriangularUpsilonFeasible h c (mkTriangularUpsilon h cc₁ cc₂ ca) := by
  rw [triangularUpsilonFeasible_iff]
  refine ⟨(mem_soc_of_cubic_witness h1).1, (mem_soc_of_cubic_witness h1).2,
    (mem_soc_of_cubic_witness h2).1, (mem_soc_of_cubic_witness h2).2,
    by dsimp [mkTriangularUpsilon]; linarith, hc, h1, h1', h2, h2', ha⟩

/-- Attainment for Proposition `Triangular_decomp`: for every `h > 0` and `c : ℝ`, there exists
a feasible SOCP tuple `v` whose objective equals `upsilonKernel triangularKernel h c`. -/
theorem exists_triangularUpsilon_eq_upsilonKernel {h : ℝ} (hh : 0 < h) (c : ℝ) :
    ∃ v, TriangularUpsilonFeasible h c v ∧
      triangularUpsilonObj h v = upsilonKernel triangularKernel h c := by
  rw [upsilonKernel_triangularKernel_eq hh c]
  split_ifs with ha hb hc
  · refine ⟨mkTriangularUpsilon h 0 h 0,
      mkTriangularUpsilon_feasible le_rfl hh.le hh.le le_rfl le_rfl (by linarith), ?_⟩
    simp only [triangularUpsilonObj_apply, mkTriangularUpsilon]
    field_simp [hh.ne']
    ring
  · refine ⟨mkTriangularUpsilon h (c + h) h 0,
      mkTriangularUpsilon_feasible (by linarith) (by linarith) hh.le le_rfl le_rfl (by linarith),
      ?_⟩
    simp only [triangularUpsilonObj_apply, mkTriangularUpsilon]
    field_simp [hh.ne']
    ring
  · refine ⟨mkTriangularUpsilon h h (h - c) 0,
      mkTriangularUpsilon_feasible hh.le le_rfl (by linarith) (by linarith) le_rfl (by linarith),
      ?_⟩
    simp only [triangularUpsilonObj_apply, mkTriangularUpsilon]
    field_simp [hh.ne']
    ring
  · refine ⟨mkTriangularUpsilon h h 0 (c - h),
      mkTriangularUpsilon_feasible hh.le le_rfl le_rfl hh.le (by linarith) (by linarith), ?_⟩
    simp only [triangularUpsilonObj_apply, mkTriangularUpsilon]
    field_simp [hh.ne']
    ring

/-- Proposition `Triangular_decomp` (`5.tex:16-61`): `upsilonKernel triangularKernel h c` is the
least objective value of the SOCP `\eqref{Triangular Upsilon}` whenever `0 < h`. -/
theorem isLeast_triangularUpsilonObj {h : ℝ} (hh : 0 < h) (c : ℝ) :
    IsLeast
      {z : ℝ | ∃ v, TriangularUpsilonFeasible h c v ∧ z = triangularUpsilonObj h v}
      (upsilonKernel triangularKernel h c) := by
  obtain ⟨v, hv, hobj⟩ := exists_triangularUpsilon_eq_upsilonKernel hh c
  refine ⟨⟨v, hv, hobj.symm⟩, ?_⟩
  rintro z ⟨w, hw, rfl⟩
  exact upsilonKernel_triangularKernel_le_triangularUpsilonObj hh hw

/-- Infimal SOCP value characterization for `upsilonKernel triangularKernel h c` when `0 < h`
(Proposition `Triangular_decomp`). -/
theorem upsilonKernel_triangularKernel_eq_sInf_socp {h : ℝ} (hh : 0 < h) (c : ℝ) :
    upsilonKernel triangularKernel h c =
      sInf {z : ℝ | ∃ v, TriangularUpsilonFeasible h c v ∧ z = triangularUpsilonObj h v} :=
  (isLeast_triangularUpsilonObj hh c).csInf_eq.symm

/-- At `h = 1, c = 1`, `upsilonKernel triangularKernelPaper 1 1` differs from the optimal value
of the SOCP `\eqref{Triangular Upsilon}` (`1 / 3 ≠ 1`). -/
theorem upsilonKernel_triangularKernelPaper_ne_sInf_socp :
    upsilonKernel triangularKernelPaper 1 1 ≠
      sInf {z : ℝ | ∃ v, TriangularUpsilonFeasible 1 1 v ∧ z = triangularUpsilonObj 1 v} := by
  rw [← upsilonKernel_triangularKernel_eq_sInf_socp zero_lt_one 1,
    upsilonKernel_triangularKernelPaper_one_one,
    upsilonKernel_triangularKernel_eq zero_lt_one 1]
  split_ifs <;> norm_num

/-- Literal Proposition `Triangular_decomp` fails for the literal source kernel
`triangularKernelPaper`. -/
theorem not_triangular_decomp_paper :
    ¬ (∀ {h : ℝ}, 0 < h → ∀ c : ℝ,
      IsLeast
        {z : ℝ | ∃ v, TriangularUpsilonFeasible h c v ∧ z = triangularUpsilonObj h v}
        (upsilonKernel triangularKernelPaper h c)) := by
  intro hprop
  have h1 := (hprop zero_lt_one 1).csInf_eq
  exact upsilonKernel_triangularKernelPaper_ne_sInf_socp h1.symm

end Papers.arxiv_2504_01678
