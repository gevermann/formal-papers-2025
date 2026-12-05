module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaorong Zou, "Trigonometric Interpolation
   Based Approach for Second Order Fredholm Integro-Differential Equations",
   arXiv:2508.09413 (v1), https://arxiv.org/abs/2508.09413v1. Original paper copyright (c) 2025
   Xiaorong Zou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2508_09413.LinearSystem
public import Papers.arxiv_2508_09413.TrigInterpolation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weakly Singular Kernel Integration by Parts and Spectral Discretization

This module formalizes under standard Lean axioms Subsection 3.2 and Step 3(c) of Subsection 3.3
for weakly singular integrable kernels `k(x, y) = |x - y|^γ` (`γ > -1`): exact primitives
`k₁, k₂`, two-fold integration by parts across `t = x` for Volterra and Fredholm integrals, 2D
sine-interpolant spectral discretization, linear reduction into `Alg:FIDE`, a Section-4 nonsingular
witness, and counterexamples to three literal discrepancies in the source preprint.

## Main declarations

* **Power-law kernel and primitives**: `powerKernel`, `powerKernelPrim1`, `powerKernelPrim2`,
  `powerKernelPrim1_self`, `powerKernelPrim2_self`, `continuous_powerKernelPrim1`,
  `continuous_powerKernelPrim2`, `hasDerivAt_powerKernelPrim1`, `hasDerivAt_powerKernelPrim2`,
  `intervalIntegrable_powerKernel`, `intervalIntegrable_powerKernel_mul`.
* **Two-fold integration by parts**: `volterra_two_fold_ibp`, `fredholm_two_fold_ibp`,
  `volterra_two_fold_ibp_powerKernel`, `fredholm_two_fold_ibp_powerKernel`,
  `fredholm_two_fold_ibp_powerKernel_of_isExtendedFIDESolution`.
* **Volterra singular spectral discretization**: `singInterpKernel2D`,
  `singInterpKernel2D_eq_sinePoly2D`, `singEtaMat`, `singWeightMat`, `singVolterraWeightMat`,
  `singVolterraIntegralVec`, `singVolterraHMat`, `singVolterraC0`, `singVolterraCM`,
  `singVolterraCm`, `singVolterraCrest`, `singVolterraIntegralVec_eq_modeSum`,
  `singVolterraIntegralVec_eq_linear`, `singVolterraFideSystem_iff_colloc_and_bc`.
* **Repaired Fredholm singular spectral discretization**: `singFredholmWeightMat`,
  `singFredholmIntegralVec`, `singFredholmHMat`, `singFredholmC0`, `singFredholmCM`,
  `singFredholmCm`, `singFredholmCmn`, `singFredholmCrest`, `singFredholmIntegralVec_eq_modeSum`,
  `singFredholmIntegralVec_eq_linear`, `singFredholmFideSystem_iff_colloc_and_bc`,
  `singFredholmFideSystem_iff_recovered_ansatz`,
  `singFredholmFideSystem_existsUnique_of_isUnit_det`, `singFredholmFideSystem_nonsingular_witness`.
* **Source notes counterexamples**: `powerKernelPrim2Literal`,
  `counterexample_powerKernelPrim2Literal`, `singularIntegralLiteral`,
  `counterexample_singularIntegralLiteral`, `singVolterraWeightMatLiteral`,
  `counterexample_singVolterraWeightMatLiteral`.

## Source correspondence (`IDE_Fredholm.tex`, `arXiv:2508.09413v1`)

* Subsection 3.2 (lines 393–407): `powerKernel`, `powerKernelPrim1`, `powerKernelPrim2`,
  `hasDerivAt_powerKernelPrim1`, `hasDerivAt_powerKernelPrim2`, `intervalIntegrable_powerKernel`.
* Subsection 3.2, Eq. (24) (lines 408–411): `volterra_two_fold_ibp`, `fredholm_two_fold_ibp`,
  `volterra_two_fold_ibp_powerKernel`, `fredholm_two_fold_ibp_powerKernel`,
  `fredholm_two_fold_ibp_powerKernel_of_isExtendedFIDESolution`.
* Subsection 3.2, Eqs. (25)–(26) (lines 412–441) and Subsection 3.3, Step 3(c) (lines 475–478):
  `singVolterraWeightMat`, `singVolterraHMat`, `singVolterraC0`, `singVolterraCM`,
  `singVolterraCm`, `singVolterraCrest`, `singVolterraIntegralVec_eq_linear`,
  `singVolterraFideSystem_iff_colloc_and_bc`, and the Fredholm counterparts `singFredholm*`.

## Source notes

* Line 406 of `arXiv:2508.09413v1` writes `|x - y|^((1 + γ)(2 + γ))` instead of `|x - y|^(2 + γ)`
  in `k₂(x, y)`; see `powerKernelPrim2Literal` and `counterexample_powerKernelPrim2Literal`.
* Line 410 (Eq. (24)) of `arXiv:2508.09413v1` uses Volterra upper limit `x` instead of `e` (omitting
  `e`-terms and `∫_x^e`) and drops `μ(x)` on boundary terms; see `singularIntegralLiteral` and
  `counterexample_singularIntegralLiteral`.
* Line 423 of `arXiv:2508.09413v1` omits `δ_{j = l}` on `(π / b)(x_k - s)` in `w^k(j, l)`; see
  `singVolterraWeightMatLiteral` and `counterexample_singVolterraWeightMatLiteral`.
-/

public section

namespace Papers.arxiv_2508_09413

/-! ### 1. Power-Law Weakly Singular Kernel `|x - y|^γ` and Exact Primitives `k₁, k₂` -/

/-- Weakly singular power-law kernel `k(x, y) = |x - y|^γ` (`γ > -1`). -/
noncomputable def powerKernel (γ x y : ℝ) : ℝ := |x - y| ^ γ

/-- Definitional unfolding of `powerKernel`. -/
theorem powerKernel_def (γ x : ℝ) : powerKernel γ x = fun y ↦ |x - y| ^ γ := by rfl

/-- Evaluation formula for `powerKernel`. -/
@[simp, grind =]
theorem powerKernel_apply (γ x y : ℝ) : powerKernel γ x y = |x - y| ^ γ := by rfl

/-- First `y`-primitive `k₁(x, y)` of `|x - y|^γ` vanishing at `y = x`. -/
noncomputable def powerKernelPrim1 (γ x y : ℝ) : ℝ :=
  if y ≤ x then -(|x - y| ^ (1 + γ)) / (1 + γ) else (|x - y| ^ (1 + γ)) / (1 + γ)

/-- Definitional unfolding of `powerKernelPrim1`. -/
theorem powerKernelPrim1_def (γ x : ℝ) : powerKernelPrim1 γ x = fun y ↦
    if y ≤ x then -(|x - y| ^ (1 + γ)) / (1 + γ) else (|x - y| ^ (1 + γ)) / (1 + γ) := by rfl

/-- Evaluation formula for `powerKernelPrim1`. -/
@[simp, grind =]
theorem powerKernelPrim1_apply (γ x y : ℝ) : powerKernelPrim1 γ x y =
    if y ≤ x then -(|x - y| ^ (1 + γ)) / (1 + γ) else (|x - y| ^ (1 + γ)) / (1 + γ) := by rfl

/-- Exact second `y`-primitive `k₂(x, y) = |x - y|^(2 + γ) / ((1 + γ)(2 + γ))` of `|x - y|^γ`
vanishing at `y = x`. -/
noncomputable def powerKernelPrim2 (γ x y : ℝ) : ℝ := (|x - y| ^ (2 + γ)) / ((1 + γ) * (2 + γ))

/-- Definitional unfolding of `powerKernelPrim2`. -/
theorem powerKernelPrim2_def (γ x : ℝ) :
    powerKernelPrim2 γ x = fun y ↦ (|x - y| ^ (2 + γ)) / ((1 + γ) * (2 + γ)) := by rfl

/-- Evaluation formula for `powerKernelPrim2`. -/
@[simp, grind =]
theorem powerKernelPrim2_apply (γ x y : ℝ) :
    powerKernelPrim2 γ x y = (|x - y| ^ (2 + γ)) / ((1 + γ) * (2 + γ)) := by rfl

/-- `k₁(x, x) = 0` for `γ > -1`. -/
theorem powerKernelPrim1_self {γ : ℝ} (hγ : -1 < γ) (x : ℝ) : powerKernelPrim1 γ x x = 0 := by
  simp [powerKernelPrim1_apply, Real.zero_rpow (by linarith : (1 + γ) ≠ 0)]

/-- `k₂(x, x) = 0` for `γ > -1`. -/
theorem powerKernelPrim2_self {γ : ℝ} (hγ : -1 < γ) (x : ℝ) : powerKernelPrim2 γ x x = 0 := by
  simp [powerKernelPrim2_apply, Real.zero_rpow (by linarith : (2 + γ) ≠ 0)]

/-- `powerKernelPrim1 γ x` is continuous on `ℝ` for every `γ > -1`. -/
theorem continuous_powerKernelPrim1 {γ : ℝ} (hγ : -1 < γ) (x : ℝ) :
    Continuous (powerKernelPrim1 γ x) := by
  have hpow : Continuous (fun y : ℝ ↦ |x - y| ^ (1 + γ)) :=
    (continuous_const.sub continuous_id).abs.rpow_const fun _ ↦ Or.inr (by linarith)
  rw [powerKernelPrim1_def]
  exact Continuous.if_le (hpow.neg.div_const (1 + γ)) (hpow.div_const (1 + γ))
    continuous_id continuous_const fun y hy ↦ by
      simp [hy, Real.zero_rpow (by linarith : (1 + γ) ≠ 0)]

/-- `powerKernelPrim2 γ x` is continuous on `ℝ` for every `γ > -1`. -/
theorem continuous_powerKernelPrim2 {γ : ℝ} (hγ : -1 < γ) (x : ℝ) :
    Continuous (powerKernelPrim2 γ x) := by
  rw [powerKernelPrim2_def]
  exact ((continuous_const.sub continuous_id).abs.rpow_const fun _ ↦ Or.inr (by linarith)).div_const
    ((1 + γ) * (2 + γ))

/-- Away from the singularity (`y ≠ x`), `∂_y k₁(x, y) = |x - y|^γ` for every `γ > -1`. -/
theorem hasDerivAt_powerKernelPrim1 {γ : ℝ} (hγ : -1 < γ) {x y : ℝ} (hyx : y ≠ x) :
    HasDerivAt (powerKernelPrim1 γ x) (powerKernel γ x y) y := by
  have h1 : (1 + γ) ≠ 0 := by linarith
  rcases lt_or_gt_of_ne hyx with hlt | hgt
  · have hpos : 0 < x - y := sub_pos.mpr hlt
    have hev : powerKernelPrim1 γ x =ᶠ[nhds y] fun t ↦ -((x - t) ^ (1 + γ)) / (1 + γ) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      simp only [powerKernelPrim1_apply, ht.le, ite_true, abs_of_pos (sub_pos.mpr ht)]
    have hd_sub : HasDerivAt (fun t : ℝ ↦ x - t) (-1) y := by
      simpa using (hasDerivAt_const y x).fun_sub (hasDerivAt_id' y)
    refine (((hd_sub.rpow_const (p := 1 + γ) (Or.inl hpos.ne')).neg.div_const
      (1 + γ)).congr_deriv ?_).congr_of_eventuallyEq hev
    rw [powerKernel_apply, abs_of_pos hpos, show (1 + γ) - 1 = γ by ring]; field_simp
  · have hpos : 0 < y - x := sub_pos.mpr hgt
    have hev : powerKernelPrim1 γ x =ᶠ[nhds y] fun t ↦ ((t - x) ^ (1 + γ)) / (1 + γ) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      rw [powerKernelPrim1_apply]; simp only [not_le.mpr ht, ite_false]
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht)]
    have hd_pow := ((hasDerivAt_id' y).sub_const x).rpow_const (p := 1 + γ) (Or.inl hpos.ne')
    refine ((hd_pow.div_const (1 + γ)).congr_deriv ?_).congr_of_eventuallyEq hev
    rw [powerKernel_apply, abs_sub_comm, abs_of_pos hpos, show (1 + γ) - 1 = γ by ring]; field_simp

/-- Everywhere on `ℝ` (including at `y = x`), `∂_y k₂(x, y) = k₁(x, y)` for every `γ > -1`. -/
theorem hasDerivAt_powerKernelPrim2 {γ : ℝ} (hγ : -1 < γ) (x y : ℝ) :
    HasDerivAt (powerKernelPrim2 γ x) (powerKernelPrim1 γ x y) y := by
  have h1 : (1 + γ) ≠ 0 := by linarith
  have h2 : (2 + γ) ≠ 0 := by linarith
  rcases lt_trichotomy x y with hgt | rfl | hlt
  · have hpos : 0 < y - x := sub_pos.mpr hgt
    have hev : powerKernelPrim2 γ x =ᶠ[nhds y]
        fun t ↦ ((t - x) ^ (2 + γ)) / ((1 + γ) * (2 + γ)) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      rw [powerKernelPrim2_apply, abs_sub_comm, abs_of_pos (sub_pos.mpr ht)]
    have hd_pow := ((hasDerivAt_id' y).sub_const x).rpow_const (p := 2 + γ) (Or.inl hpos.ne')
    refine ((hd_pow.div_const ((1 + γ) * (2 + γ))).congr_deriv ?_).congr_of_eventuallyEq hev
    rw [powerKernelPrim1_apply]; simp only [not_le.mpr hgt, ite_false]
    rw [abs_sub_comm, abs_of_pos hpos, show (2 + γ) - 1 = 1 + γ by ring]; field_simp
  · rw [powerKernelPrim1_self hγ, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Filter.Tendsto (fun t : ℝ ↦ |t| ^ (1 + γ) / ((1 + γ) * (2 + γ)))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have h0 : Continuous (fun t : ℝ ↦ |t| ^ (1 + γ) / ((1 + γ) * (2 + γ))) :=
        (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).div_const _
      have hval : |0| ^ (1 + γ) / ((1 + γ) * (2 + γ)) = 0 := by simp [Real.zero_rpow h1]
      simpa only [hval] using (h0.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hcont
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htabs : 0 < |t| := abs_pos.mpr ht; have hden : 0 < (1 + γ) * (2 + γ) := by nlinarith
    rw [powerKernelPrim2_self hγ, sub_zero, smul_eq_mul, powerKernelPrim2_apply,
      show x - (x + t) = -t by ring, abs_neg, Real.norm_eq_abs, abs_mul, abs_inv, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos htabs _), abs_of_pos hden,
      show (2 + γ) = (1 + γ) + 1 by ring, Real.rpow_add htabs, Real.rpow_one]
    field_simp; exact le_rfl
  · have hpos : 0 < x - y := sub_pos.mpr hlt
    have hev : powerKernelPrim2 γ x =ᶠ[nhds y]
        fun t ↦ ((x - t) ^ (2 + γ)) / ((1 + γ) * (2 + γ)) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      rw [powerKernelPrim2_apply, abs_of_pos (sub_pos.mpr ht)]
    have hd_sub : HasDerivAt (fun t : ℝ ↦ x - t) (-1) y := by
      simpa using (hasDerivAt_const y x).fun_sub (hasDerivAt_id' y)
    have hd_pow := hd_sub.rpow_const (p := 2 + γ) (Or.inl hpos.ne')
    refine ((hd_pow.div_const ((1 + γ) * (2 + γ))).congr_deriv ?_).congr_of_eventuallyEq hev
    simp only [powerKernelPrim1_apply, hlt.le, ite_true, abs_of_pos hpos,
      show (2 + γ) - 1 = 1 + γ by ring]; field_simp

/-- For `γ > -1`, `y ↦ |x - y|^γ` is interval-integrable on every interval `[a, b]`. -/
theorem intervalIntegrable_powerKernel {γ : ℝ} (hγ : -1 < γ) (x a b : ℝ) :
    IntervalIntegrable (powerKernel γ x) MeasureTheory.volume a b := by
  suffices h0 : ∀ c : ℝ, IntervalIntegrable (powerKernel γ x) MeasureTheory.volume x c from
    (h0 a).symm.trans (h0 b)
  intro c
  rcases le_total x c with hxc | hcx
  · have hbase : IntervalIntegrable (fun t : ℝ ↦ (t - x) ^ γ) MeasureTheory.volume x c := by
      simpa using
        (intervalIntegral.intervalIntegrable_rpow' hγ (a := x - x) (b := c - x)).comp_sub_right x
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxc] at hbase ⊢
    exact hbase.congr_fun
      (fun t ht ↦ by rw [powerKernel_apply, abs_sub_comm, abs_of_pos (sub_pos.mpr ht.1)])
      measurableSet_Ioc
  · have hl := (intervalIntegral.intervalIntegrable_rpow' hγ (a := 0) (b := x - c)).comp_sub_left x
    have hbase : IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ γ) MeasureTheory.volume c x := by
      simpa only [sub_zero, sub_sub_cancel] using hl.symm
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcx).mp hbase |>.congr_fun
      (fun t ht ↦ by rw [powerKernel_apply, abs_of_nonneg (sub_nonneg.mpr ht.2)])
      measurableSet_Ioc |> (intervalIntegrable_iff_integrableOn_Ioc_of_le hcx).mpr).symm

/-- For `γ > -1` and any function `v` continuous on `Set.uIcc a b`, `t ↦ |x - t|^γ * v t` is
interval-integrable on `a..b`. -/
theorem intervalIntegrable_powerKernel_mul {γ : ℝ} (hγ : -1 < γ) (x a b : ℝ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Set.uIcc a b)) :
    IntervalIntegrable (fun t ↦ powerKernel γ x t * v t) MeasureTheory.volume a b :=
  (intervalIntegrable_powerKernel hγ x a b).mul_continuousOn hv

/-- Unrepaired second primitive formula for `k₂(x, y)` with exponent `(1 + γ)(2 + γ)` instead of
`2 + γ`. -/
noncomputable def powerKernelPrim2Literal (γ x y : ℝ) : ℝ :=
  (|x - y| ^ ((1 + γ) * (2 + γ))) / ((1 + γ) * (2 + γ))

/-- Definitional unfolding of `powerKernelPrim2Literal`. -/
theorem powerKernelPrim2Literal_def (γ x : ℝ) : powerKernelPrim2Literal γ x =
    fun y ↦ (|x - y| ^ ((1 + γ) * (2 + γ))) / ((1 + γ) * (2 + γ)) := by rfl

/-- Evaluation formula for `powerKernelPrim2Literal`. -/
@[simp, grind =]
theorem powerKernelPrim2Literal_apply (γ x y : ℝ) : powerKernelPrim2Literal γ x y =
    (|x - y| ^ ((1 + γ) * (2 + γ))) / ((1 + γ) * (2 + γ)) := by rfl

/-- Counterexample for singular exponent `γ = -1 / 2` at `x = 1, y = 2`: the unrepaired formula
`powerKernelPrim2Literal` has `y`-derivative `1`, whereas `powerKernelPrim1 (-1 / 2) 1 2` equals
`2`. -/
theorem counterexample_powerKernelPrim2Literal :
    deriv (powerKernelPrim2Literal (-1 / 2) 1) 2 ≠ powerKernelPrim1 (-1 / 2) 1 2 := by
  have hev : powerKernelPrim2Literal (-1 / 2) 1 =ᶠ[nhds (2 : ℝ)]
      fun t ↦ ((t - 1) ^ ((3 : ℝ) / 4)) / ((3 : ℝ) / 4) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)] with t ht
    rw [powerKernelPrim2Literal_apply, abs_sub_comm, abs_of_pos (sub_pos.mpr ht)]; norm_num
  have hd_sub : HasDerivAt (fun t : ℝ ↦ t - (1 : ℝ)) 1 2 := (hasDerivAt_id' (2 : ℝ)).sub_const 1
  have hd_pow := hd_sub.rpow_const (p := (3 : ℝ) / 4) (Or.inl (by norm_num))
  have hderiv : deriv (powerKernelPrim2Literal (-1 / 2) 1) 2 = 1 :=
    (((hd_pow.div_const ((3 : ℝ) / 4)).congr_deriv (by norm_num)).congr_of_eventuallyEq hev).deriv
  have hrhs : powerKernelPrim1 (-1 / 2) 1 2 = 2 := by
    simp only [powerKernelPrim1_apply, show ¬((2 : ℝ) ≤ 1) by norm_num, ite_false]; norm_num
  rw [hderiv, hrhs]; norm_num

/-! ### 2. Two-Fold Integration by Parts Across `t = x` and Eq. (24) Counterexample -/

private lemma two_fold_ibp_no_sing {a b x : ℝ} {v : ℝ → ℝ} {k k₁ k₂ : ℝ → ℝ → ℝ}
    (hv : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ 2 v t) (hk₁_cont : ContinuousOn (k₁ x) (Set.uIcc a b))
    (hk₁_deriv : ∀ t ∈ Set.Ioo (min a b) (max a b), HasDerivAt (k₁ x) (k x t) t)
    (hk₂_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt (k₂ x) (k₁ x t) t)
    (hint : IntervalIntegrable (fun t ↦ k x t * v t) MeasureTheory.volume a b) :
    ∫ t in a..b, k x t * v t = v b * k₁ x b - v a * k₁ x a -
      deriv v b * k₂ x b + deriv v a * k₂ x a + ∫ t in a..b, k₂ x t * iteratedDeriv 2 v t := by
  have hv_cont : ContinuousOn v (Set.uIcc a b) :=
    fun t ht ↦ (hv t ht).continuousAt.continuousWithinAt
  have hdv_cd1 : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ 1 (deriv v) t :=
    fun t ht ↦ (hv t ht).derivWithin (by norm_num)
  have hdv_cont : ContinuousOn (deriv v) (Set.uIcc a b) :=
    fun t ht ↦ (hdv_cd1 t ht).continuousAt.continuousWithinAt
  have hddv_cont : ContinuousOn (iteratedDeriv 2 v) (Set.uIcc a b) := fun t ht ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hdv_cd1 t ht).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hv_diff : ∀ t ∈ Set.uIcc a b, HasDerivAt v (deriv v t) t :=
    fun t ht ↦ ((hv t ht).differentiableAt (by norm_num)).hasDerivAt
  have hdv_diff : ∀ t ∈ Set.uIcc a b, HasDerivAt (deriv v) (iteratedDeriv 2 v t) t := fun t ht ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hdv_cd1 t ht).differentiableAt (by norm_num)).hasDerivAt
  have hk₂_cont : ContinuousOn (k₂ x) (Set.uIcc a b) :=
    fun t ht ↦ (hk₂_deriv t ht).continuousAt.continuousWithinAt
  have hint1 : IntervalIntegrable (fun t ↦ k₁ x t * deriv v t) MeasureTheory.volume a b :=
    (hk₁_cont.mul hdv_cont).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t ↦ k₂ x t * iteratedDeriv 2 v t)
      MeasureTheory.volume a b := (hk₂_cont.mul hddv_cont).intervalIntegrable
  have hibp1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right (hk₁_cont.mul hv_cont)
    (fun t ht ↦ ((hk₁_deriv t ht).mul (hv_diff t (Set.Ioo_subset_Icc_self ht))).hasDerivWithinAt)
    (hint.add hint1)
  have hibp2 := intervalIntegral.integral_eq_sub_of_hasDeriv_right (hk₂_cont.mul hdv_cont)
    (fun t ht ↦ ((hk₂_deriv t (Set.Ioo_subset_Icc_self ht)).mul
      (hdv_diff t (Set.Ioo_subset_Icc_self ht))).hasDerivWithinAt) (hint1.add hint2)
  rw [intervalIntegral.integral_add hint hint1] at hibp1
  rw [intervalIntegral.integral_add hint1 hint2] at hibp2
  dsimp only [Pi.mul_apply] at hibp1 hibp2; linarith

/-- General Volterra two-fold integration by parts up to the singular point `t = x`, for any
kernel `k` with primitives `k₁, k₂` vanishing at `t = x` and any `v` that is `C²` at every point
of `Set.uIcc s x`. -/
theorem volterra_two_fold_ibp (s x : ℝ) (μ : ℝ → ℝ) {v : ℝ → ℝ} {k k₁ k₂ : ℝ → ℝ → ℝ}
    (hv : ∀ t ∈ Set.uIcc s x, ContDiffAt ℝ 2 v t) (hk₁_cont : ContinuousOn (k₁ x) (Set.uIcc s x))
    (hk₁_self : k₁ x x = 0) (hk₂_self : k₂ x x = 0)
    (hk₁_deriv : ∀ t ∈ Set.Ioo (min s x) (max s x), HasDerivAt (k₁ x) (k x t) t)
    (hk₂_deriv : ∀ t ∈ Set.uIcc s x, HasDerivAt (k₂ x) (k₁ x t) t)
    (hint : IntervalIntegrable (fun t ↦ k x t * v t) MeasureTheory.volume s x) :
    μ x * ∫ t in s..x, k x t * v t = μ x * (-v s * k₁ x s + deriv v s * k₂ x s +
      ∫ t in s..x, k₂ x t * iteratedDeriv 2 v t) := by
  have h := two_fold_ibp_no_sing hv hk₁_cont hk₁_deriv hk₂_deriv hint
  rw [hk₁_self, hk₂_self] at h; congr 1; linarith

/-- General Fredholm two-fold integration by parts across the singularity `t = x`, valid for any
`s, e, x : ℝ` (including interior singularities `x ∈ (s, e)`) and any `v` that is `C²` at every
point of `Set.uIcc s e`. -/
theorem fredholm_two_fold_ibp (s e x : ℝ) (μ : ℝ → ℝ) {v : ℝ → ℝ} {k k₁ k₂ : ℝ → ℝ → ℝ}
    (hv : ∀ t ∈ Set.uIcc s e, ContDiffAt ℝ 2 v t) (hk₁_cont : ContinuousOn (k₁ x) (Set.uIcc s e))
    (hk₁_deriv : ∀ t ∈ Set.Ioo (min s e) (max s e), t ≠ x → HasDerivAt (k₁ x) (k x t) t)
    (hk₂_deriv : ∀ t ∈ Set.uIcc s e, HasDerivAt (k₂ x) (k₁ x t) t)
    (hint : IntervalIntegrable (fun t ↦ k x t * v t) MeasureTheory.volume s e) :
    μ x * ∫ t in s..e, k x t * v t = μ x * (v e * k₁ x e - v s * k₁ x s -
      deriv v e * k₂ x e + deriv v s * k₂ x s + ∫ t in s..e, k₂ x t * iteratedDeriv 2 v t) := by
  congr 1
  by_cases hx : x ∈ Set.Ioo (min s e) (max s e)
  · have hx_mem : x ∈ Set.uIcc s e := Set.Ioo_subset_Icc_self hx
    have hsub1 : Set.uIcc s x ⊆ Set.uIcc s e := Set.uIcc_subset_uIcc Set.left_mem_uIcc hx_mem
    have hsub2 : Set.uIcc x e ⊆ Set.uIcc s e := Set.uIcc_subset_uIcc hx_mem Set.right_mem_uIcc
    have hint_sx := hint.mono_set hsub1; have hint_xe := hint.mono_set hsub2
    have hderiv_sub : ∀ {u v : ℝ}, (u = x ∨ v = x) → u ∈ Set.uIcc s e → v ∈ Set.uIcc s e →
        ∀ t ∈ Set.Ioo (min u v) (max u v), HasDerivAt (k₁ x) (k x t) t := by
      intro u v hux hu hv t ht
      have hne : t ≠ x := fun htx ↦ by
        rcases le_total u v with h | h <;> rcases hux with rfl | rfl <;> simp [htx, h] at ht
      exact hk₁_deriv t ⟨lt_of_le_of_lt (le_min hu.1 hv.1) ht.1,
        lt_of_lt_of_le ht.2 (max_le hu.2 hv.2)⟩ hne
    have h1 := two_fold_ibp_no_sing (fun t ht ↦ hv t (hsub1 ht)) (hk₁_cont.mono hsub1)
      (hderiv_sub (Or.inr rfl) Set.left_mem_uIcc hx_mem) (fun t ht ↦ hk₂_deriv t (hsub1 ht)) hint_sx
    have h2 := two_fold_ibp_no_sing (fun t ht ↦ hv t (hsub2 ht)) (hk₁_cont.mono hsub2)
      (hderiv_sub (Or.inl rfl) hx_mem Set.right_mem_uIcc)
      (fun t ht ↦ hk₂_deriv t (hsub2 ht)) hint_xe
    have hk₂_cont : ContinuousOn (k₂ x) (Set.uIcc s e) :=
      fun t ht ↦ (hk₂_deriv t ht).continuousAt.continuousWithinAt
    have hddv_cont : ContinuousOn (iteratedDeriv 2 v) (Set.uIcc s e) := fun t ht ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (((hv t ht).derivWithin (m := 1) (by norm_num)).derivWithin
        (m := 0) (by norm_num)).continuousAt.continuousWithinAt
    have hint2_se : IntervalIntegrable (fun t ↦ k₂ x t * iteratedDeriv 2 v t)
        MeasureTheory.volume s e := (hk₂_cont.mul hddv_cont).intervalIntegrable
    linarith [intervalIntegral.integral_add_adjacent_intervals hint_sx hint_xe,
      intervalIntegral.integral_add_adjacent_intervals (hint2_se.mono_set hsub1)
        (hint2_se.mono_set hsub2)]
  · exact two_fold_ibp_no_sing hv hk₁_cont
      (fun t ht ↦ hk₁_deriv t ht fun htx ↦ hx (htx ▸ ht)) hk₂_deriv hint

/-- Volterra two-fold integration by parts specialized to the power-law kernel `|x - t|^γ`
(`γ > -1`) for any `v` that is `C²` at every point of `Set.uIcc s x`. -/
theorem volterra_two_fold_ibp_powerKernel {γ : ℝ} (hγ : -1 < γ) (s x : ℝ) (μ : ℝ → ℝ) {v : ℝ → ℝ}
    (hv : ∀ t ∈ Set.uIcc s x, ContDiffAt ℝ 2 v t) :
    μ x * ∫ t in s..x, powerKernel γ x t * v t =
      μ x * (-v s * powerKernelPrim1 γ x s + deriv v s * powerKernelPrim2 γ x s +
        ∫ t in s..x, powerKernelPrim2 γ x t * iteratedDeriv 2 v t) :=
  volterra_two_fold_ibp s x μ hv (continuous_powerKernelPrim1 hγ x).continuousOn
    (powerKernelPrim1_self hγ x) (powerKernelPrim2_self hγ x)
    (fun t ht ↦ hasDerivAt_powerKernelPrim1 hγ (by
      rcases le_total s x with hsx | hxs
      · rw [max_eq_right hsx] at ht; exact ht.2.ne
      · rw [min_eq_right hxs] at ht; exact ht.1.ne'))
    (fun t _ ↦ hasDerivAt_powerKernelPrim2 hγ x t)
    (intervalIntegrable_powerKernel_mul hγ x s x
      (fun t ht ↦ (hv t ht).continuousAt.continuousWithinAt))

/-- Fredholm two-fold integration by parts specialized to the power-law kernel `|x - t|^γ`
(`γ > -1`) across any interval `[s, e]` and singularity `x : ℝ`, for any `v` that is `C²` at every
point of `Set.uIcc s e`. -/
theorem fredholm_two_fold_ibp_powerKernel {γ : ℝ} (hγ : -1 < γ) (s e x : ℝ) (μ : ℝ → ℝ)
    {v : ℝ → ℝ} (hv : ∀ t ∈ Set.uIcc s e, ContDiffAt ℝ 2 v t) :
    fredholmIntegralComponent s e μ (powerKernel γ) v x =
      μ x * (v e * powerKernelPrim1 γ x e - v s * powerKernelPrim1 γ x s -
        deriv v e * powerKernelPrim2 γ x e + deriv v s * powerKernelPrim2 γ x s +
        ∫ t in s..e, powerKernelPrim2 γ x t * iteratedDeriv 2 v t) := by
  rw [fredholmIntegralComponent_apply]
  exact fredholm_two_fold_ibp s e x μ hv (continuous_powerKernelPrim1 hγ x).continuousOn
    (fun _ _ hne ↦ hasDerivAt_powerKernelPrim1 hγ hne)
    (fun t _ ↦ hasDerivAt_powerKernelPrim2 hγ x t)
    (intervalIntegrable_powerKernel_mul hγ x s e
      (fun t ht ↦ (hv t ht).continuousAt.continuousWithinAt))

/-- For `0 < s < e < b` and `γ > -1`, any `IsExtendedFIDESolution` on `[0, b]` is `C²` at every
point of `Set.uIcc s e` and satisfies the Fredholm two-fold integration-by-parts identity on
`[s, e]` expressed with `derivWithin v (Set.Icc s e)` and `iteratedDerivWithin 2 v (Set.Icc s e)`.
-/
theorem fredholm_two_fold_ibp_powerKernel_of_isExtendedFIDESolution
    {s e b γ : ℝ} (hs : 0 < s) (hse : s < e) (heb : e < b) (hγ : -1 < γ)
    {p q r μ h : ℝ → ℝ} {D : Matrix (Fin 2) (Fin 4) ℝ} {α β : ℝ} {v : ℝ → ℝ}
    (hv : IsExtendedFIDESolution s e b p q r μ h (powerKernel γ) D α β v) :
    (∀ t ∈ Set.uIcc s e, ContDiffAt ℝ 2 v t) ∧
      ∀ x : ℝ, fredholmIntegralComponent s e μ (powerKernel γ) v x =
        μ x * (v e * powerKernelPrim1 γ x e - v s * powerKernelPrim1 γ x s -
          derivWithin v (Set.Icc s e) e * powerKernelPrim2 γ x e +
          derivWithin v (Set.Icc s e) s * powerKernelPrim2 γ x s +
          ∫ t in s..e, powerKernelPrim2 γ x t * iteratedDerivWithin 2 v (Set.Icc s e) t) := by
  have hcd := ((isExtendedFIDESolution_iff s e b p q r μ h (powerKernel γ) D α β v).mp hv).1
  have hcd_all : ∀ t ∈ Set.uIcc s e, ContDiffAt ℝ 2 v t := fun t ht ↦
    hcd.contDiffAt (mem_nhds_iff.mpr ⟨Set.Ioo 0 b, Set.Ioo_subset_Icc_self, isOpen_Ioo,
      ⟨lt_of_lt_of_le hs (Set.uIcc_of_le hse.le ▸ ht).1,
        lt_of_le_of_lt (Set.uIcc_of_le hse.le ▸ ht).2 heb⟩⟩)
  have hd1 : ∀ t ∈ Set.Icc s e, derivWithin v (Set.Icc s e) t = deriv v t := fun t ht ↦ by
    rw [← iteratedDerivWithin_one, ← iteratedDeriv_one]
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hse)
      ((hcd_all t (Set.uIcc_of_le hse.le ▸ ht)).of_le (mod_cast (by norm_num : 1 ≤ 2))) ht
  have hd2 : ∀ t ∈ Set.uIcc s e, iteratedDerivWithin 2 v (Set.Icc s e) t = iteratedDeriv 2 v t :=
    fun t ht ↦ iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hse) (hcd_all t ht)
      (Set.uIcc_of_le hse.le ▸ ht)
  refine ⟨hcd_all, fun x ↦ ?_⟩
  rw [hd1 s (Set.left_mem_Icc.mpr hse.le), hd1 e (Set.right_mem_Icc.mpr hse.le)]
  refine (fredholm_two_fold_ibp_powerKernel hγ s e x μ hcd_all).trans ?_
  congr 2; exact intervalIntegral.integral_congr fun t ht ↦ by rw [hd2 t ht]

/-- Unrepaired singular integral reduction formula using Volterra upper limit `x` and omitting
the factor `μ(x)` on the boundary terms. -/
noncomputable def singularIntegralLiteral (x s : ℝ) (μ v u z : ℝ → ℝ) (k₁ k₂ : ℝ → ℝ → ℝ) : ℝ :=
  -v s * k₁ x s + u s * k₂ x s + μ x * ∫ t in s..x, k₂ x t * z t

/-- Definitional unfolding of `singularIntegralLiteral`. -/
theorem singularIntegralLiteral_def (x s : ℝ) (μ v u z : ℝ → ℝ) (k₁ k₂ : ℝ → ℝ → ℝ) :
    singularIntegralLiteral x s μ v u z k₁ k₂ =
      -v s * k₁ x s + u s * k₂ x s + μ x * ∫ t in s..x, k₂ x t * z t := by rfl

/-- Evaluation formula for `singularIntegralLiteral`. -/
@[simp, grind =]
theorem singularIntegralLiteral_apply (x s : ℝ) (μ v u z : ℝ → ℝ) (k₁ k₂ : ℝ → ℝ → ℝ) :
    singularIntegralLiteral x s μ v u z k₁ k₂ =
      -v s * k₁ x s + u s * k₂ x s + μ x * ∫ t in s..x, k₂ x t * z t := by rfl

/-- Counterexample to `singularIntegralLiteral` on `[s, e] = [1, 3]`, `γ = -1 / 2`, `v ≡ 1`
(`u ≡ 0`, `z ≡ 0`), at `x = 2`: (a) for `μ ≡ 1`, the Fredholm integral equals `4` whereas
`singularIntegralLiteral` evaluates to `2`; (b) for `μ ≡ 2`, even the Volterra integral
`2 ∫_1^2 |2 - t|^(-1/2) dt` equals `4` whereas `singularIntegralLiteral` evaluates to `2`. -/
theorem counterexample_singularIntegralLiteral :
    fredholmIntegralComponent 1 3 (fun _ ↦ 1) (powerKernel (-1 / 2)) (fun _ ↦ 1) 2 ≠
      singularIntegralLiteral 2 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
        (powerKernelPrim1 (-1 / 2)) (powerKernelPrim2 (-1 / 2)) ∧
    (2 : ℝ) * (∫ t in (1 : ℝ)..2, powerKernel (-1 / 2) 2 t * (1 : ℝ)) ≠
      singularIntegralLiteral 2 1 (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
        (powerKernelPrim1 (-1 / 2)) (powerKernelPrim2 (-1 / 2)) := by
  have hγ : (-1 : ℝ) < -1 / 2 := by norm_num
  have hcd : ContDiff ℝ 2 (fun _ : ℝ ↦ (1 : ℝ)) := contDiff_const
  have hd1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
  have hd2 : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    ext t; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
  have hk1_1 : powerKernelPrim1 (-1 / 2) 2 1 = -2 := by
    simp only [powerKernelPrim1_apply, show (1 : ℝ) ≤ 2 by norm_num, ite_true]; norm_num
  have hk1_3 : powerKernelPrim1 (-1 / 2) 2 3 = 2 := by
    simp only [powerKernelPrim1_apply, show ¬((3 : ℝ) ≤ 2) by norm_num, ite_false]; norm_num
  have hlit : ∀ μ : ℝ → ℝ, singularIntegralLiteral 2 1 μ (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (powerKernelPrim1 (-1 / 2)) (powerKernelPrim2 (-1 / 2)) = 2 := fun μ ↦ by
    rw [singularIntegralLiteral_apply, hk1_1]; simp
  have hfred : fredholmIntegralComponent 1 3 (fun _ ↦ 1) (powerKernel (-1 / 2))
      (fun _ ↦ 1) 2 = 4 := by
    rw [fredholm_two_fold_ibp_powerKernel hγ 1 3 2 (fun _ ↦ 1) (fun _ _ ↦ hcd.contDiffAt),
      hd1, hd2, hk1_1, hk1_3]; simp; norm_num
  have hvolt : (2 : ℝ) * (∫ t in (1 : ℝ)..2, powerKernel (-1 / 2) 2 t * (1 : ℝ)) = 4 := by
    have hv := volterra_two_fold_ibp_powerKernel hγ 1 2 (fun _ ↦ 2) (fun _ _ ↦ hcd.contDiffAt)
    rw [hd1, hd2, hk1_1] at hv; simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at hv
    linarith
  rw [hfred, hvolt, hlit, hlit]; exact ⟨by norm_num, by norm_num⟩

/-! ### 3. 2D Sine Interpolant, Quadrature Weights, and Eqs. (25)–(26) Counterexample -/

/-- 2D sine polynomial interpolant `∑_{1 ≤ i, j < M} c_{ij} sin(i π x / b) sin(j π t / b)` for
the smoothed kernel `k₂(x, t)` on `[0, b]²`, defined as `sinePoly2D b b M M c`. -/
public noncomputable abbrev singInterpKernel2D (b : ℝ) (M : ℕ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) : ℝ → ℝ → ℝ := sinePoly2D b b M M c

/-- Identification of `singInterpKernel2D` with `sinePoly2D`. -/
theorem singInterpKernel2D_eq_sinePoly2D (b : ℝ) (M : ℕ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    singInterpKernel2D b M c = sinePoly2D b b M M c := by rfl

/-- Definitional unfolding of `singInterpKernel2D`. -/
theorem singInterpKernel2D_def (b : ℝ) (M : ℕ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    singInterpKernel2D b M c = fun x t ↦ ∑ i : Fin (M - 1), ∑ j : Fin (M - 1),
      c i j * Real.sin (((i.1 + 1 : ℕ) : ℝ) * Real.pi * x / b) *
        Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) := by
  rw [singInterpKernel2D_eq_sinePoly2D, sinePoly2D_def]

/-- Evaluation formula for `singInterpKernel2D`. -/
@[grind =]
theorem singInterpKernel2D_apply (b : ℝ) (M : ℕ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (x t : ℝ) : singInterpKernel2D b M c x t = ∑ i : Fin (M - 1), ∑ j : Fin (M - 1),
      c i j * Real.sin (((i.1 + 1 : ℕ) : ℝ) * Real.pi * x / b) *
        Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) := by
  rw [singInterpKernel2D_eq_sinePoly2D, sinePoly2D_apply]

/-- Grid-evaluated kernel coefficient matrix `η_{k, j} = ∑_{1 ≤ i < M} c_{ij} sin(2 π i k / N)`
(`N = 2 M`) of size `(M - 1) × (M - 1)`. -/
noncomputable def singEtaMat (M : ℕ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ := Matrix.of fun k j ↦ ∑ i : Fin (M - 1),
  c i j * Real.sin (2 * Real.pi * ((i.1 + 1 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)))

/-- Definitional unfolding of `singEtaMat`. -/
theorem singEtaMat_def (M : ℕ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    singEtaMat M c = Matrix.of fun k j ↦ ∑ i : Fin (M - 1), c i j *
      Real.sin (2 * Real.pi * ((i.1 + 1 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) := by rfl

/-- Entry formula for `singEtaMat`. -/
@[simp, grind =]
theorem singEtaMat_apply (M : ℕ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (k j : Fin (M - 1)) : singEtaMat M c k j = ∑ i : Fin (M - 1), c i j *
      Real.sin (2 * Real.pi * ((i.1 + 1 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) := by rfl

private lemma sing_mul_pi_collocNode_div {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (a : ℝ) (r : ℕ) :
    a * Real.pi * collocNode b M r / b = 2 * Real.pi * a * (r : ℝ) / (2 * (M : ℝ)) := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  rw [collocNode_apply]; field_simp

/-- Evaluation of `singInterpKernel2D` at an interior grid node `x_{k + 1}` factors through
`singEtaMat`. -/
theorem singInterpKernel2D_collocNode {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (k : Fin (M - 1)) (t : ℝ) :
    singInterpKernel2D b M c (collocNode b M (k.1 + 1)) t =
      ∑ j : Fin (M - 1), singEtaMat M c k j *
        Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) := by
  rw [singInterpKernel2D_apply, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [singEtaMat_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [sing_mul_pi_collocNode_div hb hM]

/-- Exact sine-product quadrature weight matrix on `[collocNode b M r₁, collocNode b M r₂]`,
incorporating the diagonal indicator `δ_{j = l}`. -/
noncomputable def singWeightMat (b : ℝ) (M r₁ r₂ : ℕ) : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ :=
  Matrix.of fun j l ↦
    (if j ≠ l then
      (Real.sin (2 * Real.pi * ((j.1 : ℝ) - (l.1 : ℝ)) * (r₂ : ℝ) / (2 * (M : ℝ))) -
        Real.sin (2 * Real.pi * ((j.1 : ℝ) - (l.1 : ℝ)) * (r₁ : ℝ) / (2 * (M : ℝ)))) /
        ((j.1 : ℝ) - (l.1 : ℝ))
    else (Real.pi / b) * (collocNode b M r₂ - collocNode b M r₁)) -
    (Real.sin (2 * Real.pi * ((j.1 + l.1 + 2 : ℕ) : ℝ) * (r₂ : ℝ) / (2 * (M : ℝ))) -
      Real.sin (2 * Real.pi * ((j.1 + l.1 + 2 : ℕ) : ℝ) * (r₁ : ℝ) / (2 * (M : ℝ)))) /
      ((j.1 + l.1 + 2 : ℕ) : ℝ)

/-- Definitional unfolding of `singWeightMat`. -/
theorem singWeightMat_def (b : ℝ) (M r₁ r₂ : ℕ) : singWeightMat b M r₁ r₂ = Matrix.of fun j l ↦
    (if j ≠ l then
      (Real.sin (2 * Real.pi * ((j.1 : ℝ) - (l.1 : ℝ)) * (r₂ : ℝ) / (2 * (M : ℝ))) -
        Real.sin (2 * Real.pi * ((j.1 : ℝ) - (l.1 : ℝ)) * (r₁ : ℝ) / (2 * (M : ℝ)))) /
        ((j.1 : ℝ) - (l.1 : ℝ))
    else (Real.pi / b) * (collocNode b M r₂ - collocNode b M r₁)) -
    (Real.sin (2 * Real.pi * ((j.1 + l.1 + 2 : ℕ) : ℝ) * (r₂ : ℝ) / (2 * (M : ℝ))) -
      Real.sin (2 * Real.pi * ((j.1 + l.1 + 2 : ℕ) : ℝ) * (r₁ : ℝ) / (2 * (M : ℝ)))) /
      ((j.1 + l.1 + 2 : ℕ) : ℝ) := by rfl

/-- Entry formula for `singWeightMat`. -/
@[simp, grind =]
theorem singWeightMat_apply (b : ℝ) (M r₁ r₂ : ℕ) (j l : Fin (M - 1)) :
    singWeightMat b M r₁ r₂ j l =
      (if j ≠ l then
        (Real.sin (2 * Real.pi * ((j.1 : ℝ) - (l.1 : ℝ)) * (r₂ : ℝ) / (2 * (M : ℝ))) -
          Real.sin (2 * Real.pi * ((j.1 : ℝ) - (l.1 : ℝ)) * (r₁ : ℝ) / (2 * (M : ℝ)))) /
          ((j.1 : ℝ) - (l.1 : ℝ))
      else (Real.pi / b) * (collocNode b M r₂ - collocNode b M r₁)) -
      (Real.sin (2 * Real.pi * ((j.1 + l.1 + 2 : ℕ) : ℝ) * (r₂ : ℝ) / (2 * (M : ℝ))) -
        Real.sin (2 * Real.pi * ((j.1 + l.1 + 2 : ℕ) : ℝ) * (r₁ : ℝ) / (2 * (M : ℝ)))) /
        ((j.1 + l.1 + 2 : ℕ) : ℝ) := by rfl

/-- Exact evaluation of `∫_{x_{r₁}}^{x_{r₂}} sin((j + 1) π t / b) sin((l + 1) π t / b) dt`
as `(b / (2 π)) * singWeightMat b M r₁ r₂ j l`. -/
theorem sing_integral_sin_mul_sin {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M) (r₁ r₂ : ℕ)
    (j l : Fin (M - 1)) :
    ∫ t in collocNode b M r₁..collocNode b M r₂,
      Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) *
        Real.sin (((l.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) =
      (b / (2 * Real.pi)) * singWeightMat b M r₁ r₂ j l := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; have hM0 : (M : ℝ) ≠ 0 := by positivity
  let α : ℝ := ((j.1 : ℝ) - (l.1 : ℝ)) * Real.pi / b
  let β : ℝ := ((j.1 + l.1 + 2 : ℕ) : ℝ) * Real.pi / b
  have hsum_pos : ((j.1 + l.1 + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hβ0 : β ≠ 0 := div_ne_zero (mul_ne_zero hsum_pos hpi) hb
  let F : ℝ → ℝ := fun t ↦
    (1 / 2) * ((if j ≠ l then Real.sin (α * t) / α else t) - Real.sin (β * t) / β)
  have hderiv : ∀ t : ℝ, HasDerivAt F
      (Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) *
        Real.sin (((l.1 + 1 : ℕ) : ℝ) * Real.pi * t / b)) t := fun t ↦ by
    have hdβ : HasDerivAt (fun u : ℝ ↦ Real.sin (β * u) / β) (Real.cos (β * t)) t := by
      refine (((hasDerivAt_id' t).const_mul β).sin.div_const β).congr_deriv ?_; field_simp
    have hdα : HasDerivAt (fun u : ℝ ↦ if j ≠ l then Real.sin (α * u) / α else u)
        (Real.cos (α * t)) t := by
      by_cases hjl : j = l
      · simpa [hjl, α] using hasDerivAt_id' t
      · have hdiff : ((j.1 : ℝ) - (l.1 : ℝ)) ≠ 0 :=
          sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hjl))
        have hα0 : α ≠ 0 := div_ne_zero (mul_ne_zero hdiff hpi) hb
        simp only [ne_eq, hjl, not_false_eq_true, ite_true]
        refine (((hasDerivAt_id' t).const_mul α).sin.div_const α).congr_deriv ?_; field_simp
    refine ((hdα.sub hdβ).const_mul (1 / 2)).congr_deriv ?_
    have hA : α * t = ((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b -
        ((l.1 + 1 : ℕ) : ℝ) * Real.pi * t / b := by dsimp [α]; push_cast; ring
    have hB : β * t = ((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b +
        ((l.1 + 1 : ℕ) : ℝ) * Real.pi * t / b := by dsimp [β]; push_cast; ring
    rw [hA, hB, Real.cos_sub, Real.cos_add]; ring
  have hcont : Continuous (fun t : ℝ ↦
      Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) *
        Real.sin (((l.1 + 1 : ℕ) : ℝ) * Real.pi * t / b)) :=
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const b)).mul
      (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const b))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (hcont.intervalIntegrable _ _)]
  have hα_node : ∀ r : ℕ, α * collocNode b M r =
      2 * Real.pi * ((j.1 : ℝ) - (l.1 : ℝ)) * (r : ℝ) / (2 * (M : ℝ)) := fun r ↦ by
    dsimp [α]; field_simp
  have hβ_node : ∀ r : ℕ, β * collocNode b M r =
      2 * Real.pi * ((j.1 + l.1 + 2 : ℕ) : ℝ) * (r : ℝ) / (2 * (M : ℝ)) := fun r ↦ by
    dsimp [β]; field_simp
  dsimp only [F]; rw [singWeightMat_apply, hα_node, hα_node, hβ_node, hβ_node]
  by_cases hjl : j = l
  · dsimp only [β]; simp only [ne_eq, hjl, not_true_eq_false, ite_false]; field_simp; ring
  · have hdiff : ((j.1 : ℝ) - (l.1 : ℝ)) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hjl))
    simp only [ne_eq, hjl, not_false_eq_true, ite_true]; dsimp only [α, β]; field_simp; ring

/-- Repaired Volterra singular weight matrix `W^k` on `[s, x_{k+1}]` with `δ_{j = l}`. -/
noncomputable def singVolterraWeightMat (b : ℝ) (M m : ℕ) (k : Fin (M - 1)) :
    Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ := singWeightMat b M m (k.1 + 1)

/-- Definitional unfolding of `singVolterraWeightMat`. -/
theorem singVolterraWeightMat_def (b : ℝ) (M m : ℕ) (k : Fin (M - 1)) :
    singVolterraWeightMat b M m k = singWeightMat b M m (k.1 + 1) := by rfl

/-- Entry formula for `singVolterraWeightMat`. -/
@[simp, grind =]
theorem singVolterraWeightMat_apply (b : ℝ) (M m : ℕ) (k j l : Fin (M - 1)) :
    singVolterraWeightMat b M m k j l = singWeightMat b M m (k.1 + 1) j l := by rfl

/-- Unrepaired Volterra weight matrix omitting `δ_{j = l}` on `(π / b)(x_k - s)`. -/
noncomputable def singVolterraWeightMatLiteral (b : ℝ) (M m : ℕ) (k : Fin (M - 1)) :
    Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ := Matrix.of fun j l ↦
  (if j ≠ l then
    (Real.sin (2 * Real.pi * ((j.1 : ℝ) - (l.1 : ℝ)) * ((k.1 + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) -
      Real.sin (2 * Real.pi * ((j.1 : ℝ) - (l.1 : ℝ)) * (m : ℝ) / (2 * (M : ℝ)))) /
      ((j.1 : ℝ) - (l.1 : ℝ))
  else 0) + (Real.pi / b) * (collocNode b M (k.1 + 1) - collocNode b M m) -
  (Real.sin (2 * Real.pi * ((j.1 + l.1 + 2 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) -
    Real.sin (2 * Real.pi * ((j.1 + l.1 + 2 : ℕ) : ℝ) * (m : ℝ) / (2 * (M : ℝ)))) /
    ((j.1 + l.1 + 2 : ℕ) : ℝ)

/-- Definitional unfolding of `singVolterraWeightMatLiteral`. -/
theorem singVolterraWeightMatLiteral_def (b : ℝ) (M m : ℕ) (k : Fin (M - 1)) :
    singVolterraWeightMatLiteral b M m k = Matrix.of fun j l ↦
      (if j ≠ l then
        (Real.sin (2 * Real.pi * ((j.1 : ℝ) - (l.1 : ℝ)) * ((k.1 + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) -
          Real.sin (2 * Real.pi * ((j.1 : ℝ) - (l.1 : ℝ)) * (m : ℝ) / (2 * (M : ℝ)))) /
          ((j.1 : ℝ) - (l.1 : ℝ))
      else 0) + (Real.pi / b) * (collocNode b M (k.1 + 1) - collocNode b M m) -
      (Real.sin (2 * Real.pi * ((j.1 + l.1 + 2 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) -
        Real.sin (2 * Real.pi * ((j.1 + l.1 + 2 : ℕ) : ℝ) * (m : ℝ) / (2 * (M : ℝ)))) /
        ((j.1 + l.1 + 2 : ℕ) : ℝ) := by rfl

/-- Entry formula for `singVolterraWeightMatLiteral`. -/
@[simp, grind =]
theorem singVolterraWeightMatLiteral_apply (b : ℝ) (M m : ℕ) (k j l : Fin (M - 1)) :
    singVolterraWeightMatLiteral b M m k j l =
      (if j ≠ l then
        (Real.sin (2 * Real.pi * ((j.1 : ℝ) - (l.1 : ℝ)) * ((k.1 + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) -
          Real.sin (2 * Real.pi * ((j.1 : ℝ) - (l.1 : ℝ)) * (m : ℝ) / (2 * (M : ℝ)))) /
          ((j.1 : ℝ) - (l.1 : ℝ))
      else 0) + (Real.pi / b) * (collocNode b M (k.1 + 1) - collocNode b M m) -
      (Real.sin (2 * Real.pi * ((j.1 + l.1 + 2 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) -
        Real.sin (2 * Real.pi * ((j.1 + l.1 + 2 : ℕ) : ℝ) * (m : ℝ) / (2 * (M : ℝ)))) /
        ((j.1 + l.1 + 2 : ℕ) : ℝ) := by rfl

/-- Counterexample on `M = 4, b = 4, m = 1, k = 1, j = 0, l = 1`: omitting `δ_{j = l}` adds an
extraneous `π / 4` to `w^k(j, l)` and breaks the sine-product quadrature identity on `[1, 2]`. -/
theorem counterexample_singVolterraWeightMatLiteral :
    let k : Fin 3 := ⟨1, by omega⟩; let j : Fin 3 := ⟨0, by omega⟩; let l : Fin 3 := ⟨1, by omega⟩
    singVolterraWeightMatLiteral 4 4 1 k j l - singVolterraWeightMat 4 4 1 k j l = Real.pi / 4 ∧
      ((4 : ℝ) / (2 * Real.pi)) * singVolterraWeightMatLiteral 4 4 1 k j l ≠
        ∫ t in collocNode 4 4 1..collocNode 4 4 2,
          Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / 4) *
            Real.sin (((l.1 + 1 : ℕ) : ℝ) * Real.pi * t / 4) := by
  intro k j l; have hjl : j ≠ l := by decide
  have hdiff : singVolterraWeightMatLiteral 4 4 1 k j l - singVolterraWeightMat 4 4 1 k j l =
      Real.pi / 4 := by
    simp only [singVolterraWeightMatLiteral_apply, singVolterraWeightMat_apply, singWeightMat_apply,
      ne_eq, hjl, not_false_eq_true, ite_true, k, collocNode_apply]; ring
  refine ⟨hdiff, ?_⟩
  rw [sing_integral_sin_mul_sin (by norm_num : (4 : ℝ) ≠ 0) (by omega : 1 ≤ 4) 1 2 j l]
  change ((4 : ℝ) / (2 * Real.pi)) * singVolterraWeightMatLiteral 4 4 1 k j l ≠
    ((4 : ℝ) / (2 * Real.pi)) * singVolterraWeightMat 4 4 1 k j l
  intro h; have h1 := mul_left_cancel₀ (by positivity : (4 : ℝ) / (2 * Real.pi) ≠ 0) h
  linarith [Real.pi_pos]

/-! ### 4. Repaired Volterra Singular Discretization -/

private lemma sing_integral_interp_mul_ansatzZ {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (r₁ r₂ : ℕ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (B : Fin (M - 1) → ℝ)
    (k : Fin (M - 1)) :
    ∫ t in collocNode b M r₁..collocNode b M r₂,
      singInterpKernel2D b M c (collocNode b M (k.1 + 1)) t * ansatzZ b M B t =
      (b / (2 * Real.pi)) * ∑ j : Fin (M - 1), ∑ l : Fin (M - 1),
        singEtaMat M c k j * singWeightMat b M r₁ r₂ j l * B l := by
  have hterm_cont : ∀ j l : Fin (M - 1), Continuous (fun t : ℝ ↦ (singEtaMat M c k j * B l) *
      (Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) *
        Real.sin (((l.1 + 1 : ℕ) : ℝ) * Real.pi * t / b))) := fun _ _ ↦
    continuous_const.mul
      ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const b)).mul
        (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const b)))
  have hrew : (fun t : ℝ ↦ singInterpKernel2D b M c (collocNode b M (k.1 + 1)) t *
        ansatzZ b M B t) = fun t : ℝ ↦ ∑ j : Fin (M - 1), ∑ l : Fin (M - 1),
        (singEtaMat M c k j * B l) * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * t / b) *
          Real.sin (((l.1 + 1 : ℕ) : ℝ) * Real.pi * t / b)) := by
    ext t; rw [singInterpKernel2D_collocNode hb hM, ansatzZ_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, intervalIntegral.integral_finsetSum
    (fun j _ ↦ (continuous_finsetSum _ fun l _ ↦ hterm_cont j l).intervalIntegrable _ _)]
  simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (fun l _ ↦ (hterm_cont j l).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, sing_integral_sin_mul_sin hb hM r₁ r₂ j l]; ring

private lemma sing_lin_rhs {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (H : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ)
    (k : Fin (M - 1)) :
    let Ve := ansatzExtVec b M aNeg1 a₀ B
    let w := ((2 * aNeg1 * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) • onesVec M +
      ((2 * a₀ * Real.pi ^ 2) / (b * (M : ℝ) ^ 2)) • modeIdxVec M -
      ((2 * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) • interiorVec Ve
    (b / (2 * Real.pi)) * H.mulVec w k =
      Ve 0 * ((Real.pi / b) *
          (H.mulVec (onesVec M) k / (M : ℝ) - H.mulVec (modeIdxVec M) k / ((M : ℝ) ^ 2))) +
        Ve (Fin.last M) * ((Real.pi / (b * (M : ℝ) ^ 2)) * H.mulVec (modeIdxVec M) k) -
        (Real.pi / (b * (M : ℝ))) * H.mulVec (interiorVec Ve) k := by
  intro Ve w; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hv0 : Ve 0 = aNeg1 := by
    dsimp only [Ve]; rw [ansatzExtVec_apply, Fin.val_zero, ansatzV_collocNode_zero]
  have hvM : Ve (Fin.last M) = aNeg1 + a₀ * b := by
    dsimp only [Ve]; rw [ansatzExtVec_apply, Fin.val_last, ansatzV_collocNode_M hb hM]
  dsimp only [w]
  rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv0, hvM]; field_simp; ring

private lemma sing_diffMatrix_mulVec_split {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 2 ≤ M)
    (heven : Even M) (idx : Fin (M + 1)) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    let Ve := ansatzExtVec b M aNeg1 a₀ B
    ansatzDerivExtVec b M a₀ B idx = diffMatrix b M idx 0 * Ve 0 +
      (∑ r : Fin (M - 1), diffMatrix b M idx ⟨r.1 + 1, by omega⟩ * interiorVec Ve r) +
      diffMatrix b M idx (Fin.last M) * Ve (Fin.last M) := by
  intro Ve; rw [ansatzDerivExtVec_eq_diffMatrix_mulVec hb hM heven aNeg1 a₀ B]
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.castSucc_zero]
  simp only [interiorVec_apply]; rfl

/-- Discretized Volterra singular integral vector `G` on the trigonometric ansatz `(aNeg1, a₀, B)`.
-/
noncomputable def singVolterraIntegralVec (b : ℝ) (M m : ℕ) (ν : Fin (M - 1) → ℝ)
    (k₁ k₂ : ℝ → ℝ → ℝ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) : Fin (M - 1) → ℝ := fun k ↦
  let xk := collocNode b M (k.1 + 1); let s := collocNode b M m
  ν k * (-k₁ xk s * ansatzV b M aNeg1 a₀ B s + k₂ xk s * ansatzU b M a₀ B s +
    ∫ t in s..xk, singInterpKernel2D b M c xk t * ansatzZ b M B t)

/-- Definitional unfolding of `singVolterraIntegralVec`. -/
theorem singVolterraIntegralVec_def (b : ℝ) (M m : ℕ) (ν : Fin (M - 1) → ℝ) (k₁ k₂ : ℝ → ℝ → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    singVolterraIntegralVec b M m ν k₁ k₂ c aNeg1 a₀ B = fun k ↦
      let xk := collocNode b M (k.1 + 1); let s := collocNode b M m
      ν k * (-k₁ xk s * ansatzV b M aNeg1 a₀ B s + k₂ xk s * ansatzU b M a₀ B s +
        ∫ t in s..xk, singInterpKernel2D b M c xk t * ansatzZ b M B t) := by rfl

/-- Component formula for `singVolterraIntegralVec`. -/
@[simp, grind =]
theorem singVolterraIntegralVec_apply (b : ℝ) (M m : ℕ) (ν : Fin (M - 1) → ℝ) (k₁ k₂ : ℝ → ℝ → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ)
    (k : Fin (M - 1)) : singVolterraIntegralVec b M m ν k₁ k₂ c aNeg1 a₀ B k =
      ν k * (-k₁ (collocNode b M (k.1 + 1)) (collocNode b M m) *
          ansatzV b M aNeg1 a₀ B (collocNode b M m) +
        k₂ (collocNode b M (k.1 + 1)) (collocNode b M m) *
          ansatzU b M a₀ B (collocNode b M m) +
        ∫ t in collocNode b M m..collocNode b M (k.1 + 1),
          singInterpKernel2D b M c (collocNode b M (k.1 + 1)) t * ansatzZ b M B t) := by rfl

/-- Exact mode-sum representation of `singVolterraIntegralVec` using `singEtaMat` and
`singVolterraWeightMat`. -/
theorem singVolterraIntegralVec_eq_modeSum {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (mIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ) (k₁ k₂ : ℝ → ℝ → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ)
    (k : Fin (M - 1)) :
    singVolterraIntegralVec b M mIdx.1 ν k₁ k₂ c aNeg1 a₀ B k =
      ν k * (-k₁ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1) *
          ansatzExtVec b M aNeg1 a₀ B mIdx +
        k₂ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1) *
          ansatzDerivExtVec b M a₀ B mIdx +
        (b / (2 * Real.pi)) * ∑ j : Fin (M - 1), ∑ l : Fin (M - 1),
          singEtaMat M c k j * singVolterraWeightMat b M mIdx.1 k j l * B l) := by
  rw [singVolterraIntegralVec_apply, ansatzExtVec_apply, ansatzDerivExtVec_apply,
    sing_integral_interp_mul_ansatzZ hb hM mIdx.1 (k.1 + 1) c B k]; rfl

/-- Volterra spectral coupling matrix `H` with `k`-th row `η(k, :) · W^k · diag(K²) · S`. -/
noncomputable def singVolterraHMat (b : ℝ) (M m : ℕ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ :=
  Matrix.of fun k r ↦ ∑ j : Fin (M - 1), ∑ l : Fin (M - 1),
    singEtaMat M c k j * singVolterraWeightMat b M m k j l * modeSqVec M l * sineMatrix M l r

/-- Definitional unfolding of `singVolterraHMat`. -/
theorem singVolterraHMat_def (b : ℝ) (M m : ℕ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    singVolterraHMat b M m c = Matrix.of fun k r ↦ ∑ j : Fin (M - 1), ∑ l : Fin (M - 1),
      singEtaMat M c k j * singVolterraWeightMat b M m k j l * modeSqVec M l *
        sineMatrix M l r := by rfl

/-- Entry formula for `singVolterraHMat`. -/
@[simp, grind =]
theorem singVolterraHMat_apply (b : ℝ) (M m : ℕ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (k r : Fin (M - 1)) : singVolterraHMat b M m c k r = ∑ j : Fin (M - 1), ∑ l : Fin (M - 1),
      singEtaMat M c k j * singVolterraWeightMat b M m k j l * modeSqVec M l *
        sineMatrix M l r := by rfl

/-- Volterra singular linear coefficient vector `C_0`. -/
noncomputable def singVolterraC0 (b : ℝ) (M : ℕ) (mIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₂ : ℝ → ℝ → ℝ) (H : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) : Fin (M - 1) → ℝ := fun k ↦
  (Real.pi / b) * ν k *
      (H.mulVec (onesVec M) k / (M : ℝ) - H.mulVec (modeIdxVec M) k / ((M : ℝ) ^ 2)) +
    diffMatrix b M mIdx 0 * (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1))

/-- Definitional unfolding of `singVolterraC0`. -/
theorem singVolterraC0_def (b : ℝ) (M : ℕ) (mIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₂ : ℝ → ℝ → ℝ) (H : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    singVolterraC0 b M mIdx ν k₂ H = fun k ↦ (Real.pi / b) * ν k *
        (H.mulVec (onesVec M) k / (M : ℝ) - H.mulVec (modeIdxVec M) k / ((M : ℝ) ^ 2)) +
      diffMatrix b M mIdx 0 * (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) := by
  rfl

/-- Component formula for `singVolterraC0`. -/
@[simp, grind =]
theorem singVolterraC0_apply (b : ℝ) (M : ℕ) (mIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₂ : ℝ → ℝ → ℝ) (H : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (k : Fin (M - 1)) :
    singVolterraC0 b M mIdx ν k₂ H k = (Real.pi / b) * ν k *
        (H.mulVec (onesVec M) k / (M : ℝ) - H.mulVec (modeIdxVec M) k / ((M : ℝ) ^ 2)) +
      diffMatrix b M mIdx 0 * (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) := by
  rfl

/-- Volterra singular linear coefficient vector `C_M`. -/
noncomputable def singVolterraCM (b : ℝ) (M : ℕ) (mIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₂ : ℝ → ℝ → ℝ) (H : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) : Fin (M - 1) → ℝ := fun k ↦
  (Real.pi / (b * (M : ℝ) ^ 2)) * ν k * H.mulVec (modeIdxVec M) k +
    diffMatrix b M mIdx (Fin.last M) *
      (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1))

/-- Definitional unfolding of `singVolterraCM`. -/
theorem singVolterraCM_def (b : ℝ) (M : ℕ) (mIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₂ : ℝ → ℝ → ℝ) (H : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    singVolterraCM b M mIdx ν k₂ H = fun k ↦
      (Real.pi / (b * (M : ℝ) ^ 2)) * ν k * H.mulVec (modeIdxVec M) k +
      diffMatrix b M mIdx (Fin.last M) *
        (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) := by rfl

/-- Component formula for `singVolterraCM`. -/
@[simp, grind =]
theorem singVolterraCM_apply (b : ℝ) (M : ℕ) (mIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₂ : ℝ → ℝ → ℝ) (H : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (k : Fin (M - 1)) :
    singVolterraCM b M mIdx ν k₂ H k =
      (Real.pi / (b * (M : ℝ) ^ 2)) * ν k * H.mulVec (modeIdxVec M) k +
      diffMatrix b M mIdx (Fin.last M) *
        (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) := by rfl

/-- Volterra singular left-endpoint coefficient vector `C_m = -ν ∘ k₁(X, s)`. -/
noncomputable def singVolterraCm (b : ℝ) (M : ℕ) (mIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₁ : ℝ → ℝ → ℝ) : Fin (M - 1) → ℝ :=
  fun k ↦ -(ν k * k₁ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1))

/-- Definitional unfolding of `singVolterraCm`. -/
theorem singVolterraCm_def (b : ℝ) (M : ℕ) (mIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₁ : ℝ → ℝ → ℝ) : singVolterraCm b M mIdx ν k₁ =
      fun k ↦ -(ν k * k₁ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) := by rfl

/-- Component formula for `singVolterraCm`. -/
@[simp, grind =]
theorem singVolterraCm_apply (b : ℝ) (M : ℕ) (mIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₁ : ℝ → ℝ → ℝ) (k : Fin (M - 1)) : singVolterraCm b M mIdx ν k₁ k =
      -(ν k * k₁ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) := by rfl

/-- Volterra singular interior coupling matrix `C_{rest}`. -/
noncomputable def singVolterraCrest (b : ℝ) (M : ℕ) (mIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₂ : ℝ → ℝ → ℝ) (H : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ := Matrix.of fun k r ↦
  -(Real.pi / (b * (M : ℝ))) * ν k * H k r +
    (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) *
      diffMatrix b M mIdx ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.isLt)⟩

/-- Definitional unfolding of `singVolterraCrest`. -/
theorem singVolterraCrest_def (b : ℝ) (M : ℕ) (mIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₂ : ℝ → ℝ → ℝ) (H : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    singVolterraCrest b M mIdx ν k₂ H = Matrix.of fun k r ↦
      -(Real.pi / (b * (M : ℝ))) * ν k * H k r +
      (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) *
        diffMatrix b M mIdx ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.isLt)⟩ := by rfl

/-- Entry formula for `singVolterraCrest`. -/
@[simp, grind =]
theorem singVolterraCrest_apply (b : ℝ) (M : ℕ) (mIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₂ : ℝ → ℝ → ℝ) (H : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (k r : Fin (M - 1)) :
    singVolterraCrest b M mIdx ν k₂ H k r = -(Real.pi / (b * (M : ℝ))) * ν k * H k r +
      (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) *
        diffMatrix b M mIdx ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.isLt)⟩ := by rfl

/-- Exact linear recovery of `singVolterraIntegralVec` on any even grid `M ≥ 2`. -/
theorem singVolterraIntegralVec_eq_linear {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 2 ≤ M)
    (heven : Even M) (mIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ) (k₁ k₂ : ℝ → ℝ → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    let Ve := ansatzExtVec b M aNeg1 a₀ B; let H := singVolterraHMat b M mIdx.1 c
    singVolterraIntegralVec b M mIdx.1 ν k₁ k₂ c aNeg1 a₀ B =
      Ve 0 • singVolterraC0 b M mIdx ν k₂ H + Ve mIdx • singVolterraCm b M mIdx ν k₁ +
        Ve (Fin.last M) • singVolterraCM b M mIdx ν k₂ H +
        (singVolterraCrest b M mIdx ν k₂ H).mulVec (interiorVec Ve) := by
  intro Ve H; have hM1 : 1 ≤ M := by omega
  let w := ((2 * aNeg1 * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) • onesVec M +
    ((2 * a₀ * Real.pi ^ 2) / (b * (M : ℝ) ^ 2)) • modeIdxVec M -
    ((2 * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) • interiorVec Ve
  have hB : B = (Matrix.diagonal (modeSqVec M) * sineMatrix M).mulVec w := by
    simpa only [w, Ve, recoverModeB_def] using (recoverModeB_ansatzV hb hM1 aNeg1 a₀ B).symm
  ext k; rw [singVolterraIntegralVec_eq_modeSum hb hM1 mIdx ν k₁ k₂ c aNeg1 a₀ B k]
  have hsum_H : (∑ j : Fin (M - 1), ∑ l : Fin (M - 1),
      singEtaMat M c k j * singVolterraWeightMat b M mIdx.1 k j l * B l) = H.mulVec w k := by
    have hBl : ∀ l : Fin (M - 1), B l = modeSqVec M l * ∑ r : Fin (M - 1), sineMatrix M l r * w r :=
      fun l ↦ by rw [hB, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct]
    simp_rw [hBl, Finset.mul_sum, ← mul_assoc]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm, Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [H]; rw [singVolterraHMat_apply]; simp_rw [Finset.sum_mul]
  have hCrest : (singVolterraCrest b M mIdx ν k₂ H).mulVec (interiorVec Ve) k =
      -(Real.pi / (b * (M : ℝ))) * ν k * H.mulVec (interiorVec Ve) k +
        (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) *
          ∑ r : Fin (M - 1), diffMatrix b M mIdx ⟨r.1 + 1, by omega⟩ * interiorVec Ve r := by
    rw [Matrix.mulVec, dotProduct]
    simp_rw [singVolterraCrest_apply, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rfl
  rw [hsum_H, sing_lin_rhs hb hM1 H aNeg1 a₀ B k,
    sing_diffMatrix_mulVec_split hb hM heven mIdx aNeg1 a₀ B]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hCrest, singVolterraC0_apply,
    singVolterraCm_apply, singVolterraCM_apply]; ring

/-- Algorithm `Alg:FIDE` equivalence (Steps 1–3 with Step 3(c) column update at `mIdx`) for
the Volterra singular discretization (`Cmn = 0`). -/
theorem singVolterraFideSystem_iff_colloc_and_bc {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 2 ≤ M)
    (heven : Even M) (mIdx mnIdx : Fin (M + 1)) (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ)
    (P Q R ν : Fin (M - 1) → ℝ) (k₁ k₂ : ℝ → ℝ → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    let Ve := ansatzExtVec b M aNeg1 a₀ B; let Ue := ansatzDerivExtVec b M a₀ B
    let H := singVolterraHMat b M mIdx.1 c
    (ansatzSecondDerivVec b M B =
        (R + hadamardVec Q (interiorVec Ve) + hadamardVec P (interiorVec Ue)) +
          singVolterraIntegralVec b M mIdx.1 ν k₁ k₂ c aNeg1 a₀ B ∧
      D.mulVec ![Ve mIdx, Ue mIdx, Ve mnIdx, Ue mnIdx] = ![α, β]) ↔
      (fideSystemMatrix b M mIdx mnIdx D P Q
        (singVolterraC0 b M mIdx ν k₂ H) (singVolterraCM b M mIdx ν k₂ H)
        (singVolterraCm b M mIdx ν k₁) 0
        (singVolterraCrest b M mIdx ν k₂ H)).mulVec Ve = fideRhsVec M α β R := by
  intro Ve Ue H
  have hlin : singVolterraIntegralVec b M mIdx.1 ν k₁ k₂ c aNeg1 a₀ B =
      fideLinearIntegral mIdx mnIdx (singVolterraC0 b M mIdx ν k₂ H)
        (singVolterraCM b M mIdx ν k₂ H) (singVolterraCm b M mIdx ν k₁) 0
        (singVolterraCrest b M mIdx ν k₂ H) Ve := by
    rw [singVolterraIntegralVec_eq_linear hb hM heven mIdx ν k₁ k₂ c aNeg1 a₀ B,
      fideLinearIntegral_def]; ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, add_zero]; ring
  rw [hlin]
  exact fideSystem_iff_colloc_and_bc hb hM heven mIdx mnIdx D α β P Q R
    (singVolterraC0 b M mIdx ν k₂ H) (singVolterraCM b M mIdx ν k₂ H)
    (singVolterraCm b M mIdx ν k₁) 0 (singVolterraCrest b M mIdx ν k₂ H) aNeg1 a₀ B

/-! ### 5. Repaired Fredholm Singular Discretization on `[s, e] = [x_m, x_{m+n}]` -/

/-- Repaired Fredholm singular quadrature weight matrix `W` on `[x_m, x_{m+n}]` with `δ_{j = l}`. -/
noncomputable def singFredholmWeightMat (b : ℝ) (M m n : ℕ) :
    Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ := singWeightMat b M m (m + n)

/-- Definitional unfolding of `singFredholmWeightMat`. -/
theorem singFredholmWeightMat_def (b : ℝ) (M m n : ℕ) :
    singFredholmWeightMat b M m n = singWeightMat b M m (m + n) := by rfl

/-- Entry formula for `singFredholmWeightMat`. -/
@[simp, grind =]
theorem singFredholmWeightMat_apply (b : ℝ) (M m n : ℕ) (j l : Fin (M - 1)) :
    singFredholmWeightMat b M m n j l = singWeightMat b M m (m + n) j l := by rfl

/-- Discretized Fredholm singular integral vector `G` over `[x_m, x_{m+n}]`. -/
noncomputable def singFredholmIntegralVec (b : ℝ) (M m n : ℕ) (ν : Fin (M - 1) → ℝ)
    (k₁ k₂ : ℝ → ℝ → ℝ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) : Fin (M - 1) → ℝ := fun k ↦
  let xk := collocNode b M (k.1 + 1); let s := collocNode b M m; let e := collocNode b M (m + n)
  ν k * (k₁ xk e * ansatzV b M aNeg1 a₀ B e - k₁ xk s * ansatzV b M aNeg1 a₀ B s -
    k₂ xk e * ansatzU b M a₀ B e + k₂ xk s * ansatzU b M a₀ B s +
    ∫ t in s..e, singInterpKernel2D b M c xk t * ansatzZ b M B t)

/-- Definitional unfolding of `singFredholmIntegralVec`. -/
theorem singFredholmIntegralVec_def (b : ℝ) (M m n : ℕ) (ν : Fin (M - 1) → ℝ) (k₁ k₂ : ℝ → ℝ → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    singFredholmIntegralVec b M m n ν k₁ k₂ c aNeg1 a₀ B = fun k ↦
      let xk := collocNode b M (k.1 + 1); let s := collocNode b M m; let e := collocNode b M (m + n)
      ν k * (k₁ xk e * ansatzV b M aNeg1 a₀ B e - k₁ xk s * ansatzV b M aNeg1 a₀ B s -
        k₂ xk e * ansatzU b M a₀ B e + k₂ xk s * ansatzU b M a₀ B s +
        ∫ t in s..e, singInterpKernel2D b M c xk t * ansatzZ b M B t) := by rfl

/-- Component formula for `singFredholmIntegralVec`. -/
@[simp, grind =]
theorem singFredholmIntegralVec_apply (b : ℝ) (M m n : ℕ) (ν : Fin (M - 1) → ℝ) (k₁ k₂ : ℝ → ℝ → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ)
    (k : Fin (M - 1)) : singFredholmIntegralVec b M m n ν k₁ k₂ c aNeg1 a₀ B k =
      ν k * (k₁ (collocNode b M (k.1 + 1)) (collocNode b M (m + n)) *
          ansatzV b M aNeg1 a₀ B (collocNode b M (m + n)) -
        k₁ (collocNode b M (k.1 + 1)) (collocNode b M m) *
          ansatzV b M aNeg1 a₀ B (collocNode b M m) -
        k₂ (collocNode b M (k.1 + 1)) (collocNode b M (m + n)) *
          ansatzU b M a₀ B (collocNode b M (m + n)) +
        k₂ (collocNode b M (k.1 + 1)) (collocNode b M m) *
          ansatzU b M a₀ B (collocNode b M m) +
        ∫ t in collocNode b M m..collocNode b M (m + n),
          singInterpKernel2D b M c (collocNode b M (k.1 + 1)) t * ansatzZ b M B t) := by rfl

/-- Exact mode-sum representation of `singFredholmIntegralVec` using `singEtaMat` and
`singFredholmWeightMat`. -/
theorem singFredholmIntegralVec_eq_modeSum {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    {m n : ℕ} (hmn : m + n ≤ M) (ν : Fin (M - 1) → ℝ) (k₁ k₂ : ℝ → ℝ → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ)
    (k : Fin (M - 1)) :
    let mIdx : Fin (M + 1) := ⟨m, by omega⟩; let mnIdx : Fin (M + 1) := ⟨m + n, by omega⟩
    singFredholmIntegralVec b M m n ν k₁ k₂ c aNeg1 a₀ B k =
      ν k * (k₁ (collocNode b M (k.1 + 1)) (collocNode b M (m + n)) *
          ansatzExtVec b M aNeg1 a₀ B mnIdx -
        k₁ (collocNode b M (k.1 + 1)) (collocNode b M m) * ansatzExtVec b M aNeg1 a₀ B mIdx -
        k₂ (collocNode b M (k.1 + 1)) (collocNode b M (m + n)) *
          ansatzDerivExtVec b M a₀ B mnIdx +
        k₂ (collocNode b M (k.1 + 1)) (collocNode b M m) * ansatzDerivExtVec b M a₀ B mIdx +
        (b / (2 * Real.pi)) * ∑ j : Fin (M - 1), ∑ l : Fin (M - 1),
          singEtaMat M c k j * singFredholmWeightMat b M m n j l * B l) := by
  intro mIdx mnIdx
  rw [singFredholmIntegralVec_apply, ansatzExtVec_apply, ansatzExtVec_apply,
    ansatzDerivExtVec_apply, ansatzDerivExtVec_apply,
    sing_integral_interp_mul_ansatzZ hb hM m (m + n) c B k]; rfl

/-- Repaired Fredholm spectral coupling matrix `H = η · W · diag(K²) · S`. -/
noncomputable def singFredholmHMat (b : ℝ) (M m n : ℕ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ :=
  singEtaMat M c * singFredholmWeightMat b M m n * Matrix.diagonal (modeSqVec M) * sineMatrix M

/-- Definitional unfolding of `singFredholmHMat`. -/
theorem singFredholmHMat_def (b : ℝ) (M m n : ℕ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    singFredholmHMat b M m n c = singEtaMat M c * singFredholmWeightMat b M m n *
      Matrix.diagonal (modeSqVec M) * sineMatrix M := by rfl

/-- Entry formula for `singFredholmHMat`. -/
@[simp, grind =]
theorem singFredholmHMat_apply (b : ℝ) (M m n : ℕ) (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (k r : Fin (M - 1)) : singFredholmHMat b M m n c k r = (singEtaMat M c *
      singFredholmWeightMat b M m n * Matrix.diagonal (modeSqVec M) * sineMatrix M) k r := by rfl

/-- Repaired Fredholm singular coefficient vector `C_0`. -/
noncomputable def singFredholmC0 (b : ℝ) (M : ℕ) (mIdx mnIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₂ : ℝ → ℝ → ℝ) (H : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) : Fin (M - 1) → ℝ := fun k ↦
  (Real.pi / b) * ν k *
      (H.mulVec (onesVec M) k / (M : ℝ) - H.mulVec (modeIdxVec M) k / ((M : ℝ) ^ 2)) +
    diffMatrix b M mIdx 0 * (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) -
    diffMatrix b M mnIdx 0 * (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mnIdx.1))

/-- Definitional unfolding of `singFredholmC0`. -/
theorem singFredholmC0_def (b : ℝ) (M : ℕ) (mIdx mnIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₂ : ℝ → ℝ → ℝ) (H : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    singFredholmC0 b M mIdx mnIdx ν k₂ H = fun k ↦ (Real.pi / b) * ν k *
        (H.mulVec (onesVec M) k / (M : ℝ) - H.mulVec (modeIdxVec M) k / ((M : ℝ) ^ 2)) +
      diffMatrix b M mIdx 0 * (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) -
      diffMatrix b M mnIdx 0 * (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mnIdx.1)) := by
  rfl

/-- Component formula for `singFredholmC0`. -/
@[simp, grind =]
theorem singFredholmC0_apply (b : ℝ) (M : ℕ) (mIdx mnIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₂ : ℝ → ℝ → ℝ) (H : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (k : Fin (M - 1)) :
    singFredholmC0 b M mIdx mnIdx ν k₂ H k = (Real.pi / b) * ν k *
        (H.mulVec (onesVec M) k / (M : ℝ) - H.mulVec (modeIdxVec M) k / ((M : ℝ) ^ 2)) +
      diffMatrix b M mIdx 0 * (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) -
      diffMatrix b M mnIdx 0 * (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mnIdx.1)) := by
  rfl

/-- Repaired Fredholm singular coefficient vector `C_M`. -/
noncomputable def singFredholmCM (b : ℝ) (M : ℕ) (mIdx mnIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₂ : ℝ → ℝ → ℝ) (H : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) : Fin (M - 1) → ℝ := fun k ↦
  (Real.pi / (b * (M : ℝ) ^ 2)) * ν k * H.mulVec (modeIdxVec M) k +
    diffMatrix b M mIdx (Fin.last M) *
      (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) -
    diffMatrix b M mnIdx (Fin.last M) *
      (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mnIdx.1))

/-- Definitional unfolding of `singFredholmCM`. -/
theorem singFredholmCM_def (b : ℝ) (M : ℕ) (mIdx mnIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₂ : ℝ → ℝ → ℝ) (H : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    singFredholmCM b M mIdx mnIdx ν k₂ H = fun k ↦
      (Real.pi / (b * (M : ℝ) ^ 2)) * ν k * H.mulVec (modeIdxVec M) k +
      diffMatrix b M mIdx (Fin.last M) *
        (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) -
      diffMatrix b M mnIdx (Fin.last M) *
        (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mnIdx.1)) := by rfl

/-- Component formula for `singFredholmCM`. -/
@[simp, grind =]
theorem singFredholmCM_apply (b : ℝ) (M : ℕ) (mIdx mnIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₂ : ℝ → ℝ → ℝ) (H : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (k : Fin (M - 1)) :
    singFredholmCM b M mIdx mnIdx ν k₂ H k =
      (Real.pi / (b * (M : ℝ) ^ 2)) * ν k * H.mulVec (modeIdxVec M) k +
      diffMatrix b M mIdx (Fin.last M) *
        (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) -
      diffMatrix b M mnIdx (Fin.last M) *
        (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mnIdx.1)) := by rfl

/-- Repaired Fredholm singular left-endpoint coefficient vector `C_m = -ν ∘ k₁(X, s)`. -/
noncomputable def singFredholmCm (b : ℝ) (M : ℕ) (mIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₁ : ℝ → ℝ → ℝ) : Fin (M - 1) → ℝ :=
  fun k ↦ -(ν k * k₁ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1))

/-- Definitional unfolding of `singFredholmCm`. -/
theorem singFredholmCm_def (b : ℝ) (M : ℕ) (mIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₁ : ℝ → ℝ → ℝ) : singFredholmCm b M mIdx ν k₁ =
      fun k ↦ -(ν k * k₁ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) := by rfl

/-- Component formula for `singFredholmCm`. -/
@[simp, grind =]
theorem singFredholmCm_apply (b : ℝ) (M : ℕ) (mIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₁ : ℝ → ℝ → ℝ) (k : Fin (M - 1)) : singFredholmCm b M mIdx ν k₁ k =
      -(ν k * k₁ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) := by rfl

/-- Repaired Fredholm singular right-endpoint coefficient vector `C_{m+n} = ν ∘ k₁(X, e)`. -/
noncomputable def singFredholmCmn (b : ℝ) (M : ℕ) (mnIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₁ : ℝ → ℝ → ℝ) : Fin (M - 1) → ℝ :=
  fun k ↦ ν k * k₁ (collocNode b M (k.1 + 1)) (collocNode b M mnIdx.1)

/-- Definitional unfolding of `singFredholmCmn`. -/
theorem singFredholmCmn_def (b : ℝ) (M : ℕ) (mnIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₁ : ℝ → ℝ → ℝ) : singFredholmCmn b M mnIdx ν k₁ =
      fun k ↦ ν k * k₁ (collocNode b M (k.1 + 1)) (collocNode b M mnIdx.1) := by rfl

/-- Component formula for `singFredholmCmn`. -/
@[simp, grind =]
theorem singFredholmCmn_apply (b : ℝ) (M : ℕ) (mnIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₁ : ℝ → ℝ → ℝ) (k : Fin (M - 1)) : singFredholmCmn b M mnIdx ν k₁ k =
      ν k * k₁ (collocNode b M (k.1 + 1)) (collocNode b M mnIdx.1) := by rfl

/-- Repaired Fredholm singular interior coupling matrix `C_{rest}`. -/
noncomputable def singFredholmCrest (b : ℝ) (M : ℕ) (mIdx mnIdx : Fin (M + 1))
    (ν : Fin (M - 1) → ℝ) (k₂ : ℝ → ℝ → ℝ) (H : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ := Matrix.of fun k r ↦
  -(Real.pi / (b * (M : ℝ))) * ν k * H k r +
    (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) *
      diffMatrix b M mIdx ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.isLt)⟩ -
    (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mnIdx.1)) *
      diffMatrix b M mnIdx ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.isLt)⟩

/-- Definitional unfolding of `singFredholmCrest`. -/
theorem singFredholmCrest_def (b : ℝ) (M : ℕ) (mIdx mnIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₂ : ℝ → ℝ → ℝ) (H : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) :
    singFredholmCrest b M mIdx mnIdx ν k₂ H = Matrix.of fun k r ↦
      -(Real.pi / (b * (M : ℝ))) * ν k * H k r +
      (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) *
        diffMatrix b M mIdx ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.isLt)⟩ -
      (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mnIdx.1)) *
        diffMatrix b M mnIdx ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.isLt)⟩ := by rfl

/-- Entry formula for `singFredholmCrest`. -/
@[simp, grind =]
theorem singFredholmCrest_apply (b : ℝ) (M : ℕ) (mIdx mnIdx : Fin (M + 1)) (ν : Fin (M - 1) → ℝ)
    (k₂ : ℝ → ℝ → ℝ) (H : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (k r : Fin (M - 1)) :
    singFredholmCrest b M mIdx mnIdx ν k₂ H k r = -(Real.pi / (b * (M : ℝ))) * ν k * H k r +
      (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) *
        diffMatrix b M mIdx ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.isLt)⟩ -
      (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mnIdx.1)) *
        diffMatrix b M mnIdx ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_of_lt_sub r.isLt)⟩ := by rfl

/-- Exact linear recovery of `singFredholmIntegralVec` on any even grid `M ≥ 2`. -/
theorem singFredholmIntegralVec_eq_linear {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 2 ≤ M)
    (heven : Even M) {m n : ℕ} (hmn : m + n ≤ M) (ν : Fin (M - 1) → ℝ) (k₁ k₂ : ℝ → ℝ → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    let mIdx : Fin (M + 1) := ⟨m, by omega⟩; let mnIdx : Fin (M + 1) := ⟨m + n, by omega⟩
    let Ve := ansatzExtVec b M aNeg1 a₀ B; let H := singFredholmHMat b M m n c
    singFredholmIntegralVec b M m n ν k₁ k₂ c aNeg1 a₀ B =
      Ve 0 • singFredholmC0 b M mIdx mnIdx ν k₂ H + Ve mIdx • singFredholmCm b M mIdx ν k₁ +
        Ve mnIdx • singFredholmCmn b M mnIdx ν k₁ +
        Ve (Fin.last M) • singFredholmCM b M mIdx mnIdx ν k₂ H +
        (singFredholmCrest b M mIdx mnIdx ν k₂ H).mulVec (interiorVec Ve) := by
  intro mIdx mnIdx Ve H; have hM1 : 1 ≤ M := by omega
  let w := ((2 * aNeg1 * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) • onesVec M +
    ((2 * a₀ * Real.pi ^ 2) / (b * (M : ℝ) ^ 2)) • modeIdxVec M -
    ((2 * Real.pi ^ 2) / ((M : ℝ) * b ^ 2)) • interiorVec Ve
  have hB : B = (Matrix.diagonal (modeSqVec M) * sineMatrix M).mulVec w := by
    simpa only [w, Ve, recoverModeB_def] using (recoverModeB_ansatzV hb hM1 aNeg1 a₀ B).symm
  ext k; rw [singFredholmIntegralVec_eq_modeSum hb hM1 hmn ν k₁ k₂ c aNeg1 a₀ B k]
  have hsum_H : (∑ j : Fin (M - 1), ∑ l : Fin (M - 1),
      singEtaMat M c k j * singFredholmWeightMat b M m n j l * B l) = H.mulVec w k := by
    have hmul : H.mulVec w = (singEtaMat M c * singFredholmWeightMat b M m n).mulVec B := by
      dsimp only [H]; rw [singFredholmHMat_def, hB, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hCrest : (singFredholmCrest b M mIdx mnIdx ν k₂ H).mulVec (interiorVec Ve) k =
      -(Real.pi / (b * (M : ℝ))) * ν k * H.mulVec (interiorVec Ve) k +
        (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mIdx.1)) *
          (∑ r : Fin (M - 1), diffMatrix b M mIdx ⟨r.1 + 1, by omega⟩ * interiorVec Ve r) -
        (ν k * k₂ (collocNode b M (k.1 + 1)) (collocNode b M mnIdx.1)) *
          (∑ r : Fin (M - 1), diffMatrix b M mnIdx ⟨r.1 + 1, by omega⟩ * interiorVec Ve r) := by
    rw [Matrix.mulVec, dotProduct]
    simp_rw [singFredholmCrest_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; rfl
  rw [hsum_H, sing_lin_rhs hb hM1 H aNeg1 a₀ B k,
    sing_diffMatrix_mulVec_split hb hM heven mIdx aNeg1 a₀ B,
    sing_diffMatrix_mulVec_split hb hM heven mnIdx aNeg1 a₀ B]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hCrest, singFredholmC0_apply,
    singFredholmCm_apply, singFredholmCmn_apply, singFredholmCM_apply]; ring

/-- Algorithm `Alg:FIDE` equivalence (Steps 1–3 with column updates at both `mIdx` and `mnIdx`)
for the repaired Fredholm singular discretization over `[x_m, x_{m+n}]`. -/
theorem singFredholmFideSystem_iff_colloc_and_bc {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 2 ≤ M)
    (heven : Even M) {m n : ℕ} (hmn : m + n ≤ M) (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ)
    (P Q R ν : Fin (M - 1) → ℝ) (k₁ k₂ : ℝ → ℝ → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    let mIdx : Fin (M + 1) := ⟨m, by omega⟩; let mnIdx : Fin (M + 1) := ⟨m + n, by omega⟩
    let Ve := ansatzExtVec b M aNeg1 a₀ B; let Ue := ansatzDerivExtVec b M a₀ B
    let H := singFredholmHMat b M m n c
    (ansatzSecondDerivVec b M B =
        (R + hadamardVec Q (interiorVec Ve) + hadamardVec P (interiorVec Ue)) +
          singFredholmIntegralVec b M m n ν k₁ k₂ c aNeg1 a₀ B ∧
      D.mulVec ![Ve mIdx, Ue mIdx, Ve mnIdx, Ue mnIdx] = ![α, β]) ↔
      (fideSystemMatrix b M mIdx mnIdx D P Q
        (singFredholmC0 b M mIdx mnIdx ν k₂ H) (singFredholmCM b M mIdx mnIdx ν k₂ H)
        (singFredholmCm b M mIdx ν k₁) (singFredholmCmn b M mnIdx ν k₁)
        (singFredholmCrest b M mIdx mnIdx ν k₂ H)).mulVec Ve = fideRhsVec M α β R := by
  intro mIdx mnIdx Ve Ue H
  have hlin : singFredholmIntegralVec b M m n ν k₁ k₂ c aNeg1 a₀ B =
      fideLinearIntegral mIdx mnIdx (singFredholmC0 b M mIdx mnIdx ν k₂ H)
        (singFredholmCM b M mIdx mnIdx ν k₂ H) (singFredholmCm b M mIdx ν k₁)
        (singFredholmCmn b M mnIdx ν k₁) (singFredholmCrest b M mIdx mnIdx ν k₂ H) Ve := by
    rw [singFredholmIntegralVec_eq_linear hb hM heven hmn ν k₁ k₂ c aNeg1 a₀ B,
      fideLinearIntegral_def]; ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hlin]
  exact fideSystem_iff_colloc_and_bc hb hM heven mIdx mnIdx D α β P Q R
    (singFredholmC0 b M mIdx mnIdx ν k₂ H) (singFredholmCM b M mIdx mnIdx ν k₂ H)
    (singFredholmCm b M mIdx ν k₁) (singFredholmCmn b M mnIdx ν k₁)
    (singFredholmCrest b M mIdx mnIdx ν k₂ H) aNeg1 a₀ B

/-- Mode-recovery equivalence for the repaired Fredholm singular discretization: an extended grid
vector `Ve` solves the singular `Alg:FIDE` linear system if and only if its canonically recovered
integrated trigonometric ansatz satisfies the singular Fredholm collocation equation and boundary
conditions. -/
theorem singFredholmFideSystem_iff_recovered_ansatz {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 2 ≤ M)
    (heven : Even M) {m n : ℕ} (hmn : m + n ≤ M) (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ)
    (P Q R ν : Fin (M - 1) → ℝ) (k₁ k₂ : ℝ → ℝ → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ) (Ve : Fin (M + 1) → ℝ) :
    let mIdx : Fin (M + 1) := ⟨m, by omega⟩; let mnIdx : Fin (M + 1) := ⟨m + n, by omega⟩
    let a₀ := recoverA0 b (Ve 0) (Ve (Fin.last M))
    let B := recoverModeB b M (Ve 0) a₀ (interiorVec Ve)
    let Ue := ansatzDerivExtVec b M a₀ B; let H := singFredholmHMat b M m n c
    (fideSystemMatrix b M mIdx mnIdx D P Q
        (singFredholmC0 b M mIdx mnIdx ν k₂ H) (singFredholmCM b M mIdx mnIdx ν k₂ H)
        (singFredholmCm b M mIdx ν k₁) (singFredholmCmn b M mnIdx ν k₁)
        (singFredholmCrest b M mIdx mnIdx ν k₂ H)).mulVec Ve = fideRhsVec M α β R ↔
      (ansatzSecondDerivVec b M B =
          (R + hadamardVec Q (interiorVec Ve) + hadamardVec P (interiorVec Ue)) +
            singFredholmIntegralVec b M m n ν k₁ k₂ c (Ve 0) a₀ B ∧
        D.mulVec ![Ve mIdx, Ue mIdx, Ve mnIdx, Ue mnIdx] = ![α, β]) := by
  intro mIdx mnIdx a₀ B Ue H
  have hrec := ansatzExtVec_recoverModeB hb (by omega : 1 ≤ M) Ve
  have hiff := singFredholmFideSystem_iff_colloc_and_bc hb hM heven hmn D α β P Q R ν k₁ k₂ c
    (Ve 0) a₀ B
  dsimp only at hiff; rw [hrec] at hiff; exact hiff.symm

/-- Unique existence of the repaired Fredholm singular discrete FIDE trigonometric ansatz whenever
the `(M + 1) × (M + 1)` system matrix `Φ` is nonsingular (`IsUnit Φ.det`). -/
theorem singFredholmFideSystem_existsUnique_of_isUnit_det {b : ℝ} (hb : b ≠ 0) {M : ℕ}
    (hM : 2 ≤ M) (heven : Even M) {m n : ℕ} (hmn : m + n ≤ M) (D : Matrix (Fin 2) (Fin 4) ℝ)
    (α β : ℝ) (P Q R ν : Fin (M - 1) → ℝ) (k₁ k₂ : ℝ → ℝ → ℝ)
    (c : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ)
    (hdet : IsUnit (fideSystemMatrix b M ⟨m, by omega⟩ ⟨m + n, by omega⟩ D P Q
      (singFredholmC0 b M ⟨m, by omega⟩ ⟨m + n, by omega⟩ ν k₂ (singFredholmHMat b M m n c))
      (singFredholmCM b M ⟨m, by omega⟩ ⟨m + n, by omega⟩ ν k₂ (singFredholmHMat b M m n c))
      (singFredholmCm b M ⟨m, by omega⟩ ν k₁) (singFredholmCmn b M ⟨m + n, by omega⟩ ν k₁)
      (singFredholmCrest b M ⟨m, by omega⟩ ⟨m + n, by omega⟩ ν k₂
        (singFredholmHMat b M m n c))).det) :
    ∃! p : ℝ × ℝ × (Fin (M - 1) → ℝ),
      let mIdx : Fin (M + 1) := ⟨m, by omega⟩; let mnIdx : Fin (M + 1) := ⟨m + n, by omega⟩
      let Ve := ansatzExtVec b M p.1 p.2.1 p.2.2; let Ue := ansatzDerivExtVec b M p.2.1 p.2.2
      ansatzSecondDerivVec b M p.2.2 =
          (R + hadamardVec Q (interiorVec Ve) + hadamardVec P (interiorVec Ue)) +
            singFredholmIntegralVec b M m n ν k₁ k₂ c p.1 p.2.1 p.2.2 ∧
        D.mulVec ![Ve mIdx, Ue mIdx, Ve mnIdx, Ue mnIdx] = ![α, β] := by
  let mIdx : Fin (M + 1) := ⟨m, by omega⟩; let mnIdx : Fin (M + 1) := ⟨m + n, by omega⟩
  let H := singFredholmHMat b M m n c
  have hlin : ∀ aNeg1 a₀ B, singFredholmIntegralVec b M m n ν k₁ k₂ c aNeg1 a₀ B =
      fideLinearIntegral mIdx mnIdx (singFredholmC0 b M mIdx mnIdx ν k₂ H)
        (singFredholmCM b M mIdx mnIdx ν k₂ H) (singFredholmCm b M mIdx ν k₁)
        (singFredholmCmn b M mnIdx ν k₁) (singFredholmCrest b M mIdx mnIdx ν k₂ H)
        (ansatzExtVec b M aNeg1 a₀ B) := fun aNeg1 a₀ B ↦ by
    rw [singFredholmIntegralVec_eq_linear hb hM heven hmn ν k₁ k₂ c aNeg1 a₀ B,
      fideLinearIntegral_def]; ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simpa only [hlin] using existsUnique_ansatz_of_isUnit_det hb hM heven mIdx mnIdx D α β P Q R
    (singFredholmC0 b M mIdx mnIdx ν k₂ H) (singFredholmCM b M mIdx mnIdx ν k₂ H)
    (singFredholmCm b M mIdx ν k₁) (singFredholmCmn b M mnIdx ν k₁)
    (singFredholmCrest b M mIdx mnIdx ν k₂ H) hdet

private lemma sing_witness_det_ne_zero :
    let D : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0]]
    let k₁ := powerKernelPrim1 (-1 / 2); let k₂ := powerKernelPrim2 (-1 / 2)
    let H := singFredholmHMat 4 4 1 2 0
    let mIdx : Fin 5 := ⟨1, by decide⟩; let mnIdx : Fin 5 := ⟨3, by decide⟩
    (fideSystemMatrix 4 4 mIdx mnIdx D 0 0
      (singFredholmC0 4 4 mIdx mnIdx (onesVec 4) k₂ H)
      (singFredholmCM 4 4 mIdx mnIdx (onesVec 4) k₂ H)
      (singFredholmCm 4 4 mIdx (onesVec 4) k₁) (singFredholmCmn 4 4 mnIdx (onesVec 4) k₁)
      (singFredholmCrest 4 4 mIdx mnIdx (onesVec 4) k₂ H)).det ≠ 0 := by
  intro D k₁ k₂ H mIdx mnIdx hdet0
  obtain ⟨Ve, hVe_ne, hΦVe⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet0
  have hrhs0 : fideRhsVec 4 0 0 0 = 0 := by
    ext i; rw [fideRhsVec_apply, Pi.zero_apply]; split_ifs <;> simp
  have hrec := (singFredholmFideSystem_iff_recovered_ansatz (b := 4) (by norm_num) (M := 4)
    (by omega) ⟨2, rfl⟩ (m := 1) (n := 2) (by omega) D 0 0 0 0 0 (onesVec 4) k₁ k₂ 0 Ve).mp
    (by rw [hΦVe, hrhs0])
  let aNeg1 := Ve 0; let a₀ := recoverA0 4 aNeg1 (Ve (Fin.last 4))
  let B := recoverModeB 4 4 aNeg1 a₀ (interiorVec Ve)
  have hVe_rec := ansatzExtVec_recoverModeB (b := 4) (by norm_num) (M := 4) (by omega) Ve
  change ansatzExtVec 4 4 aNeg1 a₀ B = Ve at hVe_rec
  have hcolloc : ansatzSecondDerivVec 4 4 B =
      singFredholmIntegralVec 4 4 1 2 (onesVec 4) k₁ k₂ 0 aNeg1 a₀ B := by
    have h0 : ∀ x : Fin 3 → ℝ, (0 : Fin 3 → ℝ) + hadamardVec 0 x = 0 := fun x ↦ by
      ext i; simp [hadamardVec_apply]
    have hc := hrec.1; rw [h0, h0, zero_add] at hc; exact hc
  have hn : ∀ r : ℕ, collocNode 4 4 r = r := fun r ↦ by rw [collocNode_apply]; ring
  have hv1_0 : ansatzV 4 4 aNeg1 a₀ B 1 = 0 := by
    have h0 : Ve mIdx = 0 := by
      simpa [D, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mIdx] using congr_fun hrec.2 0
    have h := congr_fun hVe_rec mIdx; rw [h0, ansatzExtVec_apply] at h; simpa [mIdx, hn] using h
  have hv3_0 : ansatzV 4 4 aNeg1 a₀ B 3 = 0 := by
    have h1 : Ve mnIdx = 0 := by
      simpa [D, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mnIdx] using congr_fun hrec.2 1
    have h := congr_fun hVe_rec mnIdx; rw [h1, ansatzExtVec_apply] at h; simpa [mnIdx, hn] using h
  let u₁ := ansatzU 4 4 a₀ B 1; let u₃ := ansatzU 4 4 a₀ B 3
  let G := singFredholmIntegralVec 4 4 1 2 (onesVec 4) k₁ k₂ 0 aNeg1 a₀ B
  have hG_eq : ∀ k : Fin 3, G k =
      k₂ ((k.1 + 1 : ℕ) : ℝ) 1 * u₁ - k₂ ((k.1 + 1 : ℕ) : ℝ) 3 * u₃ := fun k ↦ by
    dsimp only [G]; rw [singFredholmIntegralVec_apply, onesVec_apply, one_mul]
    simp only [hn, Nat.cast_one, show ((1 + 2 : ℕ) : ℝ) = 3 by norm_num, hv1_0, hv3_0]
    simp [u₁, u₃]; ring
  have h2r : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hk2 (x y : ℝ) : k₂ x y = |x - y| ^ ((3 : ℝ) / 2) / ((3 : ℝ) / 4) := by
    simp only [k₂, powerKernelPrim2_apply]; norm_num
  have hk2_0 : ∀ x, k₂ x x = 0 := fun x ↦ by
    simp [hk2, Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]
  have hk2_2 : k₂ 3 1 = 8 * Real.sqrt 2 / 3 ∧ k₂ 1 3 = 8 * Real.sqrt 2 / 3 := by
    simp only [hk2, show |(3 : ℝ) - 1| = 2 by norm_num, show |(1 : ℝ) - 3| = 2 by norm_num, h2r]
    constructor <;> ring
  have hk2_1 : k₂ 2 1 = 4 / 3 ∧ k₂ 2 3 = 4 / 3 := by
    simp only [hk2, show |(2 : ℝ) - 1| = 1 by norm_num, show |(2 : ℝ) - 3| = 1 by norm_num,
      Real.one_rpow]; norm_num
  have hG0 : G 0 = -(8 * Real.sqrt 2 / 3) * u₃ := by
    rw [hG_eq 0]; simp only [Fin.val_zero, zero_add, Nat.cast_one, hk2_0, hk2_2.2]; ring
  have hG1 : G 1 = (4 / 3) * (u₁ - u₃) := by
    rw [hG_eq 1]; simp only [Fin.val_one, Nat.reduceAdd, Nat.cast_ofNat, hk2_1.1, hk2_1.2]; ring
  have hG2 : G 2 = (8 * Real.sqrt 2 / 3) * u₁ := by
    rw [hG_eq 2]; simp only [Fin.val_two, Nat.reduceAdd, Nat.cast_ofNat, hk2_0, hk2_2.1]; ring
  have h2B : (2 : ℝ) • B = (sineMatrix 4).mulVec G := by
    dsimp only [G]; rw [← hcolloc,
      ansatzSecondDerivVec_eq_sineMatrix_mulVec (by norm_num) (by omega),
      Matrix.mulVec_mulVec, sineMatrix_mul_self (by omega : 1 ≤ 4), Matrix.smul_mulVec,
      Matrix.one_mulVec]; norm_num
  have hs2 : Real.sin (2 * Real.pi / 4) = 1 := by
    rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hs3 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hs4 : Real.sin (4 * Real.pi / 4) = 0 := by
    rw [show 4 * Real.pi / 4 = Real.pi by ring, Real.sin_pi]
  have hs6 : Real.sin (6 * Real.pi / 4) = -1 := by
    rw [show 6 * Real.pi / 4 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hs9 : Real.sin (9 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 9 * Real.pi / 4 = Real.pi / 4 + 2 * Real.pi by ring, Real.sin_add_two_pi]; simp
  have hc2 : Real.cos (2 * Real.pi / 4) = 0 := by
    rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hc3 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hc6 : Real.cos (6 * Real.pi / 4) = 0 := by
    rw [show 6 * Real.pi / 4 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi]; simp
  have hc9 : Real.cos (9 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 9 * Real.pi / 4 = Real.pi / 4 + 2 * Real.pi by ring, Real.cos_add_two_pi]; simp
  have hS : ∀ i j : Fin 3, sineMatrix 4 i j =
      Real.sin ((((i.1 + 1) * (j.1 + 1) : ℕ) : ℝ) * Real.pi / 4) := fun i j ↦ by
    rw [sineMatrix_apply]; congr 1; push_cast; ring
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hB0 : B 0 = 2 * (u₁ - u₃) := by
    have h := congr_fun h2B 0
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hG0, hG1, hG2,
      hS, hS, hS] at h; norm_num [Real.sin_pi_div_four, hs2, hs3] at h
    linear_combination (1 / 2) * h + (2 / 3) * (u₁ - u₃) * hsq2
  have hB1 : B 1 = -(4 * Real.sqrt 2 / 3) * (u₁ + u₃) := by
    have h := congr_fun h2B 1
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hG0, hG1, hG2,
      hS, hS, hS] at h; norm_num [hs2, hs4, hs6] at h; linarith only [h]
  have hB2 : B 2 = (2 / 3) * (u₁ - u₃) := by
    have h := congr_fun h2B 2
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hG0, hG1, hG2,
      hS, hS, hS] at h; norm_num [hs3, hs6, hs9] at h
    linear_combination (1 / 2) * h + (2 / 3) * (u₁ - u₃) * hsq2
  have ha0_eq : a₀ = -(4 / Real.pi ^ 2) * B 1 := by
    have hv := congr_arg₂ (· - ·) hv3_0 hv1_0
    rw [sub_self, ansatzV_apply, ansatzV_apply, Fin.sum_univ_three, Fin.sum_univ_three] at hv
    norm_num [show ∀ a : ℝ, a * Real.pi * 1 / 4 = a * Real.pi / 4 by intro; ring,
      show ∀ a : ℝ, a * Real.pi * 3 / 4 = 3 * a * Real.pi / 4 by intro; ring,
      Real.sin_pi_div_four, hs2, hs3, hs6, hs9] at hv
    rw [show Real.pi * 3 / 4 = 3 * Real.pi / 4 by ring, hs3] at hv; linear_combination (1 / 2) * hv
  have hu1 : u₁ =
      a₀ - (4 / Real.pi) * (B 0 * (Real.sqrt 2 / 2) - (B 2 / 3) * (Real.sqrt 2 / 2)) := by
    dsimp only [u₁]; rw [ansatzU_apply, Fin.sum_univ_three]
    norm_num [show ∀ a : ℝ, a * Real.pi * 1 / 4 = a * Real.pi / 4 by intro; ring,
      Real.cos_pi_div_four, hc2, hc3]; ring
  have hu3 : u₃ = a₀ - (4 / Real.pi) *
      (-(B 0 * (Real.sqrt 2 / 2)) + (B 2 / 3) * (Real.sqrt 2 / 2)) := by
    dsimp only [u₃]; rw [ansatzU_apply, Fin.sum_univ_three]
    norm_num [show ∀ a : ℝ, a * Real.pi * 3 / 4 = 3 * a * Real.pi / 4 by intro; ring,
      hc3, hc6, hc9]; rw [show Real.pi * 3 / 4 = 3 * Real.pi / 4 by ring, hc3]; ring
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hu1_0 : u₁ = 0 ∧ u₃ = 0 := by
    have hsum : (u₁ + u₃) * (3 * Real.pi ^ 2 - 32 * Real.sqrt 2) = 0 := by
      have h1 : u₁ + u₃ = 2 * a₀ := by linarith only [hu1, hu3]
      rw [ha0_eq, hB1] at h1
      have h2 := congr_arg (· * (3 * Real.pi ^ 2)) h1; field_simp at h2; linarith only [h2]
    have hfac : 3 * Real.pi ^ 2 - 32 * Real.sqrt 2 < 0 := by
      have h3 : (1.4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      nlinarith only [Real.pi_lt_d2, Real.pi_pos, h3]
    have hs0 := (mul_eq_zero.mp hsum).resolve_right (ne_of_lt hfac)
    have hdiff : (u₁ - u₃) * (9 * Real.pi + 64 * Real.sqrt 2) = 0 := by
      have h1 : u₁ - u₃ = -(4 * Real.sqrt 2 / Real.pi) * (B 0 - B 2 / 3) := by
        linear_combination hu1 - hu3
      rw [hB0, hB2] at h1
      have h2 := congr_arg (· * (9 * Real.pi)) h1; field_simp at h2; linarith only [h2]
    have hd0 := (mul_eq_zero.mp hdiff).resolve_right (ne_of_gt (by positivity))
    exact ⟨by linarith only [hs0, hd0], by linarith only [hs0, hd0]⟩
  have hB_0 : B = 0 := by ext i; fin_cases i <;> simp [hB0, hB1, hB2, hu1_0.1, hu1_0.2]
  have ha0_0 : a₀ = 0 := by simp [ha0_eq, hB1, hu1_0.1, hu1_0.2]
  have haNeg1_0 : aNeg1 = 0 := by simpa [ha0_0, hB_0, ansatzV_apply] using hv1_0
  have h0_ext : ansatzExtVec 4 4 0 0 0 = 0 := by ext i; simp [ansatzExtVec_apply]
  rw [haNeg1_0, ha0_0, hB_0, h0_ext] at hVe_rec; exact hVe_ne hVe_rec.symm

/-- Concrete Section-4-aligned nonsingularity witness on `M = 4, b = 4, m = 1, n = 2`
(`[s, e] = [1, 3]`) with Dirichlet boundary matrix `D`, `P = Q = 0`, `ν = onesVec 4`,
`k₁ = powerKernelPrim1 (-1 / 2)`, `k₂ = powerKernelPrim2 (-1 / 2)`, and `c = 0`. -/
theorem singFredholmFideSystem_nonsingular_witness :
    let D : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0]]
    let k₁ := powerKernelPrim1 (-1 / 2); let k₂ := powerKernelPrim2 (-1 / 2)
    let H := singFredholmHMat 4 4 1 2 0
    let mIdx : Fin 5 := ⟨1, by decide⟩; let mnIdx : Fin 5 := ⟨3, by decide⟩
    let Φ := fideSystemMatrix 4 4 mIdx mnIdx D 0 0
      (singFredholmC0 4 4 mIdx mnIdx (onesVec 4) k₂ H)
      (singFredholmCM 4 4 mIdx mnIdx (onesVec 4) k₂ H)
      (singFredholmCm 4 4 mIdx (onesVec 4) k₁) (singFredholmCmn 4 4 mnIdx (onesVec 4) k₁)
      (singFredholmCrest 4 4 mIdx mnIdx (onesVec 4) k₂ H)
    IsUnit Φ.det ∧ ∀ (α β : ℝ) (R : Fin 3 → ℝ), ∃! p : ℝ × ℝ × (Fin 3 → ℝ),
      let Ve := ansatzExtVec 4 4 p.1 p.2.1 p.2.2; let Ue := ansatzDerivExtVec 4 4 p.2.1 p.2.2
      ansatzSecondDerivVec 4 4 p.2.2 =
          R + singFredholmIntegralVec 4 4 1 2 (onesVec 4) k₁ k₂ 0 p.1 p.2.1 p.2.2 ∧
        D.mulVec ![Ve mIdx, Ue mIdx, Ve mnIdx, Ue mnIdx] = ![α, β] := by
  intro D k₁ k₂ H mIdx mnIdx Φ
  have hdet : IsUnit Φ.det := isUnit_iff_ne_zero.mpr sing_witness_det_ne_zero
  refine ⟨hdet, fun α β R ↦ ?_⟩
  have h0 : ∀ Ve Ue : Fin 5 → ℝ,
      R + hadamardVec 0 (interiorVec Ve) + hadamardVec 0 (interiorVec Ue) = R := fun Ve Ue ↦ by
    ext i; simp [hadamardVec_apply]
  simpa only [h0] using singFredholmFideSystem_existsUnique_of_isUnit_det (b := 4) (by norm_num)
    (M := 4) (by omega) ⟨2, rfl⟩ (m := 1) (n := 2) (by omega) D α β 0 0 R (onesVec 4) k₁ k₂ 0 hdet

end Papers.arxiv_2508_09413
