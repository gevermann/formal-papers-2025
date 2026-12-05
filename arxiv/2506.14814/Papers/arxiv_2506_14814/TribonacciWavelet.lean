module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankita Yadav, Amit K. Verma,
   "Semi-orthogonal Tribonacci Wavelets and Numerical Solutions of Nonlinear Singular BVPs
   Arising in a Chemical Reaction", arXiv:2506.14814, https://arxiv.org/abs/2506.14814. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2506_14814.Preliminaries

import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semi-Orthogonal Tribonacci Wavelets and Function Approximation

This module formalizes in Lean with standard axioms the semi-orthogonal Tribonacci wavelet (SOTW)
family on `[0, 1)`, its normalization constants, subinterval orthogonality and intra-subinterval
inner-product structure, the explicit basis at resolution `k = 3` and polynomial truncation `M = 3`,
the Gram matrix and normal-equation projection formula `B = G D⁻¹` for `L²[0, 1]` function
approximation, and the concrete test functions approximated in the source text.

For each polynomial order `m : ℕ`, we define the squared `L²[0, 1]` normalization constant
`z_m = ∫ t in 0..1, (T_m(t))²`, prove strict positivity for all `m`, compute the exact rational
values `z_0 = 1`, `z_1 = 1 / 3`, `z_2 = 1 / 5`, and `z_3 = 839 / 315`, and verify unit `L²[0, 1]`
norm of the normalized Tribonacci polynomials `T̂_m(t) = z_m^{-1/2} T_m(t)`. We then define the
dyadic semi-orthogonal Tribonacci wavelets `sotwWavelet k n m`, establish measurability, uniform
boundedness, `L²[0, 1]` membership, pairwise orthogonality across distinct dyadic subintervals
`n₁ ≠ n₂`, unit `L²[0, 1]` norm for `1 ≤ n ≤ 2 ^ (k - 1)`, and non-orthogonality within a common
subinterval (`⟨W_{n, 0}, W_{n, 1}⟩ = √3 / 2`).

On the flattened `2 ^ (k - 1) * M` basis `sotwBasisVec k M`, we assemble the Gram matrix
`sotwGramMatrix k M`, prove symmetry and strict positive definiteness for every `k ≥ 1` and `M : ℕ`,
deduce invertibility of `D` and `det D`, formalize the expansion `B = G D⁻¹`, and prove residual
orthogonality, the Pythagorean identity, unique `L²[0, 1]` best approximation over the SOTW span,
and comparison against arbitrary dyadic step approximations. Finally, we formalize the test
functions `sincTestFun` (`sin t / t` extended by `1` at `0`) and `entropyTestFun` (`t log t`),
proving continuity on `[0, 1]`, `L²[0, 1]` integrability, and optimal SOTW projection bounds.

## Main declarations

* `Papers.arxiv_2506_14814.tribonacciNormSq`, `Papers.arxiv_2506_14814.tribonacciNormSq_pos`,
  `Papers.arxiv_2506_14814.normTribonacciPoly`,
  `Papers.arxiv_2506_14814.integral_normTribonacciPoly_sq`: normalization constants `z_m` and
  unit-norm rescaled Tribonacci polynomials `T̂_m`.
* `Papers.arxiv_2506_14814.sotwWavelet`,
  `Papers.arxiv_2506_14814.integral_sotwWavelet_mul_of_ne`,
  `Papers.arxiv_2506_14814.integral_sotwWavelet_mul_self_subinterval`,
  `Papers.arxiv_2506_14814.integral_sotwWavelet_sq`,
  `Papers.arxiv_2506_14814.integral_sotwWavelet_zero_mul_one`: semi-orthogonal Tribonacci
  wavelets, inter-subinterval orthogonality, unit `L²[0, 1]` norm, and intra-subinterval inner
  products.
* `Papers.arxiv_2506_14814.sotwWavelet_three_zero`,
  `Papers.arxiv_2506_14814.sotwWavelet_three_one`,
  `Papers.arxiv_2506_14814.sotwWavelet_three_two`,
  `Papers.arxiv_2506_14814.sotwWavelet_three_one_one_ne_const`,
  `Papers.arxiv_2506_14814.sotwWavelet_three_three_two_ne_misprint`: closed-form basis at
  `k = 3, M = 3` and point-evaluation witnesses for the two display misprints in `\label{P3_E11}`.
* `Papers.arxiv_2506_14814.sotwBasisVec`, `Papers.arxiv_2506_14814.sotwGramMatrix`,
  `Papers.arxiv_2506_14814.sotwGramMatrix_posDef`, `Papers.arxiv_2506_14814.sotwCoeffVec`,
  `Papers.arxiv_2506_14814.sotwApprox`: flattened SOTW basis vector, positive-definite Gram
  matrix `D`, normal-equation coefficient vector `B = G D⁻¹`, and SOTW truncated expansion.
* `Papers.arxiv_2506_14814.integral_sub_sotwApprox_mul_sotwBasisVec`,
  `Papers.arxiv_2506_14814.integral_sub_sotwApprox_sq_add`,
  `Papers.arxiv_2506_14814.integral_sub_sotwApprox_sq_le`,
  `Papers.arxiv_2506_14814.integral_sub_sum_sotwBasisVec_sq_eq_iff`,
  `Papers.arxiv_2506_14814.integral_sub_sotwApprox_sq_le_step`: `L²[0, 1]` residual
  orthogonality, Pythagorean theorem, unique best approximation, and dyadic step-function bound.
* `Papers.arxiv_2506_14814.sincTestFun`, `Papers.arxiv_2506_14814.entropyTestFun`,
  `Papers.arxiv_2506_14814.continuousOn_sincTestFun`,
  `Papers.arxiv_2506_14814.continuousOn_entropyTestFun`: continuous `L²[0, 1]` benchmark
  functions and their optimal SOTW approximations.

## Source correspondence

* Ankita Yadav and Amit K. Verma, *Semi-orthogonal Tribonacci Wavelets and Numerical Solutions of
  Nonlinear Singular BVPs Arising in a Chemical Reaction*, `arXiv:2506.14814v1`
  (`NonOWCM_AY_2025.tex`):
  - Section 3: wavelet definition `\label{eq2_P3}`, normalized Tribonacci polynomial
    `\label{P3_E8}`, normalization integral `\label{P3_E9}`, and explicit `k = 3, M = 3` basis
    display `\label{P3_E11}`.
  - Subsection 3.1: SOTW series truncations `\label{eq4_P3}`, flattened coefficient/basis
    vectors `\label{eq5_P3}`, Gram matrix `D` and
    projection formula `B = G D⁻¹`, test function `sin t / t`, and test function
    `t log t`.

## Formalization Notes

In `arXiv:2506.14814v1`, the unnumbered display `\label{P3_E11}` listing the twelve basis functions
for `k = 3, M = 3` contains two typographical misprints relative to the defining formula
`\label{eq2_P3}`:

* `\mathcal{W}_{1, 1}(t)` on `[0, 1/4)` is printed as the constant `8\sqrt{3}`, omitting the factor
  `t`; by `\label{eq2_P3}` with `T_1(t) = t` and `z_1 = 1/3`, the exact value on `[0, 1/4)` is
  `2 \cdot \sqrt{3} \cdot (4t) = 8\sqrt{3}\, t` (see `sotwWavelet_three_one_one` and
  `sotwWavelet_three_one_one_ne_const` at `t = 1/8`).
* `\mathcal{W}_{3, 2}(t)` on `[1/2, 3/4)` is printed with shift `(4t - 1)^2` instead of
  `(4t - 2)^2`; for `n = 3`, `2^{3-1} t - 3 + 1 = 4t - 2`, giving `2\sqrt{5}(4t - 2)^2` on
  `[1/2, 3/4)` (see `sotwWavelet_three_three_two` and `sotwWavelet_three_three_two_ne_misprint` at
  `t = 1/2`).
-/

public section

namespace Papers.arxiv_2506_14814

open scoped Matrix

/-! ### Normalization Constants and Normalized Tribonacci Polynomials -/

private theorem integral_pos_of_continuousOn_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hnonneg : ∀ t ∈ Set.Icc a b, 0 ≤ f t) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo a b) (hf₀ : 0 < f t₀) :
    0 < ∫ t in a..b, f t := by
  simpa only [intervalIntegral.integral_zero] using
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (lt_trans ht₀.1 ht₀.2) continuousOn_const hcont
      (fun t ht ↦ hnonneg t (Set.Ioc_subset_Icc_self ht))
      ⟨t₀, Set.Ioo_subset_Icc_self ht₀, hf₀⟩

/-- Squared `L²[0, 1]` normalization constant `z_m = ∫ t in 0..1, (T_m(t)) ^ 2` of the `m`-th
Tribonacci polynomial. -/
noncomputable def tribonacciNormSq (m : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ((tribonacciPoly m).eval t) ^ 2

/-- Unfolding equation for `tribonacciNormSq`. -/
theorem tribonacciNormSq_def (m : ℕ) :
    tribonacciNormSq m = ∫ t in (0 : ℝ)..1, ((tribonacciPoly m).eval t) ^ 2 := by
  rfl

/-- Every Tribonacci normalization constant `tribonacciNormSq m` is strictly positive. -/
theorem tribonacciNormSq_pos (m : ℕ) : 0 < tribonacciNormSq m := by
  rw [tribonacciNormSq_def]
  have hcont : Continuous fun t : ℝ ↦ ((tribonacciPoly m).eval t) ^ 2 :=
    (tribonacciPoly m).continuous.pow 2
  have hpos_half : 0 < ((tribonacciPoly m).eval (1 / 2 : ℝ)) ^ 2 :=
    sq_pos_of_pos (tribonacciPoly_eval_pos m (by norm_num : (0 : ℝ) < 1 / 2))
  exact integral_pos_of_continuousOn_Icc hcont.continuousOn
    (fun t _ ↦ sq_nonneg _) ⟨by norm_num, by norm_num⟩ hpos_half

/-- Every Tribonacci normalization constant `tribonacciNormSq m` is nonzero. -/
theorem tribonacciNormSq_ne_zero (m : ℕ) : tribonacciNormSq m ≠ 0 :=
  ne_of_gt (tribonacciNormSq_pos m)

/-- Exact normalization constant `z_0 = 1`. -/
@[simp]
theorem tribonacciNormSq_zero : tribonacciNormSq 0 = 1 := by
  rw [tribonacciNormSq_def]
  simp

/-- Exact normalization constant `z_1 = 1 / 3`. -/
@[simp]
theorem tribonacciNormSq_one : tribonacciNormSq 1 = 1 / 3 := by
  rw [tribonacciNormSq_def]
  simp only [tribonacciPoly_eval_one_idx]
  rw [integral_pow]
  norm_num

/-- Exact normalization constant `z_2 = 1 / 5`. -/
@[simp]
theorem tribonacciNormSq_two : tribonacciNormSq 2 = 1 / 5 := by
  rw [tribonacciNormSq_def]
  have heq : (fun t : ℝ ↦ ((tribonacciPoly 2).eval t) ^ 2) = fun t : ℝ ↦ t ^ 4 := by
    ext t
    rw [tribonacciPoly_eval_two_idx]
    ring
  rw [heq, integral_pow]
  norm_num

/-- Exact normalization constant `z_3 = 839 / 315`. -/
@[simp]
theorem tribonacciNormSq_three : tribonacciNormSq 3 = 839 / 315 := by
  rw [tribonacciNormSq_def]
  have hantideriv : ∀ t : ℝ,
      HasDerivAt
        (fun x : ℝ ↦ x ^ 9 / 9 + 2 * x ^ 7 / 7 + 3 * x ^ 5 / 5 + 2 * x ^ 3 / 3 + x)
        (((tribonacciPoly 3).eval t) ^ 2) t := fun t ↦ by
    have heval : ((tribonacciPoly 3).eval t) ^ 2 =
        t ^ 8 + 2 * t ^ 6 + 3 * t ^ 4 + 2 * t ^ 2 + 1 := by
      rw [tribonacciPoly_three]
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      ring
    rw [heval]
    have h9 : HasDerivAt (fun x : ℝ ↦ x ^ 9 / 9) (t ^ 8) t := by
      simpa using (hasDerivAt_pow 9 t).div_const (9 : ℝ)
    have h7 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 7 / 7) (2 * t ^ 6) t := by
      convert ((hasDerivAt_pow 7 t).const_mul (2 : ℝ)).div_const (7 : ℝ) using 1
      ring
    have h5 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 5 / 5) (3 * t ^ 4) t := by
      convert ((hasDerivAt_pow 5 t).const_mul (3 : ℝ)).div_const (5 : ℝ) using 1
      ring
    have h3 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3 / 3) (2 * t ^ 2) t := by
      convert ((hasDerivAt_pow 3 t).const_mul (2 : ℝ)).div_const (3 : ℝ) using 1
      ring
    exact (((h9.add h7).add h5).add h3).add (hasDerivAt_id t)
  have hint : IntervalIntegrable (fun t : ℝ ↦ ((tribonacciPoly 3).eval t) ^ 2)
      MeasureTheory.volume 0 1 :=
    ((tribonacciPoly 3).continuous.pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hantideriv t) hint]
  norm_num

/-- Normalized `m`-th Tribonacci polynomial `(1 / √z_m) * T_m(t)` with unit `L²[0, 1]` norm. -/
noncomputable def normTribonacciPoly (m : ℕ) (t : ℝ) : ℝ :=
  (1 / Real.sqrt (tribonacciNormSq m)) * (tribonacciPoly m).eval t

/-- Unfolding equation for `normTribonacciPoly`. -/
theorem normTribonacciPoly_def (m : ℕ) (t : ℝ) :
    normTribonacciPoly m t =
      (1 / Real.sqrt (tribonacciNormSq m)) * (tribonacciPoly m).eval t := by
  rfl

/-- Closed form `T̂_0(t) = 1`. -/
@[simp, grind =]
theorem normTribonacciPoly_zero (t : ℝ) : normTribonacciPoly 0 t = 1 := by
  rw [normTribonacciPoly_def, tribonacciNormSq_zero, tribonacciPoly_eval_zero_idx]
  norm_num

/-- Closed form `T̂_1(t) = √3 * t`. -/
@[simp, grind =]
theorem normTribonacciPoly_one (t : ℝ) : normTribonacciPoly 1 t = Real.sqrt 3 * t := by
  rw [normTribonacciPoly_def, tribonacciNormSq_one, tribonacciPoly_eval_one_idx, Real.sqrt_div
    zero_le_one, Real.sqrt_one, one_div_one_div]

/-- Closed form `T̂_2(t) = √5 * t ^ 2`. -/
@[simp, grind =]
theorem normTribonacciPoly_two (t : ℝ) : normTribonacciPoly 2 t = Real.sqrt 5 * t ^ 2 := by
  rw [normTribonacciPoly_def, tribonacciNormSq_two, tribonacciPoly_eval_two_idx, Real.sqrt_div
    zero_le_one, Real.sqrt_one, one_div_one_div]

/-- Continuity of `normTribonacciPoly m` on `ℝ`. -/
theorem continuous_normTribonacciPoly (m : ℕ) : Continuous (normTribonacciPoly m) :=
  continuous_const.mul (tribonacciPoly m).continuous

/-- Every normalized Tribonacci polynomial `normTribonacciPoly m` has unit squared `L²[0, 1]`
norm. -/
theorem integral_normTribonacciPoly_sq (m : ℕ) :
    (∫ t in (0 : ℝ)..1, (normTribonacciPoly m t) ^ 2) = 1 := by
  have hpos : 0 < tribonacciNormSq m := tribonacciNormSq_pos m
  have hsq : ∀ t : ℝ, (normTribonacciPoly m t) ^ 2 =
      (1 / tribonacciNormSq m) * ((tribonacciPoly m).eval t) ^ 2 := fun t ↦ by
    rw [normTribonacciPoly_def, mul_pow, div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos)]
  simp_rw [hsq]
  rw [intervalIntegral.integral_const_mul, ← tribonacciNormSq_def]
  exact one_div_mul_cancel (ne_of_gt hpos)

/-! ### Semi-Orthogonal Tribonacci Wavelets -/

/-- The semi-orthogonal Tribonacci wavelet `W_{n, m}(t)` at resolution level `k`, dyadic shift `n`,
and polynomial order `m`, supported on `[ (n - 1) / 2 ^ (k - 1), n / 2 ^ (k - 1) )`. -/
noncomputable def sotwWavelet (k n m : ℕ) (t : ℝ) : ℝ :=
  if ((n : ℝ) - 1) / (2 : ℝ) ^ (k - 1) ≤ t ∧ t < (n : ℝ) / (2 : ℝ) ^ (k - 1) then
    (2 : ℝ) ^ (((k : ℝ) - 1) / 2) * normTribonacciPoly m ((2 : ℝ) ^ (k - 1) * t - (n : ℝ) + 1)
  else 0

/-- Unfolding equation for `sotwWavelet`. -/
theorem sotwWavelet_def (k n m : ℕ) (t : ℝ) :
    sotwWavelet k n m t =
      if ((n : ℝ) - 1) / (2 : ℝ) ^ (k - 1) ≤ t ∧ t < (n : ℝ) / (2 : ℝ) ^ (k - 1) then
        (2 : ℝ) ^ (((k : ℝ) - 1) / 2) *
          normTribonacciPoly m ((2 : ℝ) ^ (k - 1) * t - (n : ℝ) + 1)
      else 0 := by
  rfl

/-- Evaluation of `sotwWavelet k n m t` on its active dyadic subinterval
`Set.Ico (((n : ℝ) - 1) / 2 ^ (k - 1)) ((n : ℝ) / 2 ^ (k - 1))`. -/
theorem sotwWavelet_of_mem_Ico {k n m : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ico (((n : ℝ) - 1) / (2 : ℝ) ^ (k - 1)) ((n : ℝ) / (2 : ℝ) ^ (k - 1))) :
    sotwWavelet k n m t =
      (2 : ℝ) ^ (((k : ℝ) - 1) / 2) *
        normTribonacciPoly m ((2 : ℝ) ^ (k - 1) * t - (n : ℝ) + 1) := by
  rw [sotwWavelet_def, ite_eq_left_iff]
  exact fun hnot ↦ absurd ht hnot

/-- Vanishing of `sotwWavelet k n m t` outside its active dyadic subinterval. -/
theorem sotwWavelet_of_notMem_Ico {k n m : ℕ} {t : ℝ}
    (ht : t ∉ Set.Ico (((n : ℝ) - 1) / (2 : ℝ) ^ (k - 1)) ((n : ℝ) / (2 : ℝ) ^ (k - 1))) :
    sotwWavelet k n m t = 0 := by
  rw [sotwWavelet_def, ite_eq_right_iff]
  exact fun hmem ↦ absurd hmem ht

private theorem sotwWavelet_eq_indicator (k n m : ℕ) :
    sotwWavelet k n m =
      Set.indicator (Set.Ico (((n : ℝ) - 1) / (2 : ℝ) ^ (k - 1)) ((n : ℝ) / (2 : ℝ) ^ (k - 1)))
        (fun t ↦ (2 : ℝ) ^ (((k : ℝ) - 1) / 2) *
          normTribonacciPoly m ((2 : ℝ) ^ (k - 1) * t - (n : ℝ) + 1)) := by
  ext t
  by_cases ht : t ∈ Set.Ico (((n : ℝ) - 1) / (2 : ℝ) ^ (k - 1)) ((n : ℝ) / (2 : ℝ) ^ (k - 1))
  · rw [sotwWavelet_of_mem_Ico ht, Set.indicator_of_mem ht]
  · rw [sotwWavelet_of_notMem_Ico ht, Set.indicator_of_notMem ht]

/-- At polynomial order `m = 0`, `sotwWavelet k n 0` is the scaled characteristic step function of
`[ (n - 1) / 2 ^ (k - 1), n / 2 ^ (k - 1) )` with amplitude `2 ^ ((k - 1) / 2)`. -/
theorem sotwWavelet_zero_order (k n : ℕ) (t : ℝ) :
    sotwWavelet k n 0 t =
      if ((n : ℝ) - 1) / (2 : ℝ) ^ (k - 1) ≤ t ∧ t < (n : ℝ) / (2 : ℝ) ^ (k - 1) then
        (2 : ℝ) ^ (((k : ℝ) - 1) / 2)
      else 0 := by
  rw [sotwWavelet_def, normTribonacciPoly_zero, mul_one]

/-- Every wavelet `sotwWavelet k n m` with shift index `n > 2 ^ (k - 1)` vanishes identically for
all `t < 1` (since its support `[ (n - 1) / 2 ^ (k - 1), n / 2 ^ (k - 1) )` lies in `[1, ∞)`). -/
theorem sotwWavelet_eq_zero_of_gt_pow {k n m : ℕ} {t : ℝ} (ht : t < 1) (hn : 2 ^ (k - 1) < n) :
    sotwWavelet k n m t = 0 := by
  apply sotwWavelet_of_notMem_Ico
  intro hmem
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  have hn_le : (2 : ℝ) ^ (k - 1) + 1 ≤ (n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hn
  have hge_one : 1 ≤ ((n : ℝ) - 1) / (2 : ℝ) ^ (k - 1) := by
    rw [one_le_div hpow_pos]
    linarith
  linarith [hmem.1]

/-- Borel measurability of `sotwWavelet k n m`. -/
theorem measurable_sotwWavelet (k n m : ℕ) : Measurable (sotwWavelet k n m) := by
  rw [sotwWavelet_eq_indicator]
  have hcont : Continuous (fun t : ℝ ↦ (2 : ℝ) ^ (((k : ℝ) - 1) / 2) *
      normTribonacciPoly m ((2 : ℝ) ^ (k - 1) * t - (n : ℝ) + 1)) :=
    continuous_const.mul ((continuous_normTribonacciPoly m).comp
      (((continuous_const.mul continuous_id).sub continuous_const).add continuous_const))
  exact hcont.measurable.indicator measurableSet_Ico

/-- Uniform global boundedness of `sotwWavelet k n m` on `ℝ`. -/
theorem exists_bound_sotwWavelet (k n m : ℕ) :
    ∃ B ≥ 0, ∀ t : ℝ, |sotwWavelet k n m t| ≤ B := by
  let a : ℝ := ((n : ℝ) - 1) / (2 : ℝ) ^ (k - 1)
  let b : ℝ := (n : ℝ) / (2 : ℝ) ^ (k - 1)
  let f : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ (((k : ℝ) - 1) / 2) *
    normTribonacciPoly m ((2 : ℝ) ^ (k - 1) * t - (n : ℝ) + 1)
  have hcont : Continuous f :=
    continuous_const.mul ((continuous_normTribonacciPoly m).comp
      (((continuous_const.mul continuous_id).sub continuous_const).add continuous_const))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc a b) hcont.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun t ↦ ?_⟩
  by_cases ht : t ∈ Set.Ico a b
  · rw [sotwWavelet_of_mem_Ico ht]
    have hCt : |f t| ≤ C := by
      simpa only [Real.norm_eq_abs] using hC t (Set.Ico_subset_Icc_self ht)
    exact le_trans hCt (le_max_left C 0)
  · rw [sotwWavelet_of_notMem_Ico ht, abs_zero]
    exact le_max_right C 0

private theorem memLp_of_measurable_of_bdd {f : ℝ → ℝ} (hf : Measurable f)
    (hbdd : ∃ B ≥ 0, ∀ t : ℝ, |f t| ≤ B) (p : ENNReal) {s : Set ℝ}
    [Fact (MeasureTheory.volume s < ⊤)] :
    MeasureTheory.MemLp f p (MeasureTheory.volume.restrict s) := by
  obtain ⟨B, _, hB⟩ := hbdd
  exact MeasureTheory.MemLp.of_bound hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hB t)

/-- Interval integrability of `sotwWavelet k n m` over any compact interval `a..b`. -/
theorem intervalIntegrable_sotwWavelet (k n m : ℕ) (a b : ℝ) :
    IntervalIntegrable (sotwWavelet k n m) MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff]
  have hfin : Fact (MeasureTheory.volume (Set.uIoc a b) < ⊤) := ⟨measure_Ioc_lt_top⟩
  exact (MeasureTheory.memLp_one_iff_integrable.mp
    (memLp_of_measurable_of_bdd (measurable_sotwWavelet k n m)
      (exists_bound_sotwWavelet k n m) 1))

/-- Every wavelet `sotwWavelet k n m` belongs to `L²[0, 1]`. -/
theorem memLp_sotwWavelet (k n m : ℕ) :
    MeasureTheory.MemLp (sotwWavelet k n m) 2
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hfin : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) 1) < ⊤) := ⟨measure_Icc_lt_top⟩
  exact memLp_of_measurable_of_bdd (measurable_sotwWavelet k n m)
    (exists_bound_sotwWavelet k n m) 2

private theorem sotwWavelet_mul_eq_zero_of_lt {k n₁ n₂ m₁ m₂ : ℕ} (hlt : n₁ < n₂) (t : ℝ) :
    sotwWavelet k n₁ m₁ t * sotwWavelet k n₂ m₂ t = 0 := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  by_cases ht : t < (n₁ : ℝ) / (2 : ℝ) ^ (k - 1)
  · have hn_le : (n₁ : ℝ) ≤ (n₂ : ℝ) - 1 := by
      have hsucc : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    have hdiv_le : (n₁ : ℝ) / (2 : ℝ) ^ (k - 1) ≤ ((n₂ : ℝ) - 1) / (2 : ℝ) ^ (k - 1) :=
      div_le_div_of_nonneg_right hn_le (le_of_lt hpow_pos)
    have hnot : t ∉ Set.Ico (((n₂ : ℝ) - 1) / (2 : ℝ) ^ (k - 1))
        ((n₂ : ℝ) / (2 : ℝ) ^ (k - 1)) := fun hmem ↦ by linarith [hmem.1]
    rw [sotwWavelet_of_notMem_Ico hnot, mul_zero]
  · have hnot : t ∉ Set.Ico (((n₁ : ℝ) - 1) / (2 : ℝ) ^ (k - 1))
        ((n₁ : ℝ) / (2 : ℝ) ^ (k - 1)) := fun hmem ↦ ht hmem.2
    rw [sotwWavelet_of_notMem_Ico hnot, zero_mul]

/-- Wavelets on distinct dyadic subintervals `n₁ ≠ n₂` have disjoint supports, so their pointwise
product vanishes everywhere on `ℝ`. -/
theorem sotwWavelet_mul_eq_zero_of_ne {k n₁ n₂ m₁ m₂ : ℕ} (hne : n₁ ≠ n₂) (t : ℝ) :
    sotwWavelet k n₁ m₁ t * sotwWavelet k n₂ m₂ t = 0 := by
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact sotwWavelet_mul_eq_zero_of_lt hlt t
  · exact absurd rfl hne
  · rw [mul_comm, sotwWavelet_mul_eq_zero_of_lt hgt t]

/-- Semi-orthogonality of the Tribonacci wavelet family: wavelets localized on distinct dyadic
subintervals `n₁ ≠ n₂` are orthogonal in `L²[0, 1]`. -/
theorem integral_sotwWavelet_mul_of_ne {k n₁ n₂ m₁ m₂ : ℕ} (hne : n₁ ≠ n₂) :
    (∫ t in (0 : ℝ)..1, sotwWavelet k n₁ m₁ t * sotwWavelet k n₂ m₂ t) = 0 := by
  simp [sotwWavelet_mul_eq_zero_of_ne hne]

private theorem two_rpow_half_mul_self {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) ^ (((k : ℝ) - 1) / 2) * (2 : ℝ) ^ (((k : ℝ) - 1) / 2) = (2 : ℝ) ^ (k - 1) := by
  rw [← Real.rpow_add two_pos, add_halves]
  have hk_cast : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  rw [hk_cast, Real.rpow_natCast]

private theorem intervalIntegrable_mul_of_bdd {f g : ℝ → ℝ}
    (hf : Measurable f) (hbf : ∃ B ≥ 0, ∀ t, |f t| ≤ B)
    (hg : Measurable g) (hbg : ∃ B ≥ 0, ∀ t, |g t| ≤ B) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ f t * g t) MeasureTheory.volume a b := by
  obtain ⟨Bf, hBf0, hBf⟩ := hbf
  obtain ⟨Bg, hBg0, hBg⟩ := hbg
  rw [intervalIntegrable_iff]
  have hfin : Fact (MeasureTheory.volume (Set.uIoc a b) < ⊤) := ⟨measure_Ioc_lt_top⟩
  refine MeasureTheory.memLp_one_iff_integrable.mp
    (memLp_of_measurable_of_bdd (hf.mul hg) ⟨Bf * Bg, mul_nonneg hBf0 hBg0, fun t ↦ ?_⟩ 1)
  change |f t * g t| ≤ Bf * Bg
  rw [abs_mul]
  exact mul_le_mul (hBf t) (hBg t) (abs_nonneg _) hBf0

private theorem ae_ne_point (x : ℝ) : ∀ᵐ t ∂MeasureTheory.volume, t ≠ x := by
  rw [MeasureTheory.ae_iff]
  simp

/-- Within a common dyadic subinterval `1 ≤ n ≤ 2 ^ (k - 1)` (for `1 ≤ k`), the `L²[0, 1]` inner
product of `sotwWavelet k n m₁` and `sotwWavelet k n m₂` equals the `[0, 1]` inner product of the
normalized Tribonacci polynomials `normTribonacciPoly m₁` and `normTribonacciPoly m₂`. -/
theorem integral_sotwWavelet_mul_self_subinterval {k n : ℕ} (hk : 1 ≤ k) (hn₁ : 1 ≤ n)
    (hn₂ : n ≤ 2 ^ (k - 1)) (m₁ m₂ : ℕ) :
    (∫ t in (0 : ℝ)..1, sotwWavelet k n m₁ t * sotwWavelet k n m₂ t) =
      ∫ y in (0 : ℝ)..1, normTribonacciPoly m₁ y * normTribonacciPoly m₂ y := by
  let c : ℝ := (2 : ℝ) ^ (k - 1)
  have hc_pos : 0 < c := by positivity
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  let a : ℝ := ((n : ℝ) - 1) / c
  let b : ℝ := (n : ℝ) / c
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₁
  have hn2_real : (n : ℝ) ≤ c := by
    dsimp only [c]
    exact_mod_cast hn₂
  have ha_nonneg : 0 ≤ a := div_nonneg (by linarith) (le_of_lt hc_pos)
  have hab : a < b := div_lt_div_of_pos_right (by linarith) hc_pos
  have hb_le : b ≤ 1 := (div_le_one hc_pos).mpr hn2_real
  let f : ℝ → ℝ := fun t ↦ sotwWavelet k n m₁ t * sotwWavelet k n m₂ t
  have hint : ∀ x y : ℝ, IntervalIntegrable f MeasureTheory.volume x y := fun x y ↦
    intervalIntegrable_mul_of_bdd
      (measurable_sotwWavelet k n m₁) (exists_bound_sotwWavelet k n m₁)
      (measurable_sotwWavelet k n m₂) (exists_bound_sotwWavelet k n m₂) x y
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a 1)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b 1)
  have hleft : (∫ t in (0 : ℝ)..a, f t) = 0 := by
    have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc 0 a → f t = 0 := by
      filter_upwards [ae_ne_point a] with t hta ht_mem
      rw [Set.uIoc_of_le ha_nonneg] at ht_mem
      have hlt : t < a := lt_of_le_of_ne ht_mem.2 hta
      have hnot : t ∉ Set.Ico a b := fun hm ↦ not_lt_of_ge hm.1 hlt
      dsimp only [f]
      rw [sotwWavelet_of_notMem_Ico hnot, zero_mul]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  have hright : (∫ t in b..1, f t) = 0 := by
    have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc b 1 → f t = 0 := by
      refine Filter.Eventually.of_forall fun t ht_mem ↦ ?_
      rw [Set.uIoc_of_le hb_le] at ht_mem
      have hnot : t ∉ Set.Ico a b := fun hm ↦ not_lt_of_ge (le_of_lt ht_mem.1) hm.2
      dsimp only [f]
      rw [sotwWavelet_of_notMem_Ico hnot, zero_mul]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  have hmid : (∫ t in a..b, f t) =
      ∫ y in (0 : ℝ)..1, normTribonacciPoly m₁ y * normTribonacciPoly m₂ y := by
    let g : ℝ → ℝ := fun y ↦ normTribonacciPoly m₁ y * normTribonacciPoly m₂ y
    have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc a b →
        f t = c * g (c * t + (1 - (n : ℝ))) := by
      filter_upwards [ae_ne_point b] with t htb ht_mem
      rw [Set.uIoc_of_le (le_of_lt hab)] at ht_mem
      have hmem : t ∈ Set.Ico a b := ⟨le_of_lt ht_mem.1, lt_of_le_of_ne ht_mem.2 htb⟩
      dsimp only [f, g]
      rw [sotwWavelet_of_mem_Ico hmem, sotwWavelet_of_mem_Ico hmem]
      have harg : c * t - (n : ℝ) + 1 = c * t + (1 - (n : ℝ)) := by ring
      calc
        ((2 : ℝ) ^ (((k : ℝ) - 1) / 2) * normTribonacciPoly m₁ (c * t - (n : ℝ) + 1)) *
            ((2 : ℝ) ^ (((k : ℝ) - 1) / 2) * normTribonacciPoly m₂ (c * t - (n : ℝ) + 1))
          = ((2 : ℝ) ^ (((k : ℝ) - 1) / 2) * (2 : ℝ) ^ (((k : ℝ) - 1) / 2)) *
              (normTribonacciPoly m₁ (c * t - (n : ℝ) + 1) *
                normTribonacciPoly m₂ (c * t - (n : ℝ) + 1)) := by ring
        _ = c * (normTribonacciPoly m₁ (c * t + (1 - (n : ℝ))) *
              normTribonacciPoly m₂ (c * t + (1 - (n : ℝ)))) := by
            rw [two_rpow_half_mul_self hk, harg]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add _ hc_ne]
    have ha_end : c * a + (1 - (n : ℝ)) = 0 := by
      dsimp only [a]
      field_simp [hc_ne]
      ring
    have hb_end : c * b + (1 - (n : ℝ)) = 1 := by
      dsimp only [b]
      field_simp [hc_ne]
      ring
    rw [ha_end, hb_end, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  linarith [hsplit1, hsplit2, hleft, hright, hmid]

/-- Every wavelet `sotwWavelet k n m` with `1 ≤ k` and `1 ≤ n ≤ 2 ^ (k - 1)` has unit squared
`L²[0, 1]` norm. -/
theorem integral_sotwWavelet_sq {k n : ℕ} (hk : 1 ≤ k) (hn₁ : 1 ≤ n) (hn₂ : n ≤ 2 ^ (k - 1))
    (m : ℕ) :
    (∫ t in (0 : ℝ)..1, (sotwWavelet k n m t) ^ 2) = 1 := by
  simp_rw [sq]
  rw [integral_sotwWavelet_mul_self_subinterval hk hn₁ hn₂ m m]
  simp_rw [← sq]
  exact integral_normTribonacciPoly_sq m

/-- Wavelets of distinct polynomial orders on the same dyadic subinterval need not be orthogonal:
for `1 ≤ k` and `1 ≤ n ≤ 2 ^ (k - 1)`, the inner product of `W_{n, 0}` and `W_{n, 1}` equals
`√3 / 2 ≠ 0`. -/
theorem integral_sotwWavelet_zero_mul_one {k n : ℕ} (hk : 1 ≤ k) (hn₁ : 1 ≤ n)
    (hn₂ : n ≤ 2 ^ (k - 1)) :
    (∫ t in (0 : ℝ)..1, sotwWavelet k n 0 t * sotwWavelet k n 1 t) = Real.sqrt 3 / 2 := by
  rw [integral_sotwWavelet_mul_self_subinterval hk hn₁ hn₂ 0 1]
  simp only [normTribonacciPoly_zero, normTribonacciPoly_one, one_mul]
  rw [intervalIntegral.integral_const_mul]
  have hid : (∫ y in (0 : ℝ)..1, y) = 1 / 2 := by
    have h1 : (∫ y in (0 : ℝ)..1, y ^ 1) =
        ((1 : ℝ) ^ (1 + 1) - (0 : ℝ) ^ (1 + 1)) / ((1 : ℕ) + 1) :=
      integral_pow 1
    simp only [pow_one] at h1
    norm_num at h1 ⊢
  rw [hid]
  ring

/-! ### Explicit `k = 3, M = 3` Basis and Display-Misprint Witnesses -/

private theorem two_rpow_three_sub_one_div_two :
    (2 : ℝ) ^ ((((3 : ℕ) : ℝ) - 1) / 2) = 2 := by
  have hexp : (((3 : ℕ) : ℝ) - 1) / 2 = (1 : ℝ) := by norm_num
  rw [hexp, Real.rpow_one]

/-- Closed-form evaluation of `sotwWavelet 3 n 0 t` at resolution `k = 3` and polynomial order
`m = 0`. -/
theorem sotwWavelet_three_zero (n : ℕ) (t : ℝ) :
    sotwWavelet 3 n 0 t =
      if ((n : ℝ) - 1) / 4 ≤ t ∧ t < (n : ℝ) / 4 then 2 else 0 := by
  rw [sotwWavelet_zero_order, two_rpow_three_sub_one_div_two]
  norm_num

/-- Closed-form evaluation of `sotwWavelet 3 n 1 t` at resolution `k = 3` and polynomial order
`m = 1`. -/
theorem sotwWavelet_three_one (n : ℕ) (t : ℝ) :
    sotwWavelet 3 n 1 t =
      if ((n : ℝ) - 1) / 4 ≤ t ∧ t < (n : ℝ) / 4 then
        2 * Real.sqrt 3 * (4 * t - ((n : ℝ) - 1))
      else 0 := by
  rw [sotwWavelet_def, two_rpow_three_sub_one_div_two, normTribonacciPoly_one]
  norm_num
  split_ifs
  · ring
  · rfl

/-- Closed-form evaluation of `sotwWavelet 3 n 2 t` at resolution `k = 3` and polynomial order
`m = 2`. -/
theorem sotwWavelet_three_two (n : ℕ) (t : ℝ) :
    sotwWavelet 3 n 2 t =
      if ((n : ℝ) - 1) / 4 ≤ t ∧ t < (n : ℝ) / 4 then
        2 * Real.sqrt 5 * (4 * t - ((n : ℝ) - 1)) ^ 2
      else 0 := by
  rw [sotwWavelet_def, two_rpow_three_sub_one_div_two, normTribonacciPoly_two]
  norm_num
  split_ifs
  · ring
  · rfl

/-- Explicit basis function `W_{1, 0}(t)` at `k = 3`: `2` on `[0, 1/4)` and `0` otherwise. -/
theorem sotwWavelet_three_one_zero (t : ℝ) :
    sotwWavelet 3 1 0 t = if 0 ≤ t ∧ t < 1 / 4 then 2 else 0 := by
  rw [sotwWavelet_three_zero]
  norm_num

/-- Explicit basis function `W_{1, 1}(t)` at `k = 3`: `8 * √3 * t` on `[0, 1/4)` and `0`
otherwise. -/
theorem sotwWavelet_three_one_one (t : ℝ) :
    sotwWavelet 3 1 1 t = if 0 ≤ t ∧ t < 1 / 4 then 8 * Real.sqrt 3 * t else 0 := by
  rw [sotwWavelet_three_one]
  norm_num
  split_ifs
  · ring
  · rfl

/-- Explicit basis function `W_{1, 2}(t)` at `k = 3`: `32 * √5 * t ^ 2` on `[0, 1/4)` and `0`
otherwise. -/
theorem sotwWavelet_three_one_two (t : ℝ) :
    sotwWavelet 3 1 2 t = if 0 ≤ t ∧ t < 1 / 4 then 32 * Real.sqrt 5 * t ^ 2 else 0 := by
  rw [sotwWavelet_three_two]
  norm_num
  split_ifs
  · ring
  · rfl

/-- Explicit basis function `W_{2, 0}(t)` at `k = 3`: `2` on `[1/4, 1/2)` and `0` otherwise. -/
theorem sotwWavelet_three_two_zero (t : ℝ) :
    sotwWavelet 3 2 0 t = if 1 / 4 ≤ t ∧ t < 1 / 2 then 2 else 0 := by
  rw [sotwWavelet_three_zero]
  norm_num

/-- Explicit basis function `W_{2, 1}(t)` at `k = 3`: `2 * √3 * (4 * t - 1)` on `[1/4, 1/2)` and
`0` otherwise. -/
theorem sotwWavelet_three_two_one (t : ℝ) :
    sotwWavelet 3 2 1 t =
      if 1 / 4 ≤ t ∧ t < 1 / 2 then 2 * Real.sqrt 3 * (4 * t - 1) else 0 := by
  rw [sotwWavelet_three_one]
  norm_num

/-- Explicit basis function `W_{2, 2}(t)` at `k = 3`: `2 * √5 * (4 * t - 1) ^ 2` on `[1/4, 1/2)`
and `0` otherwise. -/
theorem sotwWavelet_three_two_two (t : ℝ) :
    sotwWavelet 3 2 2 t =
      if 1 / 4 ≤ t ∧ t < 1 / 2 then 2 * Real.sqrt 5 * (4 * t - 1) ^ 2 else 0 := by
  rw [sotwWavelet_three_two]
  norm_num

/-- Explicit basis function `W_{3, 0}(t)` at `k = 3`: `2` on `[1/2, 3/4)` and `0` otherwise. -/
theorem sotwWavelet_three_three_zero (t : ℝ) :
    sotwWavelet 3 3 0 t = if 1 / 2 ≤ t ∧ t < 3 / 4 then 2 else 0 := by
  rw [sotwWavelet_three_zero]
  norm_num

/-- Explicit basis function `W_{3, 1}(t)` at `k = 3`: `2 * √3 * (4 * t - 2)` on `[1/2, 3/4)` and
`0` otherwise. -/
theorem sotwWavelet_three_three_one (t : ℝ) :
    sotwWavelet 3 3 1 t =
      if 1 / 2 ≤ t ∧ t < 3 / 4 then 2 * Real.sqrt 3 * (4 * t - 2) else 0 := by
  rw [sotwWavelet_three_one]
  norm_num

/-- Explicit basis function `W_{3, 2}(t)` at `k = 3`: `2 * √5 * (4 * t - 2) ^ 2` on `[1/2, 3/4)`
and `0` otherwise. -/
theorem sotwWavelet_three_three_two (t : ℝ) :
    sotwWavelet 3 3 2 t =
      if 1 / 2 ≤ t ∧ t < 3 / 4 then 2 * Real.sqrt 5 * (4 * t - 2) ^ 2 else 0 := by
  rw [sotwWavelet_three_two]
  norm_num

/-- Explicit basis function `W_{4, 0}(t)` at `k = 3`: `2` on `[3/4, 1)` and `0` otherwise. -/
theorem sotwWavelet_three_four_zero (t : ℝ) :
    sotwWavelet 3 4 0 t = if 3 / 4 ≤ t ∧ t < 1 then 2 else 0 := by
  rw [sotwWavelet_three_zero]
  norm_num

/-- Explicit basis function `W_{4, 1}(t)` at `k = 3`: `2 * √3 * (4 * t - 3)` on `[3/4, 1)` and `0`
otherwise. -/
theorem sotwWavelet_three_four_one (t : ℝ) :
    sotwWavelet 3 4 1 t =
      if 3 / 4 ≤ t ∧ t < 1 then 2 * Real.sqrt 3 * (4 * t - 3) else 0 := by
  rw [sotwWavelet_three_one]
  norm_num

/-- Explicit basis function `W_{4, 2}(t)` at `k = 3`: `2 * √5 * (4 * t - 3) ^ 2` on `[3/4, 1)` and
`0` otherwise. -/
theorem sotwWavelet_three_four_two (t : ℝ) :
    sotwWavelet 3 4 2 t =
      if 3 / 4 ≤ t ∧ t < 1 then 2 * Real.sqrt 5 * (4 * t - 3) ^ 2 else 0 := by
  rw [sotwWavelet_three_two]
  norm_num

/-- At `t = 1 / 8 ∈ [0, 1 / 4)`, `sotwWavelet 3 1 1 (1 / 8) = √3`, which differs from the constant
`8 * √3` obtained when omitting the factor `t`. -/
theorem sotwWavelet_three_one_one_ne_const :
    sotwWavelet 3 1 1 (1 / 8) = Real.sqrt 3 ∧
      sotwWavelet 3 1 1 (1 / 8) ≠ 8 * Real.sqrt 3 := by
  have hval : sotwWavelet 3 1 1 (1 / 8) = Real.sqrt 3 := by
    rw [sotwWavelet_three_one_one]
    norm_num
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- At `t = 1 / 2 ∈ [1 / 2, 3 / 4)`, `sotwWavelet 3 3 2 (1 / 2) = 0`, which differs from the
non-vanishing expression `2 * √5 * (4 * (1 / 2) - 1) ^ 2 = 2 * √5`. -/
theorem sotwWavelet_three_three_two_ne_misprint :
    sotwWavelet 3 3 2 (1 / 2) = 0 ∧
      sotwWavelet 3 3 2 (1 / 2) ≠ 2 * Real.sqrt 5 * (4 * (1 / 2 : ℝ) - 1) ^ 2 := by
  have hval : sotwWavelet 3 3 2 (1 / 2) = 0 := by
    rw [sotwWavelet_three_three_two]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hrhs : 2 * Real.sqrt 5 * (4 * (1 / 2 : ℝ) - 1) ^ 2 = 2 * Real.sqrt 5 := by ring
  rw [hrhs]
  linarith

/-! ### Flattened SOTW Basis, Positive-Definite Gram Matrix, and Optimal `L²[0, 1]` Projection -/

/-- Flattened `2 ^ (k - 1) * M`-element SOTW basis vector `W(t)` indexed via `finProdFinEquiv` in
row-major lexicographic order `(n, m) ∈ Fin (2 ^ (k - 1)) × Fin M`. -/
noncomputable def sotwBasisVec (k M : ℕ) (i : Fin (2 ^ (k - 1) * M)) (t : ℝ) : ℝ :=
  let p := finProdFinEquiv.symm i
  sotwWavelet k (p.1.1 + 1) p.2.1 t

/-- Unfolding equation for `sotwBasisVec`. -/
theorem sotwBasisVec_def (k M : ℕ) (i : Fin (2 ^ (k - 1) * M)) (t : ℝ) :
    sotwBasisVec k M i t =
      sotwWavelet k ((finProdFinEquiv.symm i).1.1 + 1) (finProdFinEquiv.symm i).2.1 t := by
  rfl

/-- Evaluating `sotwBasisVec k M` at a paired index `finProdFinEquiv (n, m)` recovers
`sotwWavelet k (n.1 + 1) m.1`. -/
@[simp, grind =]
theorem sotwBasisVec_finProdFinEquiv (k M : ℕ) (n : Fin (2 ^ (k - 1))) (m : Fin M) (t : ℝ) :
    sotwBasisVec k M (finProdFinEquiv (n, m)) t = sotwWavelet k (n.1 + 1) m.1 t := by
  rw [sotwBasisVec_def, Equiv.symm_apply_apply]

/-- Borel measurability of `sotwBasisVec k M i`. -/
theorem measurable_sotwBasisVec (k M : ℕ) (i : Fin (2 ^ (k - 1) * M)) :
    Measurable (sotwBasisVec k M i) :=
  measurable_sotwWavelet k ((finProdFinEquiv.symm i).1.1 + 1) (finProdFinEquiv.symm i).2.1

/-- Global uniform boundedness of `sotwBasisVec k M i`. -/
theorem exists_bound_sotwBasisVec (k M : ℕ) (i : Fin (2 ^ (k - 1) * M)) :
    ∃ B ≥ 0, ∀ t : ℝ, |sotwBasisVec k M i t| ≤ B :=
  exists_bound_sotwWavelet k ((finProdFinEquiv.symm i).1.1 + 1) (finProdFinEquiv.symm i).2.1

/-- Interval integrability of `sotwBasisVec k M i` over any `a..b`. -/
theorem intervalIntegrable_sotwBasisVec (k M : ℕ) (i : Fin (2 ^ (k - 1) * M)) (a b : ℝ) :
    IntervalIntegrable (sotwBasisVec k M i) MeasureTheory.volume a b :=
  intervalIntegrable_sotwWavelet k ((finProdFinEquiv.symm i).1.1 + 1)
    (finProdFinEquiv.symm i).2.1 a b

/-- Membership of `sotwBasisVec k M i` in `L²[0, 1]`. -/
theorem memLp_sotwBasisVec (k M : ℕ) (i : Fin (2 ^ (k - 1) * M)) :
    MeasureTheory.MemLp (sotwBasisVec k M i) 2
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  memLp_sotwWavelet k ((finProdFinEquiv.symm i).1.1 + 1) (finProdFinEquiv.symm i).2.1

/-- The `2 ^ (k - 1) * M × 2 ^ (k - 1) * M` Gram matrix
`D_{i, j} = ∫ t in 0..1, W_i(t) * W_j(t)` of the truncated SOTW basis on `[0, 1]`. -/
noncomputable def sotwGramMatrix (k M : ℕ) :
    Matrix (Fin (2 ^ (k - 1) * M)) (Fin (2 ^ (k - 1) * M)) ℝ :=
  Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, sotwBasisVec k M i t * sotwBasisVec k M j t

/-- Unfolding equation for `sotwGramMatrix`. -/
theorem sotwGramMatrix_def (k M : ℕ) :
    sotwGramMatrix k M =
      Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, sotwBasisVec k M i t * sotwBasisVec k M j t := by
  rfl

/-- Matrix-entry evaluation for `sotwGramMatrix`. -/
@[simp, grind =]
theorem sotwGramMatrix_apply (k M : ℕ) (i j : Fin (2 ^ (k - 1) * M)) :
    sotwGramMatrix k M i j = ∫ t in (0 : ℝ)..1, sotwBasisVec k M i t * sotwBasisVec k M j t := by
  rfl

/-- Symmetry of the SOTW Gram matrix `Dᵀ = D`. -/
theorem sotwGramMatrix_isSymm (k M : ℕ) : (sotwGramMatrix k M).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, sotwGramMatrix_apply, mul_comm]

private theorem measurable_sum_sotwBasisVec (k M : ℕ) (c : Fin (2 ^ (k - 1) * M) → ℝ) :
    Measurable (fun t : ℝ ↦ ∑ i : Fin (2 ^ (k - 1) * M), c i * sotwBasisVec k M i t) :=
  Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_sotwBasisVec k M i)

private theorem exists_bound_sum_sotwBasisVec (k M : ℕ) (c : Fin (2 ^ (k - 1) * M) → ℝ) :
    ∃ B ≥ 0, ∀ t : ℝ, |∑ i : Fin (2 ^ (k - 1) * M), c i * sotwBasisVec k M i t| ≤ B := by
  choose B hB_nonneg hB using fun i ↦ exists_bound_sotwBasisVec k M i
  refine ⟨∑ i : Fin (2 ^ (k - 1) * M), |c i| * B i,
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hB_nonneg i), fun t ↦ ?_⟩
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hB i t) (abs_nonneg _)

private theorem intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  have heq : (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i :=
    funext fun t ↦ (Finset.sum_apply t s f).symm
  rw [heq]
  exact IntervalIntegrable.sum s hf

/-- Bilinear form identity expressing `c ⬝ᵥ (D *ᵥ d)` as the `L²[0, 1]` inner product of the
corresponding SOTW linear combinations. -/
theorem dotProduct_sotwGramMatrix_mulVec (k M : ℕ) (c d : Fin (2 ^ (k - 1) * M) → ℝ) :
    c ⬝ᵥ (sotwGramMatrix k M *ᵥ d) =
      ∫ t in (0 : ℝ)..1,
        (∑ i : Fin (2 ^ (k - 1) * M), c i * sotwBasisVec k M i t) *
          (∑ j : Fin (2 ^ (k - 1) * M), d j * sotwBasisVec k M j t) := by
  have hint : ∀ i j : Fin (2 ^ (k - 1) * M),
      IntervalIntegrable (fun t ↦ (c i * sotwBasisVec k M i t) * (d j * sotwBasisVec k M j t))
        MeasureTheory.volume 0 1 := fun i j ↦ by
    have heq : (fun t ↦ (c i * sotwBasisVec k M i t) * (d j * sotwBasisVec k M j t)) =
        fun t ↦ (c i * d j) * (sotwBasisVec k M i t * sotwBasisVec k M j t) := by
      ext t; ring
    rw [heq]
    exact (intervalIntegrable_mul_of_bdd (measurable_sotwBasisVec k M i)
      (exists_bound_sotwBasisVec k M i) (measurable_sotwBasisVec k M j)
      (exists_bound_sotwBasisVec k M j) 0 1).const_mul (c i * d j)
  have hprod : (fun t : ℝ ↦
      (∑ i : Fin (2 ^ (k - 1) * M), c i * sotwBasisVec k M i t) *
        (∑ j : Fin (2 ^ (k - 1) * M), d j * sotwBasisVec k M j t)) =
      fun t : ℝ ↦ ∑ i : Fin (2 ^ (k - 1) * M), ∑ j : Fin (2 ^ (k - 1) * M),
        (c i * sotwBasisVec k M i t) * (d j * sotwBasisVec k M j t) := by
    ext t
    exact Finset.sum_mul_sum Finset.univ Finset.univ _ _
  rw [hprod, intervalIntegral.integral_finsetSum]
  · simp only [dotProduct, Matrix.mulVec, sotwGramMatrix_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (fun j _ ↦ hint i j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : (fun t ↦ (c i * sotwBasisVec k M i t) * (d j * sotwBasisVec k M j t)) =
        fun t ↦ (c i * d j) * (sotwBasisVec k M i t * sotwBasisVec k M j t) := by
      ext t; ring
    rw [heq, intervalIntegral.integral_const_mul]
    ring
  · intro i _
    exact intervalIntegrable_finset_sum Finset.univ fun j _ ↦ hint i j

/-- For every resolution `k ≥ 1` and truncation order `M`, the SOTW Gram matrix `sotwGramMatrix k M`
is strictly positive definite. -/
theorem sotwGramMatrix_posDef {k M : ℕ} (hk : 1 ≤ k) : (sotwGramMatrix k M).PosDef := by
  have hherm : (sotwGramMatrix k M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      (sotwGramMatrix_isSymm k M).eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun c hc ↦ ?_
  simp only [star_trivial]
  rw [dotProduct_sotwGramMatrix_mulVec]
  let F : ℝ → ℝ := fun t ↦ ∑ i : Fin (2 ^ (k - 1) * M), c i * sotwBasisVec k M i t
  change 0 < ∫ t in (0 : ℝ)..1, F t * F t
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
  let n₀ : Fin (2 ^ (k - 1)) := (finProdFinEquiv.symm i₀).1
  let m₀ : Fin M := (finProdFinEquiv.symm i₀).2
  have hi₀_eq : finProdFinEquiv (n₀, m₀) = i₀ := finProdFinEquiv.apply_symm_apply i₀
  let p : ℝ := (2 : ℝ) ^ (k - 1)
  have hp_pos : 0 < p := by positivity
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  let a : ℝ := (n₀.1 : ℝ) / p
  let b : ℝ := ((n₀.1 : ℝ) + 1) / p
  have ha_nonneg : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) (le_of_lt hp_pos)
  have hab : a < b := div_lt_div_of_pos_right (by linarith) hp_pos
  have hb_le : b ≤ 1 := by
    rw [div_le_one hp_pos]
    dsimp only [p]
    have hsucc : n₀.1 + 1 ≤ 2 ^ (k - 1) := Nat.succ_le_of_lt n₀.2
    exact_mod_cast hsucc
  have hintF : ∀ x y : ℝ, IntervalIntegrable (fun t ↦ F t * F t) MeasureTheory.volume x y :=
    fun x y ↦ intervalIntegrable_mul_of_bdd (measurable_sum_sotwBasisVec k M c)
      (exists_bound_sum_sotwBasisVec k M c) (measurable_sum_sotwBasisVec k M c)
      (exists_bound_sum_sotwBasisVec k M c) x y
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hintF 0 a) (hintF a 1)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hintF a b) (hintF b 1)
  have hleft : 0 ≤ ∫ t in (0 : ℝ)..a, F t * F t :=
    intervalIntegral.integral_nonneg ha_nonneg fun t _ ↦ mul_self_nonneg (F t)
  have hright : 0 ≤ ∫ t in b..1, F t * F t :=
    intervalIntegral.integral_nonneg hb_le fun t _ ↦ mul_self_nonneg (F t)
  let Q : ℝ → ℝ := fun y ↦
    ∑ m : Fin M, (c (finProdFinEquiv (n₀, m)) / Real.sqrt (tribonacciNormSq m.1)) *
      (tribonacciPoly m.1).eval y
  have hF_eq_Q : ∀ t ∈ Set.Ico a b,
      F t * F t = p * (Q (p * t + (-(n₀.1 : ℝ))) * Q (p * t + (-(n₀.1 : ℝ)))) := fun t ht ↦ by
    have hFt : F t = (2 : ℝ) ^ (((k : ℝ) - 1) / 2) * Q (p * t + (-(n₀.1 : ℝ))) := by
      dsimp only [F]
      rw [← finProdFinEquiv.sum_comp (fun i ↦ c i * sotwBasisVec k M i t), Fintype.sum_prod_type]
      simp only [sotwBasisVec_finProdFinEquiv]
      have hmem_n0 : t ∈ Set.Ico ((((n₀.1 + 1 : ℕ) : ℝ) - 1) / p) (((n₀.1 + 1 : ℕ) : ℝ) / p) := by
        simpa [a, b, Nat.cast_add, Nat.cast_one] using ht
      rw [Finset.sum_eq_single n₀]
      · dsimp only [Q]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [sotwWavelet_of_mem_Ico hmem_n0, normTribonacciPoly_def]
        have harg : p * t - ((n₀.1 + 1 : ℕ) : ℝ) + 1 = p * t + (-(n₀.1 : ℝ)) := by
          push_cast; ring
        rw [harg]
        ring
      · intro n _ hnn₀
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hne_idx : n.1 + 1 ≠ n₀.1 + 1 := fun heq ↦ hnn₀ (Fin.ext (Nat.add_right_cancel heq))
        have hprod0 := sotwWavelet_mul_eq_zero_of_ne (k := k) (m₁ := m.1) (m₂ := 0) hne_idx t
        have hw0_ne : sotwWavelet k (n₀.1 + 1) 0 t ≠ 0 := by
          rw [sotwWavelet_of_mem_Ico hmem_n0, normTribonacciPoly_zero, mul_one]
          exact ne_of_gt (Real.rpow_pos_of_pos two_pos _)
        rw [(mul_eq_zero.mp hprod0).resolve_right hw0_ne, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ n₀) hnot
    rw [hFt]
    calc
      ((2 : ℝ) ^ (((k : ℝ) - 1) / 2) * Q (p * t + (-(n₀.1 : ℝ)))) *
          ((2 : ℝ) ^ (((k : ℝ) - 1) / 2) * Q (p * t + (-(n₀.1 : ℝ))))
        = ((2 : ℝ) ^ (((k : ℝ) - 1) / 2) * (2 : ℝ) ^ (((k : ℝ) - 1) / 2)) *
            (Q (p * t + (-(n₀.1 : ℝ))) * Q (p * t + (-(n₀.1 : ℝ)))) := by ring
      _ = p * (Q (p * t + (-(n₀.1 : ℝ))) * Q (p * t + (-(n₀.1 : ℝ)))) := by
          rw [two_rpow_half_mul_self hk]
  have hmid_eq : (∫ t in a..b, F t * F t) = ∫ y in (0 : ℝ)..1, Q y * Q y := by
    have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc a b →
        F t * F t = p * (Q (p * t + (-(n₀.1 : ℝ))) * Q (p * t + (-(n₀.1 : ℝ)))) := by
      filter_upwards [ae_ne_point b] with t htb ht_mem
      rw [Set.uIoc_of_le (le_of_lt hab)] at ht_mem
      exact hF_eq_Q t ⟨le_of_lt ht_mem.1, lt_of_le_of_ne ht_mem.2 htb⟩
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add (fun y ↦ Q y * Q y) hp_ne]
    have ha_end : p * a + (-(n₀.1 : ℝ)) = 0 := by
      dsimp only [a]; field_simp [hp_ne]; ring
    have hb_end : p * b + (-(n₀.1 : ℝ)) = 1 := by
      dsimp only [b]; field_simp [hp_ne]; ring
    rw [ha_end, hb_end, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul]
  have hexists_y0 : ∃ y₀ ∈ Set.Ioo (0 : ℝ) 1, Q y₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hcoeff0 := eq_zero_of_sum_tribonacciPoly_eval_eq_zero_on_Ioo hall
    have hm0 := congr_fun hcoeff0 m₀
    dsimp only [Pi.zero_apply] at hm0
    have hsqrt_ne : Real.sqrt (tribonacciNormSq m₀.1) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (tribonacciNormSq_pos m₀.1))
    have hci0 : c (finProdFinEquiv (n₀, m₀)) = 0 :=
      (div_eq_zero_iff.mp hm0).resolve_right hsqrt_ne
    rw [hi₀_eq] at hci0
    exact hi₀ hci0
  obtain ⟨y₀, hy₀, hQy₀⟩ := hexists_y0
  have hcont_sum : ∀ s : Finset (Fin M),
      Continuous (fun y : ℝ ↦ ∑ m ∈ s,
        (c (finProdFinEquiv (n₀, m)) / Real.sqrt (tribonacciNormSq m.1)) *
          (tribonacciPoly m.1).eval y) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | @insert m s hms ih =>
      have hins : (fun y : ℝ ↦ ∑ j ∈ insert m s,
          (c (finProdFinEquiv (n₀, j)) / Real.sqrt (tribonacciNormSq j.1)) *
            (tribonacciPoly j.1).eval y) =
          fun y : ℝ ↦ (c (finProdFinEquiv (n₀, m)) / Real.sqrt (tribonacciNormSq m.1)) *
            (tribonacciPoly m.1).eval y +
            ∑ j ∈ s, (c (finProdFinEquiv (n₀, j)) / Real.sqrt (tribonacciNormSq j.1)) *
              (tribonacciPoly j.1).eval y := funext fun _ ↦ Finset.sum_insert hms
      rw [hins]
      exact (continuous_const.mul (tribonacciPoly m.1).continuous).add ih
  have hcontQ2 : Continuous (fun y ↦ Q y * Q y) :=
    (hcont_sum Finset.univ).mul (hcont_sum Finset.univ)
  have hQ_pos : 0 < ∫ y in (0 : ℝ)..1, Q y * Q y :=
    integral_pos_of_continuousOn_Icc hcontQ2.continuousOn
      (fun y _ ↦ mul_self_nonneg (Q y)) hy₀ (mul_self_pos.mpr hQy₀)
  linarith [hsplit1, hsplit2, hleft, hright, hmid_eq, hQ_pos]

/-- Invertibility of the SOTW Gram matrix `sotwGramMatrix k M` for `1 ≤ k`. -/
theorem isUnit_sotwGramMatrix {k M : ℕ} (hk : 1 ≤ k) : IsUnit (sotwGramMatrix k M) :=
  (sotwGramMatrix_posDef hk).isUnit

/-- Invertibility of `det (sotwGramMatrix k M)` for `1 ≤ k`. -/
theorem isUnit_det_sotwGramMatrix {k M : ℕ} (hk : 1 ≤ k) : IsUnit (sotwGramMatrix k M).det :=
  (Matrix.isUnit_iff_isUnit_det (sotwGramMatrix k M)).mp (isUnit_sotwGramMatrix hk)

/-- Vector `G` of `L²[0, 1]` inner products `G_i = ∫ t in 0..1, g t * W_i(t)` of `g` against the
flattened SOTW basis. -/
noncomputable def sotwInnerVec (k M : ℕ) (g : ℝ → ℝ) : Fin (2 ^ (k - 1) * M) → ℝ :=
  fun i ↦ ∫ t in (0 : ℝ)..1, g t * sotwBasisVec k M i t

/-- Unfolding equation for `sotwInnerVec`. -/
theorem sotwInnerVec_def (k M : ℕ) (g : ℝ → ℝ) :
    sotwInnerVec k M g = fun i ↦ ∫ t in (0 : ℝ)..1, g t * sotwBasisVec k M i t := by
  rfl

/-- Coordinate evaluation of `sotwInnerVec`. -/
@[simp, grind =]
theorem sotwInnerVec_apply (k M : ℕ) (g : ℝ → ℝ) (i : Fin (2 ^ (k - 1) * M)) :
    sotwInnerVec k M g i = ∫ t in (0 : ℝ)..1, g t * sotwBasisVec k M i t := by
  rfl

/-- Flattened SOTW expansion coefficient vector `B = G D⁻¹`. -/
noncomputable def sotwCoeffVec (k M : ℕ) (g : ℝ → ℝ) : Fin (2 ^ (k - 1) * M) → ℝ :=
  Matrix.vecMul (sotwInnerVec k M g) (sotwGramMatrix k M)⁻¹

/-- Unfolding equation for `sotwCoeffVec`. -/
theorem sotwCoeffVec_def (k M : ℕ) (g : ℝ → ℝ) :
    sotwCoeffVec k M g = Matrix.vecMul (sotwInnerVec k M g) (sotwGramMatrix k M)⁻¹ := by
  rfl

/-- Because `sotwGramMatrix k M` (and hence its inverse) is symmetric, `B = G D⁻¹` agrees with the
column-vector action `D⁻¹ *ᵥ G`. -/
theorem sotwCoeffVec_eq_mulVec (k M : ℕ) (g : ℝ → ℝ) :
    sotwCoeffVec k M g = (sotwGramMatrix k M)⁻¹ *ᵥ sotwInnerVec k M g := by
  rw [sotwCoeffVec_def, ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv,
    (sotwGramMatrix_isSymm k M).eq]

/-- Normal equations `D *ᵥ B = G` satisfied by `sotwCoeffVec k M g` whenever `1 ≤ k`. -/
theorem sotwGramMatrix_mulVec_sotwCoeffVec {k M : ℕ} (hk : 1 ≤ k) (g : ℝ → ℝ) :
    sotwGramMatrix k M *ᵥ sotwCoeffVec k M g = sotwInnerVec k M g := by
  rw [sotwCoeffVec_eq_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_sotwGramMatrix hk), Matrix.one_mulVec]

/-- Doubly indexed SOTW expansion coefficient `ρ_{n, m}` of `g` on the `(n.1 + 1)`-th dyadic
subinterval at polynomial order `m.1`. -/
noncomputable def sotwCoeff (k M : ℕ) (g : ℝ → ℝ) (n : Fin (2 ^ (k - 1))) (m : Fin M) : ℝ :=
  sotwCoeffVec k M g (finProdFinEquiv (n, m))

/-- Unfolding equation for `sotwCoeff`. -/
theorem sotwCoeff_def (k M : ℕ) (g : ℝ → ℝ) (n : Fin (2 ^ (k - 1))) (m : Fin M) :
    sotwCoeff k M g n m = sotwCoeffVec k M g (finProdFinEquiv (n, m)) := by
  rfl

/-- Truncated SOTW series approximation
`∑ n : Fin (2 ^ (k - 1)), ∑ m : Fin M, ρ_{n, m} * W_{n + 1, m}(t)` of `g : ℝ → ℝ`. -/
noncomputable def sotwApprox (k M : ℕ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ n : Fin (2 ^ (k - 1)), ∑ m : Fin M, sotwCoeff k M g n m * sotwWavelet k (n.1 + 1) m.1 t

/-- Unfolding equation for `sotwApprox`. -/
theorem sotwApprox_def (k M : ℕ) (g : ℝ → ℝ) (t : ℝ) :
    sotwApprox k M g t =
      ∑ n : Fin (2 ^ (k - 1)), ∑ m : Fin M,
        sotwCoeff k M g n m * sotwWavelet k (n.1 + 1) m.1 t := by
  rfl

/-- Flattened representation `sotwApprox k M g t = ∑ i, B_i * W_i(t)`. -/
theorem sotwApprox_eq_sum_basisVec (k M : ℕ) (g : ℝ → ℝ) (t : ℝ) :
    sotwApprox k M g t =
      ∑ i : Fin (2 ^ (k - 1) * M), sotwCoeffVec k M g i * sotwBasisVec k M i t := by
  rw [sotwApprox_def,
    ← finProdFinEquiv.sum_comp (fun i ↦ sotwCoeffVec k M g i * sotwBasisVec k M i t),
    Fintype.sum_prod_type]
  simp only [sotwBasisVec_finProdFinEquiv, sotwCoeff_def]

/-- Borel measurability of `sotwApprox k M g`. -/
theorem measurable_sotwApprox (k M : ℕ) (g : ℝ → ℝ) : Measurable (sotwApprox k M g) := by
  have heq : sotwApprox k M g =
      fun t ↦ ∑ i : Fin (2 ^ (k - 1) * M), sotwCoeffVec k M g i * sotwBasisVec k M i t :=
    funext (sotwApprox_eq_sum_basisVec k M g)
  rw [heq]
  exact measurable_sum_sotwBasisVec k M (sotwCoeffVec k M g)

/-- Interval integrability of `sotwApprox k M g` over any `a..b`. -/
theorem intervalIntegrable_sotwApprox (k M : ℕ) (g : ℝ → ℝ) (a b : ℝ) :
    IntervalIntegrable (sotwApprox k M g) MeasureTheory.volume a b := by
  have heq : sotwApprox k M g =
      fun t ↦ ∑ i : Fin (2 ^ (k - 1) * M), sotwCoeffVec k M g i * sotwBasisVec k M i t :=
    funext (sotwApprox_eq_sum_basisVec k M g)
  rw [heq]
  exact intervalIntegrable_finset_sum Finset.univ fun i _ ↦
    (intervalIntegrable_sotwBasisVec k M i a b).const_mul (sotwCoeffVec k M g i)

/-- Membership of `sotwApprox k M g` in `L²[0, 1]`. -/
theorem memLp_sotwApprox (k M : ℕ) (g : ℝ → ℝ) :
    MeasureTheory.MemLp (sotwApprox k M g) 2
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have heq : sotwApprox k M g =
      fun t ↦ ∑ i : Fin (2 ^ (k - 1) * M), sotwCoeffVec k M g i * sotwBasisVec k M i t :=
    funext (sotwApprox_eq_sum_basisVec k M g)
  rw [heq]
  have hfin : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) 1) < ⊤) := ⟨measure_Icc_lt_top⟩
  exact memLp_of_measurable_of_bdd (measurable_sum_sotwBasisVec k M (sotwCoeffVec k M g))
    (exists_bound_sum_sotwBasisVec k M (sotwCoeffVec k M g)) 2

/-! ### `L²[0, 1]` Integrability Wrappers and Best-Approximation Theorems -/

private theorem memLp_of_continuousOn_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hfin : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) 1) < ⊤) := ⟨measure_Icc_lt_top⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine MeasureTheory.MemLp.of_bound (hg.aestronglyMeasurable measurableSet_Icc) C ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun t ht ↦ hC t ht

private theorem memLp_Ioc_of_memLp_Icc {g : ℝ → ℝ}
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  hg.mono_measure (MeasureTheory.Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)

private theorem intervalIntegrable_of_memLp_Icc {g : ℝ → ℝ}
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    IntervalIntegrable g MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hfin : Fact (MeasureTheory.volume (Set.Ioc (0 : ℝ) 1) < ⊤) := ⟨measure_Ioc_lt_top⟩
  exact (memLp_Ioc_of_memLp_Icc hg).integrable one_le_two

private theorem intervalIntegrable_sq_of_memLp_Icc {g : ℝ → ℝ}
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    IntervalIntegrable (fun t ↦ (g t) ^ 2) MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (memLp_Ioc_of_memLp_Icc hg).integrable_sq

private theorem intervalIntegrable_mul_of_memLp_Icc_of_bdd {g h : ℝ → ℝ}
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hh_meas : Measurable h) (hh_bdd : ∃ B ≥ 0, ∀ t : ℝ, |h t| ≤ B) :
    IntervalIntegrable (fun t ↦ g t * h t) MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hfin : Fact (MeasureTheory.volume (Set.Ioc (0 : ℝ) 1) < ⊤) := ⟨measure_Ioc_lt_top⟩
  have hh_lp : MeasureTheory.MemLp h 2 (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    memLp_of_measurable_of_bdd hh_meas hh_bdd 2
  exact (memLp_Ioc_of_memLp_Icc hg).integrable_mul hh_lp

/-- For `g ∈ L²[0, 1]`, the product `t ↦ g t * sotwBasisVec k M i t` is interval-integrable on
`0..1`. -/
theorem intervalIntegrable_mul_sotwBasisVec_of_memLp_Icc (k M : ℕ) {g : ℝ → ℝ}
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (i : Fin (2 ^ (k - 1) * M)) :
    IntervalIntegrable (fun t ↦ g t * sotwBasisVec k M i t) MeasureTheory.volume 0 1 :=
  intervalIntegrable_mul_of_memLp_Icc_of_bdd hg (measurable_sotwBasisVec k M i)
    (exists_bound_sotwBasisVec k M i)

/-- Galerkin orthogonality: for `1 ≤ k` and `g ∈ L²[0, 1]`, the SOTW approximation error
`g - sotwApprox k M g` is orthogonal in `L²[0, 1]` to every basis element `sotwBasisVec k M i`. -/
theorem integral_sub_sotwApprox_mul_sotwBasisVec {k M : ℕ} (hk : 1 ≤ k) {g : ℝ → ℝ}
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (i : Fin (2 ^ (k - 1) * M)) :
    (∫ t in (0 : ℝ)..1, (g t - sotwApprox k M g t) * sotwBasisVec k M i t) = 0 := by
  have hint_g : IntervalIntegrable (fun t ↦ g t * sotwBasisVec k M i t)
      MeasureTheory.volume 0 1 :=
    intervalIntegrable_mul_sotwBasisVec_of_memLp_Icc k M hg i
  have hint_ij : ∀ j : Fin (2 ^ (k - 1) * M),
      IntervalIntegrable
        (fun t ↦ sotwCoeffVec k M g j * (sotwBasisVec k M j t * sotwBasisVec k M i t))
        MeasureTheory.volume 0 1 := fun j ↦
    (intervalIntegrable_mul_of_bdd (measurable_sotwBasisVec k M j)
      (exists_bound_sotwBasisVec k M j) (measurable_sotwBasisVec k M i)
      (exists_bound_sotwBasisVec k M i) 0 1).const_mul (sotwCoeffVec k M g j)
  have happ_mul : (fun t ↦ sotwApprox k M g t * sotwBasisVec k M i t) =
      fun t ↦ ∑ j : Fin (2 ^ (k - 1) * M),
        sotwCoeffVec k M g j * (sotwBasisVec k M j t * sotwBasisVec k M i t) := by
    ext t
    rw [sotwApprox_eq_sum_basisVec, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_app : IntervalIntegrable (fun t ↦ sotwApprox k M g t * sotwBasisVec k M i t)
      MeasureTheory.volume 0 1 := by
    rw [happ_mul]
    exact intervalIntegrable_finset_sum Finset.univ fun j _ ↦ hint_ij j
  have hsub : (fun t ↦ (g t - sotwApprox k M g t) * sotwBasisVec k M i t) =
      fun t ↦ g t * sotwBasisVec k M i t - sotwApprox k M g t * sotwBasisVec k M i t := by
    ext t; ring
  rw [hsub, intervalIntegral.integral_sub hint_g hint_app, happ_mul,
    intervalIntegral.integral_finsetSum (fun j _ ↦ hint_ij j)]
  have hsum_eq : (∑ j : Fin (2 ^ (k - 1) * M),
      ∫ t in (0 : ℝ)..1, sotwCoeffVec k M g j * (sotwBasisVec k M j t * sotwBasisVec k M i t)) =
      (sotwGramMatrix k M *ᵥ sotwCoeffVec k M g) i := by
    simp only [Matrix.mulVec, dotProduct, sotwGramMatrix_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    have hcomm : (∫ t in (0 : ℝ)..1, sotwBasisVec k M j t * sotwBasisVec k M i t) =
        ∫ t in (0 : ℝ)..1, sotwBasisVec k M i t * sotwBasisVec k M j t := by
      congr 1; ext t; ring
    rw [hcomm, mul_comm]
  rw [hsum_eq, sotwGramMatrix_mulVec_sotwCoeffVec hk g, sotwInnerVec_apply, sub_self]

private theorem integral_sub_sotwApprox_mul_sum_sotwBasisVec {k M : ℕ} (hk : 1 ≤ k) {g : ℝ → ℝ}
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (d : Fin (2 ^ (k - 1) * M) → ℝ) :
    (∫ t in (0 : ℝ)..1,
      (g t - sotwApprox k M g t) *
        (∑ i : Fin (2 ^ (k - 1) * M), d i * sotwBasisVec k M i t)) = 0 := by
  have hint_err : ∀ i : Fin (2 ^ (k - 1) * M),
      IntervalIntegrable (fun t ↦ d i * ((g t - sotwApprox k M g t) * sotwBasisVec k M i t))
        MeasureTheory.volume 0 1 := fun i ↦ by
    have hsub : IntervalIntegrable
        (fun t ↦ (g t - sotwApprox k M g t) * sotwBasisVec k M i t)
        MeasureTheory.volume 0 1 := by
      have heq_sub : (fun t ↦ (g t - sotwApprox k M g t) * sotwBasisVec k M i t) =
          fun t ↦ g t * sotwBasisVec k M i t - sotwApprox k M g t * sotwBasisVec k M i t := by
        ext t; ring
      rw [heq_sub]
      exact (intervalIntegrable_mul_sotwBasisVec_of_memLp_Icc k M hg i).sub
        (intervalIntegrable_mul_of_memLp_Icc_of_bdd (memLp_sotwApprox k M g)
          (measurable_sotwBasisVec k M i) (exists_bound_sotwBasisVec k M i))
    exact hsub.const_mul (d i)
  have heq : (fun t ↦ (g t - sotwApprox k M g t) *
      (∑ i : Fin (2 ^ (k - 1) * M), d i * sotwBasisVec k M i t)) =
      fun t ↦ ∑ i : Fin (2 ^ (k - 1) * M),
        d i * ((g t - sotwApprox k M g t) * sotwBasisVec k M i t) := by
    ext t
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq, intervalIntegral.integral_finsetSum (fun i _ ↦ hint_err i)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_sub_sotwApprox_mul_sotwBasisVec hk hg i,
    mul_zero]

private theorem integral_sub_sum_sotwBasisVec_sq_decomp {k M : ℕ} (hk : 1 ≤ k) {g : ℝ → ℝ}
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (c : Fin (2 ^ (k - 1) * M) → ℝ) :
    (∫ t in (0 : ℝ)..1,
      (g t - ∑ i : Fin (2 ^ (k - 1) * M), c i * sotwBasisVec k M i t) ^ 2) =
      (∫ t in (0 : ℝ)..1, (g t - sotwApprox k M g t) ^ 2) +
        ∫ t in (0 : ℝ)..1, (∑ i : Fin (2 ^ (k - 1) * M),
          (sotwCoeffVec k M g i - c i) * sotwBasisVec k M i t) ^ 2 := by
  let r : ℝ → ℝ := fun t ↦ g t - sotwApprox k M g t
  let δ : Fin (2 ^ (k - 1) * M) → ℝ := fun i ↦ sotwCoeffVec k M g i - c i
  let u : ℝ → ℝ := fun t ↦ ∑ i : Fin (2 ^ (k - 1) * M), δ i * sotwBasisVec k M i t
  have hr_lp : MeasureTheory.MemLp r 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    hg.sub (memLp_sotwApprox k M g)
  have hint_r2 : IntervalIntegrable (fun t ↦ (r t) ^ 2) MeasureTheory.volume 0 1 :=
    intervalIntegrable_sq_of_memLp_Icc hr_lp
  have hint_ru : IntervalIntegrable (fun t ↦ 2 * (r t * u t)) MeasureTheory.volume 0 1 :=
    (intervalIntegrable_mul_of_memLp_Icc_of_bdd hr_lp
      (measurable_sum_sotwBasisVec k M δ) (exists_bound_sum_sotwBasisVec k M δ)).const_mul 2
  have hint_u2 : IntervalIntegrable (fun t ↦ (u t) ^ 2) MeasureTheory.volume 0 1 := by
    have heq : (fun t ↦ (u t) ^ 2) = fun t ↦ u t * u t := funext fun _ ↦ sq _
    rw [heq]
    exact intervalIntegrable_mul_of_bdd (measurable_sum_sotwBasisVec k M δ)
      (exists_bound_sum_sotwBasisVec k M δ) (measurable_sum_sotwBasisVec k M δ)
      (exists_bound_sum_sotwBasisVec k M δ) 0 1
  have hpoint : ∀ t : ℝ,
      (g t - ∑ i : Fin (2 ^ (k - 1) * M), c i * sotwBasisVec k M i t) ^ 2 =
        ((r t) ^ 2 + 2 * (r t * u t)) + (u t) ^ 2 := fun t ↦ by
    have hdiff : g t - ∑ i : Fin (2 ^ (k - 1) * M), c i * sotwBasisVec k M i t = r t + u t := by
      dsimp only [r, u, δ]
      rw [sotwApprox_eq_sum_basisVec]
      have hsub_sum : (∑ i : Fin (2 ^ (k - 1) * M),
          (sotwCoeffVec k M g i - c i) * sotwBasisVec k M i t) =
          (∑ i : Fin (2 ^ (k - 1) * M), sotwCoeffVec k M g i * sotwBasisVec k M i t) -
            ∑ i : Fin (2 ^ (k - 1) * M), c i * sotwBasisVec k M i t := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ sub_mul _ _ _
      rw [hsub_sum]
      ring
    rw [hdiff]
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_add (hint_r2.add hint_ru) hint_u2,
    intervalIntegral.integral_add hint_r2 hint_ru, intervalIntegral.integral_const_mul]
  have horth : (∫ t in (0 : ℝ)..1, r t * u t) = 0 :=
    integral_sub_sotwApprox_mul_sum_sotwBasisVec hk hg δ
  rw [horth, mul_zero, add_zero]

/-- Pythagorean identity for the SOTW orthogonal projection in `L²[0, 1]`: for `1 ≤ k` and
`g ∈ L²[0, 1]`, `‖g - sotwApprox k M g‖₂² + ‖sotwApprox k M g‖₂² = ‖g‖₂²`. -/
theorem integral_sub_sotwApprox_sq_add {k M : ℕ} (hk : 1 ≤ k) {g : ℝ → ℝ}
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    (∫ t in (0 : ℝ)..1, (g t - sotwApprox k M g t) ^ 2) +
        (∫ t in (0 : ℝ)..1, (sotwApprox k M g t) ^ 2) =
      ∫ t in (0 : ℝ)..1, (g t) ^ 2 := by
  have h0 := integral_sub_sum_sotwBasisVec_sq_decomp (M := M) hk hg 0
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at h0
  have heq : (fun t ↦ (∑ i : Fin (2 ^ (k - 1) * M),
      sotwCoeffVec k M g i * sotwBasisVec k M i t) ^ 2) =
      fun t ↦ (sotwApprox k M g t) ^ 2 := by
    ext t
    rw [sotwApprox_eq_sum_basisVec]
  rw [heq] at h0
  exact h0.symm

/-- `L²[0, 1]` best-approximation optimality of `sotwApprox k M g`: for `1 ≤ k`, `g ∈ L²[0, 1]`,
and every coefficient vector `c : Fin (2 ^ (k - 1) * M) → ℝ`, `sotwApprox k M g` minimizes the
squared `L²[0, 1]` error over the SOTW subspace. -/
theorem integral_sub_sotwApprox_sq_le {k M : ℕ} (hk : 1 ≤ k) {g : ℝ → ℝ}
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (c : Fin (2 ^ (k - 1) * M) → ℝ) :
    (∫ t in (0 : ℝ)..1, (g t - sotwApprox k M g t) ^ 2) ≤
      ∫ t in (0 : ℝ)..1,
        (g t - ∑ i : Fin (2 ^ (k - 1) * M), c i * sotwBasisVec k M i t) ^ 2 := by
  rw [integral_sub_sum_sotwBasisVec_sq_decomp hk hg c]
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1,
      (∑ i : Fin (2 ^ (k - 1) * M), (sotwCoeffVec k M g i - c i) * sotwBasisVec k M i t) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ sq_nonneg _
  linarith

/-- Uniqueness of the optimal SOTW coefficient vector: for `1 ≤ k` and `g ∈ L²[0, 1]`, a
linear combination `∑ i, c i * sotwBasisVec k M i` attains the minimum squared `L²[0, 1]` error if
and only if `c = sotwCoeffVec k M g`. -/
theorem integral_sub_sum_sotwBasisVec_sq_eq_iff {k M : ℕ} (hk : 1 ≤ k) {g : ℝ → ℝ}
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (c : Fin (2 ^ (k - 1) * M) → ℝ) :
    (∫ t in (0 : ℝ)..1,
      (g t - ∑ i : Fin (2 ^ (k - 1) * M), c i * sotwBasisVec k M i t) ^ 2) =
      (∫ t in (0 : ℝ)..1, (g t - sotwApprox k M g t) ^ 2) ↔
      c = sotwCoeffVec k M g := by
  rw [integral_sub_sum_sotwBasisVec_sq_decomp hk hg c]
  constructor
  · intro heq
    have hzero : (∫ t in (0 : ℝ)..1,
        (∑ i : Fin (2 ^ (k - 1) * M),
          (sotwCoeffVec k M g i - c i) * sotwBasisVec k M i t) ^ 2) = 0 := by linarith
    let δ : Fin (2 ^ (k - 1) * M) → ℝ := sotwCoeffVec k M g - c
    have hquad : star δ ⬝ᵥ (sotwGramMatrix k M *ᵥ δ) = 0 := by
      simp only [star_trivial]
      rw [dotProduct_sotwGramMatrix_mulVec]
      simpa only [δ, Pi.sub_apply, sq] using hzero
    by_contra hne
    have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hpos := (sotwGramMatrix_posDef hk).dotProduct_mulVec_pos hδ_ne
    linarith
  · rintro rfl
    simp

/-- Dyadic step-function comparison bound: whenever `1 ≤ k` and `1 ≤ M` (so the order-`0` Haar/step
wavelets `W_{n, 0}` belong to the SOTW span), the squared `L²[0, 1]` error of `sotwApprox k M g`
is bounded above by that of any dyadic step combination
`∑ n : Fin (2 ^ (k - 1)), w n * sotwWavelet k (n.1 + 1) 0`. -/
theorem integral_sub_sotwApprox_sq_le_step {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) {g : ℝ → ℝ}
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (w : Fin (2 ^ (k - 1)) → ℝ) :
    (∫ t in (0 : ℝ)..1, (g t - sotwApprox k M g t) ^ 2) ≤
      ∫ t in (0 : ℝ)..1,
        (g t - ∑ n : Fin (2 ^ (k - 1)), w n * sotwWavelet k (n.1 + 1) 0 t) ^ 2 := by
  let m0 : Fin M := ⟨0, hM⟩
  let c : Fin (2 ^ (k - 1) * M) → ℝ := fun i ↦
    if (finProdFinEquiv.symm i).2.1 = 0 then w (finProdFinEquiv.symm i).1 else 0
  have hsum_eq : ∀ t : ℝ,
      (∑ i : Fin (2 ^ (k - 1) * M), c i * sotwBasisVec k M i t) =
        ∑ n : Fin (2 ^ (k - 1)), w n * sotwWavelet k (n.1 + 1) 0 t := fun t ↦ by
    rw [← finProdFinEquiv.sum_comp (fun i ↦ c i * sotwBasisVec k M i t), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_eq_single m0]
    · simp only [c, m0, Equiv.symm_apply_apply, sotwBasisVec_finProdFinEquiv, ↓reduceIte]
    · intro m _ hmm0
      have hm_ne : m.1 ≠ 0 := fun h0 ↦ hmm0 (Fin.ext h0)
      simp only [c, Equiv.symm_apply_apply, hm_ne, ↓reduceIte, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ m0) hnot
  simpa only [hsum_eq] using integral_sub_sotwApprox_sq_le hk hg c

/-! ### Concrete Function-Approximation Benchmark Examples -/

/-- The cardinal-sine test function `g(t) = sin t / t` (continuously extended by `g(0) = 1` at the
origin). -/
noncomputable def sincTestFun (t : ℝ) : ℝ :=
  if t = 0 then 1 else Real.sin t / t

/-- Unfolding equation for `sincTestFun`. -/
theorem sincTestFun_def (t : ℝ) :
    sincTestFun t = if t = 0 then 1 else Real.sin t / t := by
  rfl

/-- Value `sincTestFun 0 = 1` at the removable singularity `t = 0`. -/
@[simp]
theorem sincTestFun_zero : sincTestFun 0 = 1 := by
  simp [sincTestFun]

/-- Evaluation `sincTestFun t = sin t / t` away from `t = 0`. -/
theorem sincTestFun_of_ne_zero {t : ℝ} (ht : t ≠ 0) : sincTestFun t = Real.sin t / t := by
  rw [sincTestFun_def, ite_eq_right_iff]
  exact fun h ↦ absurd h ht

/-- Global continuity of `sincTestFun` on `ℝ`. -/
theorem continuous_sincTestFun : Continuous sincTestFun := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    have hderiv : HasDerivAt Real.sin 1 0 := by
      simpa using Real.hasDerivAt_sin 0
    have hslope := hderiv.tendsto_slope_zero
    rw [ContinuousAt, sincTestFun_zero, Filter.tendsto_iff_forall_eventually_mem]
    intro s hs
    have hev := Filter.tendsto_iff_forall_eventually_mem.mp hslope s hs
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with x hx
    by_cases hx0 : x = 0
    · subst hx0
      rw [sincTestFun_zero]
      exact mem_of_mem_nhds hs
    · rw [sincTestFun_of_ne_zero hx0]
      have hval : x⁻¹ • (Real.sin (0 + x) - Real.sin 0) = Real.sin x / x := by
        simp [smul_eq_mul, div_eq_inv_mul]
      have hmem := hx hx0
      rwa [hval] at hmem
  · have hopen : IsOpen ({0}ᶜ : Set ℝ) := isOpen_compl_singleton
    have hcont_on : ContinuousOn (fun x : ℝ ↦ Real.sin x / x) ({0}ᶜ : Set ℝ) :=
      Real.continuous_sin.continuousOn.div continuousOn_id fun x hx ↦ hx
    have hcont_at : ContinuousAt (fun x : ℝ ↦ Real.sin x / x) t :=
      hcont_on.continuousAt (hopen.mem_nhds ht)
    refine hcont_at.congr ?_
    filter_upwards [hopen.mem_nhds ht] with x hx
    exact (sincTestFun_of_ne_zero hx).symm

/-- Continuity of `sincTestFun` on `[0, 1]`. -/
theorem continuousOn_sincTestFun : ContinuousOn sincTestFun (Set.Icc 0 1) :=
  continuous_sincTestFun.continuousOn

/-- Membership of `sincTestFun` in `L²[0, 1]`. -/
theorem memLp_sincTestFun :
    MeasureTheory.MemLp sincTestFun 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  memLp_of_continuousOn_Icc continuousOn_sincTestFun

/-- Optimal `L²[0, 1]` approximation property for `sincTestFun` at resolution `k = 1` and
truncation order `M = 5`. -/
theorem integral_sub_sotwApprox_sincTestFun_sq_le (c : Fin (2 ^ (1 - 1) * 5) → ℝ) :
    (∫ t in (0 : ℝ)..1, (sincTestFun t - sotwApprox 1 5 sincTestFun t) ^ 2) ≤
      ∫ t in (0 : ℝ)..1,
        (sincTestFun t - ∑ i : Fin (2 ^ (1 - 1) * 5), c i * sotwBasisVec 1 5 i t) ^ 2 :=
  integral_sub_sotwApprox_sq_le le_rfl memLp_sincTestFun c

/-- The logarithmic singularity test function `g(t) = t * log t` (taking `0` at `t = 0` and
`t = 1`). -/
@[expose] noncomputable def entropyTestFun (t : ℝ) : ℝ :=
  t * Real.log t

/-- Unfolding equation for `entropyTestFun`. -/
theorem entropyTestFun_def (t : ℝ) : entropyTestFun t = t * Real.log t :=
  rfl

/-- Pointwise evaluation of `entropyTestFun`. -/
@[simp, grind =]
theorem entropyTestFun_apply (t : ℝ) : entropyTestFun t = t * Real.log t :=
  rfl

/-- Evaluation `entropyTestFun 0 = 0`. -/
theorem entropyTestFun_zero : entropyTestFun 0 = 0 := by
  simp

/-- Evaluation `entropyTestFun 1 = 0`. -/
theorem entropyTestFun_one : entropyTestFun 1 = 0 := by
  simp

/-- Evaluation `entropyTestFun (exp x) = x * exp x` on positive reals `t = exp x`. -/
theorem entropyTestFun_exp (x : ℝ) : entropyTestFun (Real.exp x) = x * Real.exp x := by
  simp [mul_comm]

/-- Global continuity of `entropyTestFun` (`t ↦ t * log t`). -/
theorem continuous_entropyTestFun : Continuous entropyTestFun :=
  Real.continuous_mul_log

/-- Continuity of `entropyTestFun` on `[0, 1]`. -/
theorem continuousOn_entropyTestFun : ContinuousOn entropyTestFun (Set.Icc 0 1) :=
  continuous_entropyTestFun.continuousOn

/-- Membership of `entropyTestFun` in `L²[0, 1]`. -/
theorem memLp_entropyTestFun :
    MeasureTheory.MemLp entropyTestFun 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  memLp_of_continuousOn_Icc continuousOn_entropyTestFun

/-- Optimal `L²[0, 1]` approximation property for `entropyTestFun` at resolution `k = 1` and
truncation order `M = 7`. -/
theorem integral_sub_sotwApprox_entropyTestFun_sq_le (c : Fin (2 ^ (1 - 1) * 7) → ℝ) :
    (∫ t in (0 : ℝ)..1, (entropyTestFun t - sotwApprox 1 7 entropyTestFun t) ^ 2) ≤
      ∫ t in (0 : ℝ)..1,
        (entropyTestFun t - ∑ i : Fin (2 ^ (1 - 1) * 7), c i * sotwBasisVec 1 7 i t) ^ 2 :=
  integral_sub_sotwApprox_sq_le le_rfl memLp_entropyTestFun c

end Papers.arxiv_2506_14814
