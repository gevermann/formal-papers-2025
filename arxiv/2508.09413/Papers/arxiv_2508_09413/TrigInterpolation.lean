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

public import PaperLib.NumericalAnalysis.Collocation.SineInterpolation
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic

/-!
# One- and Two-Dimensional Trigonometric Interpolation on Non-Periodic Functions

This module formalizes the one-dimensional and two-dimensional trigonometric interpolation theory
under standard Lean axioms, covering odd periodic sine polynomial interpolation via the Discrete
Sine Transform Type I (DST-I) and Complex Inverse Fast Fourier Transform (IFFT), smooth cut-off odd
periodic extensions for non-periodic functions on bounded intervals, two-stage tensor-product 2D
trigonometric interpolation, and normalized grid-set maximum error identities.

## Main declarations

* `Papers.arxiv_2508_09413.periodicGrid`, `Papers.arxiv_2508_09413.sinePoly`,
  `Papers.arxiv_2508_09413.periodicGrid_two_mul_eq_oddPeriodicGridNode`,
  `Papers.arxiv_2508_09413.oddSineCoeff`,
  `Papers.arxiv_2508_09413.oddSineCoeff_eq_oddSineInterpCoeff`,
  `Papers.arxiv_2508_09413.discreteIFFT`,
  `Papers.arxiv_2508_09413.discreteIFFT_zero_im`,
  `Papers.arxiv_2508_09413.discreteIFFT_half_im`,
  `Papers.arxiv_2508_09413.neg_one_pow_mul_oddSineCoeff_eq_two_mul_im_discreteIFFT`: 1D evenly
  spaced grid, sine polynomial, odd sine coefficients, and complex IFFT identity.
* `Papers.arxiv_2508_09413.odd_eval_zero`,
  `Papers.arxiv_2508_09413.odd_periodic_eval_half_period`,
  `Papers.arxiv_2508_09413.oddSineCoeff_eq_sum_discreteSineMode`,
  `Papers.arxiv_2508_09413.sinePoly_oddSineCoeff_periodicGrid`,
  `Papers.arxiv_2508_09413.eq_oddSineCoeff_of_sinePoly_interp`,
  `Papers.arxiv_2508_09413.existsUnique_sinePoly_interp_of_odd_periodic`,
  `Papers.arxiv_2508_09413.existsUnique_sinePoly_interp_pow_two`: symmetry vanishing, DST-I
  reduction, and existence/uniqueness of the degree `M - 1` sine interpolant on `2M` nodes.
* `Papers.arxiv_2508_09413.cutoffOrigin`, `Papers.arxiv_2508_09413.cutoffHalfPeriod`,
  `Papers.arxiv_2508_09413.oddPeriodicExtend`, `Papers.arxiv_2508_09413.nonperiodicSineInterp`,
  `Papers.arxiv_2508_09413.nonperiodicSineInterp_eq_at_shifted_grid`,
  `Papers.arxiv_2508_09413.nonperiodicSineInterp_eq_at_half_grid`: 1D cut-off odd periodic
  extension and exact nodal interpolation on `[s, e]`.
* `Papers.arxiv_2508_09413.IsBiOddPeriodic`, `Papers.arxiv_2508_09413.sinePoly2D`,
  `Papers.arxiv_2508_09413.stage1SineCoeff2D`, `Papers.arxiv_2508_09413.stage2SineCoeff2D`,
  `Papers.arxiv_2508_09413.stage2SineCoeff2D_eq_double_sum`,
  `Papers.arxiv_2508_09413.stage2SineCoeff2D_comm`,
  `Papers.arxiv_2508_09413.existsUnique_sinePoly2D_interp_of_biOddPeriodic`,
  `Papers.arxiv_2508_09413.existsUnique_sinePoly2D_interp_pow_two`: 2D tensor-product sine
  interpolation, two-stage coefficient recovery, commutativity, and uniqueness.
* `Papers.arxiv_2508_09413.oddPeriodicExtend2D`,
  `Papers.arxiv_2508_09413.nonperiodicSineInterp2D`,
  `Papers.arxiv_2508_09413.interpGridSet2D`, `Papers.arxiv_2508_09413.gridNode2D`,
  `Papers.arxiv_2508_09413.extendedGridSet2D`,
  `Papers.arxiv_2508_09413.section2ExtendedGridSet2D`,
  `Papers.arxiv_2508_09413.gridMaxError2D`, `Papers.arxiv_2508_09413.gridMaxError2D_eq_zero`,
  `Papers.arxiv_2508_09413.extendedMaxError2D`,
  `Papers.arxiv_2508_09413.extendedMaxError2D_nonneg`,
  `Papers.arxiv_2508_09413.extendedMaxError2D_pos_of_ne_on_grid`,
  `Papers.arxiv_2508_09413.extendedMaxError2D_self_eq_zero`,
  `Papers.arxiv_2508_09413.extendedMaxError2D_sinePoly2D_eq_zero`,
  `Papers.arxiv_2508_09413.interpGridSet2D_subset_extendedGridSet2D`,
  `Papers.arxiv_2508_09413.extendedGridSet2D_benchmark_nonempty`,
  `Papers.arxiv_2508_09413.benchmark_exp_interp2D_witness`,
  `Papers.arxiv_2508_09413.benchmark_exp_extendedMaxError2D_witness`: 2D non-periodic cut-off
  interpolation, error metrics (`err_g`, `err_e`), `S_g ⊆ S_e`, and `[2, 3]²` witnesses.

## Source correspondence

* `IDE_Fredholm.tex` (`arXiv:2508.09413v1`):
  * Section 2.1, Algorithm `main_thm`, Equations (4)–(6): 1D periodic and non-periodic sine
    interpolation.
  * Section 2.2, Algorithm `alg:dim2`, Table 1: 2D tensor-product
    trigonometric interpolation, `err_g`, `err_e`, and `S_g ⊆ S_e`.
  * Section 2.2 literal TeX conventions (`IDE_Fredholm.tex:128, 131–144, 176`):
    1. *Shifted `[o_i, o_i + b_i]` evaluation vs `[-b_i, b_i]`*: line 128 writes
       `z_{jk} := f(x_j, y_k)` over `[-b_1, b_1] × [-b_2, b_2]` before shifting by `(o_1, o_2)` in
       step 3, and line 176 writes `S_g = {(x_j, y_k), 0 ≤ j, k ≤ 2^q} ∩ [s, e]^2` for the shifted
       nodes `o_i + j (b_i / M_i)` on `[o_i, o_i + b_i]` (unshifted `x_j ∈ [-b_i, 0]` is disjoint
       from `[2, 3]`).
    2. *Cut-off boundary conditions vs step indicator `h_i`*: lines 131–141 display the step
       indicator `1_{[s_i, e_i]}` while line 101 notes a smooth closed-form cut-off; our hypotheses
       `h_i(s_i - δ_i) = 0`, `h_i(e_i + δ_i) = 0`, and `h_i ≡ 1` on `[s_i, e_i]` accommodate both
       smooth cut-offs vanishing at `s_i - δ_i, e_i + δ_i` and the indicator `1_{[s_i, e_i]}`
       (`0 < δ_i`).
    3. *Stage 1 `N_2` columns*: lines 143–144 refer to `C_1` as `M_1 × M_2` (`0 ≤ k < M_2`) before
       transforming along `y` over all `N_2 = 2 M_2` nodes; `stage1SineCoeff2D` and
       `stage2SineCoeff2D` transform over all `N_2` nodes (`Finset.Ioo 0 (2 * M₂)`), matching the
       `N_2 N_1 log_2(N_1)` operation count and `stage2SineCoeff2D_comm`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2508_09413

/-! ### 1. 1D Odd Periodic Sine Interpolation -/

/-- Evenly spaced grid node `x_j = -b + j * (2b / N)` on `[-b, b]`. -/
noncomputable def periodicGrid (b : ℝ) (N : ℕ) (j : ℕ) : ℝ :=
  -b + (j : ℝ) * (2 * b / (N : ℝ))

/-- Definitional unfolding of `periodicGrid`. -/
theorem periodicGrid_def (b : ℝ) (N : ℕ) (j : ℕ) :
    periodicGrid b N j = -b + (j : ℝ) * (2 * b / (N : ℝ)) := by rfl

/-- Pointwise evaluation formula for `periodicGrid`. -/
@[simp, grind =]
theorem periodicGrid_apply (b : ℝ) (N : ℕ) (j : ℕ) :
    periodicGrid b N j = -b + (j : ℝ) * (2 * b / (N : ℝ)) := by rfl

/-- Initial grid node `x_0 = -b`. -/
theorem periodicGrid_zero (b : ℝ) (N : ℕ) : periodicGrid b N 0 = -b := by simp

/-- Midpoint grid node `x_M = 0` on a `2M`-point grid for `1 ≤ M`. -/
theorem periodicGrid_midpoint (b : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    periodicGrid b (2 * M) M = 0 := by
  rw [periodicGrid_def]
  have : (M : ℝ) ≠ 0 := by positivity
  push_cast; field_simp; ring

/-- Symmetry of the `2M`-point grid under reflection `k ↦ 2M - k`. -/
theorem periodicGrid_two_mul_sub (b : ℝ) {M k : ℕ} (hM : 1 ≤ M) (hk : k ≤ 2 * M) :
    periodicGrid b (2 * M) (2 * M - k) = -periodicGrid b (2 * M) k := by
  rw [periodicGrid_def, periodicGrid_def, Nat.cast_sub hk]
  have : (M : ℝ) ≠ 0 := by positivity
  push_cast; field_simp; ring

/-- Shifted grid formula `o + periodicGrid b (2M) (M + m) = o + m * (b / M)`. -/
theorem add_periodicGrid_add_mid (o b : ℝ) {M : ℕ} (hM : 1 ≤ M) (m : ℕ) :
    o + periodicGrid b (2 * M) (M + m) = o + (m : ℝ) * (b / (M : ℝ)) := by
  rw [periodicGrid_def]
  have : (M : ℝ) ≠ 0 := by positivity
  push_cast; field_simp; ring

/-- Bridge lemma linking `periodicGrid b (2 * M) k` to `SineCollocation.oddPeriodicGridNode`. -/
theorem periodicGrid_two_mul_eq_oddPeriodicGridNode (b : ℝ) (M k : ℕ) :
    periodicGrid b (2 * M) k = SineCollocation.oddPeriodicGridNode b M k := by
  simp only [periodicGrid_def, SineCollocation.oddPeriodicGridNode_def, Nat.cast_mul,
    Nat.cast_ofNat]

/-- Odd trigonometric sine polynomial `f_M(x) = ∑_{0 ≤ j < M - 1} a_j sin((j + 1) π x / b)`. -/
public noncomputable abbrev sinePoly := SineCollocation.sinePoly

/-- Definitional unfolding of `sinePoly`. -/
theorem sinePoly_def (b : ℝ) (M : ℕ) (a : Fin (M - 1) → ℝ) :
    sinePoly b M a =
      fun x ↦ ∑ j : Fin (M - 1), a j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * x / b) :=
  SineCollocation.sinePoly_def b M a

/-- Pointwise evaluation formula for `sinePoly`. -/
@[grind =]
theorem sinePoly_apply (b : ℝ) (M : ℕ) (a : Fin (M - 1) → ℝ) (x : ℝ) :
    sinePoly b M a x =
      ∑ j : Fin (M - 1), a j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * x / b) :=
  SineCollocation.sinePoly_apply b M a x

/-- Zero-coefficient sine polynomial vanishes identically. -/
theorem sinePoly_zero_coeff (b : ℝ) (M : ℕ) (x : ℝ) : sinePoly b M 0 x = 0 := by simp

/-- Every `sinePoly b M a` is an odd function on `ℝ`. -/
theorem odd_sinePoly (b : ℝ) (M : ℕ) (a : Fin (M - 1) → ℝ) :
    Function.Odd (sinePoly b M a) :=
  SineCollocation.odd_sinePoly b M a

/-- Every `sinePoly b M a` is `2b`-periodic whenever `b ≠ 0`. -/
theorem periodic_sinePoly {b : ℝ} (hb : b ≠ 0) (M : ℕ) (a : Fin (M - 1) → ℝ) :
    Function.Periodic (sinePoly b M a) (2 * b) :=
  SineCollocation.periodic_sinePoly hb M a

/-- Every `sinePoly b M a` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_sinePoly (b : ℝ) (M : ℕ) (a : Fin (M - 1) → ℝ) :
    ContDiff ℝ ⊤ (sinePoly b M a) :=
  SineCollocation.contDiff_sinePoly b M a

/-- Any odd function on `ℝ` vanishes at `0`. -/
theorem odd_eval_zero {f : ℝ → ℝ} (hf : Function.Odd f) : f 0 = 0 := by
  have h := hf 0; simp only [neg_zero] at h; linarith

/-- Any odd `2b`-periodic function vanishes at `b`. -/
theorem odd_periodic_eval_half_period {f : ℝ → ℝ} {b : ℝ}
    (hf_odd : Function.Odd f) (hf_per : Function.Periodic f (2 * b)) : f b = 0 := by
  have h1 : f (-b + 2 * b) = f (-b) := hf_per (-b)
  rw [show -b + 2 * b = b by ring, hf_odd b] at h1
  linarith

/-- Any odd `2b`-periodic function vanishes at `-b`. -/
private lemma odd_periodic_eval_neg_half_period {f : ℝ → ℝ} {b : ℝ}
    (hf_odd : Function.Odd f) (hf_per : Function.Periodic f (2 * b)) : f (-b) = 0 := by
  rw [hf_odd b, odd_periodic_eval_half_period hf_odd hf_per, neg_zero]

/-- Sine basis mode evaluated at `periodicGrid b (2M) k`. -/
theorem sin_periodicGrid_two_mul {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M) (j k : ℕ) :
    Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * periodicGrid b (2 * M) k / b) =
      (-1 : ℝ) ^ (j + 1) *
        Real.sin (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * (k : ℝ) / (2 * (M : ℝ))) := by
  rw [periodicGrid_def]
  have : (M : ℝ) ≠ 0 := by positivity
  have harg : (((j + 1 : ℕ) : ℝ) * Real.pi * (-b + (k : ℝ) * (2 * b / ((2 * M : ℕ) : ℝ))) / b) =
      2 * Real.pi * ((j + 1 : ℕ) : ℝ) * (k : ℝ) / (2 * (M : ℝ)) -
        ((j + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast; field_simp; ring
  rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; ring

private lemma sin_two_pi_eq_discreteSineMode {M : ℕ} (hM : 1 ≤ M) (j k : Fin (M - 1)) :
    Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) / (2 * (M : ℝ))) =
      Matrix.discreteSineMode (M - 1) k j := by
  rw [Matrix.discreteSineMode_apply]
  have : (M : ℝ) ≠ 0 := by positivity
  have hMsub : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by rw [Nat.cast_sub hM]; push_cast; ring
  rw [hMsub]; congr 1; push_cast; field_simp

private lemma discreteSineMode_symm_apply (m : ℕ) (j k : Fin m) :
    Matrix.discreteSineMode m j k = Matrix.discreteSineMode m k j := by
  simp only [Matrix.discreteSineMode_apply, mul_comm (k.1 + 1)]

private lemma neg_one_pow_sq_mul (n : ℕ) (x : ℝ) :
    (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * x) = x := by
  rw [← mul_assoc, ← mul_pow]; norm_num

/-- Evaluation of `sinePoly b M a` at interior grid node `k + 1` (`0 ≤ k < M - 1`). -/
theorem sinePoly_periodicGrid_succ {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (a : Fin (M - 1) → ℝ) (k : Fin (M - 1)) :
    sinePoly b M a (periodicGrid b (2 * M) (k.1 + 1)) =
      ∑ j : Fin (M - 1),
        ((-1 : ℝ) ^ (j.1 + 1) * a j) * Matrix.discreteSineMode (M - 1) k j := by
  rw [sinePoly_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sin_periodicGrid_two_mul hb hM j.1 (k.1 + 1), sin_two_pi_eq_discreteSineMode hM j k]; ring

/-- Odd sine interpolation coefficient `a_j` (indexed by `j : Fin (M - 1)` for mode `j + 1`). -/
noncomputable def oddSineCoeff (M : ℕ) (y : ℕ → ℝ) (j : Fin (M - 1)) : ℝ :=
  (2 / (2 * (M : ℝ))) *
    ∑ k ∈ Finset.Ioo 0 (2 * M),
      (-1 : ℝ) ^ (j.1 + 1) * y k *
        Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (k : ℝ) / (2 * (M : ℝ)))

/-- Definitional unfolding of `oddSineCoeff`. -/
theorem oddSineCoeff_def (M : ℕ) (y : ℕ → ℝ) (j : Fin (M - 1)) :
    oddSineCoeff M y j = (2 / (2 * (M : ℝ))) * ∑ k ∈ Finset.Ioo 0 (2 * M), (-1 : ℝ) ^ (j.1 + 1) *
      y k * Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (k : ℝ) / (2 * (M : ℝ))) := by rfl

/-- Entry formula for `oddSineCoeff`. -/
@[simp, grind =]
theorem oddSineCoeff_apply (M : ℕ) (y : ℕ → ℝ) (j : Fin (M - 1)) :
    oddSineCoeff M y j = (2 / (2 * (M : ℝ))) * ∑ k ∈ Finset.Ioo 0 (2 * M), (-1 : ℝ) ^ (j.1 + 1) *
      y k * Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (k : ℝ) / (2 * (M : ℝ))) := by rfl

/-- Bridge lemma linking `oddSineCoeff` to `SineCollocation.oddSineInterpCoeff`. -/
theorem oddSineCoeff_eq_oddSineInterpCoeff (M : ℕ) (y : ℕ → ℝ) (j : Fin (M - 1)) :
    oddSineCoeff M y j =
      SineCollocation.oddSineInterpCoeff M (fun k : Fin (2 * M) ↦ y k.1) j := by
  have hM : 1 ≤ M := by have := j.isLt; omega
  rw [oddSineCoeff_def, SineCollocation.oddSineInterpCoeff_eq_sum_univ]
  have hfin : (∑ k : Fin (2 * M),
      (-1 : ℝ) ^ (j.1 + 1) * y k.1 *
        Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (k.1 : ℝ) / (2 * (M : ℝ)))) =
      ∑ k ∈ Finset.range (2 * M),
        (-1 : ℝ) ^ (j.1 + 1) * y k *
          Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (k : ℝ) / (2 * (M : ℝ))) :=
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (-1 : ℝ) ^ (j.1 + 1) * y k *
      Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (k : ℝ) / (2 * (M : ℝ)))) (2 * M)
  rw [hfin]
  have hrange : Finset.range (2 * M) = insert 0 (Finset.Ioo 0 (2 * M)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, zero_add]

/-- Complex Discrete Inverse Fast Fourier Transform (IFFT) of length `N` for real samples `y`. -/
noncomputable def discreteIFFT (N : ℕ) (y : ℕ → ℝ) (j : ℕ) : ℂ :=
  (1 / (N : ℝ) : ℂ) *
    ∑ k ∈ Finset.range N,
      (y k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ))

/-- Definitional unfolding of `discreteIFFT`. -/
theorem discreteIFFT_def (N : ℕ) (y : ℕ → ℝ) (j : ℕ) :
    discreteIFFT N y j = (1 / (N : ℝ) : ℂ) * ∑ k ∈ Finset.range N,
      (y k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ)) := by rfl

/-- Entry formula for `discreteIFFT`. -/
@[simp, grind =]
theorem discreteIFFT_apply (N : ℕ) (y : ℕ → ℝ) (j : ℕ) :
    discreteIFFT N y j = (1 / (N : ℝ) : ℂ) * ∑ k ∈ Finset.range N,
      (y k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ)) := by rfl

/-- Vanishing of the imaginary part of the zero-frequency IFFT mode `discreteIFFT (2 * M) y 0`. -/
theorem discreteIFFT_zero_im (M : ℕ) (y : ℕ → ℝ) :
    (discreteIFFT (2 * M) y 0).im = 0 := by
  rw [discreteIFFT_def]
  have h1 : (1 / ((2 * M : ℕ) : ℝ) : ℂ) = ((1 / ((2 * M : ℕ) : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h1, Complex.im_ofReal_mul, Complex.im_sum]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one,
    Complex.ofReal_im, Finset.sum_const_zero, mul_zero]

/-- Vanishing of the imaginary part of the Nyquist IFFT mode `discreteIFFT (2 * M) y M`. -/
theorem discreteIFFT_half_im (M : ℕ) (y : ℕ → ℝ) :
    (discreteIFFT (2 * M) y M).im = 0 := by
  rw [discreteIFFT_def]
  have h1 : (1 / ((2 * M : ℕ) : ℝ) : ℂ) = ((1 / ((2 * M : ℕ) : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h1, Complex.im_ofReal_mul, Complex.im_sum]
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  · have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM0
    have hsum : ∑ k ∈ Finset.range (2 * M),
        ((y k : ℂ) * Complex.exp
          (2 * Real.pi * Complex.I * (M : ℂ) * (k : ℂ) / ((2 * M : ℕ) : ℂ))).im = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [show 2 * Real.pi * Complex.I * (M : ℂ) * (k : ℂ) / ((2 * M : ℕ) : ℂ) =
          (((k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I by
        push_cast; field_simp [hM_ne],
        Complex.im_ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add,
        Real.sin_nat_mul_pi, mul_zero]
    rw [hsum, mul_zero]

/-- Complex IFFT representation of `oddSineCoeff`:
`(-1)^(j + 1) * a_j = 2 * Im(IFFT_{2M}(y)_{j + 1})`. -/
theorem neg_one_pow_mul_oddSineCoeff_eq_two_mul_im_discreteIFFT
    {M : ℕ} (hM : 1 ≤ M) (y : ℕ → ℝ) (j : Fin (M - 1)) :
    (-1 : ℝ) ^ (j.1 + 1) * oddSineCoeff M y j =
      2 * (discreteIFFT (2 * M) y (j.1 + 1)).im := by
  rw [oddSineCoeff_def, discreteIFFT_def]
  have h1 : (1 / ((2 * M : ℕ) : ℝ) : ℂ) = ((1 / (2 * (M : ℝ)) : ℝ) : ℂ) := by
    rw [show ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) by push_cast; ring]; push_cast; rfl
  rw [h1, Complex.im_ofReal_mul, Complex.im_sum]
  have hterm : ∀ k : ℕ,
      ((y k : ℂ) * Complex.exp
        (2 * Real.pi * Complex.I * ((j.1 + 1 : ℕ) : ℂ) * (k : ℂ) / ((2 * M : ℕ) : ℂ))).im =
      y k * Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (k : ℝ) / (2 * (M : ℝ))) := fun k ↦ by
    let θ : ℝ := 2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (k : ℝ) / (2 * (M : ℝ))
    rw [show 2 * Real.pi * Complex.I * ((j.1 + 1 : ℕ) : ℂ) * (k : ℂ) / ((2 * M : ℕ) : ℂ) =
        (θ : ℂ) * Complex.I by dsimp [θ]; push_cast; ring,
      Complex.im_ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  simp_rw [hterm]
  have hrange : Finset.range (2 * M) = insert 0 (Finset.Ioo 0 (2 * M)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [hrange, Finset.sum_insert (by simp),
    show y 0 * Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * ((0 : ℕ) : ℝ) / (2 * (M : ℝ))) = 0 by
      norm_num,
    zero_add, mul_left_comm, Finset.mul_sum]
  simp_rw [mul_assoc, neg_one_pow_sq_mul]; ring

/-- Half-range DST-I reduction of `oddSineCoeff` for odd-symmetric samples `y (2M - k) = -y k`. -/
theorem oddSineCoeff_eq_sum_discreteSineMode {M : ℕ} (hM : 1 ≤ M) (y : ℕ → ℝ)
    (hy_symm : ∀ k, 0 < k → k < M → y (2 * M - k) = -y k) (j : Fin (M - 1)) :
    oddSineCoeff M y j =
      (2 / (M : ℝ)) *
        ∑ k : Fin (M - 1),
          (-1 : ℝ) ^ (j.1 + 1) * y (k.1 + 1) * Matrix.discreteSineMode (M - 1) j k := by
  rw [oddSineCoeff_def]
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  let term : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (j.1 + 1) * y k *
    Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (k : ℝ) / (2 * (M : ℝ)))
  change (2 / (2 * (M : ℝ))) * ∑ k ∈ Finset.Ioo 0 (2 * M), term k = _
  have hpart : Finset.Ioo 0 (2 * M) = insert M (Finset.Ioo 0 M ∪ Finset.Ioo M (2 * M)) := by
    ext k; simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_union]; omega
  rw [hpart, Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_Ioo]; omega),
    Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      simp only [Finset.mem_Ioo] at hk1 hk2; omega),
    show term M = 0 by
      dsimp [term]
      rw [show 2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (M : ℝ) / (2 * (M : ℝ)) =
        ((j.1 + 1 : ℕ) : ℝ) * Real.pi by field_simp, Real.sin_nat_mul_pi, mul_zero],
    zero_add]
  have hupper : ∑ k ∈ Finset.Ioo M (2 * M), term k = ∑ k ∈ Finset.Ioo 0 M, term k := by
    refine Finset.sum_bij (fun k _ ↦ 2 * M - k)
      (fun k hk ↦ by simp only [Finset.mem_Ioo] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by simp only [Finset.mem_Ioo] at hk₁ hk₂; omega)
      (fun r hr ↦ ⟨2 * M - r, by simp only [Finset.mem_Ioo] at hr ⊢; omega,
        by simp only [Finset.mem_Ioo] at hr; omega⟩) (fun k hk ↦ ?_)
    simp only [Finset.mem_Ioo] at hk
    have hsym := hy_symm (2 * M - k) (by omega) (by omega)
    rw [show 2 * M - (2 * M - k) = k by omega] at hsym
    have hcast : ((2 * M - k : ℕ) : ℝ) = 2 * (M : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    dsimp [term]
    rw [show 2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (k : ℝ) / (2 * (M : ℝ)) =
        -(2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * ((2 * M - k : ℕ) : ℝ) / (2 * (M : ℝ))) +
          ((j.1 + 1 : ℕ) : ℝ) * (2 * Real.pi) by rw [hcast]; field_simp; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_neg, hsym]; ring
  rw [hupper, ← two_mul]
  have hfin : ∑ k ∈ Finset.Ioo 0 M, term k = ∑ k : Fin (M - 1),
      (-1 : ℝ) ^ (j.1 + 1) * y (k.1 + 1) * Matrix.discreteSineMode (M - 1) j k := by
    refine Finset.sum_bij (fun k hk ↦ ⟨k - 1, by simp only [Finset.mem_Ioo] at hk; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have h := congr_arg Fin.val heq; simp only [Finset.mem_Ioo] at hk₁ hk₂; dsimp at h; omega)
      (fun r _ ↦ ⟨r.1 + 1, by simp only [Finset.mem_Ioo]; omega, by ext; simp⟩) (fun k hk ↦ ?_)
    simp only [Finset.mem_Ioo] at hk
    have hmode := sin_two_pi_eq_discreteSineMode hM j ⟨k - 1, by omega⟩
    dsimp only [term] at hmode ⊢; rw [show (k - 1) + 1 = k by omega] at hmode ⊢
    rw [hmode, discreteSineMode_symm_apply]
  rw [hfin]; field_simp

private lemma sinePoly_neg_halfPeriod (b : ℝ) (M : ℕ) (a : Fin (M - 1) → ℝ) (x : ℝ) :
    sinePoly (-b) M a (-x) = sinePoly b M a x := by
  simp only [sinePoly_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show ((j.1 + 1 : ℕ) : ℝ) * Real.pi * (-x) / (-b) =
    ((j.1 + 1 : ℕ) : ℝ) * Real.pi * x / b by ring]

private lemma periodicGrid_neg_halfPeriod (b : ℝ) (N k : ℕ) :
    periodicGrid (-b) N k = -periodicGrid b N k := by
  simp only [periodicGrid_apply]; ring

private lemma sinePoly_oddSineCoeff_periodicGrid_pos {b : ℝ} (hb : 0 < b) {M : ℕ} (hM : 1 ≤ M)
    {f : ℝ → ℝ} (hf_odd : Function.Odd f) (hf_per : Function.Periodic f (2 * b))
    {k : ℕ} (hk : k < 2 * M) :
    sinePoly b M (oddSineCoeff M (fun r ↦ f (periodicGrid b (2 * M) r)))
      (periodicGrid b (2 * M) k) = f (periodicGrid b (2 * M) k) := by
  have h1 : oddSineCoeff M (fun r ↦ f (periodicGrid b (2 * M) r)) =
      SineCollocation.oddSineInterpCoeff M (fun r ↦ f (periodicGrid b (2 * M) r.1)) := by
    ext j; exact oddSineCoeff_eq_oddSineInterpCoeff M (fun r ↦ f (periodicGrid b (2 * M) r)) j
  rw [h1]
  simpa only [periodicGrid_two_mul_eq_oddPeriodicGridNode] using
    SineCollocation.sinePoly_oddSineInterpCoeff_eq hb hM hf_odd hf_per ⟨k, hk⟩

/-- DST-I inversion: `sinePoly` with `oddSineCoeff` interpolates all `2M` periodic grid nodes of any
odd `2b`-periodic function `f`. -/
theorem sinePoly_oddSineCoeff_periodicGrid {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    {f : ℝ → ℝ} (hf_odd : Function.Odd f) (hf_per : Function.Periodic f (2 * b))
    {k : ℕ} (hk : k < 2 * M) :
    sinePoly b M (oddSineCoeff M (fun r ↦ f (periodicGrid b (2 * M) r)))
      (periodicGrid b (2 * M) k) = f (periodicGrid b (2 * M) k) := by
  rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
  · let g : ℝ → ℝ := fun x ↦ f (-x)
    have hg_odd : Function.Odd g := fun x ↦ by simp [g, hf_odd (-x)]
    have hg_per : Function.Periodic g (2 * (-b)) := fun x ↦ by
      simpa only [g, show -(x + 2 * (-b)) = -x + 2 * b by ring] using hf_per (-x)
    have hpos := sinePoly_oddSineCoeff_periodicGrid_pos (neg_pos.mpr hb_neg) hM hg_odd hg_per hk
    simpa only [g, periodicGrid_neg_halfPeriod, neg_neg, sinePoly_neg_halfPeriod] using hpos
  · exact sinePoly_oddSineCoeff_periodicGrid_pos hb_pos hM hf_odd hf_per hk

private lemma eq_oddSineCoeff_of_sinePoly_interp_pos {b : ℝ} (hb : 0 < b) {M : ℕ} (hM : 1 ≤ M)
    {y : ℕ → ℝ} {a : Fin (M - 1) → ℝ}
    (hinterp : ∀ k < 2 * M, sinePoly b M a (periodicGrid b (2 * M) k) = y k) :
    a = oddSineCoeff M y := by
  have huniq := SineCollocation.existsUnique_sinePoly_interp_of_odd_periodic hb hM
    (odd_sinePoly b M a) (periodic_sinePoly hb.ne' M a)
  have ha_eq : a = oddSineCoeff M (fun r ↦ sinePoly b M a (periodicGrid b (2 * M) r)) := by
    funext j
    rw [oddSineCoeff_eq_oddSineInterpCoeff]
    have h1 : a = SineCollocation.oddSineInterpCoeff M
        (fun r ↦ sinePoly b M a (SineCollocation.oddPeriodicGridNode b M r.1)) :=
      huniq.unique (y₁ := a) (fun _ ↦ rfl) (SineCollocation.sinePoly_oddSineInterpCoeff_eq hb hM
        (odd_sinePoly b M a) (periodic_sinePoly hb.ne' M a))
    simpa only [← periodicGrid_two_mul_eq_oddPeriodicGridNode] using congr_fun h1 j
  rw [ha_eq]
  funext j
  simp only [oddSineCoeff_def]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [hinterp r (Finset.mem_Ioo.mp hr).2]

/-- Uniqueness of sine polynomial coefficients from nodal values on the `2M`-point grid. -/
theorem eq_oddSineCoeff_of_sinePoly_interp {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    {y : ℕ → ℝ} {a : Fin (M - 1) → ℝ}
    (_hy_symm : ∀ k, 0 < k → k < M → y (2 * M - k) = -y k)
    (hinterp : ∀ k < 2 * M, sinePoly b M a (periodicGrid b (2 * M) k) = y k) :
    a = oddSineCoeff M y := by
  rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
  · refine eq_oddSineCoeff_of_sinePoly_interp_pos (neg_pos.mpr hb_neg) hM fun k hk ↦ ?_
    rw [periodicGrid_neg_halfPeriod, sinePoly_neg_halfPeriod]
    exact hinterp k hk
  · exact eq_oddSineCoeff_of_sinePoly_interp_pos hb_pos hM hinterp

/-- Existence and uniqueness of the degree `M - 1` odd sine polynomial interpolating any odd
`2b`-periodic function `f` at all `2M` evenly spaced grid nodes on `[-b, b]`. -/
theorem existsUnique_sinePoly_interp_of_odd_periodic {b : ℝ} (hb : 0 < b) {M : ℕ} (hM : 1 ≤ M)
    {f : ℝ → ℝ} (hf_odd : Function.Odd f) (hf_per : Function.Periodic f (2 * b)) :
    ∃! a : Fin (M - 1) → ℝ,
      ∀ k < 2 * M, sinePoly b M a (periodicGrid b (2 * M) k) = f (periodicGrid b (2 * M) k) := by
  rcases SineCollocation.existsUnique_sinePoly_interp_of_odd_periodic hb hM hf_odd hf_per with
    ⟨a, ha, huniq⟩
  refine ⟨a, fun k hk ↦ ?_, fun c hc ↦ huniq c fun k ↦ ?_⟩
  · simpa only [periodicGrid_two_mul_eq_oddPeriodicGridNode] using ha ⟨k, hk⟩
  · simpa only [← periodicGrid_two_mul_eq_oddPeriodicGridNode] using hc k.1 k.2

/-- Power-of-two specialization (`M = 2^q`, `N = 2^(q + 1)` for `1 ≤ q`) of unique odd periodic
sine interpolation. -/
theorem existsUnique_sinePoly_interp_pow_two {b : ℝ} (hb : 0 < b) {q : ℕ} (hq : 1 ≤ q)
    {f : ℝ → ℝ} (hf_odd : Function.Odd f) (hf_per : Function.Periodic f (2 * b)) :
    ∃! a : Fin (2 ^ q - 1) → ℝ,
      ∀ k < 2 ^ (q + 1),
        sinePoly b (2 ^ q) a (periodicGrid b (2 ^ (q + 1)) k) =
          f (periodicGrid b (2 ^ (q + 1)) k) := by
  have hM : 1 ≤ 2 ^ q := le_trans (by decide : 1 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hq)
  rw [show 2 ^ (q + 1) = 2 * 2 ^ q by ring]
  exact existsUnique_sinePoly_interp_of_odd_periodic hb hM hf_odd hf_per

/-! ### 2. 1D Non-Periodic Cut-Off Trigonometric Interpolation -/

/-- Shifted origin `o = s - δ` for cut-off odd periodic extension of `[s, e]`. -/
def cutoffOrigin (s δ : ℝ) : ℝ := s - δ

/-- Definitional unfolding of `cutoffOrigin`. -/
theorem cutoffOrigin_def (s δ : ℝ) : cutoffOrigin s δ = s - δ := by rfl

/-- Evaluation formula for `cutoffOrigin`. -/
@[simp, grind =]
theorem cutoffOrigin_apply (s δ : ℝ) : cutoffOrigin s δ = s - δ := by rfl

/-- Half-period `b = e + δ - o` for cut-off odd periodic extension of `[s, e]`. -/
def cutoffHalfPeriod (s e δ : ℝ) : ℝ := e + δ - cutoffOrigin s δ

/-- Definitional unfolding of `cutoffHalfPeriod`. -/
theorem cutoffHalfPeriod_def (s e δ : ℝ) :
    cutoffHalfPeriod s e δ = e + δ - cutoffOrigin s δ := by rfl

/-- Evaluation formula for `cutoffHalfPeriod`. -/
@[simp, grind =]
theorem cutoffHalfPeriod_apply (s e δ : ℝ) :
    cutoffHalfPeriod s e δ = e + δ - cutoffOrigin s δ := by rfl

/-- Algebraic simplification `cutoffHalfPeriod s e δ = e - s + 2 * δ`. -/
theorem cutoffHalfPeriod_eq (s e δ : ℝ) : cutoffHalfPeriod s e δ = e - s + 2 * δ := by
  rw [cutoffHalfPeriod_def, cutoffOrigin_def]; ring

/-- Strict positivity of `cutoffHalfPeriod s e δ` when `s < e` and `0 < δ`. -/
theorem cutoffHalfPeriod_pos {s e δ : ℝ} (hse : s < e) (hδ : 0 < δ) :
    0 < cutoffHalfPeriod s e δ := by rw [cutoffHalfPeriod_eq]; linarith

/-- Canonical odd `2b`-periodic extension of a function `F : ℝ → ℝ` from `[0, b]` to `ℝ`, wrapping
`x` into `[-b, b)` via `x - 2b * ⌊(x + b) / (2b)⌋`. -/
public noncomputable abbrev oddPeriodicExtend := SineCollocation.oddPeriodicExtend

/-- Definitional unfolding of `oddPeriodicExtend`. -/
theorem oddPeriodicExtend_def (b : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    oddPeriodicExtend b F x =
      (let u := x - 2 * b * (⌊(x + b) / (2 * b)⌋ : ℝ)
       if 0 ≤ u then F u else -F (-u)) := by
  change SineCollocation.oddPeriodicExtend b F x = _
  rw [SineCollocation.oddPeriodicExtend_def]; dsimp only; rw [mul_comm (2 * b)]
  split_ifs <;> first | rfl | linarith

/-- `oddPeriodicExtend b F` is `2b`-periodic for every `0 < b`. -/
theorem periodic_oddPeriodicExtend {b : ℝ} (hb : 0 < b) (F : ℝ → ℝ) :
    Function.Periodic (oddPeriodicExtend b F) (2 * b) :=
  SineCollocation.periodic_oddPeriodicExtend hb.ne' F

/-- `oddPeriodicExtend b F` agrees with `F` on `[0, b]` whenever `0 < b` and `F b = 0`. -/
theorem oddPeriodicExtend_eq_on_Icc {b : ℝ} (hb : 0 < b) {F : ℝ → ℝ}
    (hFb : F b = 0) {x : ℝ} (hx : x ∈ Set.Icc 0 b) :
    oddPeriodicExtend b F x = F x :=
  SineCollocation.oddPeriodicExtend_eq_of_mem_Icc hb hFb hx

/-- `oddPeriodicExtend b F` is globally odd on `ℝ` whenever `0 < b`, `F 0 = 0`, and `F b = 0`. -/
theorem odd_oddPeriodicExtend {b : ℝ} (hb : 0 < b) {F : ℝ → ℝ}
    (hF0 : F 0 = 0) (hFb : F b = 0) :
    Function.Odd (oddPeriodicExtend b F) :=
  SineCollocation.odd_oddPeriodicExtend hb hF0 hFb

/-- Cut-off odd sine trigonometric interpolant `\hat{f}_M(x) = F_M(x - o)` on `[s, e]`. -/
noncomputable def nonperiodicSineInterp (s e δ : ℝ) (M : ℕ) (h f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let o := cutoffOrigin s δ
  let b := cutoffHalfPeriod s e δ
  let Fext := oddPeriodicExtend b (fun t ↦ h (t + o) * f (t + o))
  let a := oddSineCoeff M (fun k ↦ Fext (periodicGrid b (2 * M) k))
  sinePoly b M a (x - o)

/-- Definitional unfolding of `nonperiodicSineInterp`. -/
theorem nonperiodicSineInterp_def (s e δ : ℝ) (M : ℕ) (h f : ℝ → ℝ) (x : ℝ) :
    nonperiodicSineInterp s e δ M h f x =
      (let o := cutoffOrigin s δ
       let b := cutoffHalfPeriod s e δ
       let Fext := oddPeriodicExtend b (fun t ↦ h (t + o) * f (t + o))
       let a := oddSineCoeff M (fun k ↦ Fext (periodicGrid b (2 * M) k))
       sinePoly b M a (x - o)) := by rfl

private lemma periodicGrid_mem_Icc_of_add_mem {s e δ : ℝ} (hδ : 0 < δ) (N k : ℕ)
    (hxk : cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) N k ∈ Set.Icc s e) :
    periodicGrid (cutoffHalfPeriod s e δ) N k ∈ Set.Icc 0 (cutoffHalfPeriod s e δ) := by
  rcases hxk with ⟨hxs, hxe⟩; have := cutoffHalfPeriod_eq s e δ; rw [cutoffOrigin_def] at hxs hxe
  exact ⟨by linarith, by linarith⟩

/-- Exact nodal interpolation of `nonperiodicSineInterp` at all shifted `2M`-grid points inside
`[s, e]`. -/
theorem nonperiodicSineInterp_eq_at_shifted_grid {s e δ : ℝ} (hse : s < e) (hδ : 0 < δ)
    {M : ℕ} (hM : 1 ≤ M) {h : ℝ → ℝ} (hh_left : h (s - δ) = 0) (hh_right : h (e + δ) = 0)
    (hh_one : ∀ x ∈ Set.Icc s e, h x = 1) (f : ℝ → ℝ)
    {k : ℕ} (hk : k < 2 * M)
    (hxk : cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k ∈ Set.Icc s e) :
    nonperiodicSineInterp s e δ M h f
      (cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k) =
    f (cutoffOrigin s δ + periodicGrid (cutoffHalfPeriod s e δ) (2 * M) k) := by
  rw [nonperiodicSineInterp_def]
  let o := cutoffOrigin s δ; let b := cutoffHalfPeriod s e δ
  let F : ℝ → ℝ := fun t ↦ h (t + o) * f (t + o)
  have hb : 0 < b := cutoffHalfPeriod_pos hse hδ
  have hF0 : F 0 = 0 := by simp [F, o, hh_left]
  have hFb : F b = 0 := by
    simp [F, show b + o = e + δ by dsimp [b, o]; rw [cutoffHalfPeriod_def]; ring, hh_right]
  dsimp only
  rw [show o + periodicGrid b (2 * M) k - o = periodicGrid b (2 * M) k by ring,
    sinePoly_oddSineCoeff_periodicGrid hb.ne' hM (odd_oddPeriodicExtend hb hF0 hFb)
      (periodic_oddPeriodicExtend hb F) hk,
    oddPeriodicExtend_eq_on_Icc hb hFb (periodicGrid_mem_Icc_of_add_mem hδ (2 * M) k hxk)]
  dsimp [F]; rw [add_comm (periodicGrid b (2 * M) k) o, hh_one _ hxk, one_mul]

private lemma lt_of_add_div_mem_Icc {s e δ : ℝ} (hδ : 0 < δ) {m M : ℕ} (hM : 1 ≤ M) (hm : m ≤ M)
    (hxm : cutoffOrigin s δ + (m : ℝ) * (cutoffHalfPeriod s e δ / (M : ℝ)) ∈ Set.Icc s e) :
    m < M := by
  by_contra hge; have : (M : ℝ) ≠ 0 := by positivity
  rw [show m = M by omega, show cutoffOrigin s δ + (M : ℝ) *
    (cutoffHalfPeriod s e δ / (M : ℝ)) = e + δ by
      rw [cutoffHalfPeriod_def, cutoffOrigin_def]; field_simp; ring] at hxm
  linarith [hxm.2]

/-- Half-grid nodal corollary: for `m ≤ M` such that `o + m * (b / M) ∈ [s, e]`,
`nonperiodicSineInterp` equals `f` at `o + m * (b / M)`. -/
theorem nonperiodicSineInterp_eq_at_half_grid {s e δ : ℝ} (hse : s < e) (hδ : 0 < δ)
    {M : ℕ} (hM : 1 ≤ M) {h : ℝ → ℝ} (hh_left : h (s - δ) = 0) (hh_right : h (e + δ) = 0)
    (hh_one : ∀ x ∈ Set.Icc s e, h x = 1) (f : ℝ → ℝ)
    {m : ℕ} (hm : m ≤ M)
    (hxm : cutoffOrigin s δ + (m : ℝ) * (cutoffHalfPeriod s e δ / (M : ℝ)) ∈ Set.Icc s e) :
    nonperiodicSineInterp s e δ M h f
      (cutoffOrigin s δ + (m : ℝ) * (cutoffHalfPeriod s e δ / (M : ℝ))) =
    f (cutoffOrigin s δ + (m : ℝ) * (cutoffHalfPeriod s e δ / (M : ℝ))) := by
  have hm_lt := lt_of_add_div_mem_Icc hδ hM hm hxm
  rw [← add_periodicGrid_add_mid (cutoffOrigin s δ) (cutoffHalfPeriod s e δ) hM m] at hxm ⊢
  exact nonperiodicSineInterp_eq_at_shifted_grid hse hδ hM hh_left hh_right hh_one f
    (by omega) hxm

/-! ### 3. 2D Tensor-Product Trigonometric Interpolation -/

/-- A function `F : ℝ → ℝ → ℝ` is bi-odd and `(2b₁, 2b₂)`-periodic if it is odd and `2b₁`-periodic
in its first argument and odd and `2b₂`-periodic in its second argument. -/
def IsBiOddPeriodic (b₁ b₂ : ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ y, Function.Odd (fun x ↦ F x y)) ∧
  (∀ y, Function.Periodic (fun x ↦ F x y) (2 * b₁)) ∧
  (∀ x, Function.Odd (fun y ↦ F x y)) ∧
  (∀ x, Function.Periodic (fun y ↦ F x y) (2 * b₂))

/-- Definitional unfolding of `IsBiOddPeriodic`. -/
theorem isBiOddPeriodic_def (b₁ b₂ : ℝ) (F : ℝ → ℝ → ℝ) :
    IsBiOddPeriodic b₁ b₂ F =
      ((∀ y, Function.Odd (fun x ↦ F x y)) ∧
       (∀ y, Function.Periodic (fun x ↦ F x y) (2 * b₁)) ∧
       (∀ x, Function.Odd (fun y ↦ F x y)) ∧
       (∀ x, Function.Periodic (fun y ↦ F x y) (2 * b₂))) := by rfl

/-- Logical characterization of `IsBiOddPeriodic`. -/
@[simp, grind =]
theorem isBiOddPeriodic_iff (b₁ b₂ : ℝ) (F : ℝ → ℝ → ℝ) :
    IsBiOddPeriodic b₁ b₂ F ↔
      (∀ y, Function.Odd (fun x ↦ F x y)) ∧
      (∀ y, Function.Periodic (fun x ↦ F x y) (2 * b₁)) ∧
      (∀ x, Function.Odd (fun y ↦ F x y)) ∧
      (∀ x, Function.Periodic (fun y ↦ F x y) (2 * b₂)) := by rfl

/-- Two-dimensional tensor-product sine trigonometric polynomial
`∑_{j, k} c_{j, k} sin((j + 1) π x / b₁) sin((k + 1) π y / b₂)`. -/
noncomputable def sinePoly2D (b₁ b₂ : ℝ) (M₁ M₂ : ℕ)
    (c : Matrix (Fin (M₁ - 1)) (Fin (M₂ - 1)) ℝ) (x y : ℝ) : ℝ :=
  ∑ j : Fin (M₁ - 1), ∑ k : Fin (M₂ - 1),
    c j k * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * x / b₁) *
      Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * y / b₂)

/-- Definitional unfolding of `sinePoly2D`. -/
theorem sinePoly2D_def (b₁ b₂ : ℝ) (M₁ M₂ : ℕ)
    (c : Matrix (Fin (M₁ - 1)) (Fin (M₂ - 1)) ℝ) :
    sinePoly2D b₁ b₂ M₁ M₂ c = fun x y ↦
      ∑ j : Fin (M₁ - 1), ∑ k : Fin (M₂ - 1),
        c j k * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * x / b₁) *
          Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * y / b₂) := by rfl

/-- Pointwise evaluation formula for `sinePoly2D`. -/
@[simp, grind =]
theorem sinePoly2D_apply (b₁ b₂ : ℝ) (M₁ M₂ : ℕ)
    (c : Matrix (Fin (M₁ - 1)) (Fin (M₂ - 1)) ℝ) (x y : ℝ) :
    sinePoly2D b₁ b₂ M₁ M₂ c x y =
      ∑ j : Fin (M₁ - 1), ∑ k : Fin (M₂ - 1),
        c j k * Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * x / b₁) *
          Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi * y / b₂) := by rfl

/-- Nested 1D `sinePoly` decomposition of `sinePoly2D` along `x`. -/
theorem sinePoly2D_eq_sinePoly_x (b₁ b₂ : ℝ) (M₁ M₂ : ℕ)
    (c : Matrix (Fin (M₁ - 1)) (Fin (M₂ - 1)) ℝ) (x y : ℝ) :
    sinePoly2D b₁ b₂ M₁ M₂ c x y =
      sinePoly b₁ M₁ (fun j ↦ sinePoly b₂ M₂ (c j) y) x := by
  simp only [sinePoly2D_apply, sinePoly_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Every `sinePoly2D b₁ b₂ M₁ M₂ c` is bi-odd and `(2b₁, 2b₂)`-periodic when `b₁ ≠ 0` and
`b₂ ≠ 0`. -/
theorem isBiOddPeriodic_sinePoly2D {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (M₁ M₂ : ℕ)
    (c : Matrix (Fin (M₁ - 1)) (Fin (M₂ - 1)) ℝ) :
    IsBiOddPeriodic b₁ b₂ (sinePoly2D b₁ b₂ M₁ M₂ c) := by
  have hy_eq : ∀ x y, sinePoly2D b₁ b₂ M₁ M₂ c x y =
      sinePoly b₂ M₂ (fun k ↦ sinePoly b₁ M₁ (fun j ↦ c j k) x) y := fun x y ↦ by
    simp only [sinePoly2D_apply, sinePoly_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
  refine ⟨fun y x ↦ ?_, fun y x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [sinePoly2D_eq_sinePoly_x]; exact odd_sinePoly b₁ M₁ _ x
  · simp only [sinePoly2D_eq_sinePoly_x]; exact periodic_sinePoly hb₁ M₁ _ x
  · simp only [hy_eq]; exact odd_sinePoly b₂ M₂ _ y
  · simp only [hy_eq]; exact periodic_sinePoly hb₂ M₂ _ y

/-- Stage 1 2D sine coefficients along `x` at each `y`-grid index `n`. -/
noncomputable def stage1SineCoeff2D (M₁ : ℕ) (z : ℕ → ℕ → ℝ) (j : Fin (M₁ - 1)) (n : ℕ) : ℝ :=
  oddSineCoeff M₁ (fun m ↦ z m n) j

/-- Definitional unfolding of `stage1SineCoeff2D`. -/
theorem stage1SineCoeff2D_def (M₁ : ℕ) (z : ℕ → ℕ → ℝ) (j : Fin (M₁ - 1)) (n : ℕ) :
    stage1SineCoeff2D M₁ z j n = oddSineCoeff M₁ (fun m ↦ z m n) j := by rfl

/-- Entry formula for `stage1SineCoeff2D`. -/
@[simp, grind =]
theorem stage1SineCoeff2D_apply (M₁ : ℕ) (z : ℕ → ℕ → ℝ) (j : Fin (M₁ - 1)) (n : ℕ) :
    stage1SineCoeff2D M₁ z j n = oddSineCoeff M₁ (fun m ↦ z m n) j := by rfl

/-- Stage 2 2D sine coefficient matrix `C = (c_{j, k})` obtained by applying 1D sine interpolation
along `y` to each row of `stage1SineCoeff2D`. -/
noncomputable def stage2SineCoeff2D (M₁ M₂ : ℕ) (z : ℕ → ℕ → ℝ) :
    Matrix (Fin (M₁ - 1)) (Fin (M₂ - 1)) ℝ :=
  Matrix.of fun j k ↦ oddSineCoeff M₂ (fun n ↦ stage1SineCoeff2D M₁ z j n) k

/-- Definitional unfolding of `stage2SineCoeff2D`. -/
theorem stage2SineCoeff2D_def (M₁ M₂ : ℕ) (z : ℕ → ℕ → ℝ) :
    stage2SineCoeff2D M₁ M₂ z =
      Matrix.of fun j k ↦ oddSineCoeff M₂ (fun n ↦ stage1SineCoeff2D M₁ z j n) k := by rfl

/-- Entry formula for `stage2SineCoeff2D`. -/
@[simp, grind =]
theorem stage2SineCoeff2D_apply (M₁ M₂ : ℕ) (z : ℕ → ℕ → ℝ)
    (j : Fin (M₁ - 1)) (k : Fin (M₂ - 1)) :
    stage2SineCoeff2D M₁ M₂ z j k =
      oddSineCoeff M₂ (fun n ↦ stage1SineCoeff2D M₁ z j n) k := by rfl

/-- Symmetric closed-form double-sum representation of `stage2SineCoeff2D`. -/
theorem stage2SineCoeff2D_eq_double_sum (M₁ M₂ : ℕ) (z : ℕ → ℕ → ℝ)
    (j : Fin (M₁ - 1)) (k : Fin (M₂ - 1)) :
    stage2SineCoeff2D M₁ M₂ z j k =
      (2 / (2 * (M₁ : ℝ))) * (2 / (2 * (M₂ : ℝ))) *
        ∑ m ∈ Finset.Ioo 0 (2 * M₁), ∑ n ∈ Finset.Ioo 0 (2 * M₂),
          (-1 : ℝ) ^ (j.1 + 1 + (k.1 + 1)) * z m n *
            Real.sin (2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) * (m : ℝ) / (2 * (M₁ : ℝ))) *
            Real.sin (2 * Real.pi * ((k.1 + 1 : ℕ) : ℝ) * (n : ℝ) / (2 * (M₂ : ℝ))) := by
  simp only [stage2SineCoeff2D_apply, stage1SineCoeff2D_apply, oddSineCoeff_def]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [pow_add]; ring

/-- Commutativity of the two-stage 2D sine transform: interpolating along `y` first and then `x`
yields the identical coefficient matrix `C`. -/
theorem stage2SineCoeff2D_comm (M₁ M₂ : ℕ) (z : ℕ → ℕ → ℝ)
    (j : Fin (M₁ - 1)) (k : Fin (M₂ - 1)) :
    stage2SineCoeff2D M₁ M₂ z j k =
      oddSineCoeff M₁ (fun m ↦ oddSineCoeff M₂ (fun n ↦ z m n) k) j := by
  have hswap := stage2SineCoeff2D_eq_double_sum M₂ M₁ (fun n m ↦ z m n) k j
  rw [stage2SineCoeff2D_apply] at hswap; simp_rw [stage1SineCoeff2D_apply] at hswap
  rw [stage2SineCoeff2D_eq_double_sum, hswap, Finset.sum_comm]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [add_comm (j.1 + 1) (k.1 + 1)]; ring

/-- Evaluation theorem for 2D periodic sine interpolation: `sinePoly2D` with `stage2SineCoeff2D`
interpolates all `2M₁ × 2M₂` grid nodes of any bi-odd `(2b₁, 2b₂)`-periodic function `F`. -/
theorem sinePoly2D_stage2SineCoeff2D_periodicGrid {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) {F : ℝ → ℝ → ℝ}
    (hF : IsBiOddPeriodic b₁ b₂ F) {m n : ℕ} (hm : m < 2 * M₁) (hn : n < 2 * M₂) :
    sinePoly2D b₁ b₂ M₁ M₂
      (stage2SineCoeff2D M₁ M₂
        (fun r s ↦ F (periodicGrid b₁ (2 * M₁) r) (periodicGrid b₂ (2 * M₂) s)))
      (periodicGrid b₁ (2 * M₁) m) (periodicGrid b₂ (2 * M₂) n) =
    F (periodicGrid b₁ (2 * M₁) m) (periodicGrid b₂ (2 * M₂) n) := by
  rcases hF with ⟨hodd_x, hper_x, hodd_y, hper_y⟩
  let z : ℕ → ℕ → ℝ := fun r s ↦ F (periodicGrid b₁ (2 * M₁) r) (periodicGrid b₂ (2 * M₂) s)
  rw [sinePoly2D_eq_sinePoly_x]
  have hrow : ∀ j : Fin (M₁ - 1),
      sinePoly b₂ M₂ (stage2SineCoeff2D M₁ M₂ z j) (periodicGrid b₂ (2 * M₂) n) =
        oddSineCoeff M₁ (fun r ↦ z r n) j := fun j ↦ by
    let g_j : ℝ → ℝ := fun y ↦ oddSineCoeff M₁ (fun r ↦ F (periodicGrid b₁ (2 * M₁) r) y) j
    have hgj_odd : Function.Odd g_j := fun y ↦ by
      simp only [g_j, oddSineCoeff_def, ← mul_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hy := hodd_y (periodicGrid b₁ (2 * M₁) k) y; dsimp only at hy; rw [hy]; ring
    have hgj_per : Function.Periodic g_j (2 * b₂) := fun y ↦ by
      simp only [g_j, oddSineCoeff_def]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hy := hper_y (periodicGrid b₁ (2 * M₁) k) y; dsimp only at hy; rw [hy]
    have heq_coeff : stage2SineCoeff2D M₁ M₂ z j =
        oddSineCoeff M₂ (fun s ↦ g_j (periodicGrid b₂ (2 * M₂) s)) := by
      ext k; simp only [stage2SineCoeff2D_apply, g_j, stage1SineCoeff2D_apply, z]
    rw [heq_coeff, sinePoly_oddSineCoeff_periodicGrid hb₂ hM₂ hgj_odd hgj_per hn]
  rw [show (fun j ↦ sinePoly b₂ M₂ (stage2SineCoeff2D M₁ M₂ z j) (periodicGrid b₂ (2 * M₂) n)) =
      oddSineCoeff M₁ (fun r ↦ F (periodicGrid b₁ (2 * M₁) r) (periodicGrid b₂ (2 * M₂) n)) from
    funext hrow]
  exact sinePoly_oddSineCoeff_periodicGrid hb₁ hM₁ (hodd_x _) (hper_x _) hm

/-- Existence and uniqueness of the 2D tensor-product sine polynomial interpolating any bi-odd
`(2b₁, 2b₂)`-periodic function `F` on the `2M₁ × 2M₂` evenly spaced grid. -/
theorem existsUnique_sinePoly2D_interp_of_biOddPeriodic {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) {F : ℝ → ℝ → ℝ}
    (hF : IsBiOddPeriodic b₁ b₂ F) :
    ∃! c : Matrix (Fin (M₁ - 1)) (Fin (M₂ - 1)) ℝ,
      ∀ m < 2 * M₁, ∀ n < 2 * M₂,
        sinePoly2D b₁ b₂ M₁ M₂ c (periodicGrid b₁ (2 * M₁) m) (periodicGrid b₂ (2 * M₂) n) =
          F (periodicGrid b₁ (2 * M₁) m) (periodicGrid b₂ (2 * M₂) n) := by
  let z : ℕ → ℕ → ℝ := fun r s ↦ F (periodicGrid b₁ (2 * M₁) r) (periodicGrid b₂ (2 * M₂) s)
  refine ⟨stage2SineCoeff2D M₁ M₂ z,
    fun m hm n hn ↦ sinePoly2D_stage2SineCoeff2D_periodicGrid hb₁.ne' hb₂.ne' hM₁ hM₂ hF hm hn, ?_⟩
  rcases hF with ⟨hodd_x, _, hodd_y, _⟩; intro c hc
  have hstep1 : ∀ n < 2 * M₂,
      (fun j ↦ sinePoly b₂ M₂ (c j) (periodicGrid b₂ (2 * M₂) n)) =
        fun j ↦ stage1SineCoeff2D M₁ z j n := fun n hn ↦ by
    refine eq_oddSineCoeff_of_sinePoly_interp hb₁.ne' hM₁ (fun m _ hm ↦ ?_) (fun m hm ↦ ?_)
    · change F (periodicGrid b₁ (2 * M₁) (2 * M₁ - m)) (periodicGrid b₂ (2 * M₂) n) =
        -F (periodicGrid b₁ (2 * M₁) m) (periodicGrid b₂ (2 * M₂) n)
      rw [periodicGrid_two_mul_sub b₁ hM₁ (by omega)]
      exact hodd_x (periodicGrid b₂ (2 * M₂) n) (periodicGrid b₁ (2 * M₁) m)
    · rw [← sinePoly2D_eq_sinePoly_x]; exact hc m hm n hn
  ext j k
  have hcj : c j = oddSineCoeff M₂ (fun n ↦ stage1SineCoeff2D M₁ z j n) := by
    refine eq_oddSineCoeff_of_sinePoly_interp hb₂.ne' hM₂ ?_ (fun n hn ↦ congr_fun (hstep1 n hn) j)
    intro n _ hn
    simp only [stage1SineCoeff2D_apply, oddSineCoeff_def, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [z]; rw [periodicGrid_two_mul_sub b₂ hM₂ (by omega)]
    have hy := hodd_y (periodicGrid b₁ (2 * M₁) r) (periodicGrid b₂ (2 * M₂) n)
    dsimp only at hy; rw [hy]; ring
  exact congr_fun hcj k

/-- Power-of-two specialization (`M₁ = 2^q₁`, `M₂ = 2^q₂` for `1 ≤ q₁`, `1 ≤ q₂`) of unique 2D
bi-odd periodic sine interpolation. -/
theorem existsUnique_sinePoly2D_interp_pow_two {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) {F : ℝ → ℝ → ℝ}
    (hF : IsBiOddPeriodic b₁ b₂ F) :
    ∃! c : Matrix (Fin (2 ^ q₁ - 1)) (Fin (2 ^ q₂ - 1)) ℝ,
      ∀ m < 2 ^ (q₁ + 1), ∀ n < 2 ^ (q₂ + 1),
        sinePoly2D b₁ b₂ (2 ^ q₁) (2 ^ q₂) c
          (periodicGrid b₁ (2 ^ (q₁ + 1)) m) (periodicGrid b₂ (2 ^ (q₂ + 1)) n) =
        F (periodicGrid b₁ (2 ^ (q₁ + 1)) m) (periodicGrid b₂ (2 ^ (q₂ + 1)) n) := by
  have hM₁ : 1 ≤ 2 ^ q₁ := le_trans (by decide : 1 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hq₁)
  have hM₂ : 1 ≤ 2 ^ q₂ := le_trans (by decide : 1 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hq₂)
  rw [show 2 ^ (q₁ + 1) = 2 * 2 ^ q₁ by ring, show 2 ^ (q₂ + 1) = 2 * 2 ^ q₂ by ring]
  exact existsUnique_sinePoly2D_interp_of_biOddPeriodic hb₁ hb₂ hM₁ hM₂ hF

/-- Canonical bi-odd `(2b₁, 2b₂)`-periodic extension of `F : ℝ → ℝ → ℝ` from
`[0, b₁] × [0, b₂]` to `ℝ × ℝ`. -/
noncomputable def oddPeriodicExtend2D (b₁ b₂ : ℝ) (F : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  oddPeriodicExtend b₁ (fun u ↦ oddPeriodicExtend b₂ (F u) y) x

/-- Definitional unfolding of `oddPeriodicExtend2D`. -/
theorem oddPeriodicExtend2D_def (b₁ b₂ : ℝ) (F : ℝ → ℝ → ℝ) (x y : ℝ) :
    oddPeriodicExtend2D b₁ b₂ F x y =
      oddPeriodicExtend b₁ (fun u ↦ oddPeriodicExtend b₂ (F u) y) x := by rfl

/-- `oddPeriodicExtend2D b₁ b₂ F` agrees with `F` on `[0, b₁] × [0, b₂]` when `F` vanishes on the
right/top boundaries `x = b₁` and `y = b₂`. -/
theorem oddPeriodicExtend2D_eq_on_Icc {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    {F : ℝ → ℝ → ℝ} (hFb₁ : ∀ y, F b₁ y = 0) (hFb₂ : ∀ x, F x b₂ = 0)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 b₁) (hy : y ∈ Set.Icc 0 b₂) :
    oddPeriodicExtend2D b₁ b₂ F x y = F x y := by
  rw [oddPeriodicExtend2D_def]
  have hinner_b₁ : oddPeriodicExtend b₂ (F b₁) y = 0 := by
    rw [show F b₁ = fun _ ↦ 0 from funext hFb₁]; simp [oddPeriodicExtend_def]
  rw [oddPeriodicExtend_eq_on_Icc hb₁ hinner_b₁ hx, oddPeriodicExtend_eq_on_Icc hb₂ (hFb₂ x) hy]

/-- `oddPeriodicExtend2D b₁ b₂ F` is bi-odd and `(2b₁, 2b₂)`-periodic whenever `F` vanishes along
all four boundary edges of `[0, b₁] × [0, b₂]`. -/
theorem isBiOddPeriodic_oddPeriodicExtend2D {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    {F : ℝ → ℝ → ℝ}
    (hF0_x : ∀ y, F 0 y = 0) (hFb₁ : ∀ y, F b₁ y = 0)
    (hF0_y : ∀ x, F x 0 = 0) (hFb₂ : ∀ x, F x b₂ = 0) :
    IsBiOddPeriodic b₁ b₂ (oddPeriodicExtend2D b₁ b₂ F) := by
  have hzero_ext : oddPeriodicExtend b₂ (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    funext y; simp [oddPeriodicExtend_def]
  have h0x : ∀ y, oddPeriodicExtend b₂ (F 0) y = 0 := fun y ↦ by
    rw [show F 0 = fun _ ↦ 0 from funext hF0_x, hzero_ext]
  have hbx : ∀ y, oddPeriodicExtend b₂ (F b₁) y = 0 := fun y ↦ by
    rw [show F b₁ = fun _ ↦ 0 from funext hFb₁, hzero_ext]
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simpa only [oddPeriodicExtend2D_def] using odd_oddPeriodicExtend hb₁ (h0x y) (hbx y)
  · simpa only [oddPeriodicExtend2D_def] using
      periodic_oddPeriodicExtend hb₁ (fun u ↦ oddPeriodicExtend b₂ (F u) y)
  · simp only [oddPeriodicExtend2D_def]; rw [oddPeriodicExtend_def, oddPeriodicExtend_def]
    dsimp only; split_ifs
    · exact odd_oddPeriodicExtend hb₂ (hF0_y _) (hFb₂ _) y
    · rw [odd_oddPeriodicExtend hb₂ (hF0_y _) (hFb₂ _) y, neg_neg]
  · simp only [oddPeriodicExtend2D_def]; rw [oddPeriodicExtend_def, oddPeriodicExtend_def]
    dsimp only; split_ifs
    · exact periodic_oddPeriodicExtend hb₂ (F _) y
    · rw [periodic_oddPeriodicExtend hb₂ (F _) y]

/-- Two-dimensional non-periodic cut-off sine trigonometric interpolant `\hat{f}_{M₁, M₂}(x, y)` on
`[s₁, e₁] × [s₂, e₂]`. -/
noncomputable def nonperiodicSineInterp2D (s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ) (M₁ M₂ : ℕ)
    (h₁ h₂ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  let o₁ := cutoffOrigin s₁ δ₁
  let b₁ := cutoffHalfPeriod s₁ e₁ δ₁
  let o₂ := cutoffOrigin s₂ δ₂
  let b₂ := cutoffHalfPeriod s₂ e₂ δ₂
  let Fext := oddPeriodicExtend2D b₁ b₂
    (fun u v ↦ h₁ (u + o₁) * h₂ (v + o₂) * f (u + o₁) (v + o₂))
  let c := stage2SineCoeff2D M₁ M₂
    (fun m n ↦ Fext (periodicGrid b₁ (2 * M₁) m) (periodicGrid b₂ (2 * M₂) n))
  sinePoly2D b₁ b₂ M₁ M₂ c (x - o₁) (y - o₂)

/-- Definitional unfolding of `nonperiodicSineInterp2D`. -/
theorem nonperiodicSineInterp2D_def (s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ) (M₁ M₂ : ℕ)
    (h₁ h₂ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    nonperiodicSineInterp2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ h₁ h₂ f x y =
      (let o₁ := cutoffOrigin s₁ δ₁
       let b₁ := cutoffHalfPeriod s₁ e₁ δ₁
       let o₂ := cutoffOrigin s₂ δ₂
       let b₂ := cutoffHalfPeriod s₂ e₂ δ₂
       let Fext := oddPeriodicExtend2D b₁ b₂
         (fun u v ↦ h₁ (u + o₁) * h₂ (v + o₂) * f (u + o₁) (v + o₂))
       let c := stage2SineCoeff2D M₁ M₂
         (fun m n ↦ Fext (periodicGrid b₁ (2 * M₁) m) (periodicGrid b₂ (2 * M₂) n))
       sinePoly2D b₁ b₂ M₁ M₂ c (x - o₁) (y - o₂)) := by rfl

/-- Exact nodal interpolation of `nonperiodicSineInterp2D` at all shifted `2M₁ × 2M₂` grid points
in `[s₁, e₁] × [s₂, e₂]`. -/
theorem nonperiodicSineInterp2D_eq_at_shifted_grid
    {s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ} (hs₁ : s₁ < e₁) (hδ₁ : 0 < δ₁) (hs₂ : s₂ < e₂) (hδ₂ : 0 < δ₂)
    {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {h₁ h₂ : ℝ → ℝ}
    (hh₁_left : h₁ (s₁ - δ₁) = 0) (hh₁_right : h₁ (e₁ + δ₁) = 0)
    (hh₁_one : ∀ x ∈ Set.Icc s₁ e₁, h₁ x = 1)
    (hh₂_left : h₂ (s₂ - δ₂) = 0) (hh₂_right : h₂ (e₂ + δ₂) = 0)
    (hh₂_one : ∀ y ∈ Set.Icc s₂ e₂, h₂ y = 1)
    (f : ℝ → ℝ → ℝ) {m n : ℕ} (hm : m < 2 * M₁) (hn : n < 2 * M₂)
    (hxm : cutoffOrigin s₁ δ₁ + periodicGrid (cutoffHalfPeriod s₁ e₁ δ₁) (2 * M₁) m ∈
      Set.Icc s₁ e₁)
    (hyn : cutoffOrigin s₂ δ₂ + periodicGrid (cutoffHalfPeriod s₂ e₂ δ₂) (2 * M₂) n ∈
      Set.Icc s₂ e₂) :
    nonperiodicSineInterp2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ h₁ h₂ f
      (cutoffOrigin s₁ δ₁ + periodicGrid (cutoffHalfPeriod s₁ e₁ δ₁) (2 * M₁) m)
      (cutoffOrigin s₂ δ₂ + periodicGrid (cutoffHalfPeriod s₂ e₂ δ₂) (2 * M₂) n) =
    f (cutoffOrigin s₁ δ₁ + periodicGrid (cutoffHalfPeriod s₁ e₁ δ₁) (2 * M₁) m)
      (cutoffOrigin s₂ δ₂ + periodicGrid (cutoffHalfPeriod s₂ e₂ δ₂) (2 * M₂) n) := by
  rw [nonperiodicSineInterp2D_def]
  let o₁ := cutoffOrigin s₁ δ₁; let b₁ := cutoffHalfPeriod s₁ e₁ δ₁
  let o₂ := cutoffOrigin s₂ δ₂; let b₂ := cutoffHalfPeriod s₂ e₂ δ₂
  let F : ℝ → ℝ → ℝ := fun u v ↦ h₁ (u + o₁) * h₂ (v + o₂) * f (u + o₁) (v + o₂)
  have hb₁ := cutoffHalfPeriod_pos hs₁ hδ₁; have hb₂ := cutoffHalfPeriod_pos hs₂ hδ₂
  have hF0_x : ∀ v, F 0 v = 0 := fun v ↦ by simp [F, o₁, hh₁_left]
  have hFb₁ : ∀ v, F b₁ v = 0 := fun v ↦ by
    simp [F, show b₁ + o₁ = e₁ + δ₁ by dsimp [b₁, o₁]; rw [cutoffHalfPeriod_def]; ring, hh₁_right]
  have hF0_y : ∀ u, F u 0 = 0 := fun u ↦ by simp [F, o₂, hh₂_left]
  have hFb₂ : ∀ u, F u b₂ = 0 := fun u ↦ by
    simp [F, show b₂ + o₂ = e₂ + δ₂ by dsimp [b₂, o₂]; rw [cutoffHalfPeriod_def]; ring, hh₂_right]
  dsimp only
  rw [show o₁ + periodicGrid b₁ (2 * M₁) m - o₁ = periodicGrid b₁ (2 * M₁) m by ring,
    show o₂ + periodicGrid b₂ (2 * M₂) n - o₂ = periodicGrid b₂ (2 * M₂) n by ring,
    sinePoly2D_stage2SineCoeff2D_periodicGrid hb₁.ne' hb₂.ne' hM₁ hM₂
      (isBiOddPeriodic_oddPeriodicExtend2D hb₁ hb₂ hF0_x hFb₁ hF0_y hFb₂) hm hn,
    oddPeriodicExtend2D_eq_on_Icc hb₁ hb₂ hFb₁ hFb₂
      (periodicGrid_mem_Icc_of_add_mem hδ₁ (2 * M₁) m hxm)
      (periodicGrid_mem_Icc_of_add_mem hδ₂ (2 * M₂) n hyn)]
  dsimp [F]
  rw [add_comm (periodicGrid b₁ (2 * M₁) m) o₁, add_comm (periodicGrid b₂ (2 * M₂) n) o₂,
    hh₁_one _ hxm, hh₂_one _ hyn, one_mul, one_mul]

/-- Half-grid nodal corollary for 2D cut-off sine interpolation: for `m ≤ M₁` and `n ≤ M₂` whose
shifted nodes `(o₁ + m (b₁ / M₁), o₂ + n (b₂ / M₂))` lie in `[s₁, e₁] × [s₂, e₂]`,
`nonperiodicSineInterp2D` agrees with `f`. -/
theorem nonperiodicSineInterp2D_eq_at_half_grid
    {s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ} (hs₁ : s₁ < e₁) (hδ₁ : 0 < δ₁) (hs₂ : s₂ < e₂) (hδ₂ : 0 < δ₂)
    {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {h₁ h₂ : ℝ → ℝ}
    (hh₁_left : h₁ (s₁ - δ₁) = 0) (hh₁_right : h₁ (e₁ + δ₁) = 0)
    (hh₁_one : ∀ x ∈ Set.Icc s₁ e₁, h₁ x = 1)
    (hh₂_left : h₂ (s₂ - δ₂) = 0) (hh₂_right : h₂ (e₂ + δ₂) = 0)
    (hh₂_one : ∀ y ∈ Set.Icc s₂ e₂, h₂ y = 1)
    (f : ℝ → ℝ → ℝ) {m n : ℕ} (hm : m ≤ M₁) (hn : n ≤ M₂)
    (hxm : cutoffOrigin s₁ δ₁ + (m : ℝ) * (cutoffHalfPeriod s₁ e₁ δ₁ / (M₁ : ℝ)) ∈
      Set.Icc s₁ e₁)
    (hyn : cutoffOrigin s₂ δ₂ + (n : ℝ) * (cutoffHalfPeriod s₂ e₂ δ₂ / (M₂ : ℝ)) ∈
      Set.Icc s₂ e₂) :
    nonperiodicSineInterp2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ h₁ h₂ f
      (cutoffOrigin s₁ δ₁ + (m : ℝ) * (cutoffHalfPeriod s₁ e₁ δ₁ / (M₁ : ℝ)))
      (cutoffOrigin s₂ δ₂ + (n : ℝ) * (cutoffHalfPeriod s₂ e₂ δ₂ / (M₂ : ℝ))) =
    f (cutoffOrigin s₁ δ₁ + (m : ℝ) * (cutoffHalfPeriod s₁ e₁ δ₁ / (M₁ : ℝ)))
      (cutoffOrigin s₂ δ₂ + (n : ℝ) * (cutoffHalfPeriod s₂ e₂ δ₂ / (M₂ : ℝ))) := by
  have hm_lt := lt_of_add_div_mem_Icc hδ₁ hM₁ hm hxm
  have hn_lt := lt_of_add_div_mem_Icc hδ₂ hM₂ hn hyn
  rw [← add_periodicGrid_add_mid (cutoffOrigin s₁ δ₁) (cutoffHalfPeriod s₁ e₁ δ₁) hM₁ m] at hxm ⊢
  rw [← add_periodicGrid_add_mid (cutoffOrigin s₂ δ₂) (cutoffHalfPeriod s₂ e₂ δ₂) hM₂ n] at hyn ⊢
  exact nonperiodicSineInterp2D_eq_at_shifted_grid hs₁ hδ₁ hs₂ hδ₂ hM₁ hM₂
    hh₁_left hh₁_right hh₁_one hh₂_left hh₂_right hh₂_one f (by omega) (by omega) hxm hyn

private lemma sup'_abs_nonneg {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    0 ≤ s.sup' hs (fun x ↦ |f x|) := by
  rcases hs with ⟨x, hx⟩; exact le_trans (abs_nonneg (f x)) (Finset.le_sup' (fun y ↦ |f y|) hx)

/-- Finite grid index set `S_g` of pairs `(m, n) ∈ {0, ..., M₁} × {0, ..., M₂}` whose shifted
nodes lie in `[s₁, e₁] × [s₂, e₂]`. -/
noncomputable def interpGridSet2D (s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ) (M₁ M₂ : ℕ) : Finset (ℕ × ℕ) :=
  let o₁ := cutoffOrigin s₁ δ₁
  let b₁ := cutoffHalfPeriod s₁ e₁ δ₁
  let o₂ := cutoffOrigin s₂ δ₂
  let b₂ := cutoffHalfPeriod s₂ e₂ δ₂
  (((Set.finite_le_nat M₁).prod (Set.finite_le_nat M₂)).subset
    (fun (p : ℕ × ℕ)
      (hp : p ∈ {q : ℕ × ℕ | (q.1 ≤ M₁ ∧ q.2 ≤ M₂) ∧
        o₁ + (q.1 : ℝ) * (b₁ / (M₁ : ℝ)) ∈ Set.Icc s₁ e₁ ∧
        o₂ + (q.2 : ℝ) * (b₂ / (M₂ : ℝ)) ∈ Set.Icc s₂ e₂}) ↦
      hp.1)).toFinset

/-- Membership characterization for `interpGridSet2D`. -/
@[simp]
theorem mem_interpGridSet2D_iff {s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ} {M₁ M₂ : ℕ} {p : ℕ × ℕ} :
    p ∈ interpGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ ↔
      p.1 ≤ M₁ ∧ p.2 ≤ M₂ ∧
      cutoffOrigin s₁ δ₁ + (p.1 : ℝ) * (cutoffHalfPeriod s₁ e₁ δ₁ / (M₁ : ℝ)) ∈
        Set.Icc s₁ e₁ ∧
      cutoffOrigin s₂ δ₂ + (p.2 : ℝ) * (cutoffHalfPeriod s₂ e₂ δ₂ / (M₂ : ℝ)) ∈
        Set.Icc s₂ e₂ := by
  simp only [interpGridSet2D, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, and_assoc]

/-- Normalized maximum error `err_g` over the interpolation grid subset `interpGridSet2D` in
`[s₁, e₁] × [s₂, e₂]` (totalized to `0` if `S_g` is empty). -/
noncomputable def gridMaxError2D (s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ) (M₁ M₂ : ℕ)
    (h₁ h₂ : ℝ → ℝ) (k : ℝ → ℝ → ℝ) : ℝ :=
  if hSg : (interpGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂).Nonempty then
    ((interpGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂).sup' hSg fun p ↦
      let x := cutoffOrigin s₁ δ₁ + (p.1 : ℝ) * (cutoffHalfPeriod s₁ e₁ δ₁ / (M₁ : ℝ))
      let y := cutoffOrigin s₂ δ₂ + (p.2 : ℝ) * (cutoffHalfPeriod s₂ e₂ δ₂ / (M₂ : ℝ))
      |k x y - nonperiodicSineInterp2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ h₁ h₂ k x y|) /
    ((interpGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂).sup' hSg fun p ↦
      let x := cutoffOrigin s₁ δ₁ + (p.1 : ℝ) * (cutoffHalfPeriod s₁ e₁ δ₁ / (M₁ : ℝ))
      let y := cutoffOrigin s₂ δ₂ + (p.2 : ℝ) * (cutoffHalfPeriod s₂ e₂ δ₂ / (M₂ : ℝ))
      |k x y|)
  else 0

/-- Definitional unfolding of `gridMaxError2D`. -/
theorem gridMaxError2D_def (s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ) (M₁ M₂ : ℕ) (h₁ h₂ : ℝ → ℝ) (k : ℝ → ℝ → ℝ) :
    gridMaxError2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ h₁ h₂ k =
      let S := interpGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂
      if hSg : S.Nonempty then
        (S.sup' hSg fun p ↦
          let x := cutoffOrigin s₁ δ₁ + (p.1 : ℝ) * (cutoffHalfPeriod s₁ e₁ δ₁ / (M₁ : ℝ))
          let y := cutoffOrigin s₂ δ₂ + (p.2 : ℝ) * (cutoffHalfPeriod s₂ e₂ δ₂ / (M₂ : ℝ))
          |k x y - nonperiodicSineInterp2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ h₁ h₂ k x y|) /
        (S.sup' hSg fun p ↦
          let x := cutoffOrigin s₁ δ₁ + (p.1 : ℝ) * (cutoffHalfPeriod s₁ e₁ δ₁ / (M₁ : ℝ))
          let y := cutoffOrigin s₂ δ₂ + (p.2 : ℝ) * (cutoffHalfPeriod s₂ e₂ δ₂ / (M₂ : ℝ)); |k x y|)
      else 0 := by rfl

/-- Exact vanishing of the normalized grid-set maximum error `gridMaxError2D = 0` in exact real
arithmetic whenever `h₁` and `h₂` satisfy the cut-off conditions on `[s₁, e₁]` and `[s₂, e₂]`. -/
theorem gridMaxError2D_eq_zero
    {s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ} (hs₁ : s₁ < e₁) (hδ₁ : 0 < δ₁) (hs₂ : s₂ < e₂) (hδ₂ : 0 < δ₂)
    {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {h₁ h₂ : ℝ → ℝ}
    (hh₁_left : h₁ (s₁ - δ₁) = 0) (hh₁_right : h₁ (e₁ + δ₁) = 0)
    (hh₁_one : ∀ x ∈ Set.Icc s₁ e₁, h₁ x = 1)
    (hh₂_left : h₂ (s₂ - δ₂) = 0) (hh₂_right : h₂ (e₂ + δ₂) = 0)
    (hh₂_one : ∀ y ∈ Set.Icc s₂ e₂, h₂ y = 1)
    (k : ℝ → ℝ → ℝ) :
    gridMaxError2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ h₁ h₂ k = 0 := by
  rw [gridMaxError2D_def]; dsimp +zetaDelta only; split_ifs with hSg
  · refine div_eq_zero_iff.mpr (Or.inl (le_antisymm (Finset.sup'_le hSg _ fun p hp ↦ ?_)
      (sup'_abs_nonneg _ hSg _)))
    rcases mem_interpGridSet2D_iff.mp hp with ⟨hm, hn, hxm, hyn⟩
    rw [nonperiodicSineInterp2D_eq_at_half_grid hs₁ hδ₁ hs₂ hδ₂ hM₁ hM₂
      hh₁_left hh₁_right hh₁_one hh₂_left hh₂_right hh₂_one k hm hn hxm hyn, sub_self, abs_zero]
  · rfl

/-- Shifted 2D grid coordinate pair `(o₁ + j (b₁ / M₁), o₂ + k (b₂ / M₂))`. -/
noncomputable def gridNode2D (s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ) (M₁ M₂ : ℕ) (p : ℕ × ℕ) : ℝ × ℝ :=
  (cutoffOrigin s₁ δ₁ + (p.1 : ℝ) * (cutoffHalfPeriod s₁ e₁ δ₁ / (M₁ : ℝ)),
   cutoffOrigin s₂ δ₂ + (p.2 : ℝ) * (cutoffHalfPeriod s₂ e₂ δ₂ / (M₂ : ℝ)))

/-- Definitional unfolding of `gridNode2D`. -/
theorem gridNode2D_def (s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ) (M₁ M₂ : ℕ) :
    gridNode2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ = fun p ↦
      (cutoffOrigin s₁ δ₁ + (p.1 : ℝ) * (cutoffHalfPeriod s₁ e₁ δ₁ / (M₁ : ℝ)),
       cutoffOrigin s₂ δ₂ + (p.2 : ℝ) * (cutoffHalfPeriod s₂ e₂ δ₂ / (M₂ : ℝ))) := by rfl

/-- Pointwise evaluation formula for `gridNode2D`. -/
@[simp, grind =]
theorem gridNode2D_apply (s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ) (M₁ M₂ : ℕ) (p : ℕ × ℕ) :
    gridNode2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ p =
      (cutoffOrigin s₁ δ₁ + (p.1 : ℝ) * (cutoffHalfPeriod s₁ e₁ δ₁ / (M₁ : ℝ)),
       cutoffOrigin s₂ δ₂ + (p.2 : ℝ) * (cutoffHalfPeriod s₂ e₂ δ₂ / (M₂ : ℝ))) := by rfl

/-- Extended evaluation grid index set `S_e` for exponents `(qExt₁, qExt₂)`
(`M_i = 2 ^ qExt_i`; Section 2.2 takes `qExt₁ = qExt₂ = 10`). -/
noncomputable def extendedGridSet2D (s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ) (qExt₁ qExt₂ : ℕ) :
    Finset (ℕ × ℕ) :=
  interpGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ (2 ^ qExt₁) (2 ^ qExt₂)

/-- Definitional unfolding of `extendedGridSet2D`. -/
theorem extendedGridSet2D_def (s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ) (qExt₁ qExt₂ : ℕ) :
    extendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ qExt₁ qExt₂ =
      interpGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ (2 ^ qExt₁) (2 ^ qExt₂) := by rfl

/-- Membership characterization for `extendedGridSet2D`. -/
@[simp]
theorem mem_extendedGridSet2D_iff {s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ} {qExt₁ qExt₂ : ℕ} {p : ℕ × ℕ} :
    p ∈ extendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ qExt₁ qExt₂ ↔
      p.1 ≤ 2 ^ qExt₁ ∧ p.2 ≤ 2 ^ qExt₂ ∧
      cutoffOrigin s₁ δ₁ + (p.1 : ℝ) * (cutoffHalfPeriod s₁ e₁ δ₁ / ((2 ^ qExt₁ : ℕ) : ℝ)) ∈
        Set.Icc s₁ e₁ ∧
      cutoffOrigin s₂ δ₂ + (p.2 : ℝ) * (cutoffHalfPeriod s₂ e₂ δ₂ / ((2 ^ qExt₂ : ℕ) : ℝ)) ∈
        Set.Icc s₂ e₂ :=
  mem_interpGridSet2D_iff

/-- Section 2.2 specialized extended evaluation grid `S_e` with `q₁ = q₂ = 10`. -/
noncomputable def section2ExtendedGridSet2D (s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ) : Finset (ℕ × ℕ) :=
  extendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ 10 10

/-- Definitional unfolding of `section2ExtendedGridSet2D`. -/
theorem section2ExtendedGridSet2D_def (s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ) :
    section2ExtendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ =
      extendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ 10 10 := by rfl

/-- Membership characterization for `section2ExtendedGridSet2D`. -/
@[simp]
theorem mem_section2ExtendedGridSet2D_iff {s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ} {p : ℕ × ℕ} :
    p ∈ section2ExtendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ ↔
      p ∈ extendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ 10 10 := by rfl

private lemma scale_coord_eq (o b : ℝ) {q qExt : ℕ} (hq : q ≤ qExt) (j : ℕ) :
    o + ((j * 2 ^ (qExt - q) : ℕ) : ℝ) * (b / ((2 ^ qExt : ℕ) : ℝ)) =
      o + (j : ℝ) * (b / ((2 ^ q : ℕ) : ℝ)) := by
  have h : ((2 ^ qExt : ℕ) : ℝ) = ((2 ^ q : ℕ) : ℝ) * ((2 ^ (qExt - q) : ℕ) : ℝ) := by
    exact_mod_cast (by rw [← pow_add, Nat.add_sub_of_le hq] : 2 ^ qExt = 2 ^ q * 2 ^ (qExt - q))
  rw [Nat.cast_mul, h]; field_simp

/-- Grid inclusion `S_g ⊆ S_e`: for `q₁ ≤ qExt₁` and `q₂ ≤ qExt₂`, the physical nodes of
`interpGridSet2D ... (2 ^ q₁) (2 ^ q₂)` form a subset of those of
`extendedGridSet2D ... qExt₁ qExt₂` via `(j, k) ↦ (j * 2^(qExt₁ - q₁), k * 2^(qExt₂ - q₂))`. -/
theorem interpGridSet2D_subset_extendedGridSet2D
    (s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ) {q₁ q₂ qExt₁ qExt₂ : ℕ}
    (hq₁ : q₁ ≤ qExt₁) (hq₂ : q₂ ≤ qExt₂) :
    (interpGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ (2 ^ q₁) (2 ^ q₂)).image
        (gridNode2D s₁ e₁ δ₁ s₂ e₂ δ₂ (2 ^ q₁) (2 ^ q₂)) ⊆
      (extendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ qExt₁ qExt₂).image
        (gridNode2D s₁ e₁ δ₁ s₂ e₂ δ₂ (2 ^ qExt₁) (2 ^ qExt₂)) := by
  intro xy hxy
  rcases Finset.mem_image.mp hxy with ⟨p, hp, rfl⟩
  rcases mem_interpGridSet2D_iff.mp hp with ⟨hp1, hp2, hx, hy⟩
  have hx' := scale_coord_eq (cutoffOrigin s₁ δ₁) (cutoffHalfPeriod s₁ e₁ δ₁) hq₁ p.1
  have hy' := scale_coord_eq (cutoffOrigin s₂ δ₂) (cutoffHalfPeriod s₂ e₂ δ₂) hq₂ p.2
  refine Finset.mem_image.mpr ⟨(p.1 * 2 ^ (qExt₁ - q₁), p.2 * 2 ^ (qExt₂ - q₂)),
    mem_extendedGridSet2D_iff.mpr
      ⟨le_trans (Nat.mul_le_mul_right _ hp1) (by rw [← pow_add, Nat.add_sub_of_le hq₁]),
       le_trans (Nat.mul_le_mul_right _ hp2) (by rw [← pow_add, Nat.add_sub_of_le hq₂]),
       by dsimp only; rwa [hx'], by dsimp only; rwa [hy']⟩,
    by simp only [gridNode2D_apply, hx', hy']⟩

/-- Section 2.2 specialization of `S_g ⊆ S_e` for `q < 10` (`qExt₁ = qExt₂ = 10`). -/
theorem interpGridSet2D_subset_section2ExtendedGridSet2D
    (s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ) (q : ℕ) (hq : q < 10) :
    (interpGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ (2 ^ q) (2 ^ q)).image
        (gridNode2D s₁ e₁ δ₁ s₂ e₂ δ₂ (2 ^ q) (2 ^ q)) ⊆
      (section2ExtendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂).image
        (gridNode2D s₁ e₁ δ₁ s₂ e₂ δ₂ (2 ^ 10) (2 ^ 10)) := by
  rw [section2ExtendedGridSet2D_def]
  exact interpGridSet2D_subset_extendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ (by omega) (by omega)

/-- Normalized extended maximum error `err_e` over `extendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ qExt₁ qExt₂`
for the `(M₁, M₂)`-mode 2D cut-off sine interpolant (totalized to `0` if `S_e` is empty). -/
noncomputable def extendedMaxError2D (s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ) (M₁ M₂ qExt₁ qExt₂ : ℕ)
    (h₁ h₂ : ℝ → ℝ) (k : ℝ → ℝ → ℝ) : ℝ :=
  if hSe : (extendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ qExt₁ qExt₂).Nonempty then
    ((extendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ qExt₁ qExt₂).sup' hSe fun p ↦
      let xy := gridNode2D s₁ e₁ δ₁ s₂ e₂ δ₂ (2 ^ qExt₁) (2 ^ qExt₂) p
      |k xy.1 xy.2 - nonperiodicSineInterp2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ h₁ h₂ k xy.1 xy.2|) /
    ((extendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ qExt₁ qExt₂).sup' hSe fun p ↦
      let xy := gridNode2D s₁ e₁ δ₁ s₂ e₂ δ₂ (2 ^ qExt₁) (2 ^ qExt₂) p; |k xy.1 xy.2|)
  else 0

/-- Definitional unfolding of `extendedMaxError2D`. -/
theorem extendedMaxError2D_def (s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ) (M₁ M₂ qExt₁ qExt₂ : ℕ) (h₁ h₂ : ℝ → ℝ) :
    extendedMaxError2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ qExt₁ qExt₂ h₁ h₂ = fun k ↦
      let S := extendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ qExt₁ qExt₂
      if hSe : S.Nonempty then
        (S.sup' hSe fun p ↦ let xy := gridNode2D s₁ e₁ δ₁ s₂ e₂ δ₂ (2 ^ qExt₁) (2 ^ qExt₂) p
          |k xy.1 xy.2 - nonperiodicSineInterp2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ h₁ h₂ k xy.1 xy.2|) /
        (S.sup' hSe fun p ↦ let xy := gridNode2D s₁ e₁ δ₁ s₂ e₂ δ₂ (2 ^ qExt₁) (2 ^ qExt₂) p
          |k xy.1 xy.2|)
      else 0 := by rfl

/-- Pointwise evaluation formula for `extendedMaxError2D`. -/
theorem extendedMaxError2D_apply (s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ) (M₁ M₂ qExt₁ qExt₂ : ℕ)
    (h₁ h₂ : ℝ → ℝ) (k : ℝ → ℝ → ℝ) :
    extendedMaxError2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ qExt₁ qExt₂ h₁ h₂ k =
      if hSe : (extendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ qExt₁ qExt₂).Nonempty then
        ((extendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ qExt₁ qExt₂).sup' hSe fun p ↦
          let xy := gridNode2D s₁ e₁ δ₁ s₂ e₂ δ₂ (2 ^ qExt₁) (2 ^ qExt₂) p
          |k xy.1 xy.2 - nonperiodicSineInterp2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ h₁ h₂ k xy.1 xy.2|) /
        ((extendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ qExt₁ qExt₂).sup' hSe fun p ↦
          let xy := gridNode2D s₁ e₁ δ₁ s₂ e₂ δ₂ (2 ^ qExt₁) (2 ^ qExt₂) p; |k xy.1 xy.2|)
      else 0 := by rfl

/-- Nonnegativity of `extendedMaxError2D`. -/
theorem extendedMaxError2D_nonneg (s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ) (M₁ M₂ qExt₁ qExt₂ : ℕ)
    (h₁ h₂ : ℝ → ℝ) (k : ℝ → ℝ → ℝ) :
    0 ≤ extendedMaxError2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ qExt₁ qExt₂ h₁ h₂ k := by
  rw [extendedMaxError2D_apply]; split_ifs with hSe
  · exact div_nonneg (sup'_abs_nonneg _ hSe _) (sup'_abs_nonneg _ hSe _)
  · exact le_rfl

/-- Strict positivity of `extendedMaxError2D` whenever `nonperiodicSineInterp2D` disagrees with
`k` at some node of `extendedGridSet2D` and `k` is nonzero at some node of
`extendedGridSet2D`. -/
theorem extendedMaxError2D_pos_of_ne_on_grid
    {s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ} {M₁ M₂ qExt₁ qExt₂ : ℕ} {h₁ h₂ : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    {p₁ p₂ : ℕ × ℕ}
    (hp₁ : p₁ ∈ extendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ qExt₁ qExt₂)
    (hp₂ : p₂ ∈ extendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ qExt₁ qExt₂)
    (hne : let xy := gridNode2D s₁ e₁ δ₁ s₂ e₂ δ₂ (2 ^ qExt₁) (2 ^ qExt₂) p₁
      nonperiodicSineInterp2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ h₁ h₂ k xy.1 xy.2 ≠ k xy.1 xy.2)
    (hkz : let xy := gridNode2D s₁ e₁ δ₁ s₂ e₂ δ₂ (2 ^ qExt₁) (2 ^ qExt₂) p₂
      k xy.1 xy.2 ≠ 0) :
    0 < extendedMaxError2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ qExt₁ qExt₂ h₁ h₂ k := by
  have hSe : (extendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ qExt₁ qExt₂).Nonempty := ⟨p₁, hp₁⟩
  rw [extendedMaxError2D_apply]
  simp only [hSe, ↓reduceDIte]
  refine div_pos ?_ ?_
  · refine lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) ?_
    exact Finset.le_sup' (fun p : ℕ × ℕ ↦
      let xy := gridNode2D s₁ e₁ δ₁ s₂ e₂ δ₂ (2 ^ qExt₁) (2 ^ qExt₂) p
      |k xy.1 xy.2 - nonperiodicSineInterp2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ h₁ h₂ k xy.1 xy.2|) hp₁
  · refine lt_of_lt_of_le (abs_pos.mpr hkz) ?_
    exact Finset.le_sup' (fun p : ℕ × ℕ ↦
      let xy := gridNode2D s₁ e₁ δ₁ s₂ e₂ δ₂ (2 ^ qExt₁) (2 ^ qExt₂) p
      |k xy.1 xy.2|) hp₂

/-- Exact vanishing of `extendedMaxError2D` whenever `nonperiodicSineInterp2D` agrees with `k` at
every node of `extendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ qExt₁ qExt₂`. -/
theorem extendedMaxError2D_eq_zero_of_eq_on_grid
    {s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ} {M₁ M₂ qExt₁ qExt₂ : ℕ} {h₁ h₂ : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    (heq : ∀ p ∈ extendedGridSet2D s₁ e₁ δ₁ s₂ e₂ δ₂ qExt₁ qExt₂,
      let xy := gridNode2D s₁ e₁ δ₁ s₂ e₂ δ₂ (2 ^ qExt₁) (2 ^ qExt₂) p
      nonperiodicSineInterp2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ h₁ h₂ k xy.1 xy.2 = k xy.1 xy.2) :
    extendedMaxError2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ qExt₁ qExt₂ h₁ h₂ k = 0 := by
  rw [extendedMaxError2D_apply]; split_ifs with hSe
  · refine div_eq_zero_iff.mpr (Or.inl (le_antisymm (Finset.sup'_le hSe _ fun p hp ↦ ?_)
      (sup'_abs_nonneg _ hSe _)))
    dsimp only; rw [heq p hp, sub_self, abs_zero]
  · rfl

/-- Exact vanishing of `extendedMaxError2D` when evaluating the `(2 ^ qExt₁, 2 ^ qExt₂)`
interpolant on its own extended evaluation grid `S_e`. -/
theorem extendedMaxError2D_self_eq_zero
    {s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ} (hs₁ : s₁ < e₁) (hδ₁ : 0 < δ₁) (hs₂ : s₂ < e₂) (hδ₂ : 0 < δ₂)
    (qExt₁ qExt₂ : ℕ) {h₁ h₂ : ℝ → ℝ}
    (hh₁_left : h₁ (s₁ - δ₁) = 0) (hh₁_right : h₁ (e₁ + δ₁) = 0)
    (hh₁_one : ∀ x ∈ Set.Icc s₁ e₁, h₁ x = 1)
    (hh₂_left : h₂ (s₂ - δ₂) = 0) (hh₂_right : h₂ (e₂ + δ₂) = 0)
    (hh₂_one : ∀ y ∈ Set.Icc s₂ e₂, h₂ y = 1)
    (k : ℝ → ℝ → ℝ) :
    extendedMaxError2D s₁ e₁ δ₁ s₂ e₂ δ₂ (2 ^ qExt₁) (2 ^ qExt₂) qExt₁ qExt₂ h₁ h₂ k = 0 := by
  refine extendedMaxError2D_eq_zero_of_eq_on_grid fun p hp ↦ ?_
  rcases mem_extendedGridSet2D_iff.mp hp with ⟨hm, hn, hxm, hyn⟩
  simp only [gridNode2D_apply]
  exact nonperiodicSineInterp2D_eq_at_half_grid hs₁ hδ₁ hs₂ hδ₂
    Nat.one_le_two_pow Nat.one_le_two_pow hh₁_left hh₁_right hh₁_one
    hh₂_left hh₂_right hh₂_one k hm hn hxm hyn

private lemma eq_of_odd_periodic_eq_on_Icc {b : ℝ} (hb : 0 < b) {g₁ g₂ : ℝ → ℝ}
    (h1_odd : Function.Odd g₁) (h1_per : Function.Periodic g₁ (2 * b))
    (h2_odd : Function.Odd g₂) (h2_per : Function.Periodic g₂ (2 * b))
    (heq : ∀ u ∈ Set.Icc 0 b, g₁ u = g₂ u) (x : ℝ) : g₁ x = g₂ x := by
  have h2b_pos : 0 < 2 * b := by positivity
  let m : ℤ := ⌊(x + b) / (2 * b)⌋
  let u : ℝ := x - (m : ℝ) * (2 * b)
  have hu_ge : -b ≤ u := by
    have := (le_div_iff₀ h2b_pos).mp (Int.floor_le ((x + b) / (2 * b))); dsimp [u, m]; linarith
  have hu_le : u ≤ b := by
    have := (div_lt_iff₀ h2b_pos).mp (Int.lt_floor_add_one ((x +
      b) / (2 * b))); dsimp [u, m]; linarith
  have hu_eq : g₁ u = g₂ u := by
    by_cases hu0 : 0 ≤ u
    · exact heq u ⟨hu0, hu_le⟩
    · rw [← neg_neg u, h1_odd (-u), h2_odd (-u), heq (-u) ⟨by linarith, by linarith⟩]
  rw [← (by simpa [u, zsmul_eq_mul] using h1_per.sub_zsmul_eq m (x := x) : g₁ u = g₁ x),
    ← (by simpa [u, zsmul_eq_mul] using h2_per.sub_zsmul_eq m (x := x) : g₂ u = g₂ x), hu_eq]

private lemma nonperiodicSineInterp2D_sinePoly2D_eq
    {s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ} (hs₁ : s₁ < e₁) (hδ₁ : 0 < δ₁) (hs₂ : s₂ < e₂) (hδ₂ : 0 < δ₂)
    {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {h₁ h₂ : ℝ → ℝ}
    (hh₁ : ∀ x ∈ Set.Ioo (s₁ - δ₁) (e₁ + δ₁), h₁ x = 1)
    (hh₂ : ∀ y ∈ Set.Ioo (s₂ - δ₂) (e₂ + δ₂), h₂ y = 1)
    (c : Matrix (Fin (M₁ - 1)) (Fin (M₂ - 1)) ℝ) (x y : ℝ) :
    nonperiodicSineInterp2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ h₁ h₂
      (fun u v ↦ sinePoly2D (cutoffHalfPeriod s₁ e₁ δ₁) (cutoffHalfPeriod s₂ e₂ δ₂)
        M₁ M₂ c (u - cutoffOrigin s₁ δ₁) (v - cutoffOrigin s₂ δ₂)) x y =
    sinePoly2D (cutoffHalfPeriod s₁ e₁ δ₁) (cutoffHalfPeriod s₂ e₂ δ₂)
      M₁ M₂ c (x - cutoffOrigin s₁ δ₁) (y - cutoffOrigin s₂ δ₂) := by
  rw [nonperiodicSineInterp2D_def]
  let o₁ := cutoffOrigin s₁ δ₁; let b₁ := cutoffHalfPeriod s₁ e₁ δ₁
  let o₂ := cutoffOrigin s₂ δ₂; let b₂ := cutoffHalfPeriod s₂ e₂ δ₂
  let S : ℝ → ℝ → ℝ := sinePoly2D b₁ b₂ M₁ M₂ c
  let F : ℝ → ℝ → ℝ := fun u v ↦ h₁ (u + o₁) * h₂ (v + o₂) * S (u + o₁ - o₁) (v + o₂ - o₂)
  let Fext := oddPeriodicExtend2D b₁ b₂ F
  have hb₁ := cutoffHalfPeriod_pos hs₁ hδ₁; have hb₂ := cutoffHalfPeriod_pos hs₂ hδ₂
  rcases isBiOddPeriodic_sinePoly2D hb₁.ne' hb₂.ne' M₁ M₂ c with
    ⟨hS_odd_x, hS_per_x, hS_odd_y, hS_per_y⟩
  have hS0_x : ∀ v, S 0 v = 0 := fun v ↦ odd_eval_zero (hS_odd_x v)
  have hSb₁ : ∀ v, S b₁ v = 0 := fun v ↦
    odd_periodic_eval_half_period (b := b₁) (hS_odd_x v) (hS_per_x v)
  have hS0_y : ∀ u, S u 0 = 0 := fun u ↦ odd_eval_zero (hS_odd_y u)
  have hSb₂ : ∀ u, S u b₂ = 0 := fun u ↦
    odd_periodic_eval_half_period (b := b₂) (hS_odd_y u) (hS_per_y u)
  have hF0_x : ∀ v, F 0 v = 0 := fun v ↦ by
    dsimp only [F]; rw [add_sub_cancel_right, add_sub_cancel_right, hS0_x v, mul_zero]
  have hFb₁ : ∀ v, F b₁ v = 0 := fun v ↦ by
    dsimp only [F]; rw [add_sub_cancel_right, add_sub_cancel_right, hSb₁ v, mul_zero]
  have hF0_y : ∀ u, F u 0 = 0 := fun u ↦ by
    dsimp only [F]; rw [add_sub_cancel_right, add_sub_cancel_right, hS0_y u, mul_zero]
  have hFb₂ : ∀ u, F u b₂ = 0 := fun u ↦ by
    dsimp only [F]; rw [add_sub_cancel_right, add_sub_cancel_right, hSb₂ u, mul_zero]
  have hF_Icc : ∀ u ∈ Set.Icc 0 b₁, ∀ v ∈ Set.Icc 0 b₂, F u v = S u v := by
    intro u ⟨hu0, hub₁⟩ v ⟨hv0, hvb₂⟩
    rcases eq_or_lt_of_le hu0 with rfl | _; · rw [hF0_x v, hS0_x v]
    rcases eq_or_lt_of_le hub₁ with rfl | _; · rw [hFb₁ v, hSb₁ v]
    rcases eq_or_lt_of_le hv0 with rfl | _; · rw [hF0_y u, hS0_y u]
    rcases eq_or_lt_of_le hvb₂ with rfl | _; · rw [hFb₂ u, hSb₂ u]
    have hob₁ : o₁ + b₁ = e₁ + δ₁ := by
      dsimp only [o₁, b₁]; rw [cutoffHalfPeriod_def, cutoffOrigin_def]; ring
    have hob₂ : o₂ + b₂ = e₂ + δ₂ := by
      dsimp only [o₂, b₂]; rw [cutoffHalfPeriod_def, cutoffOrigin_def]; ring
    have ho₁ : o₁ = s₁ - δ₁ := cutoffOrigin_def s₁ δ₁
    have ho₂ : o₂ = s₂ - δ₂ := cutoffOrigin_def s₂ δ₂
    dsimp only [F]
    rw [add_sub_cancel_right, add_sub_cancel_right,
      hh₁ (u + o₁) ⟨by linarith, by linarith⟩,
      hh₂ (v + o₂) ⟨by linarith, by linarith⟩, one_mul, one_mul]
  rcases isBiOddPeriodic_oddPeriodicExtend2D hb₁ hb₂ hF0_x hFb₁ hF0_y hFb₂ with
    ⟨hE_odd_x, hE_per_x, hE_odd_y, hE_per_y⟩
  have hFext_eq : ∀ u v, Fext u v = S u v := fun u v ↦
    eq_of_odd_periodic_eq_on_Icc hb₁ (hE_odd_x v) (hE_per_x v) (hS_odd_x v) (hS_per_x v)
      (fun u' hu' ↦ eq_of_odd_periodic_eq_on_Icc hb₂ (hE_odd_y u') (hE_per_y u')
        (hS_odd_y u') (hS_per_y u') (fun v' hv' ↦ by
          rw [oddPeriodicExtend2D_eq_on_Icc hb₁ hb₂ hFb₁ hFb₂ hu' hv',
            hF_Icc u' hu' v' hv']) v) u
  rcases existsUnique_sinePoly2D_interp_of_biOddPeriodic hb₁ hb₂ hM₁ hM₂
      ⟨hS_odd_x, hS_per_x, hS_odd_y, hS_per_y⟩ with ⟨_, _, huniq⟩
  have hc_eq : stage2SineCoeff2D M₁ M₂
      (fun m n ↦ Fext (periodicGrid b₁ (2 * M₁) m) (periodicGrid b₂ (2 * M₂) n)) = c :=
    (huniq _ fun m hm n hn ↦
      (sinePoly2D_stage2SineCoeff2D_periodicGrid hb₁.ne' hb₂.ne' hM₁ hM₂
        ⟨hE_odd_x, hE_per_x, hE_odd_y, hE_per_y⟩ hm hn).trans (hFext_eq _ _)).trans
      (huniq c fun _ _ _ _ ↦ rfl).symm
  change sinePoly2D b₁ b₂ M₁ M₂ _ (x - o₁) (y - o₂) = S (x - o₁) (y - o₂)
  rw [hc_eq]

/-- Exact vanishing of `extendedMaxError2D` on any shifted 2D sine polynomial `sinePoly2D` of
mode bounds `(M₁, M₂)` whenever `h₁` and `h₂` equal `1` on `(s_i - δ_i, e_i + δ_i)`. -/
theorem extendedMaxError2D_sinePoly2D_eq_zero
    {s₁ e₁ δ₁ s₂ e₂ δ₂ : ℝ} (hs₁ : s₁ < e₁) (hδ₁ : 0 < δ₁) (hs₂ : s₂ < e₂) (hδ₂ : 0 < δ₂)
    {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (qExt₁ qExt₂ : ℕ)
    {h₁ h₂ : ℝ → ℝ}
    (hh₁ : ∀ x ∈ Set.Ioo (s₁ - δ₁) (e₁ + δ₁), h₁ x = 1)
    (hh₂ : ∀ y ∈ Set.Ioo (s₂ - δ₂) (e₂ + δ₂), h₂ y = 1)
    (c : Matrix (Fin (M₁ - 1)) (Fin (M₂ - 1)) ℝ) :
    extendedMaxError2D s₁ e₁ δ₁ s₂ e₂ δ₂ M₁ M₂ qExt₁ qExt₂ h₁ h₂
      (fun x y ↦ sinePoly2D (cutoffHalfPeriod s₁ e₁ δ₁) (cutoffHalfPeriod s₂ e₂ δ₂)
        M₁ M₂ c (x - cutoffOrigin s₁ δ₁) (y - cutoffOrigin s₂ δ₂)) = 0 :=
  extendedMaxError2D_eq_zero_of_eq_on_grid fun _ _ ↦
    nonperiodicSineInterp2D_sinePoly2D_eq hs₁ hδ₁ hs₂ hδ₂ hM₁ hM₂ hh₁ hh₂ c _ _

/-! ### 4. Concrete Benchmark Witness on `[2, 3]²` -/

/-- Piecewise-linear cut-off function on `[2, 3]` with `δ = 1` (`o = 1`, `b = 3`), equal to `1` on
`[2, 3]` and `0` outside `(1, 4)`. -/
private noncomputable def benchmarkCutoff23 (x : ℝ) : ℝ :=
  if x ≤ 1 then 0 else if x < 2 then x - 1 else if x ≤ 3 then 1 else if x < 4 then 4 - x else 0

private lemma benchmarkCutoff23_spec :
    benchmarkCutoff23 (2 - 1) = 0 ∧ benchmarkCutoff23 (3 + 1) = 0 ∧
      ∀ x ∈ Set.Icc (2 : ℝ) 3, benchmarkCutoff23 x = 1 := by
  refine ⟨by norm_num [benchmarkCutoff23], by norm_num [benchmarkCutoff23], fun x ⟨hx2, hx3⟩ ↦ ?_⟩
  simp [benchmarkCutoff23, (by linarith : ¬ (x ≤ 1)), (by linarith : ¬ (x < 2)), hx3]

/-- Benchmark witness on `[s, e] = [2, 3]` with `δ = 1` (`o = 1`, `b = 3`), `M₁ = M₂ = 4` (`q = 2`),
and smooth exponential kernel `k(x, y) = exp(x + y)`: the interpolation grid `S_g` contains `(2, 2)`
corresponding to node `(5/2, 5/2) ∈ [2, 3]²`, `nonperiodicSineInterp2D` is nonzero and matches
`exp(x + y)` at every grid node in `[2, 3]²`, and `gridMaxError2D = 0`. -/
theorem benchmark_exp_interp2D_witness :
    ∃ h : ℝ → ℝ,
      h (2 - 1) = 0 ∧ h (3 + 1) = 0 ∧ (∀ x ∈ Set.Icc (2 : ℝ) 3, h x = 1) ∧
      (2, 2) ∈ interpGridSet2D 2 3 1 2 3 1 4 4 ∧
      nonperiodicSineInterp2D 2 3 1 2 3 1 4 4 h h (fun x y ↦ Real.exp (x + y))
        (5 / 2) (5 / 2) = Real.exp 5 ∧
      (∀ p ∈ interpGridSet2D 2 3 1 2 3 1 4 4,
        let x := cutoffOrigin 2 1 + (p.1 : ℝ) * (cutoffHalfPeriod 2 3 1 / (4 : ℝ))
        let y := cutoffOrigin 2 1 + (p.2 : ℝ) * (cutoffHalfPeriod 2 3 1 / (4 : ℝ))
        nonperiodicSineInterp2D 2 3 1 2 3 1 4 4 h h (fun u v ↦ Real.exp (u + v)) x y =
          Real.exp (x + y)) ∧
      nonperiodicSineInterp2D 2 3 1 2 3 1 4 4 h h (fun x y ↦ Real.exp (x + y)) ≠ 0 ∧
      gridMaxError2D 2 3 1 2 3 1 4 4 h h (fun x y ↦ Real.exp (x + y)) = 0 := by
  rcases benchmarkCutoff23_spec with ⟨hh1, hh4, hhone⟩
  have h22 : (2, 2) ∈ interpGridSet2D 2 3 1 2 3 1 4 4 := by
    rw [mem_interpGridSet2D_iff]; norm_num [cutoffOrigin_def, cutoffHalfPeriod_def]
  have hall : ∀ p ∈ interpGridSet2D 2 3 1 2 3 1 4 4,
      let x := cutoffOrigin 2 1 + (p.1 : ℝ) * (cutoffHalfPeriod 2 3 1 / (4 : ℝ))
      let y := cutoffOrigin 2 1 + (p.2 : ℝ) * (cutoffHalfPeriod 2 3 1 / (4 : ℝ))
      nonperiodicSineInterp2D 2 3 1 2 3 1 4 4 benchmarkCutoff23 benchmarkCutoff23
        (fun u v ↦ Real.exp (u + v)) x y = Real.exp (x + y) := fun p hp ↦ by
    rcases mem_interpGridSet2D_iff.mp hp with ⟨hm, hn, hxm, hyn⟩
    exact nonperiodicSineInterp2D_eq_at_half_grid (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by omega) hh1 hh4 hhone hh1 hh4 hhone _ hm hn hxm hyn
  have heval52 : nonperiodicSineInterp2D 2 3 1 2 3 1 4 4 benchmarkCutoff23 benchmarkCutoff23
      (fun x y ↦ Real.exp (x + y)) (5 / 2) (5 / 2) = Real.exp 5 := by
    have hpt := hall (2, 2) h22; dsimp only at hpt
    rw [show cutoffOrigin 2 1 + ((2 : ℕ) : ℝ) * (cutoffHalfPeriod 2 3 1 / (4 : ℝ)) = 5 / 2 by
      norm_num [cutoffOrigin_def, cutoffHalfPeriod_def]] at hpt
    rw [hpt]; congr 1; norm_num
  refine ⟨benchmarkCutoff23, hh1, hh4, hhone, h22, heval52, hall, fun hzero ↦ ?_,
    gridMaxError2D_eq_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by omega) (by omega) hh1 hh4 hhone hh1 hh4 hhone _⟩
  rw [show nonperiodicSineInterp2D 2 3 1 2 3 1 4 4 benchmarkCutoff23 benchmarkCutoff23
      (fun x y ↦ Real.exp (x + y)) (5 / 2) (5 / 2) = 0 from by rw [hzero]; rfl] at heval52
  exact (Real.exp_pos 5).ne heval52

/-- Non-vacuity of the Section 2.2 `2^10 × 2^10` extended evaluation grid `S_e` on `[2, 3]²`
with `δ = 1` (`o = 1`, `b = 3`): `(512, 512) ∈ extendedGridSet2D 2 3 1 2 3 1 10 10`. -/
theorem extendedGridSet2D_benchmark_nonempty :
    (extendedGridSet2D 2 3 1 2 3 1 10 10).Nonempty := by
  refine ⟨(512, 512), ?_⟩
  rw [mem_extendedGridSet2D_iff]; norm_num [cutoffOrigin_def, cutoffHalfPeriod_def]

private lemma sup'_pos_of_mem {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ)
    (a : α) (ha : a ∈ s) (hpos : 0 < f a) : 0 < s.sup' hs f :=
  lt_of_lt_of_le hpos (Finset.le_sup' f ha)

/-- Non-vacuity witness for `S_e`, `S_g ⊆ S_e`, and `err_e` on `[2, 3]²` with `δ = 1`, `q = 2`
(`M₁ = M₂ = 4`), `qExt₁ = qExt₂ = 10`, and `k(x, y) = exp(x + y)`. -/
theorem benchmark_exp_extendedMaxError2D_witness :
    ∃ h : ℝ → ℝ,
      h (2 - 1) = 0 ∧ h (3 + 1) = 0 ∧ (∀ x ∈ Set.Icc (2 : ℝ) 3, h x = 1) ∧
      (512, 512) ∈ section2ExtendedGridSet2D 2 3 1 2 3 1 ∧
      gridNode2D 2 3 1 2 3 1 (2 ^ 10) (2 ^ 10) (512, 512) = (5 / 2, 5 / 2) ∧
      (interpGridSet2D 2 3 1 2 3 1 (2 ^ 2) (2 ^ 2)).image
          (gridNode2D 2 3 1 2 3 1 (2 ^ 2) (2 ^ 2)) ⊆
        (section2ExtendedGridSet2D 2 3 1 2 3 1).image
          (gridNode2D 2 3 1 2 3 1 (2 ^ 10) (2 ^ 10)) ∧
      0 < (section2ExtendedGridSet2D 2 3 1 2 3 1).sup'
        (section2ExtendedGridSet2D_def 2 3 1 2 3 1 ▸ extendedGridSet2D_benchmark_nonempty)
        (fun p ↦ let xy := gridNode2D 2 3 1 2 3 1 (2 ^ 10) (2 ^ 10) p; |Real.exp (xy.1 + xy.2)|) ∧
      0 ≤ extendedMaxError2D 2 3 1 2 3 1 4 4 10 10 h h (fun x y ↦ Real.exp (x + y)) ∧
      extendedMaxError2D 2 3 1 2 3 1 (2 ^ 10) (2 ^ 10) 10 10 h h
        (fun x y ↦ Real.exp (x + y)) = 0 := by
  rcases benchmarkCutoff23_spec with ⟨hh1, hh4, hhone⟩
  have hnode : gridNode2D 2 3 1 2 3 1 (2 ^ 10) (2 ^ 10) (512, 512) = (5 / 2, 5 / 2) := by
    simp only [gridNode2D_apply, Prod.mk.injEq]; norm_num [cutoffOrigin_def, cutoffHalfPeriod_def]
  have hsub := interpGridSet2D_subset_section2ExtendedGridSet2D 2 3 1 2 3 1 2 (by omega)
  let fsup : ℕ × ℕ → ℝ := fun p ↦
    let xy := gridNode2D 2 3 1 2 3 1 (2 ^ 10) (2 ^ 10) p; |Real.exp (xy.1 + xy.2)|
  have hsup : 0 < (section2ExtendedGridSet2D 2 3 1 2 3 1).sup'
      (section2ExtendedGridSet2D_def 2 3 1 2 3 1 ▸ extendedGridSet2D_benchmark_nonempty) fsup := by
    refine sup'_pos_of_mem _ _ _ (512, 512) ?_ (abs_pos.mpr (Real.exp_ne_zero _))
    rw [mem_section2ExtendedGridSet2D_iff, mem_extendedGridSet2D_iff]
    norm_num [cutoffOrigin_def, cutoffHalfPeriod_def]
  have herr_nn := extendedMaxError2D_nonneg 2 3 1 2 3 1 4 4 10 10 benchmarkCutoff23
    benchmarkCutoff23 (fun x y ↦ Real.exp (x + y))
  have herr_zero := extendedMaxError2D_self_eq_zero (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 10 10 hh1 hh4 hhone hh1 hh4 hhone (fun x y ↦ Real.exp (x + y))
  refine ⟨benchmarkCutoff23, hh1, hh4, hhone, ?_, hnode, hsub, hsup, herr_nn, herr_zero⟩
  rw [mem_section2ExtendedGridSet2D_iff, mem_extendedGridSet2D_iff]
  norm_num [cutoffOrigin_def, cutoffHalfPeriod_def]

end Papers.arxiv_2508_09413
