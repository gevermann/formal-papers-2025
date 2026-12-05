module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Shi, Bin Wang, Kai Liu, "A novel
   semi-analytical multiple invariants-preserving integrator for conservative PDEs",
   arXiv:2504.01307, https://arxiv.org/abs/2504.01307. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.EndpointCorrection.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2504_01307.DiscreteVariationalDerivative

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Trigonometric Orthonormal Basis and Spectral Differentiation Matrix on `[-l, l]`

Formalizes the trigonometric Fourier spectral basis, `L²([-l, l])` orthonormal expansion,
skew-symmetric spectral differentiation matrix, and `(2N+1)`-dimensional spectral
synthesis/analysis linear isometry from Section 4.2 of Wei Shi, Bin Wang, and Kai Liu
(arXiv:2504.01307) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_01307.spectralBasis`, `Papers.arxiv_2504_01307.orthonormal_spectralBasis`:
  `L²([-l, l])`-orthonormal trigonometric basis `ω_0, ω_{2j+1}, ω_{2(j+1)}` in `SmoothPeriodic l`.
* `Papers.arxiv_2504_01307.spectralCoeff`, `Papers.arxiv_2504_01307.hasSum_sq_spectralCoeff`,
  `Papers.arxiv_2504_01307.spectralCoeffLp`, `Papers.arxiv_2504_01307.hasSum_spectralExpansion`:
  spectral coefficients, `FourierSeries` bridge, Parseval's identity, `ℓ²(ℕ)` linear isometry, and
  pointwise Fourier expansion.
* `Papers.arxiv_2504_01307.symplecticBlock2`, `Papers.arxiv_2504_01307.spectralDiffMatrix`,
  `Papers.arxiv_2504_01307.spatialDeriv_spectralBasis_fin`,
  `Papers.arxiv_2504_01307.iteratedSpatialDeriv_spectralBasis_fin`: `2 × 2` skew-symmetric block
  `J`, `(2N+1) × (2N+1)` skew-symmetric differentiation matrix `D_{2N+1}`, and `ω^{(k)} = D^k ω`.
* `Papers.arxiv_2504_01307.spectralSynthesis`, `Papers.arxiv_2504_01307.spectralAnalysis`,
  `Papers.arxiv_2504_01307.spectralAnalysis_spectralSynthesis`,
  `Papers.arxiv_2504_01307.spatialDeriv_spectralSynthesis`,
  `Papers.arxiv_2504_01307.iteratedSpatialDeriv_spectralSynthesis`: `(2N+1)`-mode spectral
  synthesis linear isometry, left-inverse analysis map, and derivative commutation with `D_{2N+1}ᵀ`.

## Source correspondence

* Section 4.2, equations (27)–(30): trigonometric orthonormal basis `ω_j` on
  `[-l, l]`, skew-symmetric differentiation matrix `D` and `D_{2N+1}`, iterated basis derivative
  formula `ω^{(k)} = D^k ω`, and `(2N+1)`-mode truncated spectral representation.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Interval Matrix

namespace Papers.arxiv_2504_01307

/-! ### 1. Trigonometric Orthonormal Basis on `[-l, l]` -/

private noncomputable def spectralBasisFun (l : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  if m = 0 then Real.sqrt (1 / (2 * l))
  else if Even m then Real.sqrt (1 / l) * Real.cos (((m / 2 : ℕ) : ℝ) * ((x + l) / l) * Real.pi)
  else Real.sqrt (1 / l) * Real.sin (((m / 2 + 1 : ℕ) : ℝ) * ((x + l) / l) * Real.pi)

private theorem spectralBasisFun_contDiff (l : ℝ) (m : ℕ) :
    ContDiff ℝ ∞ (spectralBasisFun l m) := by unfold spectralBasisFun; split_ifs <;> fun_prop

private theorem trig_arg_add_two_mul {l : ℝ} (hl : l ≠ 0) (k : ℕ) (x : ℝ) :
    (k : ℝ) * ((x + 2 * l + l) / l) * Real.pi =
      (k : ℝ) * ((x + l) / l) * Real.pi + (k : ℤ) * (2 * Real.pi) := by
  push_cast; field_simp [hl]; ring

private theorem spectralBasisFun_periodic (l : ℝ) (m : ℕ) :
    Function.Periodic (spectralBasisFun l m) (2 * l) := by
  intro x; by_cases hl : l = 0
  · subst hl; simp
  · unfold spectralBasisFun; split_ifs with hm0 hmeven
    · rfl
    · rw [trig_arg_add_two_mul hl (m / 2) x, Real.cos_add_int_mul_two_pi]
    · rw [trig_arg_add_two_mul hl (m / 2 + 1) x, Real.sin_add_int_mul_two_pi]

/-- Trigonometric orthonormal basis functions `ω_m` on `[-l, l]` from Section 4.2, eq. (28):
`ω_0(x) = √(1 / (2l))`, `ω_{2(j+1)}(x) = √(1 / l) cos((j + 1) ((x + l) / l) π)`, and
`ω_{2j+1}(x) = √(1 / l) sin((j + 1) ((x + l) / l) π)`. -/
noncomputable def spectralBasis (l : ℝ) (m : ℕ) : SmoothPeriodic l where
  toFun := spectralBasisFun l m
  contDiff := spectralBasisFun_contDiff l m
  periodic := spectralBasisFun_periodic l m

/-- Unfolding identity for `spectralBasis`. -/
theorem spectralBasis_def (l : ℝ) (m : ℕ) :
    (spectralBasis l m : ℝ → ℝ) = fun x ↦
      if m = 0 then Real.sqrt (1 / (2 * l))
      else if Even m then Real.sqrt (1 / l) * Real.cos (((m / 2 : ℕ) : ℝ) * ((x + l) / l) * Real.pi)
      else Real.sqrt (1 / l) * Real.sin (((m / 2 + 1 : ℕ) : ℝ) * ((x + l) / l) * Real.pi) := by rfl

/-- Pointwise evaluation of `spectralBasis`. -/
theorem spectralBasis_apply (l : ℝ) (m : ℕ) (x : ℝ) :
    spectralBasis l m x =
      if m = 0 then Real.sqrt (1 / (2 * l))
      else if Even m then Real.sqrt (1 / l) * Real.cos (((m / 2 : ℕ) : ℝ) * ((x + l) / l) * Real.pi)
      else Real.sqrt (1 / l) * Real.sin (((m / 2 + 1 : ℕ) : ℝ) * ((x + l) / l) * Real.pi) := by rfl

/-- Zeroth trigonometric basis mode `ω_0(x) = √(1 / (2l))`. -/
@[simp, grind =]
theorem spectralBasis_zero_apply (l x : ℝ) :
    spectralBasis l 0 x = Real.sqrt (1 / (2 * l)) := by simp [spectralBasis_apply]

/-- Even positive trigonometric basis mode `ω_{2(j+1)}(x) = √(1 / l) cos((j + 1)((x + l)/l)π)`. -/
@[simp, grind =]
theorem spectralBasis_two_mul_succ_apply (l : ℝ) (j : ℕ) (x : ℝ) :
    spectralBasis l (2 * (j + 1)) x =
      Real.sqrt (1 / l) * Real.cos (((j + 1 : ℕ) : ℝ) * ((x + l) / l) * Real.pi) := by
  have hev : Even (2 * (j + 1)) := ⟨j + 1, by omega⟩
  simp [spectralBasis_apply, show 2 * (j + 1) ≠ 0 by omega, hev,
    show 2 * (j + 1) / 2 = j + 1 by omega]

/-- Odd trigonometric basis mode `ω_{2j+1}(x) = √(1 / l) sin((j + 1) ((x + l) / l) π)`. -/
@[simp, grind =]
theorem spectralBasis_two_mul_add_one_apply (l : ℝ) (j : ℕ) (x : ℝ) :
    spectralBasis l (2 * j + 1) x =
      Real.sqrt (1 / l) * Real.sin (((j + 1 : ℕ) : ℝ) * ((x + l) / l) * Real.pi) := by
  simp [spectralBasis_apply, Nat.not_even_two_mul_add_one j,
    show (2 * j + 1) / 2 + 1 = j + 1 by omega]

/-- Pointwise bound `|ω_m(x)| ≤ √(1 / l)` for `0 < l`. -/
theorem abs_spectralBasis_le {l : ℝ} (hl : 0 < l) (m : ℕ) (x : ℝ) :
    |spectralBasis l m x| ≤ Real.sqrt (1 / l) := by
  rw [spectralBasis_apply]; split_ifs
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (by gcongr; linarith)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

private theorem hasDerivAt_trig_arg (l : ℝ) (n : ℤ) (x : ℝ) :
    HasDerivAt (fun t ↦ (n : ℝ) * ((t + l) / l) * Real.pi) ((n : ℝ) * (1 / l) * Real.pi) x :=
  ((((hasDerivAt_id x).add_const l).div_const l).const_mul (n : ℝ)).mul_const Real.pi

private theorem trig_arg_endpoints {l : ℝ} (hl : l ≠ 0) (n : ℤ) :
    (n : ℝ) * ((l + l) / l) * Real.pi = 0 + n * (2 * Real.pi) ∧
      (n : ℝ) * ((-l + l) / l) * Real.pi = 0 := ⟨by field_simp [hl]; ring, by simp⟩

private theorem integral_cos_int_mul {l : ℝ} (hl : 0 < l) (n : ℤ) :
    ∫ x in -l..l, Real.cos ((n : ℝ) * ((x + l) / l) * Real.pi) = if n = 0 then 2 * l else 0 := by
  split_ifs with hn
  · subst hn; simp; ring
  · have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hderiv : ∀ x ∈ uIcc (-l) l,
        HasDerivAt
          (fun t ↦ (l / ((n : ℝ) * Real.pi)) * Real.sin ((n : ℝ) * ((t + l) / l) * Real.pi))
          (Real.cos ((n : ℝ) * ((x + l) / l) * Real.pi)) x := fun x _ ↦ by
      convert ((hasDerivAt_trig_arg l n x).sin).const_mul (l / ((n : ℝ) * Real.pi)) using 1
      field_simp [hl.ne', hnR, Real.pi_ne_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable (-l) l),
      (trig_arg_endpoints hl.ne' n).1, (trig_arg_endpoints hl.ne' n).2,
      Real.sin_add_int_mul_two_pi, Real.sin_zero]; ring

private theorem integral_sin_int_mul {l : ℝ} (hl : 0 < l) (n : ℤ) :
    ∫ x in -l..l, Real.sin ((n : ℝ) * ((x + l) / l) * Real.pi) = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hderiv : ∀ x ∈ uIcc (-l) l,
        HasDerivAt
          (fun t ↦ -(l / ((n : ℝ) * Real.pi)) * Real.cos ((n : ℝ) * ((t + l) / l) * Real.pi))
          (Real.sin ((n : ℝ) * ((x + l) / l) * Real.pi)) x := fun x _ ↦ by
      convert ((hasDerivAt_trig_arg l n x).cos).const_mul (-(l / ((n : ℝ) * Real.pi))) using 1
      field_simp [hl.ne', hnR, Real.pi_ne_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable (-l) l),
      (trig_arg_endpoints hl.ne' n).1, (trig_arg_endpoints hl.ne' n).2,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]; ring

private theorem trig_args_sum_diff (a b : ℕ) (x l : ℝ) :
    let θ := ((x + l) / l) * Real.pi
    (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * ((x + l) / l) * Real.pi = (a : ℝ) * θ - (b : ℝ) * θ ∧
    (((a : ℤ) + (b : ℤ) : ℤ) : ℝ) * ((x + l) / l) * Real.pi = (a : ℝ) * θ + (b : ℝ) * θ ∧
    (a : ℝ) * ((x + l) / l) * Real.pi = (a : ℝ) * θ ∧
    (b : ℝ) * ((x + l) / l) * Real.pi = (b : ℝ) * θ := by
  dsimp only; push_cast; refine ⟨by ring, by ring, by ring, by ring⟩

private theorem integral_cos_mul_cos {l : ℝ} (hl : 0 < l) (a b : ℕ) (ha : 1 ≤ a) :
    ∫ x in -l..l, Real.cos ((a : ℝ) * ((x + l) / l) * Real.pi) *
        Real.cos ((b : ℝ) * ((x + l) / l) * Real.pi) = if a = b then l else 0 := by
  rw [show (fun x ↦ Real.cos ((a : ℝ) * ((x + l) / l) * Real.pi) *
        Real.cos ((b : ℝ) * ((x + l) / l) * Real.pi)) = fun x ↦ (1 / 2 : ℝ) *
      (Real.cos ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * ((x + l) / l) * Real.pi) +
        Real.cos ((((a : ℤ) + (b : ℤ) : ℤ) : ℝ) * ((x + l) / l) * Real.pi)) by
      ext x; obtain ⟨h1, h2, haθ, hbθ⟩ := trig_args_sum_diff a b x l
      rw [h1, h2, haθ, hbθ, Real.cos_sub, Real.cos_add]; ring,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable (-l) l)
      ((by fun_prop : Continuous _).intervalIntegrable (-l) l),
    integral_cos_int_mul hl ((a : ℤ) - (b : ℤ)), integral_cos_int_mul hl ((a : ℤ) + (b : ℤ))]
  simp only [show (a : ℤ) + (b : ℤ) ≠ 0 by omega, ↓reduceIte,
    show ((a : ℤ) - (b : ℤ) = 0) ↔ a = b by omega]; split_ifs <;> ring

private theorem integral_sin_mul_sin {l : ℝ} (hl : 0 < l) (a b : ℕ) (ha : 1 ≤ a) :
    ∫ x in -l..l, Real.sin ((a : ℝ) * ((x + l) / l) * Real.pi) *
        Real.sin ((b : ℝ) * ((x + l) / l) * Real.pi) = if a = b then l else 0 := by
  rw [show (fun x ↦ Real.sin ((a : ℝ) * ((x + l) / l) * Real.pi) *
        Real.sin ((b : ℝ) * ((x + l) / l) * Real.pi)) = fun x ↦ (1 / 2 : ℝ) *
      (Real.cos ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * ((x + l) / l) * Real.pi) -
        Real.cos ((((a : ℤ) + (b : ℤ) : ℤ) : ℝ) * ((x + l) / l) * Real.pi)) by
      ext x; obtain ⟨h1, h2, haθ, hbθ⟩ := trig_args_sum_diff a b x l
      rw [h1, h2, haθ, hbθ, Real.cos_sub, Real.cos_add]; ring,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable (-l) l)
      ((by fun_prop : Continuous _).intervalIntegrable (-l) l),
    integral_cos_int_mul hl ((a : ℤ) - (b : ℤ)), integral_cos_int_mul hl ((a : ℤ) + (b : ℤ))]
  simp only [show (a : ℤ) + (b : ℤ) ≠ 0 by omega, ↓reduceIte,
    show ((a : ℤ) - (b : ℤ) = 0) ↔ a = b by omega]; split_ifs <;> ring

private theorem integral_sin_mul_cos {l : ℝ} (hl : 0 < l) (a b : ℕ) :
    ∫ x in -l..l, Real.sin ((a : ℝ) * ((x + l) / l) * Real.pi) *
        Real.cos ((b : ℝ) * ((x + l) / l) * Real.pi) = 0 := by
  rw [show (fun x ↦ Real.sin ((a : ℝ) * ((x + l) / l) * Real.pi) *
        Real.cos ((b : ℝ) * ((x + l) / l) * Real.pi)) = fun x ↦ (1 / 2 : ℝ) *
      (Real.sin ((((a : ℤ) + (b : ℤ) : ℤ) : ℝ) * ((x + l) / l) * Real.pi) +
        Real.sin ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * ((x + l) / l) * Real.pi)) by
      ext x; obtain ⟨h1, h2, haθ, hbθ⟩ := trig_args_sum_diff a b x l
      rw [h2, h1, haθ, hbθ, Real.sin_add, Real.sin_sub]; ring,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable (-l) l)
      ((by fun_prop : Continuous _).intervalIntegrable (-l) l),
    integral_sin_int_mul hl ((a : ℤ) + (b : ℤ)), integral_sin_int_mul hl ((a : ℤ) - (b : ℤ))]
  ring

private theorem nat_parity_cases (m : ℕ) :
    m = 0 ∨ (∃ j : ℕ, m = 2 * (j + 1)) ∨ (∃ j : ℕ, m = 2 * j + 1) := by
  rcases Nat.even_or_odd m with ⟨_ | j, hk⟩ | ⟨k, hk⟩
  · left; omega
  · right; left; exact ⟨j, by omega⟩
  · right; right; exact ⟨k, hk⟩

private theorem mul_sqrt_mul_sqrt (c : ℝ) (f g : ℝ → ℝ) :
    (fun x ↦ c * f x * (c * g x)) = fun x ↦ (c * c) * (f x * g x) := by ext x; ring

private theorem inner_spectralBasis_zero_trig (l : ℝ) (g : ℝ → ℝ)
    (hg : ∫ x in -l..l, g x = 0) :
    ∫ x in -l..l, Real.sqrt (1 / (2 * l)) * (Real.sqrt (1 / l) * g x) = 0 := by
  have hconst : (fun x ↦ Real.sqrt (1 / (2 * l)) * (Real.sqrt (1 / l) * g x)) =
      fun x ↦ (Real.sqrt (1 / (2 * l)) * Real.sqrt (1 / l)) * g x := by ext x; ring
  rw [hconst, intervalIntegral.integral_const_mul, hg, mul_zero]

private theorem inner_spectralBasis_zero_even {l : ℝ} [Fact (0 < l)] (j : ℕ) :
    ⟪spectralBasis l 0, spectralBasis l (2 * (j + 1))⟫_ℝ = 0 := by
  have hl : 0 < l := Fact.out
  rw [SmoothPeriodic.inner_apply]
  simp only [spectralBasis_zero_apply, spectralBasis_two_mul_succ_apply]
  refine inner_spectralBasis_zero_trig l _ ?_
  have hneZ : ((j + 1 : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  simpa only [Int.cast_natCast] using
    (integral_cos_int_mul hl ((j + 1 : ℕ) : ℤ)).trans (ite_eq_right_iff.mpr fun h ↦ (hneZ h).elim)

private theorem inner_spectralBasis_zero_odd {l : ℝ} [Fact (0 < l)] (j : ℕ) :
    ⟪spectralBasis l 0, spectralBasis l (2 * j + 1)⟫_ℝ = 0 := by
  have hl : 0 < l := Fact.out
  rw [SmoothPeriodic.inner_apply]
  simp only [spectralBasis_zero_apply, spectralBasis_two_mul_add_one_apply]
  refine inner_spectralBasis_zero_trig l _ ?_
  simpa only [Int.cast_natCast] using integral_sin_int_mul hl ((j + 1 : ℕ) : ℤ)

private theorem inner_spectralBasis_odd_even {l : ℝ} [Fact (0 < l)] (j₁ j₂ : ℕ) :
    ⟪spectralBasis l (2 * j₁ + 1), spectralBasis l (2 * (j₂ + 1))⟫_ℝ = 0 := by
  have hl : 0 < l := Fact.out
  rw [SmoothPeriodic.inner_apply]
  simp only [spectralBasis_two_mul_add_one_apply, spectralBasis_two_mul_succ_apply]
  rw [mul_sqrt_mul_sqrt, intervalIntegral.integral_const_mul, integral_sin_mul_cos hl, mul_zero]

private theorem integral_sqrt_mul_trig_sq {l : ℝ} (hl : 0 < l) (f g : ℝ → ℝ) (c : ℝ)
    (hfg : ∫ x in -l..l, f x * g x = c) :
    ∫ x in -l..l, (Real.sqrt (1 / l) * f x) * (Real.sqrt (1 / l) * g x) = (1 / l) * c := by
  rw [mul_sqrt_mul_sqrt, intervalIntegral.integral_const_mul, hfg, ← sq,
    Real.sq_sqrt (by positivity)]

/-- `L²([-l, l])` inner product `∫_{-l}^l ω_i(x) ω_j(x) dx = δ_{ij}` of the trigonometric basis. -/
theorem inner_spectralBasis {l : ℝ} [Fact (0 < l)] (i j : ℕ) :
    ⟪spectralBasis l i, spectralBasis l j⟫_ℝ = if i = j then 1 else 0 := by
  have hl : 0 < l := Fact.out
  rcases nat_parity_cases i with rfl | ⟨j₁, rfl⟩ | ⟨j₁, rfl⟩ <;>
    rcases nat_parity_cases j with rfl | ⟨j₂, rfl⟩ | ⟨j₂, rfl⟩
  · rw [SmoothPeriodic.inner_apply]; simp only [↓reduceIte, spectralBasis_zero_apply]
    rw [intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, smul_eq_mul,
      ← sq, Real.sq_sqrt (by positivity), mul_one_div_cancel (by positivity)]
  · rw [ite_eq_right_iff.mpr (by omega)]; exact inner_spectralBasis_zero_even j₂
  · rw [ite_eq_right_iff.mpr (by omega)]; exact inner_spectralBasis_zero_odd j₂
  · rw [ite_eq_right_iff.mpr (by omega), real_inner_comm]; exact inner_spectralBasis_zero_even j₁
  · rw [SmoothPeriodic.inner_apply]; simp only [spectralBasis_two_mul_succ_apply]
    have heq : (2 * (j₁ + 1) = 2 * (j₂ + 1)) ↔ (j₁ + 1 = j₂ + 1) := by omega
    rw [integral_sqrt_mul_trig_sq hl _ _ _ (integral_cos_mul_cos hl (j₁ + 1) (j₂ + 1) (by omega))]
    simp only [heq]; split_ifs <;> simp [hl.ne']
  · rw [ite_eq_right_iff.mpr (by omega), real_inner_comm]; exact inner_spectralBasis_odd_even j₂ j₁
  · rw [ite_eq_right_iff.mpr (by omega), real_inner_comm]; exact inner_spectralBasis_zero_odd j₁
  · rw [ite_eq_right_iff.mpr (by omega)]; exact inner_spectralBasis_odd_even j₁ j₂
  · rw [SmoothPeriodic.inner_apply]; simp only [spectralBasis_two_mul_add_one_apply]
    have heq : (2 * j₁ + 1 = 2 * j₂ + 1) ↔ (j₁ + 1 = j₂ + 1) := by omega
    rw [integral_sqrt_mul_trig_sq hl _ _ _ (integral_sin_mul_sin hl (j₁ + 1) (j₂ + 1) (by omega))]
    simp only [heq]; split_ifs <;> simp [hl.ne']

/-- Orthonormality of `spectralBasis l` in `SmoothPeriodic l` when `0 < l`. -/
theorem orthonormal_spectralBasis {l : ℝ} [Fact (0 < l)] : Orthonormal ℝ (spectralBasis l) :=
  orthonormal_iff_ite.mpr inner_spectralBasis

/-- Unit `L²([-l, l])` norm `‖ω_m‖ = 1` of each trigonometric basis element. -/
theorem norm_spectralBasis {l : ℝ} [Fact (0 < l)] (m : ℕ) : ‖spectralBasis l m‖ = 1 :=
  orthonormal_spectralBasis.norm_eq_one m

/-! ### 2. Spectral Coefficients, `FourierSeries` Bridge, Parseval, and Pointwise Expansion -/

/-- The `m`-th spectral coefficient `u_m = ⟪u, ω_m⟫_{L²([-l, l])}` of `u ∈ SmoothPeriodic l`. -/
noncomputable def spectralCoeff {l : ℝ} [Fact (0 < l)] (u : SmoothPeriodic l) (m : ℕ) : ℝ :=
  ⟪u, spectralBasis l m⟫_ℝ

/-- Unfolding identity for `spectralCoeff`. -/
theorem spectralCoeff_def {l : ℝ} [Fact (0 < l)] (u : SmoothPeriodic l) (m : ℕ) :
    spectralCoeff u m = ⟪u, spectralBasis l m⟫_ℝ := by rfl
/-- Integral evaluation of `spectralCoeff`. -/
@[simp, grind =]
theorem spectralCoeff_apply {l : ℝ} [Fact (0 < l)] (u : SmoothPeriodic l) (m : ℕ) :
    spectralCoeff u m = ∫ x in -l..l, u x * spectralBasis l m x := by
  rw [spectralCoeff_def, SmoothPeriodic.inner_apply]
/-- Spectral coefficients of the zero profile vanish. -/
theorem spectralCoeff_zero {l : ℝ} [Fact (0 < l)] (m : ℕ) :
    spectralCoeff (0 : SmoothPeriodic l) m = 0 := by rw [spectralCoeff_def, inner_zero_left]
/-- Additivity of `spectralCoeff`. -/
theorem spectralCoeff_add {l : ℝ} [Fact (0 < l)] (u v : SmoothPeriodic l) (m : ℕ) :
    spectralCoeff (u + v) m = spectralCoeff u m + spectralCoeff v m := by
  rw [spectralCoeff_def, spectralCoeff_def, spectralCoeff_def, inner_add_left]
/-- Subtraction rule for `spectralCoeff`. -/
theorem spectralCoeff_sub {l : ℝ} [Fact (0 < l)] (u v : SmoothPeriodic l) (m : ℕ) :
    spectralCoeff (u - v) m = spectralCoeff u m - spectralCoeff v m := by
  rw [spectralCoeff_def, spectralCoeff_def, spectralCoeff_def, inner_sub_left]
/-- Scalar multiplication rule for `spectralCoeff`. -/
theorem spectralCoeff_smul {l : ℝ} [Fact (0 < l)] (c : ℝ) (u : SmoothPeriodic l) (m : ℕ) :
    spectralCoeff (c • u) m = c * spectralCoeff u m := by
  rw [spectralCoeff_def, spectralCoeff_def, inner_smul_left, starRingEnd_apply, star_trivial]
/-- Kronecker-delta evaluation of `spectralCoeff` on `spectralBasis`. -/
theorem spectralCoeff_spectralBasis {l : ℝ} [Fact (0 < l)] (i m : ℕ) :
    spectralCoeff (spectralBasis l i) m = if i = m then 1 else 0 := inner_spectralBasis i m

private theorem fourierFreq_two_mul_eq {l : ℝ} (hl : l ≠ 0) (k : ℕ) (x : ℝ) :
    FourierSeries.fourierFreq (2 * l) k * (x + l) = (k : ℝ) * ((x + l) / l) * Real.pi := by
  rw [FourierSeries.fourierFreq_def]; field_simp [hl]

private theorem integral_shift_trig_scaled {l : ℝ} (hl : 0 < l) (u : SmoothPeriodic l)
    (g : ℝ → ℝ) (k : ℕ) :
    (∫ x in -l..l, u x * (Real.sqrt (1 / l) * g ((k : ℝ) * ((x + l) / l) * Real.pi))) =
      Real.sqrt l * ((2 / (2 * l)) *
        ∫ t in (0 : ℝ)..(2 * l), u (t - l) * g (FourierSeries.fourierFreq (2 * l) k * t)) := by
  have hshift : (∫ t in (0 : ℝ)..(2 * l),
      u (t - l) * g (FourierSeries.fourierFreq (2 * l) k * t)) =
      ∫ x in -l..l, u x * g ((k : ℝ) * ((x + l) / l) * Real.pi) := by
    have hrew : (fun t ↦ u (t - l) * g (FourierSeries.fourierFreq (2 * l) k * t)) =
        fun t ↦ u (t - l) * g (FourierSeries.fourierFreq (2 * l) k * ((t - l) + l)) := by
      ext t; ring_nf
    rw [hrew, intervalIntegral.integral_comp_sub_right
      (fun x ↦ u x * g (FourierSeries.fourierFreq (2 * l) k * (x + l))) l]
    have ha : (0 : ℝ) - l = -l := by ring
    have hb : 2 * l - l = l := by ring
    rw [ha, hb]; congr 1 with x; rw [fourierFreq_two_mul_eq hl.ne' k x]
  have hfactor : (fun x ↦ u x * (Real.sqrt (1 / l) * g ((k : ℝ) * ((x + l) / l) * Real.pi))) =
      fun x ↦ Real.sqrt (1 / l) * (u x * g ((k : ℝ) * ((x + l) / l) * Real.pi)) := by ext x; ring
  have hsqrt : Real.sqrt (1 / l) = Real.sqrt l * (2 / (2 * l)) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 / (2 * l) by positivity), ← Real.sqrt_mul hl.le]
    congr 1; field_simp [hl.ne']
  rw [hfactor, intervalIntegral.integral_const_mul, hshift, hsqrt]; ring

/-- Bridge between `spectralCoeff u 0` and `FourierSeries.realFourierCosCoeff (2 * l)` of
`t ↦ u (t - l)`. -/
theorem spectralCoeff_zero_eq_realFourierCosCoeff {l : ℝ} [Fact (0 < l)] (u : SmoothPeriodic l) :
    spectralCoeff u 0 =
      Real.sqrt (l / 2) * FourierSeries.realFourierCosCoeff (2 * l) (fun t ↦ u (t - l)) 0 := by
  have hl : 0 < l := Fact.out
  rw [spectralCoeff_apply, FourierSeries.realFourierCosCoeff_zero_index]
  have hshift : (∫ t in (0 : ℝ)..(2 * l), u (t - l)) = ∫ x in -l..l, u x := by
    rw [intervalIntegral.integral_comp_sub_right (fun x ↦ u x) l]; congr 1 <;> ring
  have hsqrt : Real.sqrt (1 / (2 * l)) = Real.sqrt (l / 2) * (2 / (2 * l)) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 / (2 * l) by positivity),
      ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hl.ne']
  rw [hshift]; simp only [spectralBasis_zero_apply, intervalIntegral.integral_mul_const, hsqrt]
  ring

/-- Bridge between `spectralCoeff u (2 * (j + 1))` and `FourierSeries.realFourierCosCoeff (2 * l)`.
-/
theorem spectralCoeff_two_mul_succ_eq_realFourierCosCoeff {l : ℝ} [Fact (0 < l)]
    (u : SmoothPeriodic l) (j : ℕ) :
    spectralCoeff u (2 * (j + 1)) =
      Real.sqrt l * FourierSeries.realFourierCosCoeff (2 * l) (fun t ↦ u (t - l)) (j + 1) := by
  rw [spectralCoeff_apply, FourierSeries.realFourierCosCoeff_def]
  simp only [spectralBasis_two_mul_succ_apply]
  exact integral_shift_trig_scaled Fact.out u Real.cos (j + 1)

/-- Bridge between `spectralCoeff u (2 * j + 1)` and `FourierSeries.realFourierSinCoeff (2 * l)`. -/
theorem spectralCoeff_two_mul_add_one_eq_realFourierSinCoeff {l : ℝ} [Fact (0 < l)]
    (u : SmoothPeriodic l) (j : ℕ) :
    spectralCoeff u (2 * j + 1) =
      Real.sqrt l * FourierSeries.realFourierSinCoeff (2 * l) (fun t ↦ u (t - l)) (j + 1) := by
  rw [spectralCoeff_apply, FourierSeries.realFourierSinCoeff_def]
  simp only [spectralBasis_two_mul_add_one_apply]
  exact integral_shift_trig_scaled Fact.out u Real.sin (j + 1)

private theorem finset_range_two_mul_succ_add_one (N : ℕ) :
    Finset.range (2 * (N + 1) + 1) =
      insert (2 * (N + 1)) (insert (2 * N + 1) (Finset.range (2 * N + 1))) := by
  ext m; simp only [Finset.mem_range, Finset.mem_insert]; omega

/-- The `(2N+1)`-term spectral partial sum equals `FourierSeries.realFourierPartialSum (2 * l)`
evaluated at `x + l`. -/
theorem sum_spectralCoeff_mul_spectralBasis_eq_realFourierPartialSum {l : ℝ} [Fact (0 < l)]
    (u : SmoothPeriodic l) (N : ℕ) (x : ℝ) :
    (∑ m ∈ Finset.range (2 * N + 1), spectralCoeff u m * spectralBasis l m x) =
      FourierSeries.realFourierPartialSum (2 * l) (fun t ↦ u (t - l)) N (x + l) := by
  have hl : 0 < l := Fact.out
  induction N with
  | zero =>
    simp only [Nat.mul_zero, zero_add, Finset.range_one, Finset.sum_singleton,
      spectralCoeff_zero_eq_realFourierCosCoeff, spectralBasis_zero_apply,
      FourierSeries.realFourierPartialSum_zero]
    rw [mul_right_comm, ← Real.sqrt_mul (by positivity),
      show (l / 2) * (1 / (2 * l)) = (1 / 2 : ℝ) ^ 2 by field_simp [hl.ne'],
      Real.sqrt_sq (by positivity)]; ring
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsqrt : Real.sqrt l * Real.sqrt (1 / l) = 1 := by
      rw [← Real.sqrt_mul (by positivity), mul_one_div_cancel hl.ne', Real.sqrt_one]
    rw [finset_range_two_mul_succ_add_one N,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_range]; omega),
      Finset.sum_insert Finset.notMem_range_self, ih,
      FourierSeries.realFourierPartialSum_def, FourierSeries.realFourierPartialSum_def,
      hIcc, Finset.sum_insert (by simp),
      spectralCoeff_two_mul_succ_eq_realFourierCosCoeff,
      spectralCoeff_two_mul_add_one_eq_realFourierSinCoeff,
      spectralBasis_two_mul_succ_apply, spectralBasis_two_mul_add_one_apply,
      fourierFreq_two_mul_eq hl.ne' (N + 1) x]
    set c := FourierSeries.realFourierCosCoeff (2 * l) (fun t ↦ u (t - l)) (N + 1)
    set s := FourierSeries.realFourierSinCoeff (2 * l) (fun t ↦ u (t - l)) (N + 1)
    set θ := (((N + 1 : ℕ) : ℝ) * ((x + l) / l) * Real.pi)
    rw [show Real.sqrt l * c * (Real.sqrt (1 / l) * Real.cos θ) =
          (Real.sqrt l * Real.sqrt (1 / l)) * (c * Real.cos θ) by ring,
      show Real.sqrt l * s * (Real.sqrt (1 / l) * Real.sin θ) =
          (Real.sqrt l * Real.sqrt (1 / l)) * (s * Real.sin θ) by ring, hsqrt]; ring

private theorem sq_spectralCoeff_pair {l : ℝ} [Fact (0 < l)] (u : SmoothPeriodic l) (j : ℕ) :
    spectralCoeff u (2 * (j + 1)) ^ 2 + spectralCoeff u (2 * j + 1) ^ 2 =
      l * (FourierSeries.realFourierCosCoeff (2 * l) (fun t ↦ u (t - l)) (j + 1) ^ 2 +
        FourierSeries.realFourierSinCoeff (2 * l) (fun t ↦ u (t - l)) (j + 1) ^ 2) := by
  rw [spectralCoeff_two_mul_succ_eq_realFourierCosCoeff,
    spectralCoeff_two_mul_add_one_eq_realFourierSinCoeff, mul_pow, mul_pow,
    Real.sq_sqrt (Fact.out : 0 < l).le]; ring

/-- Parseval's identity on `SmoothPeriodic l`: `∑_{m=0}^∞ u_m^2 = ‖u‖_{L²([-l, l])}^2`. -/
theorem hasSum_sq_spectralCoeff {l : ℝ} [Fact (0 < l)] (u : SmoothPeriodic l) :
    HasSum (fun m : ℕ ↦ spectralCoeff u m ^ 2) (‖u‖ ^ 2) := by
  have hl : 0 < l := Fact.out
  have h2l : 0 < 2 * l := by linarith
  set f : ℝ → ℝ := fun t ↦ u (t - l)
  have hf_cont : Continuous f := u.continuous.comp (continuous_id.sub continuous_const)
  have hf_mem : MemLp f 2 (volume.restrict (Ioc 0 (2 * l))) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc 0 (2 * l)) hf_cont.continuousOn
    exact MemLp.of_bound hf_cont.aestronglyMeasurable C
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hC t (Ioc_subset_Icc_self ht))
  have hparseval := FourierSeries.hasSum_l2_error_realFourierPartialSum h2l hf_mem 0
  set a0 : ℝ := FourierSeries.realFourierCosCoeff (2 * l) f 0
  have hrhs : (∫ t in (0 : ℝ)..(2 * l),
      (f t - FourierSeries.realFourierPartialSum (2 * l) f 0 t) ^ 2) =
      ‖u‖ ^ 2 - spectralCoeff u 0 ^ 2 := by
    simp_rw [FourierSeries.realFourierPartialSum_zero]
    rw [intervalIntegral.integral_comp_sub_right (fun x ↦ (u x - a0 / 2) ^ 2) l,
      show (0 : ℝ) - l = -l by ring, show 2 * l - l = l by ring]
    have hc1 : Continuous (fun x ↦ u x ^ 2) := u.continuous.pow 2
    have hc2 : Continuous (fun x ↦ -(a0 * u x)) := (continuous_const.mul u.continuous).neg
    have hc3 : Continuous (fun _ : ℝ ↦ (a0 / 2) ^ 2) := continuous_const
    have hc23 : Continuous (fun x ↦ -(a0 * u x) + (a0 / 2) ^ 2) := hc2.add hc3
    have hexp : (fun x ↦ (u x - a0 / 2) ^ 2) =
        fun x ↦ u x ^ 2 + (-(a0 * u x) + (a0 / 2) ^ 2) := by ext x; ring
    have ha0_int : ∫ x in -l..l, u x = l * a0 := by
      have h0 : a0 = (2 / (2 * l)) * ∫ x in -l..l, u x := by
        dsimp [a0, f]; rw [FourierSeries.realFourierCosCoeff_zero_index,
          intervalIntegral.integral_comp_sub_right (fun x ↦ u x) l,
          show (0 : ℝ) - l = -l by ring, show 2 * l - l = l by ring]
      rw [h0]; field_simp [hl.ne']
    have hc0 : spectralCoeff u 0 ^ 2 = (l / 2) * a0 ^ 2 := by
      rw [spectralCoeff_zero_eq_realFourierCosCoeff, mul_pow, Real.sq_sqrt (by positivity)]
    rw [hexp, intervalIntegral.integral_add (hc1.intervalIntegrable (-l) l)
        (hc23.intervalIntegrable (-l) l),
      intervalIntegral.integral_add (hc2.intervalIntegrable (-l) l) (hc3.intervalIntegrable (-l) l),
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, smul_eq_mul,
      ← SmoothPeriodic.norm_sq_eq_integral, ha0_int, hc0]; ring
  rw [hrhs] at hparseval
  have htend_odd : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (2 * N + 1), spectralCoeff u m ^ 2)
      atTop (nhds (‖u‖ ^ 2)) := by
    have ht0 := (((hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by split_ifs <;> positivity) _).mp
      hparseval).add_const (spectralCoeff u 0 ^ 2)).comp (tendsto_add_atTop_nat 1)
    rw [sub_add_cancel] at ht0
    refine ht0.congr fun N ↦ ?_
    induction N with
    | zero => simp
    | succ N ih =>
      dsimp only [Function.comp_apply] at ih ⊢
      rw [Finset.sum_range_succ, add_right_comm, ih, finset_range_two_mul_succ_add_one N,
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_range]; omega),
        Finset.sum_insert Finset.notMem_range_self]
      split_ifs with h0
      · omega
      · rw [show (2 * l) / 2 = l by ring, ← sq_spectralCoeff_pair u N]; ring
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ sq_nonneg _) _).mpr (tendsto_order.mpr ⟨?_, ?_⟩)
  · intro a ha
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp htend_odd).1 a ha)
    refine eventually_atTop.mpr ⟨2 * N₀ + 1, fun M hM ↦ (hN₀ N₀ le_rfl).trans_le ?_⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM) fun _ _ _ ↦ sq_nonneg _
  · intro a ha
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp htend_odd).2 a ha)
    refine eventually_atTop.mpr ⟨N₀, fun M hM ↦ lt_of_le_of_lt ?_ (hN₀ M hM)⟩
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ ?_
    exact sq_nonneg _

/-- Summability of squared spectral coefficients `∑ m, (spectralCoeff u m)^2`. -/
theorem summable_sq_spectralCoeff {l : ℝ} [Fact (0 < l)] (u : SmoothPeriodic l) :
    Summable (fun m : ℕ ↦ spectralCoeff u m ^ 2) := (hasSum_sq_spectralCoeff u).summable
/-- Parseval `tsum` identity `∑' m, (spectralCoeff u m)^2 = ‖u‖^2`. -/
theorem tsum_sq_spectralCoeff {l : ℝ} [Fact (0 < l)] (u : SmoothPeriodic l) :
    (∑' m : ℕ, spectralCoeff u m ^ 2) = ‖u‖ ^ 2 := (hasSum_sq_spectralCoeff u).tsum_eq
private noncomputable def spectralCoeffPreLp {l : ℝ} [Fact (0 < l)]
    (u : SmoothPeriodic l) : PreLp (fun _ : ℕ ↦ ℝ) := spectralCoeff u
private theorem memℓp_spectralCoeff {l : ℝ} [Fact (0 < l)] (u : SmoothPeriodic l) :
    Memℓp (spectralCoeffPreLp u) 2 :=
  memℓp_gen
    (by simpa [spectralCoeffPreLp, Real.norm_eq_abs, sq_abs] using summable_sq_spectralCoeff u)

/-- Linear isometric embedding `u ↦ (⟪u, ω_m⟫)_{m ≥ 0}` from `SmoothPeriodic l` into `ℓ²(ℕ)`. -/
noncomputable def spectralCoeffLp (l : ℝ) [Fact (0 < l)] :
    SmoothPeriodic l →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.isometryOfInner
    { toFun := fun u ↦ ⟨spectralCoeffPreLp u, memℓp_spectralCoeff u⟩
      map_add' := fun u v ↦ by ext m; exact spectralCoeff_add u v m
      map_smul' := fun c u ↦ by ext m; exact spectralCoeff_smul c u m }
    (fun u v ↦ by
      let φ (w : SmoothPeriodic l) : lp (fun _ : ℕ ↦ ℝ) 2 :=
        ⟨spectralCoeffPreLp w, memℓp_spectralCoeff w⟩
      have hnorm (w : SmoothPeriodic l) : ⟪φ w, φ w⟫_ℝ = ‖w‖ ^ 2 := by
        rw [lp.inner_eq_tsum]
        simpa [φ, spectralCoeffPreLp, RCLike.inner_apply, sq] using tsum_sq_spectralCoeff w
      have hadd : φ (u + v) = φ u + φ v := by ext m; exact spectralCoeff_add u v m
      have hpol : ⟪φ u, φ v⟫_ℝ = (⟪φ (u + v), φ (u + v)⟫_ℝ - ⟪φ u, φ u⟫_ℝ - ⟪φ v, φ v⟫_ℝ) / 2 := by
        rw [hadd, inner_add_left, inner_add_right, inner_add_right, real_inner_comm]; ring
      change ⟪φ u, φ v⟫_ℝ = ⟪u, v⟫_ℝ
      rw [hpol, hnorm (u + v), hnorm u, hnorm v,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_add_left, inner_add_right, inner_add_right, real_inner_comm u v]; ring)

/-- Unfolding identity for `spectralCoeffLp`. -/
theorem spectralCoeffLp_def (l : ℝ) [Fact (0 < l)] (u : SmoothPeriodic l) :
    (spectralCoeffLp l u : ℕ → ℝ) = spectralCoeff u := by rfl
/-- Coordinate evaluation of `spectralCoeffLp`. -/
@[simp, grind =]
theorem spectralCoeffLp_apply (l : ℝ) [Fact (0 < l)] (u : SmoothPeriodic l) (m : ℕ) :
    spectralCoeffLp l u m = spectralCoeff u m := by rfl
/-- Inner-product preservation under `spectralCoeffLp`. -/
theorem spectralCoeffLp_inner (l : ℝ) [Fact (0 < l)] (u v : SmoothPeriodic l) :
    ⟪spectralCoeffLp l u, spectralCoeffLp l v⟫_ℝ = ⟪u, v⟫_ℝ := (spectralCoeffLp l).inner_map_map u v
/-- Norm preservation under `spectralCoeffLp`. -/
theorem spectralCoeffLp_norm (l : ℝ) [Fact (0 < l)] (u : SmoothPeriodic l) :
    ‖spectralCoeffLp l u‖ = ‖u‖ := (spectralCoeffLp l).norm_map u

/-! ### 3. Skew-Symmetric Differentiation Matrix `D_{2N+1}` and Basis Derivatives -/

/-- The `2 × 2` skew-symmetric symplectic block `J = [[0, 1], [-1, 0]]` from Section 4.2. -/
def symplecticBlock2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
/-- Unfolding identity for `symplecticBlock2`. -/
theorem symplecticBlock2_def : symplecticBlock2 = !![0, 1; -1, 0] := by rfl
/-- Entrywise evaluation of `symplecticBlock2`. -/
@[simp, grind =]
theorem symplecticBlock2_apply (i j : Fin 2) :
    symplecticBlock2 i j = if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl
/-- Skew-symmetry `Jᵀ = -J` of the `2 × 2` block `symplecticBlock2`. -/
theorem symplecticBlock2_transpose : symplecticBlock2ᵀ = -symplecticBlock2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Quadratic identity `J^2 = -I_2` for `symplecticBlock2`. -/
theorem symplecticBlock2_sq : symplecticBlock2 ^ 2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply]

/-- The `(2N+1) × (2N+1)` spectral differentiation matrix `D_{2N+1}` from Section 4.2:
block-diagonal `diag(0, (π/l) J, 2(π/l) J, ..., N(π/l) J)` with `m (π/l)` at `(2m-1, 2m)` and
`-m (π/l)` at `(2m, 2m-1)` for `1 ≤ m ≤ N`. -/
noncomputable def spectralDiffMatrix (l : ℝ) (N : ℕ) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  Matrix.of fun i j : Fin (2 * N + 1) ↦
    if i.1 % 2 = 1 ∧ j.1 = i.1 + 1 then ((i.1 / 2 + 1 : ℕ) : ℝ) * (Real.pi / l)
    else if 0 < i.1 ∧ i.1 % 2 = 0 ∧ j.1 + 1 = i.1 then -((i.1 / 2 : ℕ) : ℝ) * (Real.pi / l)
    else 0

/-- Unfolding identity for `spectralDiffMatrix`. -/
theorem spectralDiffMatrix_def (l : ℝ) (N : ℕ) :
    spectralDiffMatrix l N = Matrix.of fun i j : Fin (2 * N + 1) ↦
      if i.1 % 2 = 1 ∧ j.1 = i.1 + 1 then ((i.1 / 2 + 1 : ℕ) : ℝ) * (Real.pi / l)
      else if 0 < i.1 ∧ i.1 % 2 = 0 ∧ j.1 + 1 = i.1 then -((i.1 / 2 : ℕ) : ℝ) * (Real.pi / l)
      else 0 := by rfl

/-- Entrywise evaluation of `spectralDiffMatrix`. -/
@[simp, grind =]
theorem spectralDiffMatrix_apply (l : ℝ) (N : ℕ) (i j : Fin (2 * N + 1)) :
    spectralDiffMatrix l N i j =
      if i.1 % 2 = 1 ∧ j.1 = i.1 + 1 then ((i.1 / 2 + 1 : ℕ) : ℝ) * (Real.pi / l)
      else if 0 < i.1 ∧ i.1 % 2 = 0 ∧ j.1 + 1 = i.1 then -((i.1 / 2 : ℕ) : ℝ) * (Real.pi / l)
      else 0 := by rfl

/-- Zeroth row of `spectralDiffMatrix l N` is identically zero. -/
theorem spectralDiffMatrix_zero_left (l : ℝ) (N : ℕ) (j : Fin (2 * N + 1)) :
    spectralDiffMatrix l N 0 j = 0 := by simp [spectralDiffMatrix_apply]

/-- Zeroth column of `spectralDiffMatrix l N` is identically zero. -/
theorem spectralDiffMatrix_zero_right (l : ℝ) (N : ℕ) (i : Fin (2 * N + 1)) :
    spectralDiffMatrix l N i 0 = 0 := by
  rw [spectralDiffMatrix_apply]
  have h1 : ¬ (i.1 % 2 = 1 ∧ (0 : Fin (2 * N + 1)).1 = i.1 + 1) := by
    simp only [Fin.val_zero]; omega
  have h2 : ¬ (0 < i.1 ∧ i.1 % 2 = 0 ∧ (0 : Fin (2 * N + 1)).1 + 1 = i.1) := by
    simp only [Fin.val_zero]; omega
  simp only [h1, h2, ↓reduceIte]

/-- Upper-superdiagonal block entry `D_{2N+1}(2m+1, 2(m+1)) = (m + 1) (π / l)` for `m < N`. -/
theorem spectralDiffMatrix_odd_even (l : ℝ) (N m : ℕ) (hm : m < N) :
    spectralDiffMatrix l N ⟨2 * m + 1, by omega⟩ ⟨2 * (m + 1), by omega⟩ =
      ((m + 1 : ℕ) : ℝ) * (Real.pi / l) := by
  simp only [spectralDiffMatrix_apply]
  have h1 : (2 * m + 1) % 2 = 1 ∧ 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  simp [h1, show (2 * m + 1) / 2 + 1 = m + 1 by omega]

/-- Lower-subdiagonal block entry `D_{2N+1}(2(m+1), 2m+1) = -(m + 1) (π / l)` for `m < N`. -/
theorem spectralDiffMatrix_even_odd (l : ℝ) (N m : ℕ) (hm : m < N) :
    spectralDiffMatrix l N ⟨2 * (m + 1), by omega⟩ ⟨2 * m + 1, by omega⟩ =
      -((m + 1 : ℕ) : ℝ) * (Real.pi / l) := by
  simp only [spectralDiffMatrix_apply]
  have h2 : 0 < 2 * (m + 1) ∧ (2 * (m + 1)) % 2 = 0 ∧ (2 * m + 1) + 1 = 2 * (m + 1) := by omega
  simp [h2, show (2 * (m + 1)) / 2 = m + 1 by omega]

/-- Skew-symmetry `(D_{2N+1})ᵀ = -D_{2N+1}` of the spectral differentiation matrix. -/
theorem spectralDiffMatrix_transpose (l : ℝ) (N : ℕ) :
    (spectralDiffMatrix l N)ᵀ = -spectralDiffMatrix l N := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, spectralDiffMatrix_apply]
  split_ifs with h1 h2 h3 h4 h5
  · omega
  · rw [show j.1 / 2 + 1 = i.1 / 2 by omega]; ring
  · omega
  · rw [show i.1 / 2 + 1 = j.1 / 2 by omega]; ring
  · omega
  · omega
  · omega
  · omega
  · simp

/-- Spatial derivative of `ω_0` is zero. -/
theorem spatialDeriv_spectralBasis_zero (l : ℝ) :
    SmoothPeriodic.spatialDeriv (spectralBasis l 0) = 0 := by
  ext x; rw [SmoothPeriodic.spatialDeriv_apply, SmoothPeriodic.zero_apply]
  have hfn : (spectralBasis l 0 : ℝ → ℝ) = fun _ ↦ Real.sqrt (1 / (2 * l)) := by
    ext t; exact spectralBasis_zero_apply l t
  rw [hfn, deriv_const]

private theorem hasDerivAt_spectralBasis_arg (l : ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ ((j + 1 : ℕ) : ℝ) * ((t + l) / l) * Real.pi)
      (((j + 1 : ℕ) : ℝ) * (1 / l) * Real.pi) x :=
  ((((hasDerivAt_id x).add_const l).div_const l).const_mul ((j + 1 : ℕ) : ℝ)).mul_const Real.pi

/-- Spatial derivative of the odd basis mode `ω_{2j+1}` is `((j + 1) π / l) • ω_{2(j+1)}`. -/
theorem spatialDeriv_spectralBasis_two_mul_add_one (l : ℝ) (j : ℕ) :
    SmoothPeriodic.spatialDeriv (spectralBasis l (2 * j + 1)) =
      (((j + 1 : ℕ) : ℝ) * (Real.pi / l)) • spectralBasis l (2 * (j + 1)) := by
  by_cases hl : l = 0
  · subst hl; ext x; rw [SmoothPeriodic.spatialDeriv_apply, SmoothPeriodic.smul_apply,
      show (spectralBasis 0 (2 * j + 1) : ℝ → ℝ) = fun _ ↦ 0 by
        ext t; rw [spectralBasis_two_mul_add_one_apply, div_zero, Real.sqrt_zero, zero_mul],
      deriv_const, div_zero, mul_zero, zero_mul]
  · ext x; rw [SmoothPeriodic.spatialDeriv_apply, SmoothPeriodic.smul_apply,
      show (spectralBasis l (2 * j + 1) : ℝ → ℝ) = fun t ↦ Real.sqrt (1 / l) *
        Real.sin (((j + 1 : ℕ) : ℝ) * ((t + l) / l) * Real.pi) by
        ext t; exact spectralBasis_two_mul_add_one_apply l j t,
      spectralBasis_two_mul_succ_apply]
    refine (HasDerivAt.congr_deriv ((hasDerivAt_spectralBasis_arg l j x).sin.const_mul
      (Real.sqrt (1 / l))) ?_).deriv
    ring

/-- Spatial derivative of the even basis mode `ω_{2(j+1)}` is `-((j + 1) π / l) • ω_{2j+1}`. -/
theorem spatialDeriv_spectralBasis_two_mul_succ (l : ℝ) (j : ℕ) :
    SmoothPeriodic.spatialDeriv (spectralBasis l (2 * (j + 1))) =
      -(((j + 1 : ℕ) : ℝ) * (Real.pi / l)) • spectralBasis l (2 * j + 1) := by
  by_cases hl : l = 0
  · subst hl; ext x; rw [SmoothPeriodic.spatialDeriv_apply, SmoothPeriodic.smul_apply,
      show (spectralBasis 0 (2 * (j + 1)) : ℝ → ℝ) = fun _ ↦ 0 by
        ext t; rw [spectralBasis_two_mul_succ_apply, div_zero, Real.sqrt_zero, zero_mul],
      deriv_const, div_zero, mul_zero, neg_zero, zero_mul]
  · ext x; rw [SmoothPeriodic.spatialDeriv_apply, SmoothPeriodic.smul_apply,
      show (spectralBasis l (2 * (j + 1)) : ℝ → ℝ) = fun t ↦ Real.sqrt (1 / l) *
        Real.cos (((j + 1 : ℕ) : ℝ) * ((t + l) / l) * Real.pi) by
        ext t; exact spectralBasis_two_mul_succ_apply l j t,
      spectralBasis_two_mul_add_one_apply]
    refine (HasDerivAt.congr_deriv ((hasDerivAt_spectralBasis_arg l j x).cos.const_mul
      (Real.sqrt (1 / l))) ?_).deriv
    ring

private theorem sum_spectralDiffMatrix_eq_single (l : ℝ) (N : ℕ) (iIdx jIdx : Fin (2 * N + 1))
    (hzero : ∀ j : Fin (2 * N + 1), j ≠ jIdx → spectralDiffMatrix l N iIdx j = 0) :
    (∑ j : Fin (2 * N + 1), spectralDiffMatrix l N iIdx j • spectralBasis l j.1) =
      spectralDiffMatrix l N iIdx jIdx • spectralBasis l jIdx.1 :=
  Finset.sum_eq_single jIdx (fun j _ hj ↦ by rw [hzero j hj, zero_smul])
    (fun h ↦ (h (Finset.mem_univ jIdx)).elim)

/-- First-derivative basis relation `∂_x ω_i = ∑_{j=0}^{2N} (D_{2N+1})_{i, j} ω_j` for
`i : Fin (2 * N + 1)`. -/
theorem spatialDeriv_spectralBasis_fin (l : ℝ) (N : ℕ) (i : Fin (2 * N + 1)) :
    SmoothPeriodic.spatialDeriv (spectralBasis l i.1) =
      ∑ j : Fin (2 * N + 1), spectralDiffMatrix l N i j • spectralBasis l j.1 := by
  rcases i with ⟨iv, hiv⟩
  rcases nat_parity_cases iv with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hi0 : (⟨0, hiv⟩ : Fin (2 * N + 1)) = 0 := rfl
    rw [hi0, Fin.val_zero, spatialDeriv_spectralBasis_zero]; simp
  · have hm : m < N := by omega
    rw [sum_spectralDiffMatrix_eq_single l N ⟨2 * (m + 1), hiv⟩ ⟨2 * m + 1, by omega⟩
        (fun j hj ↦ ?_),
      spectralDiffMatrix_even_odd l N m hm, neg_mul]
    · exact spatialDeriv_spectralBasis_two_mul_succ l m
    · simp only [spectralDiffMatrix_apply] at hj ⊢
      have hne : j.1 ≠ 2 * m + 1 := fun h ↦ hj (Fin.ext h)
      split_ifs <;> first | omega | rfl
  · have hm : m < N := by omega
    rw [sum_spectralDiffMatrix_eq_single l N ⟨2 * m + 1, hiv⟩ ⟨2 * (m + 1), by omega⟩
        (fun j hj ↦ ?_),
      spectralDiffMatrix_odd_even l N m hm]
    · exact spatialDeriv_spectralBasis_two_mul_add_one l m
    · simp only [spectralDiffMatrix_apply] at hj ⊢
      have hne : j.1 ≠ 2 * (m + 1) := fun h ↦ hj (Fin.ext h)
      split_ifs <;> first | omega | rfl

/-- Iterated `k`-th spatial derivative formula `ω^{(k)} = D^k ω` (Section 4.2, eq. (30)):
`∂_x^k ω_i = ∑_{j=0}^{2N} (D_{2N+1}^k)_{i, j} ω_j`. -/
theorem iteratedSpatialDeriv_spectralBasis_fin (l : ℝ) (N k : ℕ) (i : Fin (2 * N + 1)) :
    SmoothPeriodic.iteratedSpatialDeriv k (spectralBasis l i.1) =
      ∑ j : Fin (2 * N + 1), (spectralDiffMatrix l N ^ k) i j • spectralBasis l j.1 := by
  induction k generalizing i with
  | zero => simp [SmoothPeriodic.iteratedSpatialDeriv_zero, Matrix.one_apply]
  | succ k ih =>
    rw [SmoothPeriodic.iteratedSpatialDeriv_succ, ih i, map_sum]
    simp_rw [map_smul, spatialDeriv_spectralBasis_fin l N, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul, pow_succ, Matrix.mul_apply]

/-! ### 4. Integration by Parts for Spectral Coefficients and Pointwise Expansion -/

/-- Integration-by-parts relation for even positive spectral coefficients of `spatialDeriv u`. -/
theorem spectralCoeff_spatialDeriv_two_mul_succ {l : ℝ} [Fact (0 < l)]
    (u : SmoothPeriodic l) (j : ℕ) :
    spectralCoeff (SmoothPeriodic.spatialDeriv u) (2 * (j + 1)) =
      (((j + 1 : ℕ) : ℝ) * (Real.pi / l)) * spectralCoeff u (2 * j + 1) := by
  rw [spectralCoeff_def, spectralCoeff_def, SmoothPeriodic.inner_spatialDeriv_left,
    spatialDeriv_spectralBasis_two_mul_succ, inner_smul_right]; ring

/-- Integration-by-parts relation for odd spectral coefficients of `spatialDeriv u`. -/
theorem spectralCoeff_spatialDeriv_two_mul_add_one {l : ℝ} [Fact (0 < l)]
    (u : SmoothPeriodic l) (j : ℕ) :
    spectralCoeff (SmoothPeriodic.spatialDeriv u) (2 * j + 1) =
      -(((j + 1 : ℕ) : ℝ) * (Real.pi / l)) * spectralCoeff u (2 * (j + 1)) := by
  rw [spectralCoeff_def, spectralCoeff_def, SmoothPeriodic.inner_spatialDeriv_left,
    spatialDeriv_spectralBasis_two_mul_add_one, inner_smul_right]; ring

private theorem even_add_self (k : ℕ) : Even (k + k) := ⟨k, rfl⟩

private theorem abs_mul_le_amgm {l : ℝ} (hl : 0 < l) (j : ℕ) (c d b : ℝ)
    (hc : |c| = (l / (((j + 1 : ℕ) : ℝ)) / Real.pi) * |d|)
    (hb : |b| ≤ Real.sqrt (1 / l)) :
    |c * b| ≤
      (1 / 2 : ℝ) * (((l / (((j + 1 : ℕ) : ℝ)) / Real.pi) ^ 2 * (1 / l)) + d ^ 2) := by
  have hb_sq : b ^ 2 ≤ 1 / l := by
    calc b ^ 2 = |b| ^ 2 := (sq_abs _).symm
      _ ≤ Real.sqrt (1 / l) ^ 2 := by gcongr
      _ = 1 / l := Real.sq_sqrt (by positivity)
  set α : ℝ := l / (((j + 1 : ℕ) : ℝ)) / Real.pi
  rw [abs_mul, hc, show α * |d| * |b| = (α * |b|) * |d| by ring]
  calc (α * |b|) * |d|
      ≤ (1 / 2 : ℝ) * ((α * |b|) ^ 2 + |d| ^ 2) := by nlinarith [sq_nonneg (α * |b| - |d|)]
    _ ≤ (1 / 2 : ℝ) * (α ^ 2 * (1 / l) + d ^ 2) := by
      rw [mul_pow, sq_abs, sq_abs]; nlinarith [sq_nonneg α]

private theorem summable_half_inv_sq (l : ℝ) :
    Summable (fun m : ℕ ↦
      (1 / 2 : ℝ) * ((l / (((m + 1) / 2 : ℕ) : ℝ) / Real.pi) ^ 2 * (1 / l))) := by
  have hbase : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) :=
    (Real.summable_nat_rpow_inv.mpr (one_lt_two : (1 : ℝ) < 2)).congr fun k ↦ by
      rw [Real.rpow_two, one_div]
  refine Summable.even_add_odd ?_ ?_
  · rw [show (fun j : ℕ ↦ (1 / 2 : ℝ) *
        ((l / (((2 * j + 1) / 2 : ℕ) : ℝ) / Real.pi) ^ 2 * (1 / l))) =
      fun j : ℕ ↦ ((1 / 2 : ℝ) * (l / Real.pi) ^ 2 * (1 / l)) * ((1 : ℝ) / (j : ℝ) ^ 2) by
        ext j; rw [show (2 * j + 1) / 2 = j by omega]; ring]
    exact hbase.mul_left _
  · rw [show (fun j : ℕ ↦ (1 / 2 : ℝ) *
        ((l / (((2 * j + 1 + 1) / 2 : ℕ) : ℝ) / Real.pi) ^ 2 * (1 / l))) =
      fun j : ℕ ↦ ((1 / 2 : ℝ) * (l / Real.pi) ^ 2 * (1 / l)) *
        ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) by
        ext j; rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega]; ring]
    exact (hbase.comp_injective (add_left_injective 1)).mul_left _

/-- Absolute summability of the spectral series `∑ m, spectralCoeff u m * spectralBasis l m x`
for any smooth `2l`-periodic profile `u : SmoothPeriodic l`. -/
theorem summable_spectralExpansion {l : ℝ} [Fact (0 < l)] (u : SmoothPeriodic l) (x : ℝ) :
    Summable (fun m : ℕ ↦ spectralCoeff u m * spectralBasis l m x) := by
  have hl : 0 < l := Fact.out
  let mate : ℕ → ℕ := fun m ↦ if Even m then m - 1 else m + 1
  have hmate_inj : Function.Injective mate := by
    intro a b hab; dsimp [mate] at hab
    rcases Nat.even_or_odd a with ⟨ka, rfl⟩ | ⟨ka, rfl⟩ <;>
      rcases Nat.even_or_odd b with ⟨kb, rfl⟩ | ⟨kb, rfl⟩ <;>
      simp only [even_add_self, Nat.not_even_two_mul_add_one, ↓reduceIte] at hab <;> omega
  let bound0 : ℕ → ℝ := fun m ↦
    (1 / 2 : ℝ) * (((l / (((m + 1) / 2 : ℕ) : ℝ) / Real.pi) ^ 2 * (1 / l)) +
      spectralCoeff (SmoothPeriodic.spatialDeriv u) (mate m) ^ 2)
  let bound : ℕ → ℝ := fun m ↦
    if m = 0 then |spectralCoeff u 0 * spectralBasis l 0 x| else bound0 m
  have hsum_deriv : Summable (fun m : ℕ ↦
      (1 / 2 : ℝ) * spectralCoeff (SmoothPeriodic.spatialDeriv u) (mate m) ^ 2) :=
    ((summable_sq_spectralCoeff (SmoothPeriodic.spatialDeriv u)).comp_injective hmate_inj).mul_left
      _
  have hsum_bound0 : Summable bound0 :=
    ((summable_half_inv_sq l).add hsum_deriv).congr fun _ ↦ by dsimp [bound0]; ring
  have hsum_bound : Summable bound :=
    (summable_nat_add_iff 1).mp (((summable_nat_add_iff 1).mpr hsum_bound0).congr fun _ ↦ rfl)
  have hibp (j m k : ℕ) (hk : (m + 1) / 2 = j + 1) (hmate : mate m = k)
      (hcoeff : spectralCoeff u m = (l / (((j + 1 : ℕ) : ℝ)) / Real.pi) *
          spectralCoeff (SmoothPeriodic.spatialDeriv u) k ∨
        spectralCoeff u m = -(l / (((j + 1 : ℕ) : ℝ)) / Real.pi) *
          spectralCoeff (SmoothPeriodic.spatialDeriv u) k) :
      |spectralCoeff u m * spectralBasis l m x| ≤ bound0 m := by
    dsimp [bound0]; rw [hk, hmate]
    refine abs_mul_le_amgm hl j _ _ _ ?_ (abs_spectralBasis_le hl _ _)
    rcases hcoeff with h | h
    · rw [h, abs_mul, abs_of_pos (by positivity)]
    · rw [h, abs_mul, abs_neg, abs_of_pos (by positivity)]
  refine Summable.of_norm_bounded hsum_bound fun m ↦ ?_
  rw [Real.norm_eq_abs]; dsimp [bound]
  split_ifs with hm0
  · subst hm0; exact le_rfl
  · rcases nat_parity_cases m with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact (hm0 rfl).elim
    · have hk_ne : (((j + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hev : Even (2 * (j + 1)) := ⟨j + 1, by omega⟩
      refine hibp j (2 * (j + 1)) (2 * j + 1) (by omega)
        (by dsimp [mate]; simp only [hev, ↓reduceIte]; omega) (Or.inr ?_)
      rw [spectralCoeff_spatialDeriv_two_mul_add_one u j]
      field_simp [hl.ne', hk_ne, Real.pi_ne_zero]
    · have hk_ne : (((j + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine hibp j (2 * j + 1) (2 * (j + 1)) (by omega)
        (by dsimp [mate]; simp only [Nat.not_even_two_mul_add_one j, ↓reduceIte]; omega) (Or.inl ?_)
      rw [spectralCoeff_spatialDeriv_two_mul_succ u j]
      field_simp [hl.ne', hk_ne, Real.pi_ne_zero]

private theorem hasSum_spectralExpansion_of_mem_Ioo {l : ℝ} [Fact (0 < l)]
    (u : SmoothPeriodic l) {x : ℝ} (hx : x ∈ Ioo (-l) l) :
    HasSum (fun m : ℕ ↦ spectralCoeff u m * spectralBasis l m x) (u x) := by
  have hl : 0 < l := Fact.out
  have hsum := summable_spectralExpansion u x
  have htend_sub : Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range (2 * N + 1), spectralCoeff u m * spectralBasis l m x)
      atTop (nhds (u x)) := by
    simp_rw [sum_spectralCoeff_mul_spectralBasis_eq_realFourierPartialSum u]
    have hcont : ContDiff ℝ 1 (fun t : ℝ ↦ u (t - l)) :=
      (u.contDiff.of_le (by simp)).comp (contDiff_id.sub contDiff_const)
    simpa [sub_add_cancel] using
      FourierSeries.tendsto_realFourierPartialSum_of_contDiff (by linarith : 0 < 2 * l) hcont
        (⟨by linarith [hx.1], by linarith [hx.2]⟩ : x + l ∈ Ioo 0 (2 * l))
  have heq := tendsto_nhds_unique
    (hsum.hasSum.tendsto_sum_nat.comp (StrictMono.tendsto_atTop fun a b hab ↦ by omega)) htend_sub
  rw [← heq]; exact hsum.hasSum

private theorem spectralBasis_sub_half_period {l : ℝ} (hl : l ≠ 0) (m : ℕ) (w : ℝ) :
    spectralBasis l m (w - l) = (-1 : ℝ) ^ ((m + 1) / 2) * spectralBasis l m w := by
  rcases nat_parity_cases m with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp
  · simp only [spectralBasis_two_mul_succ_apply]
    rw [show (2 * (j + 1) + 1) / 2 = j + 1 by omega,
      show ((j + 1 : ℕ) : ℝ) * ((w - l + l) / l) * Real.pi =
        ((j + 1 : ℕ) : ℝ) * ((w + l) / l) * Real.pi - (j + 1 : ℕ) * Real.pi by
        field_simp [hl]; ring, Real.cos_sub_nat_mul_pi]; ring
  · simp only [spectralBasis_two_mul_add_one_apply]
    rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega,
      show ((j + 1 : ℕ) : ℝ) * ((w - l + l) / l) * Real.pi =
        ((j + 1 : ℕ) : ℝ) * ((w + l) / l) * Real.pi - (j + 1 : ℕ) * Real.pi by
        field_simp [hl]; ring, Real.sin_sub_nat_mul_pi]; ring

/-- Pointwise spectral Fourier series expansion `u(x) = ∑_{m=0}^∞ u_m ω_m(x)` for all `x ∈ ℝ`
and `u ∈ SmoothPeriodic l` (Section 4.2, eq. (27)–(29)). -/
theorem hasSum_spectralExpansion {l : ℝ} [Fact (0 < l)] (u : SmoothPeriodic l) (x : ℝ) :
    HasSum (fun m : ℕ ↦ spectralCoeff u m * spectralBasis l m x) (u x) := by
  have hl : 0 < l := Fact.out; have h2l : 0 < 2 * l := by linarith
  let k : ℤ := ⌊(x + l) / (2 * l)⌋; let y : ℝ := x - k * (2 * l)
  have hy1 : -l ≤ y := by
    have := (le_div_iff₀ h2l).mp (Int.floor_le ((x + l) / (2 * l))); dsimp [y]; linarith
  have hy2 : y < l := by
    have := (div_lt_iff₀ h2l).mp (Int.lt_floor_add_one ((x + l) / (2 * l))); dsimp [y]; linarith
  have hu_eq : u x = u y := by dsimp [y]; exact (u.periodic.sub_int_mul_eq k).symm
  rw [show (fun m : ℕ ↦ spectralCoeff u m * spectralBasis l m x) =
      fun m : ℕ ↦ spectralCoeff u m * spectralBasis l m y by
      ext m; dsimp [y]; rw [(spectralBasis l m).periodic.sub_int_mul_eq k], hu_eq]
  by_cases hyl : y = -l
  · rw [hyl]
    let v : SmoothPeriodic l :=
      { toFun := fun z ↦ u (z + l)
        contDiff := u.contDiff.comp (contDiff_id.add contDiff_const)
        periodic := fun z ↦ by
          dsimp only; rw [show z + 2 * l + l = (z + l) + 2 * l by ring, u.periodic] }
    have hv0 : v 0 = u (-l) := by dsimp [v]; rw [zero_add, u.apply_neg_eq_apply_pos]
    have hv_sum := hasSum_spectralExpansion_of_mem_Ioo v (⟨by linarith, hl⟩ : (0 : ℝ) ∈ Ioo (-l) l)
    rw [hv0] at hv_sum
    refine hv_sum.congr_fun fun m ↦ ?_
    have hper_int := (show Function.Periodic (fun w ↦ u w * spectralBasis l m (w - l)) (2 * l) from
      fun w ↦ by dsimp only; rw [u.periodic w, show w + 2 * l - l = (w - l) + 2 * l by ring,
        (spectralBasis l m).periodic (w - l)]).intervalIntegral_add_eq (-l) 0
    rw [show -l + 2 * l = l by ring, show (0 : ℝ) + 2 * l = 2 * l by ring] at hper_int
    have hv_coeff : spectralCoeff v m = (-1 : ℝ) ^ ((m + 1) / 2) * spectralCoeff u m := by
      rw [spectralCoeff_apply,
        show (∫ z in -l..l, v z * spectralBasis l m z) =
          ∫ w in (0 : ℝ)..(2 * l), u w * spectralBasis l m (w - l) by
          have hsub := intervalIntegral.integral_comp_sub_right (a := -l) (b := l)
            (fun w ↦ u w * spectralBasis l m (w - l)) (-l)
          rw [show -l - (-l) = 0 by ring, show l - (-l) = 2 * l by ring] at hsub
          rw [← hsub]; congr 1 with z; dsimp [v]; ring_nf, ← hper_int]
      simp_rw [spectralBasis_sub_half_period hl.ne' m]
      rw [show (fun w ↦ u w * ((-1 : ℝ) ^ ((m + 1) / 2) * spectralBasis l m w)) =
          fun w ↦ (-1 : ℝ) ^ ((m + 1) / 2) * (u w * spectralBasis l m w) by ext w; ring,
        intervalIntegral.integral_const_mul, spectralCoeff_apply]
    have hbasis0 : spectralBasis l m (-l) = (-1 : ℝ) ^ ((m + 1) / 2) * spectralBasis l m 0 := by
      have h0 := spectralBasis_sub_half_period hl.ne' m 0; rwa [zero_sub] at h0
    rw [hv_coeff, hbasis0]; ring
  · exact hasSum_spectralExpansion_of_mem_Ioo u ⟨lt_of_le_of_ne hy1 (Ne.symm hyl), hy2⟩

/-- Pointwise `tsum` expansion `∑' m, spectralCoeff u m * spectralBasis l m x = u x`. -/
theorem tsum_spectralExpansion {l : ℝ} [Fact (0 < l)] (u : SmoothPeriodic l) (x : ℝ) :
    (∑' m : ℕ, spectralCoeff u m * spectralBasis l m x) = u x :=
  (hasSum_spectralExpansion u x).tsum_eq

/-! ### 5. Finite-Dimensional `(2N+1)`-Mode Spectral Synthesis and Analysis -/

/-- Finite-dimensional `(2N+1)`-mode spectral synthesis linear isometry
`c ↦ ∑_{i=0}^{2N} c_i ω_i` from `EuclideanSpace ℝ (Fin (2 * N + 1))` into `SmoothPeriodic l`. -/
noncomputable def spectralSynthesis (l : ℝ) [Fact (0 < l)] (N : ℕ) :
    EuclideanSpace ℝ (Fin (2 * N + 1)) →ₗᵢ[ℝ] SmoothPeriodic l :=
  LinearMap.isometryOfInner
    { toFun := fun c ↦ ∑ i : Fin (2 * N + 1), c i • spectralBasis l i.1
      map_add' := fun c d ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by simp [Finset.smul_sum, smul_smul] }
    (fun c d ↦ by
      change ⟪∑ i : Fin (2 * N + 1), c i • spectralBasis l i.1,
        ∑ j : Fin (2 * N + 1), d j • spectralBasis l j.1⟫_ℝ = ⟪c, d⟫_ℝ
      rw [sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        inner_spectralBasis, Fin.val_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, reduceIte, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm])

/-- Unfolding identity for `spectralSynthesis`. -/
theorem spectralSynthesis_def (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    spectralSynthesis l N c = ∑ i : Fin (2 * N + 1), c i • spectralBasis l i.1 := by rfl
/-- Evaluation of `spectralSynthesis` as a finite linear combination of basis profiles. -/
@[simp, grind =]
theorem spectralSynthesis_apply (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    spectralSynthesis l N c = ∑ i : Fin (2 * N + 1), c i • spectralBasis l i.1 := by rfl
/-- Pointwise spatial evaluation `(spectralSynthesis l N c)(x) = ∑_{i=0}^{2N} c_i ω_i(x)`. -/
theorem spectralSynthesis_eval (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) (x : ℝ) :
    spectralSynthesis l N c x = ∑ i : Fin (2 * N + 1), c i * spectralBasis l i.1 x := by
  rw [spectralSynthesis_apply]
  induction (Finset.univ : Finset (Fin (2 * N + 1))) using Finset.cons_induction <;> simp_all
/-- Image of a Euclidean standard basis vector under `spectralSynthesis`. -/
theorem spectralSynthesis_single (l : ℝ) [Fact (0 < l)] (N : ℕ) (i : Fin (2 * N + 1)) (a : ℝ) :
    spectralSynthesis l N (EuclideanSpace.single i a) = a • spectralBasis l i.1 := by
  rw [spectralSynthesis_apply, Finset.sum_eq_single (M := SmoothPeriodic l) i
    (fun _ _ hj ↦ by simp [EuclideanSpace.single, hj]) (fun h ↦ (h (Finset.mem_univ i)).elim)]
  simp [EuclideanSpace.single]
/-- Inner-product preservation under `spectralSynthesis`. -/
theorem spectralSynthesis_inner (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (c d : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    ⟪spectralSynthesis l N c, spectralSynthesis l N d⟫_ℝ = ⟪c, d⟫_ℝ :=
  (spectralSynthesis l N).inner_map_map c d
/-- Norm preservation under `spectralSynthesis`. -/
theorem spectralSynthesis_norm (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    ‖spectralSynthesis l N c‖ = ‖c‖ := (spectralSynthesis l N).norm_map c

/-- Finite-dimensional `(2N+1)`-mode spectral analysis map
`u ↦ (⟪u, ω_0⟫, ..., ⟪u, ω_{2N}⟫) ∈ EuclideanSpace ℝ (Fin (2 * N + 1))`. -/
noncomputable def spectralAnalysis (l : ℝ) [Fact (0 < l)] (N : ℕ) :
    SmoothPeriodic l →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * N + 1)) where
  toFun u := WithLp.toLp 2 fun i : Fin (2 * N + 1) ↦ spectralCoeff u i.1
  map_add' u v := by ext i; exact spectralCoeff_add u v i.1
  map_smul' a u := by ext i; exact spectralCoeff_smul a u i.1
/-- Unfolding identity for `spectralAnalysis`. -/
theorem spectralAnalysis_def (l : ℝ) [Fact (0 < l)] (N : ℕ) (u : SmoothPeriodic l) :
    spectralAnalysis l N u = WithLp.toLp 2 fun i : Fin (2 * N + 1) ↦ spectralCoeff u i.1 := by rfl
/-- Coordinate evaluation of `spectralAnalysis`. -/
@[simp, grind =]
theorem spectralAnalysis_apply (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (u : SmoothPeriodic l) (i : Fin (2 * N + 1)) :
    spectralAnalysis l N u i = spectralCoeff u i.1 := by rfl
/-- Adjointness `⟪spectralSynthesis l N c, u⟫ = ⟪c, spectralAnalysis l N u⟫`. -/
theorem inner_spectralSynthesis_left (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) (u : SmoothPeriodic l) :
    ⟪spectralSynthesis l N c, u⟫_ℝ = ⟪c, spectralAnalysis l N u⟫_ℝ := by
  rw [spectralSynthesis_apply, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm, RCLike.inner_apply,
    conj_trivial, mul_comm]; rfl
/-- Right-hand adjointness `⟪u, spectralSynthesis l N c⟫ = ⟪spectralAnalysis l N u, c⟫`. -/
theorem inner_spectralSynthesis_right (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (u : SmoothPeriodic l) (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    ⟪u, spectralSynthesis l N c⟫_ℝ = ⟪spectralAnalysis l N u, c⟫_ℝ := by
  rw [real_inner_comm, inner_spectralSynthesis_left, real_inner_comm]

/-- Left-inverse property `spectralAnalysis l N (spectralSynthesis l N c) = c`. -/
theorem spectralAnalysis_spectralSynthesis (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    spectralAnalysis l N (spectralSynthesis l N c) = c := by
  ext i; rw [spectralAnalysis_apply, spectralCoeff_def, spectralSynthesis_apply, sum_inner]
  simp_rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_spectralBasis, Fin.val_inj,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]

private theorem toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (c : EuclideanSpace ℝ n) (j : m) :
    Matrix.toEuclideanLin A c j = ∑ i : n, A j i * c i := by rfl

/-- Spatial derivative commutation on the `(2N+1)`-mode spectral subspace:
`∂_x (∑ c_i ω_i) = ∑ (D_{2N+1}ᵀ c)_j ω_j`. -/
theorem spatialDeriv_spectralSynthesis (l : ℝ) [Fact (0 < l)] (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    SmoothPeriodic.spatialDeriv (spectralSynthesis l N c) =
      spectralSynthesis l N (Matrix.toEuclideanLin (spectralDiffMatrix l N)ᵀ c) := by
  rw [spectralSynthesis_apply, map_sum]
  simp_rw [map_smul, spatialDeriv_spectralBasis_fin l N, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, spectralSynthesis_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, toEuclideanLin_apply]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply, mul_comm]

/-- Iterated `k`-th spatial derivative commutation on the `(2N+1)`-mode spectral subspace:
`∂_x^k (∑ c_i ω_i) = ∑ ((D_{2N+1}ᵀ)^k c)_j ω_j`. -/
theorem iteratedSpatialDeriv_spectralSynthesis (l : ℝ) [Fact (0 < l)] (N k : ℕ)
    (c : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    SmoothPeriodic.iteratedSpatialDeriv k (spectralSynthesis l N c) =
      spectralSynthesis l N (Matrix.toEuclideanLin ((spectralDiffMatrix l N)ᵀ ^ k) c) := by
  rw [spectralSynthesis_apply, map_sum]
  simp_rw [map_smul, iteratedSpatialDeriv_spectralBasis_fin l N k, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, spectralSynthesis_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, toEuclideanLin_apply, ← Matrix.transpose_pow]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply, mul_comm]

/-- Commutation of truncated spectral analysis with spatial differentiation:
`spectralAnalysis l N (∂_x u) = D_{2N+1}ᵀ (spectralAnalysis l N u)`. -/
theorem spectralAnalysis_spatialDeriv (l : ℝ) [Fact (0 < l)] (N : ℕ) (u : SmoothPeriodic l) :
    spectralAnalysis l N (SmoothPeriodic.spatialDeriv u) =
      Matrix.toEuclideanLin (spectralDiffMatrix l N)ᵀ (spectralAnalysis l N u) := by
  ext j
  rw [spectralAnalysis_apply, spectralCoeff_def, SmoothPeriodic.inner_spatialDeriv_left,
    spatialDeriv_spectralBasis_fin l N j, inner_sum, toEuclideanLin_apply, ← Finset.sum_neg_distrib]
  simp_rw [inner_smul_right, Matrix.transpose_apply, spectralAnalysis_apply, spectralCoeff_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hskew : spectralDiffMatrix l N i j = -spectralDiffMatrix l N j i := by
    have h := congr_fun (congr_fun (spectralDiffMatrix_transpose l N) i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith
  rw [hskew]; ring

end Papers.arxiv_2504_01307

end
