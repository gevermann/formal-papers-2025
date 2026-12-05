module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianyi Zeng, "On the Stability Barrier of
   Hermite Type Discretizations of Advection Equations", arXiv:2505.05792 (v1),
   https://arxiv.org/abs/2505.05792. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.HermiteInterpolation
public import PaperLib.NumericalAnalysis.FiniteDifference.HybridVariable
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Hybrid-Variable Advection Discretizations

This module formalizes Section 2 of Xianyi Zeng, "On the Stability Barrier of
Hermite Type Discretizations of Advection Equations" (`arXiv:2505.05792`, `arXiv:2505.05792v1`),
building on `PaperLib.NumericalAnalysis.FiniteDifference.HermiteInterpolation` and
`PaperLib.NumericalAnalysis.FiniteDifference.HybridVariable`.

## Main declarations

1. **Continuous stencils and `(L, R)` parameterization**:
   `IsContinuousStencil`, `stencilFromPair`, `stencilFromPair_continuous`,
   `stencilFromPair_left_sum`, `stencilFromPair_right_sum`, `stencilFromPair_unique`.
2. **Semi-discrete periodic HV ODE, Fourier matrix, and stability**:
   `hvFourierMatrix`, `det_hvFourierMatrix`, `trace_hvFourierMatrix`,
   `charpoly_hvFourierMatrix`, `hvSpectrum`, `hvOpenSpectrum`, `hvPeriodicBlochMode`,
   `frankExpr`, `IsHvStable`, `isHvStable_iff_frank`, `isHvStable_iff_frank_Ioc_pi`,
   `not_isHvStable_of_re_H_pi_neg`, `not_isHvStable_of_re_H_neg_at`,
   `hvSymbolH_zero_pos_of_upwind`.
3. **Optimal-order DDO characterization**: `hvDDO_optimal_order`, `generalHvDDO`, and
   `hvDDO_weights_unique`.
4. **Concrete eighth-order and third-order benchmark stencils**:
   `hvStable_43`, `hvUnstable_52`, `hvUnstable_70`, `hvStable_30`, and
   `hv70_printed_weight_inconsistent`.
5. **Stability barrier conjecture**: `HvStabilityBarrierConjecture`.

## Formalization notes

* `section_prelim.tex`, lines 151–156 (Eq. (2.12)): for
  `(l, r, l', r') = (4, 0, 3, 0)`, the optimal nodal weight at `j - 3` is
  `β_{-3} = 8 / 3 = 16 / 6` rather than `8 / 6 = 4 / 3`, giving
  `Re H(θ) = (32 / 3) cos^3 θ + 36 cos^2 θ + 16 cos θ - 61 / 6` (which still equals
  `-61 / 6 < 0` at `θ = π / 2`); see `hvSymbolH_70_re` and `hv70_printed_weight_inconsistent`.
-/

@[expose] public section

open NumericalAnalysis Polynomial
open scoped Polynomial

namespace Papers.arxiv_2505_05792

/-! ### 1. Continuous Stencils and `(L, R)` Parameterization -/

section StencilParameterization

/-- Continuity predicate for a hybrid-variable stencil `(l, r, l', r')`:
`l' ≤ l ≤ l' + 1` on the left and `r' ≤ r ≤ r' + 1` on the right. -/
def IsContinuousStencil (l r l' r' : ℕ) : Prop :=
  l' ≤ l ∧ l ≤ l' + 1 ∧ r' ≤ r ∧ r ≤ r' + 1

@[simp, grind =]
theorem isContinuousStencil_iff (l r l' r' : ℕ) :
    IsContinuousStencil l r l' r' ↔ l' ≤ l ∧ l ≤ l' + 1 ∧ r' ≤ r ∧ r ≤ r' + 1 := Iff.rfl

/-- Canonical continuous stencil `(l, r, l', r')` determined by total left/right counts `(L, R)`:
`l' = ⌊L / 2⌋`, `l = L - l'`, `r' = ⌊R / 2⌋`, `r = R - r'`. -/
def stencilFromPair (L R : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (L - L / 2, R - R / 2, L / 2, R / 2)

@[simp]
theorem stencilFromPair_def (L R : ℕ) :
    stencilFromPair L R = (L - L / 2, R - R / 2, L / 2, R / 2) := rfl

theorem stencilFromPair_continuous (L R : ℕ) :
    let (l, r, l', r') := stencilFromPair L R
    IsContinuousStencil l r l' r' := by
  simp only [stencilFromPair_def, isContinuousStencil_iff]; omega

theorem stencilFromPair_left_sum (L R : ℕ) :
    (stencilFromPair L R).1 + (stencilFromPair L R).2.2.1 = L := by
  simp only [stencilFromPair_def]; omega

theorem stencilFromPair_right_sum (L R : ℕ) :
    (stencilFromPair L R).2.1 + (stencilFromPair L R).2.2.2 = R := by
  simp only [stencilFromPair_def]; omega

theorem stencilFromPair_unique {L R l r l' r' : ℕ}
    (hc : IsContinuousStencil l r l' r') (hL : l + l' = L) (hR : r + r' = R) :
    (l, r, l', r') = stencilFromPair L R := by
  rcases hc with ⟨hl1, hl2, hr1, hr2⟩
  simp only [stencilFromPair_def, Prod.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

end StencilParameterization

/-! ### 2. Semi-Discrete Periodic HV ODE, Fourier Matrix, and Stability -/

section FourierStability

/-- Fourier symbol matrix of the semi-discretized periodic HV advection equation at phase `θ`:
`[[0, exp (I * θ) - 1], [G(θ), H(θ)]]`. -/
noncomputable def hvFourierMatrix (l r l' r' : ℕ) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 0
    | ⟨0, _⟩, ⟨1, _⟩ => Complex.exp (Complex.I * (θ : ℂ)) - 1
    | ⟨1, _⟩, ⟨0, _⟩ => hvSymbolG l r l' r' θ
    | ⟨1, _⟩, ⟨1, _⟩ => hvSymbolH l r l' r' θ

@[simp] theorem hvFourierMatrix_00 (l r l' r' : ℕ) (θ : ℝ) :
    hvFourierMatrix l r l' r' θ 0 0 = 0 := rfl

@[simp] theorem hvFourierMatrix_01 (l r l' r' : ℕ) (θ : ℝ) :
    hvFourierMatrix l r l' r' θ 0 1 = Complex.exp (Complex.I * (θ : ℂ)) - 1 := rfl

@[simp] theorem hvFourierMatrix_10 (l r l' r' : ℕ) (θ : ℝ) :
    hvFourierMatrix l r l' r' θ 1 0 = hvSymbolG l r l' r' θ := rfl

@[simp] theorem hvFourierMatrix_11 (l r l' r' : ℕ) (θ : ℝ) :
    hvFourierMatrix l r l' r' θ 1 1 = hvSymbolH l r l' r' θ := rfl

theorem det_hvFourierMatrix (l r l' r' : ℕ) (θ : ℝ) :
    Matrix.det (hvFourierMatrix l r l' r' θ) = -hvSymbolF l r l' r' θ := by
  rw [Matrix.det_fin_two]; simp [hvSymbolF_def]

theorem trace_hvFourierMatrix (l r l' r' : ℕ) (θ : ℝ) :
    Matrix.trace (hvFourierMatrix l r l' r' θ) = hvSymbolH l r l' r' θ := by
  rw [Matrix.trace_fin_two]; simp

theorem charpoly_hvFourierMatrix (l r l' r' : ℕ) (θ : ℝ) :
    Matrix.charpoly (hvFourierMatrix l r l' r' θ) =
      X ^ 2 - C (hvSymbolH l r l' r' θ) * X - C (hvSymbolF l r l' r' θ) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
    ne_eq, Fin.reduceEq, not_false_eq_true, hvFourierMatrix_00, hvFourierMatrix_01,
    hvFourierMatrix_10, hvFourierMatrix_11, Fin.isValue, hvSymbolF_def, map_zero, map_sub,
    map_one, map_mul]
  ring

/-- Full von Neumann eigenvalue locus `S` for `0 ≤ θ ≤ 2 * π`. -/
def hvSpectrum (l r l' r' : ℕ) : Set ℂ :=
  {μ : ℂ | ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
    μ ^ 2 - hvSymbolH l r l' r' θ * μ - hvSymbolF l r l' r' θ = 0}

/-- Open von Neumann eigenvalue locus `S'` for `0 < θ < 2 * π`. -/
def hvOpenSpectrum (l r l' r' : ℕ) : Set ℂ :=
  {μ : ℂ | ∃ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
    μ ^ 2 - hvSymbolH l r l' r' θ * μ - hvSymbolF l r l' r' θ = 0}

@[simp, grind =]
theorem mem_hvSpectrum_iff (l r l' r' : ℕ) (μ : ℂ) :
    μ ∈ hvSpectrum l r l' r' ↔
      ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        μ ^ 2 - hvSymbolH l r l' r' θ * μ - hvSymbolF l r l' r' θ = 0 := Iff.rfl

@[simp, grind =]
theorem mem_hvOpenSpectrum_iff (l r l' r' : ℕ) (μ : ℂ) :
    μ ∈ hvOpenSpectrum l r l' r' ↔
      ∃ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
        μ ^ 2 - hvSymbolH l r l' r' θ * μ - hvSymbolF l r l' r' θ = 0 := Iff.rfl

/-- Complexified semi-discrete hybrid-variable DDO acting on periodic cell averages `uBar` and
nodal values `u` on a grid of step size `h`. -/
noncomputable def hvDiscreteDiffComplex (l r l' r' : ℕ) (h : ℝ)
    (uBar u : ℤ → ℂ) (j : ℤ) : ℂ :=
  (1 / (h : ℂ)) *
    (∑ ν ∈ Finset.Ico (-(l : ℤ)) r, (hvCellWeight l r l' r' ν : ℂ) * uBar (j + ν) +
     ∑ k ∈ Finset.Icc (-(l' : ℤ)) r', (hvNodeWeight l r l' r' k : ℂ) * u (j + k))

/-- Periodic `N`-grid Bloch eigenvector correspondence (`eq:prelim_semi`): for any grid size
`N ≥ 1` (`h = 1 / N`), any nonzero mode `0 < k < N` with `θ = 2 * π * k / N ∈ (0, 2 * π)`, and
any root `μ` of `μ ^ 2 - H(θ) * μ - F(θ) = 0`, the Bloch ansatz `(uBar_j, u_j)` is `N`-periodic,
nonzero, and satisfies the semi-discrete HV eigenvalue equations with eigenvalue `-μ / h`. -/
theorem hvPeriodicBlochMode {l r l' r' N k : ℕ} (hN : 1 ≤ N) (hk0 : 0 < k) (hkN : k < N)
    {μ : ℂ} (hchar : μ ^ 2 - hvSymbolH l r l' r' (2 * Real.pi * k / N) * μ -
      hvSymbolF l r l' r' (2 * Real.pi * k / N) = 0) :
    let h : ℝ := 1 / (N : ℝ)
    let θ : ℝ := 2 * Real.pi * (k : ℝ) / (N : ℝ)
    let a : ℂ := Complex.exp (Complex.I * (θ : ℂ)) - 1
    let b : ℂ := μ
    let uBar : ℤ → ℂ := fun j ↦ a * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))
    let u : ℤ → ℂ := fun j ↦ b * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))
    θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) ∧ (a ≠ 0 ∨ b ≠ 0) ∧
    (∀ j : ℤ, uBar (j + N) = uBar j ∧ u (j + N) = u j) ∧
    (∀ j : ℤ, -(1 / (h : ℂ)) * (u (j + 1) - u j) = -(μ / (h : ℂ)) * uBar j ∧
      -hvDiscreteDiffComplex l r l' r' h uBar u j = -(μ / (h : ℂ)) * u j) := by
  intro h θ a b uBar u
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hkN_lt : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hkN
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
    refine ⟨div_pos (mul_pos (by positivity) hk_pos) hN_pos, ?_⟩
    rw [div_lt_iff₀ hN_pos]
    have hpi : 0 < 2 * Real.pi := by positivity
    nlinarith
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hexp1 : Complex.exp (Complex.I * (θ : ℂ)) = 1 := sub_eq_zero.mp ha0
    rw [Complex.exp_eq_one_iff] at hexp1; obtain ⟨m, hm⟩ := hexp1
    have hm_real : θ = (m : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hm; simpa [Complex.ofReal_re, Complex.ofReal_im] using this
    rcases le_or_gt m 0 with hm0 | hm1
    · have : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm0
      have : θ ≤ 0 := by rw [hm_real]; exact mul_nonpos_of_nonpos_of_nonneg this (by positivity)
      linarith [hθ_mem.1]
    · have : (1 : ℝ) ≤ (m : ℝ) := Int.cast_one_le_of_pos hm1
      have : 2 * Real.pi ≤ θ := by rw [hm_real]; nlinarith [Real.pi_pos]
      linarith [hθ_mem.2]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hper_exp : Complex.exp (Complex.I * ((N : ℕ) : ℂ) * (θ : ℂ)) = 1 := by
    have harg : Complex.I * ((N : ℕ) : ℂ) * (θ : ℂ) =
        ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [θ]; push_cast; field_simp [hN_ne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  refine ⟨hθ_mem, Or.inl ha_ne, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hexp_per : Complex.exp (Complex.I * ((j + N : ℤ) : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := by
      have hadd : Complex.I * ((j + N : ℤ) : ℂ) * (θ : ℂ) =
          Complex.I * (j : ℂ) * (θ : ℂ) + Complex.I * ((N : ℕ) : ℂ) * (θ : ℂ) := by
        push_cast; ring
      rw [hadd, Complex.exp_add, hper_exp, mul_one]
    exact ⟨by simp only [uBar, hexp_per], by simp only [u, hexp_per]⟩
  · have hexp_shift : ∀ m : ℤ, Complex.exp (Complex.I * ((j + m : ℤ) : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := fun m ↦ by
      have hadd : Complex.I * ((j + m : ℤ) : ℂ) * (θ : ℂ) =
          Complex.I * (m : ℂ) * (θ : ℂ) + Complex.I * (j : ℂ) * (θ : ℂ) := by
        push_cast; ring
      rw [hadd, Complex.exp_add]
    have eq1 : -(1 / (h : ℂ)) * (u (j + 1) - u j) = -(μ / (h : ℂ)) * uBar j := by
      have h1 : Complex.exp (Complex.I * ((j + 1 : ℤ) : ℂ) * (θ : ℂ)) =
          Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := by
        simpa using hexp_shift 1
      simp only [u, uBar, a, b, h1]; ring
    have hg : ∑ ν ∈ Finset.Ico (-(l : ℤ)) r,
          (hvCellWeight l r l' r' ν : ℂ) * uBar (j + ν) =
        hvSymbolG l r l' r' θ * a * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := by
      rw [hvSymbolG_def, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_; simp only [uBar, hexp_shift ν]; ring
    have hh : ∑ m ∈ Finset.Icc (-(l' : ℤ)) r',
          (hvNodeWeight l r l' r' m : ℂ) * u (j + m) =
        hvSymbolH l r l' r' θ * b * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := by
      rw [hvSymbolH_def, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; simp only [u, hexp_shift m]; ring
    have eq2 : -hvDiscreteDiffComplex l r l' r' h uBar u j = -(μ / (h : ℂ)) * u j := by
      rw [hvDiscreteDiffComplex, hg, hh]
      have hsym : hvSymbolG l r l' r' θ * a + hvSymbolH l r l' r' θ * b = μ * b := by
        have hF : hvSymbolF l r l' r' θ = hvSymbolG l r l' r' θ * a := by rw [hvSymbolF_def]; ring
        linear_combination -hchar - hF
      calc -((1 / (h : ℂ)) *
            (hvSymbolG l r l' r' θ * a * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) +
             hvSymbolH l r l' r' θ * b * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))))
          = -((1 / (h : ℂ)) * ((hvSymbolG l r l' r' θ * a + hvSymbolH l r l' r' θ * b) *
              Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)))) := by ring
        _ = -((1 / (h : ℂ)) * (μ * b * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)))) := by
            rw [hsym]
        _ = -(μ / (h : ℂ)) * u j := by simp only [u, b]; ring
    exact ⟨eq1, eq2⟩

/-- Frank stability expression
`(Re H(θ)) * Re (starRingEnd ℂ (H(θ)) * F(θ)) + (Im F(θ)) ^ 2`. -/
noncomputable def frankExpr (l r l' r' : ℕ) (θ : ℝ) : ℝ :=
  (hvSymbolH l r l' r' θ).re *
    (starRingEnd ℂ (hvSymbolH l r l' r' θ) * hvSymbolF l r l' r' θ).re +
    (hvSymbolF l r l' r' θ).im ^ 2

@[simp]
theorem frankExpr_def (l r l' r' : ℕ) (θ : ℝ) :
    frankExpr l r l' r' θ =
      (hvSymbolH l r l' r' θ).re *
        (starRingEnd ℂ (hvSymbolH l r l' r' θ) * hvSymbolF l r l' r' θ).re +
        (hvSymbolF l r l' r' θ).im ^ 2 := rfl

/-- Stability predicate for a semi-discretized hybrid-variable scheme on stencil `(l, r, l', r')`:
all roots `μ ∈ hvOpenSpectrum l r l' r'` have strictly positive real part. -/
def IsHvStable (l r l' r' : ℕ) : Prop :=
  ∀ μ ∈ hvOpenSpectrum l r l' r', 0 < μ.re

@[simp, grind =]
theorem isHvStable_iff (l r l' r' : ℕ) :
    IsHvStable l r l' r' ↔ ∀ μ ∈ hvOpenSpectrum l r l' r', 0 < μ.re := Iff.rfl

/-- **Lemma 2.1 (`lm:prelim_stab`)**: Frank's stability criterion for the semi-discretized HV
method: `IsHvStable l r l' r'` holds if and only if for every `θ ∈ (0, 2 * π)`,
`0 < (hvSymbolH l r l' r' θ).re` and `frankExpr l r l' r' θ < 0`. -/
theorem isHvStable_iff_frank (l r l' r' : ℕ) :
    IsHvStable l r l' r' ↔
      ∀ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
        0 < (hvSymbolH l r l' r' θ).re ∧
        (hvSymbolH l r l' r' θ).re *
          (starRingEnd ℂ (hvSymbolH l r l' r' θ) * hvSymbolF l r l' r' θ).re +
          (hvSymbolF l r l' r' θ).im ^ 2 < 0 := by
  simp only [isHvStable_iff, mem_hvOpenSpectrum_iff]
  constructor
  · intro hstab θ hθ
    exact (quadratic_roots_re_pos_iff (hvSymbolH l r l' r' θ) (hvSymbolF l r l' r' θ)).mp
      fun μ hμ ↦ hstab μ ⟨θ, hθ, hμ⟩
  · rintro hfrank μ ⟨θ, hθ, hμ⟩
    exact (quadratic_roots_re_pos_iff (hvSymbolH l r l' r' θ) (hvSymbolF l r l' r' θ)).mpr
      (hfrank θ hθ) μ hμ

private theorem cexp_two_pi_sub (k : ℤ) (θ : ℝ) :
    Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi - θ : ℝ) : ℂ)) =
      starRingEnd ℂ (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) := by
  have hconj : starRingEnd ℂ (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
      Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by
    rw [← Complex.exp_conj]; congr 1; simp [mul_comm]
  rw [hconj]
  have harg : Complex.I * (k : ℂ) * ((2 * Real.pi - θ : ℝ) : ℂ) =
      (-Complex.I * (k : ℂ) * (θ : ℂ)) + ((k : ℂ) * (2 * Real.pi * Complex.I)) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem hvSymbolH_two_pi_sub (l r l' r' : ℕ) (θ : ℝ) :
    hvSymbolH l r l' r' (2 * Real.pi - θ) = starRingEnd ℂ (hvSymbolH l r l' r' θ) := by
  rw [hvSymbolH_def, hvSymbolH_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, cexp_two_pi_sub]

theorem hvSymbolF_two_pi_sub (l r l' r' : ℕ) (θ : ℝ) :
    hvSymbolF l r l' r' (2 * Real.pi - θ) = starRingEnd ℂ (hvSymbolF l r l' r' θ) := by
  rw [hvSymbolF_def, hvSymbolF_def, hvSymbolG_def, hvSymbolG_def]
  have hexp : Complex.exp (Complex.I * ((2 * Real.pi - θ : ℝ) : ℂ)) - 1 =
      starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ)) - 1) := by
    have h1 := cexp_two_pi_sub 1 θ
    simp only [Int.cast_one, mul_one] at h1
    rw [h1, map_sub, map_one]
  have hg :
      ∑ ν ∈ Finset.Ico (-(l : ℤ)) r,
        (hvCellWeight l r l' r' ν : ℂ) *
          Complex.exp (Complex.I * (ν : ℂ) * ((2 * Real.pi - θ : ℝ) : ℂ)) =
      starRingEnd ℂ (∑ ν ∈ Finset.Ico (-(l : ℤ)) r,
        (hvCellWeight l r l' r' ν : ℂ) * Complex.exp (Complex.I * (ν : ℂ) * (θ : ℂ))) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, cexp_two_pi_sub]
  rw [hexp, hg, ← map_mul]

/-- Half-period reduction of Frank's stability criterion to `θ ∈ (0, π]`. -/
theorem isHvStable_iff_frank_Ioc_pi (l r l' r' : ℕ) :
    IsHvStable l r l' r' ↔
      ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi,
        0 < (hvSymbolH l r l' r' θ).re ∧
        (hvSymbolH l r l' r' θ).re *
          (starRingEnd ℂ (hvSymbolH l r l' r' θ) * hvSymbolF l r l' r' θ).re +
          (hvSymbolF l r l' r' θ).im ^ 2 < 0 := by
  rw [isHvStable_iff_frank]
  constructor
  · intro h θ hθ; exact h θ ⟨hθ.1, lt_of_le_of_lt hθ.2 (by linarith [Real.pi_pos])⟩
  · intro h θ hθ
    rcases le_or_gt θ Real.pi with hle | hgt
    · exact h θ ⟨hθ.1, hle⟩
    · obtain ⟨h1, h2⟩ := h (2 * Real.pi - θ) ⟨by linarith [hθ.2], by linarith [hgt]⟩
      have hH_re : (hvSymbolH l r l' r' (2 * Real.pi - θ)).re = (hvSymbolH l r l' r' θ).re := by
        rw [hvSymbolH_two_pi_sub, Complex.conj_re]
      have hHF_re :
          (starRingEnd ℂ (hvSymbolH l r l' r' (2 * Real.pi - θ)) *
            hvSymbolF l r l' r' (2 * Real.pi - θ)).re =
          (starRingEnd ℂ (hvSymbolH l r l' r' θ) * hvSymbolF l r l' r' θ).re := by
        rw [hvSymbolH_two_pi_sub, hvSymbolF_two_pi_sub, ← map_mul, Complex.conj_re]
      have hF_im_sq : (hvSymbolF l r l' r' (2 * Real.pi - θ)).im ^ 2 =
          (hvSymbolF l r l' r' θ).im ^ 2 := by
        rw [hvSymbolF_two_pi_sub, Complex.conj_im]; ring
      rw [hH_re] at h1 h2; rw [hHF_re, hF_im_sq] at h2; exact ⟨h1, h2⟩

theorem not_isHvStable_of_re_H_neg_at (l r l' r' : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) (hre : (hvSymbolH l r l' r' θ).re ≤ 0) :
    ¬ IsHvStable l r l' r' := by
  rw [isHvStable_iff_frank]; intro h; linarith [(h θ hθ).1]

theorem not_isHvStable_of_re_H_pi_neg (l r l' r' : ℕ)
    (hpi : (hvSymbolH l r l' r' Real.pi).re < 0) :
    ¬ IsHvStable l r l' r' ∧
      ¬ ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi, 0 < (hvSymbolH l r l' r' θ).re :=
  ⟨not_isHvStable_of_re_H_neg_at l r l' r' ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ hpi.le,
    fun h ↦ by linarith [h Real.pi ⟨Real.pi_pos, le_rfl⟩]⟩

private theorem stencilBinomRatio_nonneg (m n : ℕ) (k : ℤ) :
    0 ≤ stencilBinomRatio m n k := by
  rw [stencilBinomRatio_def]; split_ifs <;> positivity

private theorem stencilBinomRatio_neg_ge_pos {l r : ℕ} (hrl : r ≤ l) {k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    stencilBinomRatio l r (k : ℤ) ≤ stencilBinomRatio l r (-(k : ℤ)) := by
  induction l, hrl using Nat.le_induction with
  | base =>
    rw [stencilBinomRatio_def, stencilBinomRatio_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h)]
    have ha : ((r : ℤ) + (k : ℤ)).toNat = r + k := by omega
    have hb : ((r : ℤ) - (k : ℤ)).toNat = r - k := by omega
    have hc : ((r : ℤ) + -(k : ℤ)).toNat = r - k := by omega
    have hd : ((r : ℤ) - -(k : ℤ)).toNat = r + k := by omega
    rw [ha, hb, hc, hd, mul_comm ((r - k).factorial) ((r + k).factorial)]
  | @succ l hrl ih =>
    have hstep_pos : stencilBinomRatio (l + 1) r (k : ℤ) ≤ stencilBinomRatio l r (k : ℤ) := by
      rw [stencilBinomRatio_def, stencilBinomRatio_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h)]
      have h1 : (((l + 1 : ℕ) : ℤ) + (k : ℤ)).toNat = (l + k) + 1 := by omega
      have h2 : ((r : ℤ) - (k : ℤ)).toNat = r - k := by omega
      have h3 : ((l : ℤ) + (k : ℤ)).toNat = l + k := by omega
      rw [h1, h2, h3]
      have hfac_l : (((l + 1).factorial : ℕ) : ℝ) = ((l : ℝ) + 1) * (l.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac_lk : (((l + k + 1).factorial : ℕ) : ℝ) =
          ((l : ℝ) + (k : ℝ) + 1) * ((l + k).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hden_ne : ((l : ℝ) + (k : ℝ) + 1) * ((l + k).factorial : ℝ) *
          ((r - k).factorial : ℝ) ≠ 0 := by positivity
      have hratio : ((l : ℝ) + 1) / ((l : ℝ) + (k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      have hnn : 0 ≤ (l.factorial : ℝ) * (r.factorial : ℝ) /
          (((l + k).factorial : ℝ) * ((r - k).factorial : ℝ)) := by positivity
      calc (((l + 1).factorial * r.factorial : ℕ) : ℝ) /
            (((l + k + 1).factorial * (r - k).factorial : ℕ) : ℝ)
          = (((l : ℝ) + 1) / ((l : ℝ) + (k : ℝ) + 1)) * ((l.factorial : ℝ) * (r.factorial : ℝ) /
              (((l + k).factorial : ℝ) * ((r - k).factorial : ℝ))) := by
            push_cast; rw [hfac_l, hfac_lk]; field_simp [hden_ne]
        _ ≤ 1 * ((l.factorial : ℝ) * (r.factorial : ℝ) /
              (((l + k).factorial : ℝ) * ((r - k).factorial : ℝ))) :=
            mul_le_mul_of_nonneg_right hratio hnn
        _ = ((l.factorial * r.factorial : ℕ) : ℝ) /
              (((l + k).factorial * (r - k).factorial : ℕ) : ℝ) := by push_cast; ring
    have hstep_neg :
        stencilBinomRatio l r (-(k : ℤ)) ≤ stencilBinomRatio (l + 1) r (-(k : ℤ)) := by
      rw [stencilBinomRatio_def, stencilBinomRatio_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h)]
      have h1 : (((l + 1 : ℕ) : ℤ) + -(k : ℤ)).toNat = (l - k) + 1 := by omega
      have h2 : ((r : ℤ) - -(k : ℤ)).toNat = r + k := by omega
      have h3 : ((l : ℤ) + -(k : ℤ)).toNat = l - k := by omega
      rw [h1, h2, h3]
      have hsub_cast : ((l - k : ℕ) : ℝ) = (l : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
      have hden_pos : 0 < (l : ℝ) - (k : ℝ) + 1 := by
        have : (k : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr (by omega); linarith
      have hfac_l : (((l + 1).factorial : ℕ) : ℝ) = ((l : ℝ) + 1) * (l.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac_lk : ((((l - k) + 1).factorial : ℕ) : ℝ) =
          ((l : ℝ) - (k : ℝ) + 1) * ((l - k).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; rw [hsub_cast]
      have hden_ne : ((l : ℝ) - (k : ℝ) + 1) * ((l - k).factorial : ℝ) *
          ((r + k).factorial : ℝ) ≠ 0 := by positivity
      have hratio : 1 ≤ ((l : ℝ) + 1) / ((l : ℝ) - (k : ℝ) + 1) := by
        rw [one_le_div hden_pos]; have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      have hnn : 0 ≤ (l.factorial : ℝ) * (r.factorial : ℝ) /
          (((l - k).factorial : ℝ) * ((r + k).factorial : ℝ)) := by positivity
      calc ((l.factorial * r.factorial : ℕ) : ℝ) /
            (((l - k).factorial * (r + k).factorial : ℕ) : ℝ)
          = 1 * ((l.factorial : ℝ) * (r.factorial : ℝ) /
              (((l - k).factorial : ℝ) * ((r + k).factorial : ℝ))) := by push_cast; ring
        _ ≤ (((l : ℝ) + 1) / ((l : ℝ) - (k : ℝ) + 1)) * ((l.factorial : ℝ) * (r.factorial : ℝ) /
              (((l - k).factorial : ℝ) * ((r + k).factorial : ℝ))) :=
            mul_le_mul_of_nonneg_right hratio hnn
        _ = (((l + 1).factorial * r.factorial : ℕ) : ℝ) /
              ((((l - k) + 1).factorial * (r + k).factorial : ℕ) : ℝ) := by
            push_cast; rw [hfac_l, hfac_lk]; field_simp [hden_ne]
    exact hstep_pos.trans (ih.trans hstep_neg)

private theorem harmonic_mono_hweno {a b : ℕ} (hab : a ≤ b) :
    ((harmonic a : ℚ) : ℝ) ≤ ((harmonic b : ℚ) : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | @succ n h ih =>
    rw [harmonic_succ]; push_cast
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    linarith

private theorem harmonic_strictMono_hweno {a b : ℕ} (hab : a < b) :
    ((harmonic a : ℚ) : ℝ) < ((harmonic b : ℚ) : ℝ) := by
  have hle : ((harmonic (a + 1) : ℚ) : ℝ) ≤ ((harmonic b : ℚ) : ℝ) := harmonic_mono_hweno hab
  rw [harmonic_succ] at hle; push_cast at hle
  have hpos : (0 : ℝ) < ((a : ℝ) + 1)⁻¹ := by positivity
  linarith

/-- Upwind stencil condition `R < L` on a continuous stencil `(l, r, l', r')` implies
`0 < (hvSymbolH l r l' r' 0).re` (`H(0) > 0`). -/
theorem hvSymbolH_zero_pos_of_upwind {l r l' r' : ℕ}
    (hc : IsContinuousStencil l r l' r') (hup : r + r' < l + l') :
    0 < (hvSymbolH l r l' r' 0).re := by
  rcases hc with ⟨hl1, hl2, hr1, hr2⟩
  have hrl : r ≤ l := by omega
  have hrl' : r' ≤ l' := by omega
  have hH0 : (hvSymbolH l r l' r' 0).re =
      ∑ k ∈ Finset.Icc (-(l' : ℤ)) r', hvNodeWeight l r l' r' k := by
    rw [hvSymbolH_zero]; simp
  rw [hH0]
  have hsplit : Finset.Icc (-(l' : ℤ)) r' =
      insert 0 (Finset.Icc (-(l' : ℤ)) (-((r' + 1 : ℕ) : ℤ)) ∪
        (Finset.Icc (-(r' : ℤ)) (-1) ∪ Finset.Icc 1 (r' : ℤ))) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  have h0_not : (0 : ℤ) ∉ Finset.Icc (-(l' : ℤ)) (-((r' + 1 : ℕ) : ℤ)) ∪
      (Finset.Icc (-(r' : ℤ)) (-1) ∪ Finset.Icc 1 (r' : ℤ)) := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj1 : Disjoint (Finset.Icc (-(l' : ℤ)) (-((r' + 1 : ℕ) : ℤ)))
      (Finset.Icc (-(r' : ℤ)) (-1) ∪ Finset.Icc 1 (r' : ℤ)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
  have hdisj2 : Disjoint (Finset.Icc (-(r' : ℤ)) (-1)) (Finset.Icc 1 (r' : ℤ)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_insert h0_not, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  have h0_pos : 0 < hvNodeWeight l r l' r' 0 := by
    rw [hvNodeWeight_zero, stencilHarmonicDiff_def, stencilHarmonicDiff_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
      show ((l : ℤ) + 0).toNat = l by omega, show ((r : ℤ) - 0).toNat = r by omega,
      show ((l' : ℤ) + 0).toNat = l' by omega, show ((r' : ℤ) - 0).toNat = r' by omega]
    rcases eq_or_lt_of_le hrl with rfl | hlt_r
    · have h1 := harmonic_strictMono_hweno (by omega : r' < l'); linarith
    · have h1 := harmonic_strictMono_hweno hlt_r; have h2 := harmonic_mono_hweno hrl'; linarith
  have htail_nonneg :
      0 ≤ ∑ k ∈ Finset.Icc (-(l' : ℤ)) (-((r' + 1 : ℕ) : ℤ)), hvNodeWeight l r l' r' k := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [hvNodeWeight_ne (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩) (by omega)]
    have hk_le : (k : ℝ) ≤ -((r' + 1 : ℕ) : ℝ) := by exact_mod_cast hk.2
    have hr1_pos : (0 : ℝ) < ((r' + 1 : ℕ) : ℝ) := by positivity
    have hnk_pos : (0 : ℝ) < -(k : ℝ) := by linarith
    have hdiv : 0 ≤ -(2 / (k : ℝ)) := by
      rw [show -(2 / (k : ℝ)) = 2 / -(k : ℝ) by ring]
      exact div_nonneg (by norm_num) hnk_pos.le
    exact mul_nonneg (mul_nonneg hdiv (stencilBinomRatio_nonneg l r k))
      (stencilBinomRatio_nonneg l' r' k)
  have hpair_nonneg :
      0 ≤ ∑ k ∈ Finset.Icc (-(r' : ℤ)) (-1), hvNodeWeight l r l' r' k +
        ∑ k ∈ Finset.Icc 1 (r' : ℤ), hvNodeWeight l r l' r' k := by
    have hbij :
        ∑ k ∈ Finset.Icc (-(r' : ℤ)) (-1), hvNodeWeight l r l' r' k =
        ∑ k ∈ Finset.Icc 1 (r' : ℤ), hvNodeWeight l r l' r' (-k) := by
      refine Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun k₁ _ k₂ _ hEq ↦ by omega)
        (fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          exact ⟨-k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun k _ ↦ by simp)
    rw [hbij, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    have hm1 : 1 ≤ m := by omega
    rw [hvNodeWeight_ne (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega),
      hvNodeWeight_ne (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)]
    have hle1 := stencilBinomRatio_neg_ge_pos hrl hm1 (by omega : m ≤ r)
    have hle2 := stencilBinomRatio_neg_ge_pos hrl' hm1 (by omega : m ≤ r')
    have hprod :
        stencilBinomRatio l r (m : ℤ) * stencilBinomRatio l' r' (m : ℤ) ≤
        stencilBinomRatio l r (-(m : ℤ)) * stencilBinomRatio l' r' (-(m : ℤ)) :=
      mul_le_mul hle1 hle2 (stencilBinomRatio_nonneg l' r' (m : ℤ))
        (stencilBinomRatio_nonneg l r (-(m : ℤ)))
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    push_cast
    have heq :
        -(2 / -(m : ℝ)) * stencilBinomRatio l r (-(m : ℤ)) *
            stencilBinomRatio l' r' (-(m : ℤ)) +
          -(2 / (m : ℝ)) * stencilBinomRatio l r (m : ℤ) *
            stencilBinomRatio l' r' (m : ℤ) =
        (2 / (m : ℝ)) *
          (stencilBinomRatio l r (-(m : ℤ)) * stencilBinomRatio l' r' (-(m : ℤ)) -
            stencilBinomRatio l r (m : ℤ) * stencilBinomRatio l' r' (m : ℤ)) := by ring
    rw [heq]; exact mul_nonneg (div_nonneg (by norm_num) hm_pos.le) (sub_nonneg.mpr hprod)
  linarith

private theorem stencilBinomRatio_swap_neg (m n : ℕ) (k : ℤ) :
    stencilBinomRatio n m (-k) = stencilBinomRatio m n k := by
  rw [stencilBinomRatio_def, stencilBinomRatio_def]
  by_cases hk : -(m : ℤ) ≤ k ∧ k ≤ (n : ℤ)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    have h1 : ((n : ℤ) + -k).toNat = ((n : ℤ) - k).toNat := by omega
    have h2 : ((m : ℤ) - -k).toNat = ((m : ℤ) + k).toNat := by omega
    rw [h1, h2, mul_comm n.factorial m.factorial,
      mul_comm ((n - k).toNat.factorial) ((m + k).toNat.factorial)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ hk),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]

/-- Skew-symmetry `(hvSymbolH r l r' l' 0).re = -(hvSymbolH l r l' r' 0).re` under left/right
stencil reversal. -/
theorem hvSymbolH_zero_re_swap (l r l' r' : ℕ) :
    (hvSymbolH r l r' l' 0).re = -(hvSymbolH l r l' r' 0).re := by
  rw [hvSymbolH_zero, hvSymbolH_zero, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    Complex.ofReal_re, Complex.ofReal_re, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun k _ ↦ -k)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun k hk ↦ ⟨-k, by rw [Finset.mem_Icc] at hk ⊢; omega, neg_neg k⟩)
    fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [neg_zero, hvNodeWeight_zero, stencilHarmonicDiff_def, neg_nonpos,
      Nat.cast_nonneg, and_self, ↓reduceIte, add_zero, sub_zero, Int.toNat_natCast]
    ring
  · rw [hvNodeWeight_ne (Finset.mem_Icc.mpr hk) hk0,
      hvNodeWeight_ne (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (neg_ne_zero.mpr hk0),
      stencilBinomRatio_swap_neg, stencilBinomRatio_swap_neg, Int.cast_neg, div_neg, neg_neg]
    ring

/-- Full upwind equivalence (`section_prelim.tex`, line 59, footnote 1): on any continuous stencil
`(l, r, l', r')`, `0 < (hvSymbolH l r l' r' 0).re` holds if and only if `r + r' < l + l'`. -/
theorem hvSymbolH_zero_pos_iff_upwind {l r l' r' : ℕ}
    (hc : IsContinuousStencil l r l' r') :
    0 < (hvSymbolH l r l' r' 0).re ↔ r + r' < l + l' := by
  refine ⟨fun hpos ↦ ?_, hvSymbolH_zero_pos_of_upwind hc⟩
  by_contra hle
  rcases lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt | heq
  · have hc_swap : IsContinuousStencil r l r' l' := ⟨hc.2.2.1, hc.2.2.2, hc.1, hc.2.1⟩
    have hneg := hvSymbolH_zero_pos_of_upwind hc_swap hlt
    rw [hvSymbolH_zero_re_swap] at hneg
    linarith
  · obtain ⟨hl1, hl2, hr1, hr2⟩ := hc
    have hlr : l = r ∧ l' = r' := ⟨by omega, by omega⟩
    rcases hlr with ⟨rfl, rfl⟩
    have hswap := hvSymbolH_zero_re_swap l l l' l'
    linarith

end FourierStability

/-! ### 3. Optimal-Order Hybrid-Variable DDO Characterization -/

section OptimalDDO

/-- **Lemma 2.3**: For any continuous stencil `(l, r, l', r')` of order
`p = l + r + l' + r'`, the DDO `hvDDO l r l' r'` is exact on polynomials of degree `≤ p`,
satisfies the quantitative `O(|h|^p)` Taylor truncation error bound when `1 ≤ p`, and has the
explicit closed-form weights in Eqs. (2.9a)–(2.9d). -/
theorem hvDDO_optimal_order {l r l' r' : ℕ}
    (hl : l' ≤ l) (hl1 : l ≤ l' + 1) (hr : r' ≤ r) (hr1 : r ≤ r' + 1) :
    (∀ {P : Polynomial ℝ}, P.natDegree ≤ l + r + l' + r' ∨ P = 0 →
      ∀ {h : ℝ}, h ≠ 0 → ∀ x : ℝ,
        hvDDO l r l' r' (fun y ↦ P.eval y) h x = P.derivative.eval x) ∧
    (1 ≤ l + r + l' + r' →
      ∀ {u : ℝ → ℝ}, ContDiff ℝ (l + r + l' + r' + 1) u →
        ∀ {x h K : ℝ}, (hh : h ≠ 0) →
        (∀ y ∈ Set.Icc (x - (max l r : ℝ) * |h|) (x + (max l r : ℝ) * |h|),
          ‖iteratedDeriv (l + r + l' + r' + 1) u y‖ ≤ K) →
        ‖hvDDO l r l' r' u h x - deriv u x‖ ≤
          hvTruncErrConst l r l' r' * K * |h| ^ (l + r + l' + r')) ∧
    (∀ {ν : ℤ}, -(l : ℤ) ≤ ν → ν < 0 →
      hvCellWeight l r l' r' ν =
        -(if l = l' then 0
          else (2 / (l : ℝ) ^ 2) * stencilBinomRatio l r (-(l : ℤ)) *
            stencilBinomRatio l r' (-(l : ℤ))) -
        ∑ k ∈ Finset.Icc (-(l' : ℤ)) ν,
          (2 * (1 + (k : ℝ) * (stencilHarmonicDiff l r k + stencilHarmonicDiff l' r' k)) /
            (k : ℝ) ^ 2) * stencilBinomRatio l r k * stencilBinomRatio l' r' k) ∧
    (∀ {ν : ℤ}, 0 ≤ ν → ν < (r : ℤ) →
      hvCellWeight l r l' r' ν =
        ∑ k ∈ Finset.Icc (ν + 1) (r' : ℤ),
          (2 * (1 + (k : ℝ) * (stencilHarmonicDiff l r k + stencilHarmonicDiff l' r' k)) /
            (k : ℝ) ^ 2) * stencilBinomRatio l r k * stencilBinomRatio l' r' k +
        (if r = r' then 0
          else (2 / (r : ℝ) ^ 2) * stencilBinomRatio l r (r : ℤ) *
            stencilBinomRatio l' r (r : ℤ))) ∧
    (hvNodeWeight l r l' r' 0 = 2 * (stencilHarmonicDiff l r 0 + stencilHarmonicDiff l' r' 0)) ∧
    (∀ {ν : ℤ}, -(l' : ℤ) ≤ ν → ν ≤ (r' : ℤ) → ν ≠ 0 →
      hvNodeWeight l r l' r' ν =
        -(2 / (ν : ℝ)) * stencilBinomRatio l r ν * stencilBinomRatio l' r' ν) :=
  ⟨fun {_} hP {_} hh x ↦ hvDDO_polynomial_exact hl hl1 hr hr1 hP hh x,
    fun hp {u} hu {x h K} hh hK ↦
      @hvDDO_taylor_error_bound l r l' r' hl hl1 hr hr1 hp u hu x h K hh hK,
    fun h1 h2 ↦ hvCellWeight_neg_eq hl hl1 hr h1 h2,
    fun h1 h2 ↦ hvCellWeight_nonneg_eq hl hr hr1 h1 h2,
    hvNodeWeight_zero l r l' r',
    fun h1 h2 hne ↦ hvNodeWeight_ne (Finset.mem_Icc.mpr ⟨h1, h2⟩) hne⟩

/-- General hybrid-variable discrete differential operator on stencil `(l, r, l', r')` with
arbitrary cell-average weights `α` and nodal weights `β` (`eq:prelim_ddo`). -/
noncomputable def generalHvDDO (l r l' r' : ℕ) (α β : ℤ → ℝ) (u : ℝ → ℝ) (h x : ℝ) : ℝ :=
  (1 / h ^ 2) * ∑ ν ∈ Finset.Ico (-(l : ℤ)) r,
    α ν * (∫ y in (x + (ν : ℝ) * h)..(x + ((ν + 1 : ℤ) : ℝ) * h), u y) +
  (1 / h) * ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
    β k * u (x + (k : ℝ) * h)

@[simp]
theorem generalHvDDO_def (l r l' r' : ℕ) (α β : ℤ → ℝ) (u : ℝ → ℝ) (h x : ℝ) :
    generalHvDDO l r l' r' α β u h x =
      (1 / h ^ 2) * ∑ ν ∈ Finset.Ico (-(l : ℤ)) r,
        α ν * (∫ y in (x + (ν : ℝ) * h)..(x + ((ν + 1 : ℤ) : ℝ) * h), u y) +
      (1 / h) * ∑ k ∈ Finset.Icc (-(l' : ℤ)) r',
        β k * u (x + (k : ℝ) * h) := rfl

/-- **Uniqueness in Lemma 2.3**: for any continuous stencil `(l, r, l', r')`,
any weights `(α, β)` whose DDO `generalHvDDO l r l' r' α β` is exact on all polynomials of
degree `≤ l + r + l' + r'` necessarily coincide with `hvCellWeight l r l' r'` on `[-l, r)` and
`hvNodeWeight l r l' r'` on `[-l', r']`. -/
theorem hvDDO_weights_unique {l r l' r' : ℕ}
    (hl : l' ≤ l) (hl1 : l ≤ l' + 1) (hr : r' ≤ r) (hr1 : r ≤ r' + 1)
    {α β : ℤ → ℝ}
    (hexact : ∀ {P : Polynomial ℝ}, P.natDegree ≤ l + r + l' + r' ∨ P = 0 →
      ∀ {h : ℝ}, h ≠ 0 → ∀ x : ℝ,
        generalHvDDO l r l' r' α β (fun y ↦ P.eval y) h x = P.derivative.eval x) :
    (∀ {ν : ℤ}, -(l : ℤ) ≤ ν → ν < (r : ℤ) → α ν = hvCellWeight l r l' r' ν) ∧
    (∀ {k : ℤ}, -(l' : ℤ) ≤ k → k ≤ (r' : ℤ) → β k = hvNodeWeight l r l' r' k) := by
  let S₁ : Finset ℤ := Finset.Icc (-(l : ℤ)) r
  let S₂ : Finset ℤ := Finset.Icc (-(l' : ℤ)) r'
  have hsub : S₂ ⊆ S₁ := fun k hk ↦ by
    simp only [S₁, S₂, Finset.mem_Icc] at hk ⊢; omega
  have hS₁ : S₁.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hcard1 : S₁.card = l + r + 1 := by
    simp only [S₁, Int.card_Icc]; zify; rw [Int.toNat_of_nonneg (by omega)]; omega
  have hcard2 : S₂.card = l' + r' + 1 := by
    simp only [S₂, Int.card_Icc]; zify; rw [Int.toNat_of_nonneg (by omega)]; omega
  let α₀ : ℤ → ℝ := fun ν ↦ if -(l : ℤ) ≤ ν ∧ ν < (r : ℤ) then α ν else 0
  let Δα : ℤ → ℝ := fun k ↦ α₀ (k - 1) - α₀ k
  have htelescope : ∀ Q : Polynomial ℝ,
      ∑ ν ∈ Finset.Ico (-(l : ℤ)) r,
        α ν * (Q.eval ((ν + 1 : ℤ) : ℝ) - Q.eval (ν : ℝ)) =
      ∑ k ∈ S₁, Δα k * Q.eval (k : ℝ) := by
    intro Q
    have hsplit_eq : ∑ k ∈ S₁, Δα k * Q.eval (k : ℝ) =
        (∑ k ∈ S₁, α₀ (k - 1) * Q.eval (k : ℝ)) -
        (∑ k ∈ S₁, α₀ k * Q.eval (k : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [Δα]; ring
    have hshift : ∑ k ∈ S₁, α₀ (k - 1) * Q.eval (k : ℝ) =
        ∑ ν ∈ Finset.Ico (-(l : ℤ)) r, α₀ ν * Q.eval ((ν + 1 : ℤ) : ℝ) := by
      have hsplit : S₁ = insert (-(l : ℤ)) (Finset.Icc ((-(l : ℤ)) + 1) r) := by
        ext k; simp only [S₁, Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : -(l : ℤ) ∉ Finset.Icc ((-(l : ℤ)) + 1) r := by
        simp only [Finset.mem_Icc]; omega
      have h0 : α₀ (-(l : ℤ) - 1) = 0 := by
        dsimp only [α₀]; split_ifs with h <;> [omega; rfl]
      rw [hsplit, Finset.sum_insert hnot, h0, zero_mul, zero_add]
      refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun ν hν ↦ by
          rw [Finset.mem_Ico] at hν
          exact ⟨ν + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun k _ ↦ by ring_nf)
    have htail : ∑ k ∈ S₁, α₀ k * Q.eval (k : ℝ) =
        ∑ ν ∈ Finset.Ico (-(l : ℤ)) r, α₀ ν * Q.eval (ν : ℝ) := by
      have hsplit : S₁ = insert (r : ℤ) (Finset.Ico (-(l : ℤ)) r) := by
        ext k; simp only [S₁, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      have hnot : (r : ℤ) ∉ Finset.Ico (-(l : ℤ)) r := by
        simp only [Finset.mem_Ico]; omega
      have h0 : α₀ (r : ℤ) = 0 := by
        dsimp only [α₀]; split_ifs with h <;> [omega; rfl]
      rw [hsplit, Finset.sum_insert hnot, h0, zero_mul, zero_add]
    rw [hsplit_eq, hshift, htail, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    rw [Finset.mem_Ico] at hν
    have hα : α₀ ν = α ν := by dsimp only [α₀]; split_ifs with h <;> [rfl; omega]
    rw [hα]; ring
  have hpoly_id : ∀ Q : Polynomial ℝ, Q.natDegree < S₁.card + S₂.card →
      ∑ k ∈ S₁, Δα k * Q.eval (k : ℝ) + ∑ k ∈ S₂, β k * Q.derivative.eval (k : ℝ) =
        Q.derivative.derivative.eval 0 := by
    intro Q hdeg
    have hP : Q.derivative.natDegree ≤ l + r + l' + r' ∨ Q.derivative = 0 :=
      Or.inl ((Polynomial.natDegree_derivative_le Q).trans (by omega))
    have hddo := hexact hP one_ne_zero 0
    rw [generalHvDDO_def] at hddo
    have hint : ∀ ν ∈ Finset.Ico (-(l : ℤ)) r,
        (∫ y in ((0 : ℝ) + (ν : ℝ) * 1)..((0 : ℝ) + ((ν + 1 : ℤ) : ℝ) * 1),
          Q.derivative.eval y) = Q.eval ((ν + 1 : ℤ) : ℝ) - Q.eval (ν : ℝ) := by
      intro ν _
      simp only [zero_add, mul_one]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ Q.hasDerivAt y) (Q.derivative.continuous.intervalIntegrable _ _)
    rw [Finset.sum_congr rfl fun ν hν ↦ by rw [hint ν hν]] at hddo
    have hnod : ∑ k ∈ S₂, β k * Q.derivative.eval ((0 : ℝ) + (k : ℝ) * 1) =
        ∑ k ∈ S₂, β k * Q.derivative.eval (k : ℝ) :=
      Finset.sum_congr rfl fun k _ ↦ by simp
    simp only [one_div, one_pow, inv_one, one_mul] at hddo
    rw [htelescope Q, hnod] at hddo
    exact hddo
  have hβ : ∀ {k : ℤ}, -(l' : ℤ) ≤ k → k ≤ (r' : ℤ) → β k = hvNodeWeight l r l' r' k := by
    intro k hk1 hk2
    have hk : k ∈ S₂ := Finset.mem_Icc.mpr ⟨hk1, hk2⟩
    let Q := unbalancedHermiteSecond Int.cast S₁ S₂ k
    have hdeg : Q.natDegree < S₁.card + S₂.card :=
      natDegree_unbalancedHermiteSecond_lt hsub hS₁ k
    have hid := hpoly_id Q hdeg
    have h1 : ∑ j ∈ S₁, Δα j * Q.eval (j : ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [eval_unbalancedHermiteSecond Int.cast k hj, mul_zero]
    have h2 : ∑ j ∈ S₂, β j * Q.derivative.eval (j : ℝ) = β k := by
      rw [← Finset.add_sum_erase S₂ _ hk,
        eval_derivative_unbalancedHermiteSecond Int.cast_injective hsub k hk]
      simp only [↓reduceIte, mul_one]
      have hrest : ∑ j ∈ S₂.erase k, β j * Q.derivative.eval (j : ℝ) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj' := Finset.mem_erase.mp hj
          rw [eval_derivative_unbalancedHermiteSecond Int.cast_injective hsub k hj'.2,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hj'.1), mul_zero]
      rw [hrest, add_zero]
    rw [h1, zero_add, h2, ← hvNodeWeight_eq_secondDeriv hl hr hk] at hid
    exact hid
  have hΔα : ∀ k ∈ S₁, Δα k = hvCellDiffWeight l r l' r' k := by
    intro k hk
    let Q := unbalancedHermiteFirst Int.cast S₁ S₂ k
    have hdeg : Q.natDegree < S₁.card + S₂.card :=
      natDegree_unbalancedHermiteFirst_lt hsub hS₁ k
    have hid := hpoly_id Q hdeg
    have h1 : ∑ j ∈ S₁, Δα j * Q.eval (j : ℝ) = Δα k := by
      rw [← Finset.add_sum_erase S₁ _ hk,
        eval_unbalancedHermiteFirst Int.cast_injective hsub k hk]
      simp only [↓reduceIte, mul_one]
      have hrest : ∑ j ∈ S₁.erase k, Δα j * Q.eval (j : ℝ) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj' := Finset.mem_erase.mp hj
          rw [eval_unbalancedHermiteFirst Int.cast_injective hsub k hj'.2,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hj'.1), mul_zero]
      rw [hrest, add_zero]
    have h2 : ∑ j ∈ S₂, β j * Q.derivative.eval (j : ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [eval_derivative_unbalancedHermiteFirst Int.cast_injective hsub k hj, mul_zero]
    rw [h1, h2, add_zero, ← hvCellDiffWeight_eq_secondDeriv hl hl1 hr hr1 hk] at hid
    exact hid
  have htel_step : ∀ m : ℕ, m < l + r →
      - ∑ k ∈ Finset.Icc (-(l : ℤ)) (-(l : ℤ) + (m : ℤ)), Δα k =
        α (-(l : ℤ) + (m : ℤ)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]
      have h0 : α₀ (-(l : ℤ) - 1) = 0 := by
        dsimp only [α₀]; split_ifs with h <;> [omega; rfl]
      have h1 : α₀ (-(l : ℤ)) = α (-(l : ℤ)) := by
        dsimp only [α₀]; split_ifs with h <;> [rfl; omega]
      dsimp only [Δα]; rw [h0, h1]; ring
    | @succ m ih =>
      have hsplit : Finset.Icc (-(l : ℤ)) (-(l : ℤ) + ((m + 1 : ℕ) : ℤ)) =
          insert (-(l : ℤ) + ((m + 1 : ℕ) : ℤ))
            (Finset.Icc (-(l : ℤ)) (-(l : ℤ) + (m : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (-(l : ℤ) + ((m + 1 : ℕ) : ℤ)) ∉
          Finset.Icc (-(l : ℤ)) (-(l : ℤ) + (m : ℤ)) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnot, neg_add, ih (by omega)]
      have hsub1 : (-(l : ℤ) + ((m + 1 : ℕ) : ℤ)) - 1 = -(l : ℤ) + (m : ℤ) := by omega
      have ha1 : α₀ (-(l : ℤ) + (m : ℤ)) = α (-(l : ℤ) + (m : ℤ)) := by
        dsimp only [α₀]; split_ifs with h <;> [rfl; omega]
      have ha2 : α₀ (-(l : ℤ) + ((m + 1 : ℕ) : ℤ)) = α (-(l : ℤ) + ((m + 1 : ℕ) : ℤ)) := by
        dsimp only [α₀]; split_ifs with h <;> [rfl; omega]
      dsimp only [Δα]; rw [hsub1, ha1, ha2]; ring
  refine ⟨fun {ν} hν1 hν2 ↦ ?_, hβ⟩
  rw [hvCellWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hν1, hν2⟩ h)]
  have hcongr : ∑ k ∈ Finset.Icc (-(l : ℤ)) ν, hvCellDiffWeight l r l' r' k =
      ∑ k ∈ Finset.Icc (-(l : ℤ)) ν, Δα k :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      exact (hΔα k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩)).symm
  rw [hcongr]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ν = -(l : ℤ) + (m : ℤ) := ⟨(ν + l).toNat, by omega⟩
  subst hm
  exact (htel_step m (by omega)).symm

end OptimalDDO

/-! ### 4. Concrete Stencil Benchmarks `(4, 3)`, `(5, 2)`, `(7, 0)`, and `(3, 0)` -/

section Benchmarks

private theorem cos_lt_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) :
    Real.cos θ < 1 := by
  refine lt_of_le_of_ne (Real.cos_le_one θ) fun h1 ↦ ?_
  rw [Real.cos_eq_one_iff] at h1; obtain ⟨k, hk⟩ := h1
  have hk_real : θ = (k : ℝ) * (2 * Real.pi) := hk.symm
  rcases le_or_gt k 0 with hk0 | hk1
  · have : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
    have : θ ≤ 0 := by rw [hk_real]; exact mul_nonpos_of_nonpos_of_nonneg this (by positivity)
    linarith [hθ.1]
  · have : (1 : ℝ) ≤ (k : ℝ) := Int.cast_one_le_of_pos hk1
    have : 2 * Real.pi ≤ θ := by rw [hk_real]; nlinarith [Real.pi_pos]
    linarith [hθ.2]

private theorem ofReal_re_eq (z : ℂ) : ((z.re : ℝ) : ℂ) = (z + starRingEnd ℂ z) / 2 := by
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]

private theorem ofReal_frankExpr (l r l' r' : ℕ) (θ : ℝ) :
    (frankExpr l r l' r' θ : ℂ) =
      (1 / 4 : ℂ) *
        ((hvSymbolH l r l' r' θ + starRingEnd ℂ (hvSymbolH l r l' r' θ)) *
         (starRingEnd ℂ (hvSymbolH l r l' r' θ) * hvSymbolF l r l' r' θ +
          hvSymbolH l r l' r' θ * starRingEnd ℂ (hvSymbolF l r l' r' θ)) -
         (hvSymbolF l r l' r' θ - starRingEnd ℂ (hvSymbolF l r l' r' θ)) ^ 2) := by
  have h14_re : (1 / 4 : ℂ).re = 1 / 4 := by norm_num
  have h14_im : (1 / 4 : ℂ).im = 0 := by norm_num
  apply Complex.ext
  · simp only [frankExpr, Complex.ofReal_re, Complex.mul_re, Complex.mul_im, h14_re, h14_im,
      zero_mul, sub_zero, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, sq]
    ring
  · simp only [Complex.ofReal_im, Complex.mul_im, Complex.mul_re, h14_re, h14_im, zero_mul,
      Complex.sub_im, Complex.sub_re, Complex.add_im, Complex.add_re,
      Complex.conj_re, Complex.conj_im, sq]
    ring

private theorem conj_cexp_I (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) =
      (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ := by
  rw [← Complex.exp_conj, ← Complex.exp_neg]; congr 1; simp [mul_comm]

private theorem cos_ofReal_eq_cexp (θ : ℝ) :
    Complex.cos (θ : ℂ) =
      (Complex.exp (Complex.I * (θ : ℂ)) + (Complex.exp (Complex.I * (θ : ℂ)))⁻¹) / 2 := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I := by rw [mul_comm, Complex.exp_mul_I]
  have h2 : (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  rw [h2, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, h1]; ring

private theorem finset_Icc_eq_range (a b : ℕ) :
    Finset.Icc (-(a : ℤ)) (b : ℤ) =
      Finset.image (fun n : ℕ ↦ (n : ℤ) - (a : ℤ)) (Finset.range (a + b + 1)) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
  · rintro ⟨h1, h2⟩; exact ⟨(k + a).toNat, by omega, by omega⟩
  · rintro ⟨n, hn, rfl⟩; omega

private theorem finset_Ico_eq_range (a b : ℕ) :
    Finset.Ico (-(a : ℤ)) (b : ℤ) =
      Finset.image (fun n : ℕ ↦ (n : ℤ) - (a : ℤ)) (Finset.range (a + b)) := by
  ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]; constructor
  · rintro ⟨h1, h2⟩; exact ⟨(k + a).toNat, by omega, by omega⟩
  · rintro ⟨n, hn, rfl⟩; omega

private theorem sum_Icc_int_eq_range {R : Type*} [AddCommMonoid R] (a b : ℕ) (f : ℤ → R) :
    ∑ k ∈ Finset.Icc (-(a : ℤ)) (b : ℤ), f k =
      ∑ n ∈ Finset.range (a + b + 1), f ((n : ℤ) - (a : ℤ)) := by
  rw [finset_Icc_eq_range, Finset.sum_image]
  exact fun x _ y _ hxy ↦ Int.ofNat.inj (sub_left_inj.mp hxy)

private theorem sum_Ico_int_eq_range {R : Type*} [AddCommMonoid R] (a b : ℕ) (f : ℤ → R) :
    ∑ k ∈ Finset.Ico (-(a : ℤ)) (b : ℤ), f k =
      ∑ n ∈ Finset.range (a + b), f ((n : ℤ) - (a : ℤ)) := by
  rw [finset_Ico_eq_range, Finset.sum_image]
  exact fun x _ y _ hxy ↦ Int.ofNat.inj (sub_left_inj.mp hxy)

private theorem hvCellWeight_eq_sum_range (l r l' r' a : ℕ) (har : a < l + r) :
    hvCellWeight l r l' r' ((a : ℤ) - (l : ℤ)) =
      -∑ n ∈ Finset.range (a + 1), hvCellDiffWeight l r l' r' ((n : ℤ) - (l : ℤ)) := by
  rw [hvCellWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h)]
  congr 1
  have hIcc : Finset.Icc (-(l : ℤ)) ((a : ℤ) - (l : ℤ)) =
      Finset.image (fun n : ℕ ↦ (n : ℤ) - (l : ℤ)) (Finset.range (a + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨(x + l).toNat, by omega, by omega⟩
    · rintro ⟨n, hn, rfl⟩; omega
  rw [hIcc, Finset.sum_image]
  exact fun x _ y _ hxy ↦ Int.ofNat.inj (sub_left_inj.mp hxy)

private theorem hvCellWeight_eval4 (l r l' r' : ℕ) (hlr : l + r = 4) {c0 c1 c2 c3 : ℝ}
    (h0 : hvCellDiffWeight l r l' r' ((0 : ℕ) - (l : ℤ)) = c0)
    (h1 : hvCellDiffWeight l r l' r' ((1 : ℕ) - (l : ℤ)) = c1)
    (h2 : hvCellDiffWeight l r l' r' ((2 : ℕ) - (l : ℤ)) = c2)
    (h3 : hvCellDiffWeight l r l' r' ((3 : ℕ) - (l : ℤ)) = c3) :
    hvCellWeight l r l' r' ((0 : ℕ) - (l : ℤ)) = -c0 ∧
    hvCellWeight l r l' r' ((1 : ℕ) - (l : ℤ)) = -(c0 + c1) ∧
    hvCellWeight l r l' r' ((2 : ℕ) - (l : ℤ)) = -(c0 + c1 + c2) ∧
    hvCellWeight l r l' r' ((3 : ℕ) - (l : ℤ)) = -(c0 + c1 + c2 + c3) := by
  have w0 := hvCellWeight_eq_sum_range l r l' r' 0 (by omega)
  have w1 := hvCellWeight_eq_sum_range l r l' r' 1 (by omega)
  have w2 := hvCellWeight_eq_sum_range l r l' r' 2 (by omega)
  have w3 := hvCellWeight_eq_sum_range l r l' r' 3 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at w0 w1 w2 w3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp_all

private theorem hvCellWeight_eval2 (l r l' r' : ℕ) (hlr : l + r = 2) {c0 c1 : ℝ}
    (h0 : hvCellDiffWeight l r l' r' ((0 : ℕ) - (l : ℤ)) = c0)
    (h1 : hvCellDiffWeight l r l' r' ((1 : ℕ) - (l : ℤ)) = c1) :
    hvCellWeight l r l' r' ((0 : ℕ) - (l : ℤ)) = -c0 ∧
    hvCellWeight l r l' r' ((1 : ℕ) - (l : ℤ)) = -(c0 + c1) := by
  have w0 := hvCellWeight_eq_sum_range l r l' r' 0 (by omega)
  have w1 := hvCellWeight_eq_sum_range l r l' r' 1 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one] at w0 w1
  refine ⟨?_, ?_⟩ <;> simp_all

private theorem cexp_I_mul_sub (n a : ℕ) (θ : ℝ) :
    Complex.exp (Complex.I * (((n : ℤ) - (a : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
      (Complex.exp (Complex.I * (θ : ℂ)) ^ a)⁻¹ *
        Complex.exp (Complex.I * (θ : ℂ)) ^ n := by
  have harg : Complex.I * (((n : ℤ) - (a : ℤ) : ℤ) : ℂ) * (θ : ℂ) =
      -((a : ℂ) * (Complex.I * (θ : ℂ))) + (n : ℂ) * (Complex.I * (θ : ℂ)) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_nat_mul]

private noncomputable def laurent4 (a : ℕ) (c₀ c₁ c₂ c₃ : ℝ) (w : ℂ) : ℂ :=
  (w ^ a)⁻¹ * ((c₀ : ℂ) + (c₁ : ℂ) * w + (c₂ : ℂ) * w ^ 2 + (c₃ : ℂ) * w ^ 3)

private theorem hvSymbolH_eq_laurent4 {l r l' r' : ℕ} (hl' : l' + r' = 3)
    {c₀ c₁ c₂ c₃ : ℝ}
    (h0 : hvNodeWeight l r l' r' ((0 : ℕ) - (l' : ℤ)) = c₀)
    (h1 : hvNodeWeight l r l' r' ((1 : ℕ) - (l' : ℤ)) = c₁)
    (h2 : hvNodeWeight l r l' r' ((2 : ℕ) - (l' : ℤ)) = c₂)
    (h3 : hvNodeWeight l r l' r' ((3 : ℕ) - (l' : ℤ)) = c₃) (θ : ℝ) :
    hvSymbolH l r l' r' θ =
      laurent4 l' c₀ c₁ c₂ c₃ (Complex.exp (Complex.I * (θ : ℂ))) := by
  rw [hvSymbolH_def, sum_Icc_int_eq_range, show l' + r' + 1 = 4 by omega]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, cexp_I_mul_sub]
  simp only [laurent4, pow_zero, pow_one]; ring

private theorem laurent4_re_eq (a : ℕ) (c₀ c₁ c₂ c₃ θ : ℝ) {rhs : ℝ}
    (h : ∀ w : ℂ, w ≠ 0 → (w + w⁻¹) / 2 = Complex.cos (θ : ℂ) →
      (laurent4 a c₀ c₁ c₂ c₃ w + laurent4 a c₀ c₁ c₂ c₃ w⁻¹) / 2 = (rhs : ℂ)) :
    (laurent4 a c₀ c₁ c₂ c₃ (Complex.exp (Complex.I * (θ : ℂ)))).re = rhs := by
  set w : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hw_conj : starRingEnd ℂ w = w⁻¹ := conj_cexp_I θ
  have hcos : (w + w⁻¹) / 2 = Complex.cos (θ : ℂ) := (cos_ofReal_eq_cexp θ).symm
  have hre : ((laurent4 a c₀ c₁ c₂ c₃ w).re : ℂ) = (rhs : ℂ) := by
    rw [ofReal_re_eq, ← h w hw_ne hcos]; congr 2
    simp only [laurent4, map_add, map_mul, map_inv₀, map_pow, Complex.conj_ofReal, hw_conj]
  exact Complex.ofReal_injective hre

private theorem hvSymbolG_eq_laurent4 {l r l' r' : ℕ} (hlr : l + r = 4)
    {c₀ c₁ c₂ c₃ : ℝ}
    (h0 : hvCellWeight l r l' r' ((0 : ℕ) - (l : ℤ)) = c₀)
    (h1 : hvCellWeight l r l' r' ((1 : ℕ) - (l : ℤ)) = c₁)
    (h2 : hvCellWeight l r l' r' ((2 : ℕ) - (l : ℤ)) = c₂)
    (h3 : hvCellWeight l r l' r' ((3 : ℕ) - (l : ℤ)) = c₃) (θ : ℝ) :
    hvSymbolG l r l' r' θ =
      laurent4 l c₀ c₁ c₂ c₃ (Complex.exp (Complex.I * (θ : ℂ))) := by
  rw [hvSymbolG_def, sum_Ico_int_eq_range, hlr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, cexp_I_mul_sub]
  simp only [laurent4, pow_zero, pow_one]; ring

private theorem hvWeights_43 :
    (hvNodeWeight 2 2 2 1 ((0 : ℕ) - (2 : ℤ)) = 1 / 18 ∧
     hvNodeWeight 2 2 2 1 ((1 : ℕ) - (2 : ℤ)) = 4 / 3 ∧
     hvNodeWeight 2 2 2 1 ((2 : ℕ) - (2 : ℤ)) = 1 ∧
     hvNodeWeight 2 2 2 1 ((3 : ℕ) - (2 : ℤ)) = -4 / 9) ∧
    (hvCellWeight 2 2 2 1 ((0 : ℕ) - (2 : ℤ)) = -53 / 216 ∧
     hvCellWeight 2 2 2 1 ((1 : ℕ) - (2 : ℤ)) = -725 / 216 ∧
     hvCellWeight 2 2 2 1 ((2 : ℕ) - (2 : ℤ)) = 355 / 216 ∧
     hvCellWeight 2 2 2 1 ((3 : ℕ) - (2 : ℤ)) = 3 / 216) := by
  have hnw : hvNodeWeight 2 2 2 1 ((0 : ℕ) - (2 : ℤ)) = 1 / 18 ∧
      hvNodeWeight 2 2 2 1 ((1 : ℕ) - (2 : ℤ)) = 4 / 3 ∧
      hvNodeWeight 2 2 2 1 ((2 : ℕ) - (2 : ℤ)) = 1 ∧
      hvNodeWeight 2 2 2 1 ((3 : ℕ) - (2 : ℤ)) = -4 / 9 := by
    norm_num [hvNodeWeight_def, stencilBinomRatio_def, stencilHarmonicDiff_def, harmonic_succ]
  have hd : hvCellDiffWeight 2 2 2 1 (-2) = 53 / 216 ∧
      hvCellDiffWeight 2 2 2 1 (-1) = 28 / 9 ∧
      hvCellDiffWeight 2 2 2 1 1 = 44 / 27 ∧
      hvCellDiffWeight 2 2 2 1 2 = 1 / 72 := by
    norm_num [hvCellDiffWeight_def, hvCellDiffNonzero_def, stencilBinomRatio_def,
      stencilHarmonicDiff_def, harmonic_succ]
  have hd0 : hvCellDiffWeight 2 2 2 1 0 = -5 := by
    have hsum := sum_hvCellDiffWeight_eq_zero 2 2 2 1
    rw [sum_Icc_int_eq_range 2 2] at hsum
    simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat] at hsum
    norm_num at hsum; linarith [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hvCellWeight_eval4 2 2 2 1 rfl hd.1 hd.2.1 hd0 hd.2.2.1
  exact ⟨hnw, hc0.trans (by norm_num), hc1.trans (by norm_num), hc2.trans (by norm_num),
    hc3.trans (by norm_num)⟩

/-- Exact symbol formula and Fourier stability witness for the eighth-order `(4, 3)` scheme
(`stencilFromPair 4 3 = (2, 2, 2, 1)`). -/
theorem hvSymbolH_43_re (θ : ℝ) :
    (hvSymbolH 2 2 2 1 θ).re =
      (1 / 9 : ℝ) * (Real.cos θ + 1) * (Real.cos θ + 7) + 1 / 6 := by
  obtain ⟨hw, _⟩ := hvWeights_43
  rw [hvSymbolH_eq_laurent4 rfl hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 θ]
  refine laurent4_re_eq 2 (1 / 18) (4 / 3) 1 (-4 / 9) θ fun w hw_ne hcos ↦ ?_
  push_cast; rw [← hcos]; simp only [laurent4]; push_cast; field_simp [hw_ne]; ring

theorem hvFrank_43_eq (θ : ℝ) :
    frankExpr 2 2 2 1 θ =
      -(1 / 1458 : ℝ) * (1 - Real.cos θ) ^ 5 * (13 + Real.cos θ) := by
  obtain ⟨hnw, hcw⟩ := hvWeights_43
  apply Complex.ofReal_injective
  rw [ofReal_frankExpr, hvSymbolF_def,
    hvSymbolH_eq_laurent4 rfl hnw.1 hnw.2.1 hnw.2.2.1 hnw.2.2.2 θ,
    hvSymbolG_eq_laurent4 rfl hcw.1 hcw.2.1 hcw.2.2.1 hcw.2.2.2 θ]
  set w : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hw_conj : starRingEnd ℂ w = w⁻¹ := conj_cexp_I θ
  simp only [laurent4, map_add, map_sub, map_mul, map_inv₀, map_pow, map_one, Complex.conj_ofReal]
  rw [hw_conj]; push_cast; rw [cos_ofReal_eq_cexp θ]; field_simp [hw_ne]; ring

theorem hvStable_43 : IsHvStable 2 2 2 1 := by
  rw [isHvStable_iff_frank]
  intro θ hθ
  have hcos_lt : Real.cos θ < 1 := cos_lt_one_of_mem_Ioo hθ
  have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  refine ⟨by rw [hvSymbolH_43_re]; nlinarith, ?_⟩
  rw [← frankExpr_def, hvFrank_43_eq]
  have h1 : (0 : ℝ) < 1 - Real.cos θ := sub_pos.mpr hcos_lt
  have h2 : (0 : ℝ) < 13 + Real.cos θ := by linarith
  have h3 : (0 : ℝ) < (1 / 1458 : ℝ) := by norm_num
  have hprod : (0 : ℝ) < (1 / 1458 : ℝ) * (1 - Real.cos θ) ^ 5 * (13 + Real.cos θ) :=
    mul_pos (mul_pos h3 (pow_pos h1 5)) h2
  linarith

private theorem hvWeights_52 :
    (hvNodeWeight 3 1 2 1 ((0 : ℕ) - (2 : ℤ)) = 1 / 3 ∧
     hvNodeWeight 3 1 2 1 ((1 : ℕ) - (2 : ℤ)) = 3 ∧
     hvNodeWeight 3 1 2 1 ((2 : ℕ) - (2 : ℤ)) = 8 / 3 ∧
     hvNodeWeight 3 1 2 1 ((3 : ℕ) - (2 : ℤ)) = -1 / 6) ∧
    (hvCellWeight 3 1 2 1 ((0 : ℕ) - (3 : ℤ)) = -1 / 72 ∧
     hvCellWeight 3 1 2 1 ((1 : ℕ) - (3 : ℤ)) = -77 / 72 ∧
     hvCellWeight 3 1 2 1 ((2 : ℕ) - (3 : ℤ)) = -401 / 72 ∧
     hvCellWeight 3 1 2 1 ((3 : ℕ) - (3 : ℤ)) = 59 / 72) := by
  have hnw : hvNodeWeight 3 1 2 1 ((0 : ℕ) - (2 : ℤ)) = 1 / 3 ∧
      hvNodeWeight 3 1 2 1 ((1 : ℕ) - (2 : ℤ)) = 3 ∧
      hvNodeWeight 3 1 2 1 ((2 : ℕ) - (2 : ℤ)) = 8 / 3 ∧
      hvNodeWeight 3 1 2 1 ((3 : ℕ) - (2 : ℤ)) = -1 / 6 := by
    norm_num [hvNodeWeight_def, stencilBinomRatio_def, stencilHarmonicDiff_def, harmonic_succ]
  have hd : hvCellDiffWeight 3 1 2 1 (-3) = 1 / 72 ∧
      hvCellDiffWeight 3 1 2 1 (-2) = 19 / 18 ∧
      hvCellDiffWeight 3 1 2 1 (-1) = 9 / 2 ∧
      hvCellDiffWeight 3 1 2 1 1 = 59 / 72 := by
    norm_num [hvCellDiffWeight_def, hvCellDiffNonzero_def, stencilBinomRatio_def,
      stencilHarmonicDiff_def, harmonic_succ]
  have hd0 : hvCellDiffWeight 3 1 2 1 0 = -115 / 18 := by
    have hsum := sum_hvCellDiffWeight_eq_zero 3 1 2 1
    rw [sum_Icc_int_eq_range 3 1] at hsum
    simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat] at hsum
    norm_num at hsum; linarith [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hvCellWeight_eval4 3 1 2 1 rfl hd.1 hd.2.1 hd.2.2.1 hd0
  exact ⟨hnw, hc0.trans (by norm_num), hc1.trans (by norm_num), hc2.trans (by norm_num),
    hc3.trans (by norm_num)⟩

/-- Exact symbol formula and instability witness for the eighth-order `(5, 2)` scheme
(`stencilFromPair 5 2 = (3, 1, 2, 1)`): `Re H(θ) > 0` for all `θ`, yet unstable at `θ = π / 3`. -/
theorem hvSymbolH_52_re_pos (θ : ℝ) :
    (hvSymbolH 3 1 2 1 θ).re =
      (2 / 3 : ℝ) * (Real.cos θ + 1) * (Real.cos θ + 13 / 4) + 1 / 6 ∧
    0 < (hvSymbolH 3 1 2 1 θ).re := by
  obtain ⟨hw, _⟩ := hvWeights_52
  have hre : (hvSymbolH 3 1 2 1 θ).re =
      (2 / 3 : ℝ) * (Real.cos θ + 1) * (Real.cos θ + 13 / 4) + 1 / 6 := by
    rw [hvSymbolH_eq_laurent4 rfl hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 θ]
    refine laurent4_re_eq 2 (1 / 3) 3 (8 / 3) (-1 / 6) θ fun w hw_ne hcos ↦ ?_
    push_cast; rw [← hcos]; simp only [laurent4]; push_cast; field_simp [hw_ne]; ring
  have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  exact ⟨hre, by rw [hre]; nlinarith⟩

theorem hvFrank_52_eq (θ : ℝ) :
    frankExpr 3 1 2 1 θ =
      (1 / 324 : ℝ) * (1 - Real.cos θ) ^ 5 * (2 + 5 * Real.cos θ) := by
  obtain ⟨hnw, hcw⟩ := hvWeights_52
  apply Complex.ofReal_injective
  rw [ofReal_frankExpr, hvSymbolF_def,
    hvSymbolH_eq_laurent4 rfl hnw.1 hnw.2.1 hnw.2.2.1 hnw.2.2.2 θ,
    hvSymbolG_eq_laurent4 rfl hcw.1 hcw.2.1 hcw.2.2.1 hcw.2.2.2 θ]
  set w : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hw_conj : starRingEnd ℂ w = w⁻¹ := conj_cexp_I θ
  simp only [laurent4, map_add, map_sub, map_mul, map_inv₀, map_pow, map_one, Complex.conj_ofReal]
  rw [hw_conj]; push_cast; rw [cos_ofReal_eq_cexp θ]; field_simp [hw_ne]; ring

theorem hvUnstable_52 : ¬ IsHvStable 3 1 2 1 := by
  rw [isHvStable_iff_frank]
  intro h
  have hmem : Real.pi / 3 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
    ⟨div_pos Real.pi_pos (by norm_num), by linarith [Real.pi_pos]⟩
  have hneg := (h (Real.pi / 3) hmem).2
  rw [← frankExpr_def, hvFrank_52_eq, Real.cos_pi_div_three] at hneg
  norm_num at hneg

/-- Exact symbol formula and instability witness for the eighth-order `(7, 0)` scheme
(`stencilFromPair 7 0 = (4, 0, 3, 0)`): `Re H(π / 2) = -61 / 6 < 0`.
(With the exact nodal weight `β_{-3} = 8 / 3 = 16 / 6`, `Re H(θ) = (32 / 3) cos^3 θ +
36 cos^2 θ + 16 cos θ - 61 / 6`; see `hv70_printed_weight_inconsistent`.) -/
theorem hvSymbolH_70_re (θ : ℝ) :
    (hvSymbolH 4 0 3 0 θ).re =
      (32 / 3 : ℝ) * Real.cos θ ^ 3 + 36 * Real.cos θ ^ 2 + 16 * Real.cos θ - 61 / 6 := by
  have hw : hvNodeWeight 4 0 3 0 ((0 : ℕ) - (3 : ℤ)) = 8 / 3 ∧
      hvNodeWeight 4 0 3 0 ((1 : ℕ) - (3 : ℤ)) = 18 ∧
      hvNodeWeight 4 0 3 0 ((2 : ℕ) - (3 : ℤ)) = 24 ∧
      hvNodeWeight 4 0 3 0 ((3 : ℕ) - (3 : ℤ)) = 47 / 6 := by
    norm_num [hvNodeWeight_def, stencilBinomRatio_def, stencilHarmonicDiff_def, harmonic_succ]
  rw [hvSymbolH_eq_laurent4 rfl hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 θ]
  refine laurent4_re_eq 3 (8 / 3) 18 24 (47 / 6) θ fun w hw_ne hcos ↦ ?_
  push_cast; rw [← hcos]; simp only [laurent4]; push_cast; field_simp [hw_ne]; ring

theorem hvUnstable_70 : ¬ IsHvStable 4 0 3 0 := by
  refine not_isHvStable_of_re_H_neg_at 4 0 3 0
    ⟨div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 2), by linarith [Real.pi_pos]⟩ ?_
  rw [hvSymbolH_70_re, Real.cos_pi_div_two]; norm_num

/-- Counterexample showing that replacing `β_{-3} = 8 / 3 = 16 / 6` by `4 / 3 = 8 / 6` as printed
in Eq. (2.12) (`section_prelim.tex`, line 151) fails consistency `G(0) + H(0) = 0`
and polynomial exactness on `u(x) = x`. -/
theorem hv70_printed_weight_inconsistent :
    (∑ ν ∈ Finset.Ico (-(4 : ℤ)) 0, hvCellWeight 4 0 3 0 ν) +
      ((4 / 3 : ℝ) + 18 + 24 + 47 / 6) ≠ 0 := by
  have hd : hvCellDiffWeight 4 0 3 0 (-4) = 1 / 8 ∧
      hvCellDiffWeight 4 0 3 0 (-3) = 8 ∧
      hvCellDiffWeight 4 0 3 0 (-2) = 18 ∧
      hvCellDiffWeight 4 0 3 0 (-1) = -8 := by
    norm_num [hvCellDiffWeight_def, hvCellDiffNonzero_def, stencilBinomRatio_def,
      stencilHarmonicDiff_def, harmonic_succ]
  obtain ⟨c0, c1, c2, c3⟩ := hvCellWeight_eval4 4 0 3 0 rfl hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
  have hIco : Finset.Ico (-4 : ℤ) 0 = {-4, -3, -2, -1} := by decide
  rw [show (-(4 : ℤ)) = -4 by rfl, hIco, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have e0 : hvCellWeight 4 0 3 0 (-4) = -1 / 8 := c0.trans (by norm_num)
  have e1 : hvCellWeight 4 0 3 0 (-3) = -65 / 8 := c1.trans (by norm_num)
  have e2 : hvCellWeight 4 0 3 0 (-2) = -209 / 8 := c2.trans (by norm_num)
  have e3 : hvCellWeight 4 0 3 0 (-1) = -145 / 8 := c3.trans (by norm_num)
  rw [e0, e1, e2, e3]; norm_num

private noncomputable def laurent2 (a : ℕ) (c₀ c₁ : ℝ) (w : ℂ) : ℂ :=
  (w ^ a)⁻¹ * ((c₀ : ℂ) + (c₁ : ℂ) * w)

private theorem hvSymbolH_eq_laurent2 {l r l' r' : ℕ} (hl' : l' + r' = 1)
    {c₀ c₁ : ℝ}
    (h0 : hvNodeWeight l r l' r' ((0 : ℕ) - (l' : ℤ)) = c₀)
    (h1 : hvNodeWeight l r l' r' ((1 : ℕ) - (l' : ℤ)) = c₁) (θ : ℝ) :
    hvSymbolH l r l' r' θ =
      laurent2 l' c₀ c₁ (Complex.exp (Complex.I * (θ : ℂ))) := by
  rw [hvSymbolH_def, sum_Icc_int_eq_range, show l' + r' + 1 = 2 by omega]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, cexp_I_mul_sub]
  simp only [laurent2, pow_zero, pow_one]; ring

private theorem hvSymbolG_eq_laurent2 {l r l' r' : ℕ} (hlr : l + r = 2)
    {c₀ c₁ : ℝ}
    (h0 : hvCellWeight l r l' r' ((0 : ℕ) - (l : ℤ)) = c₀)
    (h1 : hvCellWeight l r l' r' ((1 : ℕ) - (l : ℤ)) = c₁) (θ : ℝ) :
    hvSymbolG l r l' r' θ =
      laurent2 l c₀ c₁ (Complex.exp (Complex.I * (θ : ℂ))) := by
  rw [hvSymbolG_def, sum_Ico_int_eq_range, hlr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, cexp_I_mul_sub]
  simp only [laurent2, pow_zero, pow_one]; ring

private theorem hvCellDiffWeights_30 :
    hvCellDiffWeight 2 0 1 0 (-2) = 1 / 2 ∧
    hvCellDiffWeight 2 0 1 0 (-1) = 8 ∧
    hvCellDiffWeight 2 0 1 0 0 = -17 / 2 := by
  have h2 : hvCellDiffWeight 2 0 1 0 (-2) = 1 / 2 := by
    rw [hvCellDiffWeight_def, hvCellDiffNonzero_def]
    norm_num [stencilBinomRatio_def, stencilHarmonicDiff_def, harmonic_succ]
  have h1 : hvCellDiffWeight 2 0 1 0 (-1) = 8 := by
    rw [hvCellDiffWeight_def, hvCellDiffNonzero_def]
    norm_num [stencilBinomRatio_def, stencilHarmonicDiff_def, harmonic_succ]
  have h0 : hvCellDiffWeight 2 0 1 0 0 = -17 / 2 := by
    have hsum := sum_hvCellDiffWeight_eq_zero 2 0 1 0
    rw [sum_Icc_int_eq_range 2 0] at hsum
    simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat] at hsum
    norm_num at hsum; linarith [h2, h1]
  exact ⟨h2, h1, h0⟩

private theorem hvWeights_30 :
    (hvNodeWeight 2 0 1 0 ((0 : ℕ) - (1 : ℤ)) = 4 ∧
     hvNodeWeight 2 0 1 0 ((1 : ℕ) - (1 : ℤ)) = 5) ∧
    (hvCellWeight 2 0 1 0 ((0 : ℕ) - (2 : ℤ)) = -1 / 2 ∧
     hvCellWeight 2 0 1 0 ((1 : ℕ) - (2 : ℤ)) = -17 / 2) := by
  have hnw : hvNodeWeight 2 0 1 0 ((0 : ℕ) - (1 : ℤ)) = 4 ∧
      hvNodeWeight 2 0 1 0 ((1 : ℕ) - (1 : ℤ)) = 5 := by
    norm_num [hvNodeWeight_def, stencilBinomRatio_def, stencilHarmonicDiff_def, harmonic_succ]
  obtain ⟨hd2, hd1, _⟩ := hvCellDiffWeights_30
  obtain ⟨hc0, hc1⟩ := hvCellWeight_eval2 2 0 1 0 rfl hd2 hd1
  exact ⟨hnw, hc0.trans (by norm_num), hc1.trans (by norm_num)⟩

/-- Exact symbol formulas and stability witness for the exceptional third-order `(3, 0)` scheme
(`stencilFromPair 3 0 = (2, 0, 1, 0)`). -/
theorem hvSymbolH_30_re (θ : ℝ) :
    (hvSymbolH 2 0 1 0 θ).re = 5 + 4 * Real.cos θ := by
  obtain ⟨hw, _⟩ := hvWeights_30
  apply Complex.ofReal_injective
  rw [ofReal_re_eq, hvSymbolH_eq_laurent2 rfl hw.1 hw.2 θ]
  set w : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hw_conj : starRingEnd ℂ w = w⁻¹ := conj_cexp_I θ
  simp only [laurent2, map_add, map_mul, map_inv₀, map_pow, Complex.conj_ofReal]
  rw [hw_conj]; push_cast; rw [cos_ofReal_eq_cexp θ]; field_simp [hw_ne]; ring

theorem hvFrank_30_eq (θ : ℝ) :
    frankExpr 2 0 1 0 θ = -(1 - Real.cos θ) ^ 4 := by
  obtain ⟨hnw, hcw⟩ := hvWeights_30
  apply Complex.ofReal_injective
  rw [ofReal_frankExpr, hvSymbolF_def,
    hvSymbolH_eq_laurent2 rfl hnw.1 hnw.2 θ,
    hvSymbolG_eq_laurent2 rfl hcw.1 hcw.2 θ]
  set w : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hw_conj : starRingEnd ℂ w = w⁻¹ := conj_cexp_I θ
  simp only [laurent2, map_add, map_sub, map_mul, map_inv₀, map_pow, map_one, Complex.conj_ofReal]
  rw [hw_conj]; push_cast; rw [cos_ofReal_eq_cexp θ]; field_simp [hw_ne]; ring

theorem hvStable_30 : IsHvStable 2 0 1 0 := by
  rw [isHvStable_iff_frank]
  intro θ hθ
  have hcos_lt : Real.cos θ < 1 := cos_lt_one_of_mem_Ioo hθ
  have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  refine ⟨by rw [hvSymbolH_30_re]; linarith, ?_⟩
  rw [← frankExpr_def, hvFrank_30_eq]
  exact neg_neg_of_pos (pow_pos (by linarith) 4)

end Benchmarks

/-! ### 5. Stability Barrier Conjecture -/

section StabilityBarrierConjecture

/-- **Conjecture 2.4**: A continuous semi-discretized hybrid-variable scheme on
stencil `(L, R)` is stable if and only if `0 ≤ R < L < R + 3` or `(L, R) = (3, 0)`. -/
def HvStabilityBarrierConjecture : Prop :=
  ∀ L R : ℕ,
    IsHvStable (L - L / 2) (R - R / 2) (L / 2) (R / 2) ↔
      (R < L ∧ L < R + 3) ∨ (L = 3 ∧ R = 0)

@[simp, grind =]
theorem hvStabilityBarrierConjecture_def :
    HvStabilityBarrierConjecture ↔
      ∀ L R : ℕ,
        IsHvStable (L - L / 2) (R - R / 2) (L / 2) (R / 2) ↔
          (R < L ∧ L < R + 3) ∨ (L = 3 ∧ R = 0) := Iff.rfl

end StabilityBarrierConjecture

end Papers.arxiv_2505_05792
