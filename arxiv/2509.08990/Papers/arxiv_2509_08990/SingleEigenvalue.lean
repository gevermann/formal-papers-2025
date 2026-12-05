module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shalmali Bandyopadhyay, Thomas Lewis, Dustin Nichols, "Numerical Approximation and Bifurcation
Results for an Elliptic Problem with Superlinear Subcritical Nonlinearity on the Boundary",
arXiv:2509.08990, https://arxiv.org/abs/2509.08990v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Principal Eigenvalue for the 1D Single-Equation Boundary Value Problem

This module formalizes the principal eigenvalue and eigenfunction analysis for the linearized
one-dimensional single-equation boundary value problem on `(0, 1)`:
`-\phi'' + \phi = 0` on `(0, 1)`, `-\phi'(0) - \lambda f'(0) \phi(0) = 0`, and
`\phi'(1) - \lambda f'(0) \phi(1) = 0`.

## Main declarations

- `IsSingleEigenpair`, `IsNontrivialSingleEigenpair`: linearized 1D boundary value problem and
  nontrivial eigenpair predicate.
- `eq_cosh_sinh_of_second_deriv_eq`: general solution characterization
  `\phi(x) = A \cosh x + B \sinh x` on `[0, 1]`.
- `steklovEig1D`, `steklovEig1D_pos`, `steklovEig1D_eq_tanh_half`: first 1D Steklov eigenvalue
  `\mu_1 = (\cosh 1 - 1) / \sinh 1 = \tanh(1 / 2)`.
- `singlePrincipalEig`, `singlePrincipalEig_eq`, `singlePrincipalEig_pos`: principal eigenvalue
  `\lambda_1 = \mu_1 / f'(0)`.
- `exists_isNontrivialSingleEigenpair_iff_quad`, `single_quad_eq_zero_iff`,
  `isLeast_singlePrincipalEig`: characteristic quadratic equation and characterization of
  `\lambda_1` as the smallest positive eigenvalue when `f'(0) > 0`.
- `singleEigenfun`, `isNontrivialSingleEigenpair_singleEigenfun`,
  `singleEigenfun_pos_iff_coth_gt`, `singleEigenfun_pos_on_Icc`, `singleEigenfun_zero`,
  `singleEigenfun_one`, `singleEigenfun_symm`, `singleEigenfun_le_one_on_Icc`: normalized
  principal eigenfunction `\phi_1`, its positivity via `\coth` monotonicity, symmetry, and unit
  supremum norm on `[0, 1]`.
- `singlePrincipalEig_two_pos`, `singlePrincipalEig_one_tenth_eq`,
  `not_exists_isNontrivialSingleEigenpair_zero`: benchmark specializations for `f(s) = s^2`,
  `f(s) = 2s + s^2`, and `f(s) = 0.1s - 0.1s^2 + s^3`.

## Source correspondence

- Section 3.1 (lines 540–637 of `3-main-arXiv.tex`), equations `\eqref{solve_for_lambda1}`,
  `\eqref{lambda1_single}`, and `\eqref{single_eigenfunction}`, plus Section 3.3 benchmark
  specializations (`f'(0) = 0`, `f'(0) = 2`, `f'(0) = 1 / 10`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_08990

section LinearizedBVP

/-- A function `φ` and scalar `lam` form an eigenpair of the linearized one-dimensional
single-equation boundary value problem `-\phi'' + \phi = 0` on `[0, 1]` with boundary conditions
`-\phi'(0) - \lambda f'(0) \phi(0) = 0` and `\phi'(1) - \lambda f'(0) \phi(1) = 0`. -/
def IsSingleEigenpair (fp0 lam : ℝ) (φ : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (deriv φ x) x ∧ HasDerivAt (deriv φ) (φ x) x) ∧
    -deriv φ 0 - lam * fp0 * φ 0 = 0 ∧
    deriv φ 1 - lam * fp0 * φ 1 = 0

/-- Definitional equality unfolding `IsSingleEigenpair`. -/
theorem isSingleEigenpair_def (fp0 lam : ℝ) (φ : ℝ → ℝ) :
    IsSingleEigenpair fp0 lam φ =
      ((∀ x ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt φ (deriv φ x) x ∧ HasDerivAt (deriv φ) (φ x) x) ∧
        -deriv φ 0 - lam * fp0 * φ 0 = 0 ∧
        deriv φ 1 - lam * fp0 * φ 1 = 0) :=
  rfl

/-- Characterization of `IsSingleEigenpair`. -/
@[simp, grind =]
theorem isSingleEigenpair_iff (fp0 lam : ℝ) (φ : ℝ → ℝ) :
    IsSingleEigenpair fp0 lam φ ↔
      ((∀ x ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt φ (deriv φ x) x ∧ HasDerivAt (deriv φ) (φ x) x) ∧
        -deriv φ 0 - lam * fp0 * φ 0 = 0 ∧
        deriv φ 1 - lam * fp0 * φ 1 = 0) :=
  Iff.rfl

/-- A nontrivial eigenpair `(lam, φ)` of the linearized one-dimensional single-equation boundary
value problem, meaning `IsSingleEigenpair fp0 lam φ` and `φ` does not vanish identically on
`[0, 1]`. -/
def IsNontrivialSingleEigenpair (fp0 lam : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsSingleEigenpair fp0 lam φ ∧ ∃ x ∈ Set.Icc (0 : ℝ) 1, φ x ≠ 0

/-- Definitional equality unfolding `IsNontrivialSingleEigenpair`. -/
theorem isNontrivialSingleEigenpair_def (fp0 lam : ℝ) (φ : ℝ → ℝ) :
    IsNontrivialSingleEigenpair fp0 lam φ =
      (IsSingleEigenpair fp0 lam φ ∧ ∃ x ∈ Set.Icc (0 : ℝ) 1, φ x ≠ 0) :=
  rfl

/-- Characterization of `IsNontrivialSingleEigenpair`. -/
@[simp, grind =]
theorem isNontrivialSingleEigenpair_iff (fp0 lam : ℝ) (φ : ℝ → ℝ) :
    IsNontrivialSingleEigenpair fp0 lam φ ↔
      (IsSingleEigenpair fp0 lam φ ∧ ∃ x ∈ Set.Icc (0 : ℝ) 1, φ x ≠ 0) :=
  Iff.rfl

private lemma eq_eval_zero_of_hasDerivAt_zero_on_Icc {w : ℝ → ℝ}
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt w 0 t)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : w x = w 0 := by
  have hle := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun t ht ↦ (hw t ht).hasDerivWithinAt) (fun _ _ ↦ by simp)
    (Set.left_mem_Icc.mpr zero_le_one) hx
  simpa [sub_eq_zero] using hle

private lemma hasDerivAt_cosh_sinh_comb (A B x : ℝ) :
    HasDerivAt (fun t ↦ A * Real.cosh t + B * Real.sinh t)
      (A * Real.sinh x + B * Real.cosh x) x :=
  ((Real.hasDerivAt_cosh x).const_mul A).add ((Real.hasDerivAt_sinh x).const_mul B)

private lemma hasDerivAt_sinh_cosh_comb (A B x : ℝ) :
    HasDerivAt (fun t ↦ A * Real.sinh t + B * Real.cosh t)
      (A * Real.cosh x + B * Real.sinh x) x :=
  ((Real.hasDerivAt_sinh x).const_mul A).add ((Real.hasDerivAt_cosh x).const_mul B)

private lemma hasDerivAt_second_eq_cosh_sinh_comb (A B : ℝ) :
    let φ : ℝ → ℝ := fun t ↦ A * Real.cosh t + B * Real.sinh t
    (∀ x : ℝ, deriv φ x = A * Real.sinh x + B * Real.cosh x) ∧
    (∀ x : ℝ, HasDerivAt φ (deriv φ x) x ∧ HasDerivAt (deriv φ) (φ x) x) := by
  intro φ
  have hderiv : deriv φ = fun t ↦ A * Real.sinh t + B * Real.cosh t :=
    funext fun t ↦ (hasDerivAt_cosh_sinh_comb A B t).deriv
  refine ⟨fun x ↦ congrFun hderiv x, fun x ↦ ?_⟩
  rw [hderiv]
  exact ⟨hasDerivAt_cosh_sinh_comb A B x, hasDerivAt_sinh_cosh_comb A B x⟩

/-- General solution characterization for `-\phi'' + \phi = 0` on `[0, 1]`: every twice
differentiable solution satisfies `\phi(x) = \phi(0) \cosh x + \phi'(0) \sinh x` and
`\phi'(x) = \phi(0) \sinh x + \phi'(0) \cosh x` for all `x ∈ [0, 1]`. -/
theorem eq_cosh_sinh_of_second_deriv_eq {φ : ℝ → ℝ}
    (hφ : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (deriv φ x) x ∧ HasDerivAt (deriv φ) (φ x) x)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    φ x = φ 0 * Real.cosh x + deriv φ 0 * Real.sinh x ∧
      deriv φ x = φ 0 * Real.sinh x + deriv φ 0 * Real.cosh x := by
  let w₁ : ℝ → ℝ := fun t ↦ Real.exp (-t) * (φ t + deriv φ t)
  let w₂ : ℝ → ℝ := fun t ↦ Real.exp t * (φ t - deriv φ t)
  have hw₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt w₁ 0 t := by
    intro t ht
    have hexp : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).fun_neg.exp
    have hsum : HasDerivAt (fun s ↦ φ s + deriv φ s) (deriv φ t + φ t) t :=
      (hφ t ht).1.add (hφ t ht).2
    convert hexp.mul hsum using 1
    ring
  have hw₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt w₂ 0 t := by
    intro t ht
    have hsub : HasDerivAt (fun s ↦ φ s - deriv φ s) (deriv φ t - φ t) t :=
      (hφ t ht).1.sub (hφ t ht).2
    convert (Real.hasDerivAt_exp t).mul hsub using 1
    ring
  have hconst₁ : w₁ x = w₁ 0 := eq_eval_zero_of_hasDerivAt_zero_on_Icc hw₁ hx
  have hconst₂ : w₂ x = w₂ 0 := eq_eval_zero_of_hasDerivAt_zero_on_Icc hw₂ hx
  have h1 : φ x + deriv φ x = (φ 0 + deriv φ 0) * Real.exp x := by
    have hmul := congrArg (Real.exp x * ·) hconst₁
    simp only [w₁, neg_zero, Real.exp_zero, one_mul] at hmul
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    linarith
  have h2 : φ x - deriv φ x = (φ 0 - deriv φ 0) * Real.exp (-x) := by
    have hmul := congrArg (Real.exp (-x) * ·) hconst₂
    simp only [w₂, Real.exp_zero, one_mul] at hmul
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    linarith
  rw [Real.cosh_eq, Real.sinh_eq]
  constructor <;> linarith

/-- Substituting the left boundary condition `-\phi'(0) - \lambda f'(0) \phi(0) = 0` into the
general solution expresses any eigenfunction and its derivative on `[0, 1]` as multiples of
`\phi(0)`. -/
theorem eq_mul_cosh_sub_sinh_of_isSingleEigenpair {fp0 lam : ℝ} {φ : ℝ → ℝ}
    (hφ : IsSingleEigenpair fp0 lam φ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    φ x = φ 0 * (Real.cosh x - lam * fp0 * Real.sinh x) ∧
      deriv φ x = φ 0 * (Real.sinh x - lam * fp0 * Real.cosh x) := by
  obtain ⟨hval, hder⟩ := eq_cosh_sinh_of_second_deriv_eq hφ.1 hx
  have hbc0 : deriv φ 0 = -lam * fp0 * φ 0 := by linarith [hφ.2.1]
  rw [hbc0] at hval hder
  exact ⟨by linarith, by linarith⟩

/-- Any nontrivial eigenfunction of the linearized 1D problem is nonzero at `x = 0`. -/
theorem isNontrivialSingleEigenpair_eval_zero_ne_zero {fp0 lam : ℝ} {φ : ℝ → ℝ}
    (hφ : IsNontrivialSingleEigenpair fp0 lam φ) : φ 0 ≠ 0 := by
  rcases hφ with ⟨hpair, x, hx, hφx⟩
  intro h0
  have hx0 := (eq_mul_cosh_sub_sinh_of_isSingleEigenpair hpair hx).1
  rw [h0, zero_mul] at hx0
  exact hφx hx0

end LinearizedBVP

section SteklovAndPrincipalEigenvalue

/-- The first one-dimensional Steklov eigenvalue `\mu_1 = (\cosh 1 - 1) / \sinh 1` for
`-\phi'' + \phi = 0` on `(0, 1)`. -/
noncomputable def steklovEig1D : ℝ :=
  (Real.cosh 1 - 1) / Real.sinh 1

/-- Definitional equality unfolding `steklovEig1D`. -/
theorem steklovEig1D_def : steklovEig1D = (Real.cosh 1 - 1) / Real.sinh 1 :=
  rfl

/-- The first one-dimensional Steklov eigenvalue is strictly positive. -/
theorem steklovEig1D_pos : 0 < steklovEig1D := by
  rw [steklovEig1D_def]
  exact div_pos (sub_pos.mpr (Real.one_lt_cosh.mpr one_ne_zero))
    (Real.sinh_pos_iff.mpr zero_lt_one)

/-- Half-angle identity `\mu_1 = (\cosh 1 - 1) / \sinh 1 = \tanh(1 / 2)`. -/
theorem steklovEig1D_eq_tanh_half : steklovEig1D = Real.tanh (1 / 2) := by
  rw [steklovEig1D_def, Real.tanh_eq_sinh_div_cosh]
  have hcosh1 : Real.cosh 1 = Real.cosh (1 / 2) ^ 2 + Real.sinh (1 / 2) ^ 2 := by
    simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using Real.cosh_two_mul (1 / 2 : ℝ)
  have hsinh1 : Real.sinh 1 = 2 * Real.sinh (1 / 2) * Real.cosh (1 / 2) := by
    simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using Real.sinh_two_mul (1 / 2 : ℝ)
  have hcs := Real.cosh_sq_sub_sinh_sq (1 / 2 : ℝ)
  have hsinh_half : Real.sinh (1 / 2) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (by norm_num)).ne'
  have hcosh_half : Real.cosh (1 / 2) ≠ 0 := (Real.cosh_pos (1 / 2)).ne'
  rw [hcosh1, hsinh1]
  have hnum : Real.cosh (1 / 2) ^ 2 + Real.sinh (1 / 2) ^ 2 - 1 = 2 * Real.sinh (1 / 2) ^ 2 := by
    linarith
  rw [hnum]
  field_simp [hsinh_half, hcosh_half]

/-- The principal eigenvalue `\lambda_1 = \mu_1 / f'(0)` of the linearized one-dimensional
single-equation boundary value problem, parameterized by `fp0 = f'(0)`. -/
noncomputable def singlePrincipalEig (fp0 : ℝ) : ℝ :=
  steklovEig1D / fp0

/-- Definitional equality unfolding `singlePrincipalEig`. -/
theorem singlePrincipalEig_def (fp0 : ℝ) : singlePrincipalEig fp0 = steklovEig1D / fp0 :=
  rfl

/-- Explicit closed form `\lambda_1 = (\cosh 1 - 1) / (f'(0) \sinh 1)`. -/
theorem singlePrincipalEig_eq (fp0 : ℝ) :
    singlePrincipalEig fp0 = (Real.cosh 1 - 1) / (fp0 * Real.sinh 1) := by
  rw [singlePrincipalEig_def, steklovEig1D_def, div_div, mul_comm]

/-- When `f'(0) > 0`, the principal eigenvalue `\lambda_1` is strictly positive. -/
theorem singlePrincipalEig_pos {fp0 : ℝ} (hfp : 0 < fp0) : 0 < singlePrincipalEig fp0 :=
  div_pos steklovEig1D_pos hfp

/-- Characteristic quadratic equation for nontrivial eigenpairs: a scalar `lam` admits a
nontrivial eigenfunction if and only if
`f'(0)^2 \sinh(1) \lambda^2 - 2 f'(0) \cosh(1) \lambda + \sinh(1) = 0`. -/
theorem exists_isNontrivialSingleEigenpair_iff_quad (fp0 lam : ℝ) :
    (∃ φ, IsNontrivialSingleEigenpair fp0 lam φ) ↔
      fp0 ^ 2 * Real.sinh 1 * lam ^ 2 - 2 * fp0 * Real.cosh 1 * lam + Real.sinh 1 = 0 := by
  constructor
  · rintro ⟨φ, hφ⟩
    have h0 : φ 0 ≠ 0 := isNontrivialSingleEigenpair_eval_zero_ne_zero hφ
    obtain ⟨h1, hd1⟩ := eq_mul_cosh_sub_sinh_of_isSingleEigenpair hφ.1
      (Set.right_mem_Icc.mpr zero_le_one)
    have hbc1 : deriv φ 1 - lam * fp0 * φ 1 = 0 := hφ.1.2.2
    have hprod :
        φ 0 * (fp0 ^ 2 * Real.sinh 1 * lam ^ 2 - 2 * fp0 * Real.cosh 1 * lam + Real.sinh 1) =
          0 := by
      linear_combination hbc1 - hd1 + lam * fp0 * h1
    exact (mul_eq_zero.mp hprod).resolve_left h0
  · intro hquad
    let φ : ℝ → ℝ := fun t ↦ 1 * Real.cosh t + (-lam * fp0) * Real.sinh t
    obtain ⟨hderiv, hode⟩ := hasDerivAt_second_eq_cosh_sinh_comb 1 (-lam * fp0)
    refine ⟨φ, ⟨⟨fun x _ ↦ hode x, ?_, ?_⟩, 0, Set.left_mem_Icc.mpr zero_le_one, ?_⟩⟩
    · simp only [φ, hderiv, Real.sinh_zero, Real.cosh_zero]
      ring
    · simp only [φ, hderiv]
      linear_combination hquad
    · simp [φ]

/-- When `f'(0) = 0`, the linearized one-dimensional problem has no finite nontrivial eigenvalue. -/
theorem not_exists_isNontrivialSingleEigenpair_zero (lam : ℝ) :
    ¬ ∃ φ, IsNontrivialSingleEigenpair 0 lam φ := by
  rw [exists_isNontrivialSingleEigenpair_iff_quad]
  simp

/-- Solution of the characteristic quadratic equation when `f'(0) ≠ 0`: its two roots are
`(\cosh 1 - 1) / (f'(0) \sinh 1)` and `(\cosh 1 + 1) / (f'(0) \sinh 1)`. -/
theorem single_quad_eq_zero_iff {fp0 : ℝ} (hfp : fp0 ≠ 0) (lam : ℝ) :
    fp0 ^ 2 * Real.sinh 1 * lam ^ 2 - 2 * fp0 * Real.cosh 1 * lam + Real.sinh 1 = 0 ↔
      lam = (Real.cosh 1 - 1) / (fp0 * Real.sinh 1) ∨
        lam = (Real.cosh 1 + 1) / (fp0 * Real.sinh 1) := by
  have hs : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_one).ne'
  have hfs : fp0 * Real.sinh 1 ≠ 0 := mul_ne_zero hfp hs
  have hfac :
      Real.sinh 1 *
          (fp0 ^ 2 * Real.sinh 1 * lam ^ 2 - 2 * fp0 * Real.cosh 1 * lam + Real.sinh 1) =
        (fp0 * Real.sinh 1 * lam - (Real.cosh 1 - 1)) *
          (fp0 * Real.sinh 1 * lam - (Real.cosh 1 + 1)) := by
    have hcs := Real.cosh_sq_sub_sinh_sq 1
    linear_combination -hcs
  calc
    fp0 ^ 2 * Real.sinh 1 * lam ^ 2 - 2 * fp0 * Real.cosh 1 * lam + Real.sinh 1 = 0
      ↔ Real.sinh 1 *
          (fp0 ^ 2 * Real.sinh 1 * lam ^ 2 - 2 * fp0 * Real.cosh 1 * lam + Real.sinh 1) = 0 :=
        (mul_eq_zero_iff_left hs).symm
    _ ↔ (fp0 * Real.sinh 1 * lam - (Real.cosh 1 - 1)) *
          (fp0 * Real.sinh 1 * lam - (Real.cosh 1 + 1)) = 0 := by rw [hfac]
    _ ↔ fp0 * Real.sinh 1 * lam - (Real.cosh 1 - 1) = 0 ∨
          fp0 * Real.sinh 1 * lam - (Real.cosh 1 + 1) = 0 := mul_eq_zero
    _ ↔ lam = (Real.cosh 1 - 1) / (fp0 * Real.sinh 1) ∨
          lam = (Real.cosh 1 + 1) / (fp0 * Real.sinh 1) := by
        simp only [sub_eq_zero, eq_div_iff hfs, mul_comm lam]

/-- When `f'(0) > 0`, `singlePrincipalEig fp0` is the least positive eigenvalue of the linearized
one-dimensional single-equation boundary value problem. -/
theorem isLeast_singlePrincipalEig {fp0 : ℝ} (hfp : 0 < fp0) :
    IsLeast {lam : ℝ | 0 < lam ∧ ∃ φ, IsNontrivialSingleEigenpair fp0 lam φ}
      (singlePrincipalEig fp0) := by
  refine ⟨⟨singlePrincipalEig_pos hfp, ?_⟩, ?_⟩
  · rw [exists_isNontrivialSingleEigenpair_iff_quad, single_quad_eq_zero_iff hfp.ne']
    exact Or.inl (singlePrincipalEig_eq fp0)
  · rintro lam ⟨_, hex⟩
    rw [exists_isNontrivialSingleEigenpair_iff_quad, single_quad_eq_zero_iff hfp.ne'] at hex
    rw [singlePrincipalEig_eq fp0]
    rcases hex with rfl | rfl
    · exact le_rfl
    · have hden : 0 < fp0 * Real.sinh 1 := mul_pos hfp (Real.sinh_pos_iff.mpr zero_lt_one)
      exact div_le_div_of_nonneg_right (by linarith) hden.le

end SteklovAndPrincipalEigenvalue

section PrincipalEigenfunction

/-- The normalized principal eigenfunction `\phi_1(x) = \cosh x - \mu_1 \sinh x` with
`\phi_1(0) = \phi_1(1) = 1`. -/
noncomputable def singleEigenfun (x : ℝ) : ℝ :=
  Real.cosh x - steklovEig1D * Real.sinh x

/-- Definitional equality unfolding `singleEigenfun`. -/
theorem singleEigenfun_def (x : ℝ) :
    singleEigenfun x = Real.cosh x - steklovEig1D * Real.sinh x :=
  rfl

/-- Parameterized form `\phi_1(x) = \cosh x - \lambda_1 f'(0) \sinh x` for any `f'(0) ≠ 0`. -/
theorem singleEigenfun_eq {fp0 : ℝ} (hfp : fp0 ≠ 0) (x : ℝ) :
    singleEigenfun x = Real.cosh x - singlePrincipalEig fp0 * fp0 * Real.sinh x := by
  rw [singleEigenfun_def, singlePrincipalEig_def, div_mul_cancel₀ _ hfp]

/-- Centered hyperbolic-cosine form `\phi_1(x) = \cosh(x - 1 / 2) / \cosh(1 / 2)`. -/
theorem singleEigenfun_eq_cosh_div_cosh (x : ℝ) :
    singleEigenfun x = Real.cosh (x - 1 / 2) / Real.cosh (1 / 2) := by
  have hcosh_half : Real.cosh (1 / 2) ≠ 0 := (Real.cosh_pos (1 / 2)).ne'
  rw [singleEigenfun_def, steklovEig1D_eq_tanh_half, Real.tanh_eq_sinh_div_cosh, Real.cosh_sub]
  field_simp [hcosh_half]

/-- Boundary normalization `\phi_1(0) = 1`. -/
@[simp, grind =]
theorem singleEigenfun_zero : singleEigenfun 0 = 1 := by
  simp [singleEigenfun_def]

/-- Boundary normalization `\phi_1(1) = 1`. -/
@[simp, grind =]
theorem singleEigenfun_one : singleEigenfun 1 = 1 := by
  have hs : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_one).ne'
  rw [singleEigenfun_def, steklovEig1D_def, div_mul_cancel₀ _ hs]
  ring

/-- Symmetry `\phi_1(1 - x) = \phi_1(x)` about the midpoint `x = 1 / 2`. -/
theorem singleEigenfun_symm (x : ℝ) : singleEigenfun (1 - x) = singleEigenfun x := by
  rw [singleEigenfun_eq_cosh_div_cosh, singleEigenfun_eq_cosh_div_cosh]
  have harg : (1 - x) - 1 / 2 = -(x - 1 / 2) := by ring
  rw [harg, Real.cosh_neg]

/-- For every `f'(0) ≠ 0`, `(singlePrincipalEig fp0, singleEigenfun)` is a nontrivial eigenpair
of the linearized one-dimensional single-equation boundary value problem. -/
theorem isNontrivialSingleEigenpair_singleEigenfun {fp0 : ℝ} (hfp : fp0 ≠ 0) :
    IsNontrivialSingleEigenpair fp0 (singlePrincipalEig fp0) singleEigenfun := by
  have hfun : singleEigenfun = fun t ↦ 1 * Real.cosh t + (-steklovEig1D) * Real.sinh t := by
    ext t
    rw [singleEigenfun_def]
    ring
  obtain ⟨hderiv, hode⟩ := hasDerivAt_second_eq_cosh_sinh_comb 1 (-steklovEig1D)
  have hlam : singlePrincipalEig fp0 * fp0 = steklovEig1D := by
    rw [singlePrincipalEig_def, div_mul_cancel₀ _ hfp]
  refine ⟨⟨fun x _ ↦ ?_, ?_, ?_⟩, 0, Set.left_mem_Icc.mpr zero_le_one, by simp⟩
  · simpa only [hfun] using hode x
  · rw [hfun, hderiv 0, hlam]
    simp only [Real.sinh_zero, Real.cosh_zero]
    ring
  · have hd1 : deriv singleEigenfun 1 = Real.sinh 1 - steklovEig1D * Real.cosh 1 := by
      rw [hfun, hderiv 1]
      ring
    rw [hd1, singleEigenfun_one, hlam, steklovEig1D_def]
    have hs : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_one).ne'
    have hcs := Real.cosh_sq_sub_sinh_sq 1
    field_simp [hs]
    linarith

private lemma strictAntiOn_cosh_div_sinh :
    StrictAntiOn (fun x : ℝ ↦ Real.cosh x / Real.sinh x) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hsx : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have hsy : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy
  have hsub : 0 < Real.sinh (y - x) := Real.sinh_pos_iff.mpr (sub_pos.mpr hxy)
  rw [div_lt_div_iff₀ hsy hsx]
  have hident : Real.sinh y * Real.cosh x - Real.cosh y * Real.sinh x = Real.sinh (y - x) :=
    (Real.sinh_sub y x).symm
  linarith

/-- For `0 < x`, positivity of `\phi_1(x)` is equivalent to `\coth(x) > \mu_1`. -/
theorem singleEigenfun_pos_iff_coth_gt {x : ℝ} (hx : 0 < x) :
    0 < singleEigenfun x ↔ steklovEig1D < Real.cosh x / Real.sinh x := by
  have hsx : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  rw [singleEigenfun_def, sub_pos, lt_div_iff₀ hsx]

/-- Positivity of the normalized principal eigenfunction `\phi_1` on `(0, 1]`, following the
monotonicity `\coth(x) \ge \coth(1) > (\cosh 1 - 1) / \sinh 1`. -/
theorem singleEigenfun_pos_on_Ioc (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    0 < singleEigenfun x := by
  rw [singleEigenfun_pos_iff_coth_gt hx.1]
  have hs1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
  have hcoth_le : Real.cosh 1 / Real.sinh 1 ≤ Real.cosh x / Real.sinh x :=
    strictAntiOn_cosh_div_sinh.antitoneOn hx.1 zero_lt_one hx.2
  have hlt : steklovEig1D < Real.cosh 1 / Real.sinh 1 := by
    rw [steklovEig1D_def]
    exact div_lt_div_of_pos_right (sub_lt_self (Real.cosh 1) zero_lt_one) hs1
  exact lt_of_lt_of_le hlt hcoth_le

/-- Positivity of the normalized principal eigenfunction `\phi_1` on `(0, 1)`. -/
theorem singleEigenfun_pos_on_Ioo (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < singleEigenfun x :=
  singleEigenfun_pos_on_Ioc x ⟨hx.1, hx.2.le⟩

/-- Positivity of the normalized principal eigenfunction `\phi_1` on `[0, 1]`. -/
theorem singleEigenfun_pos_on_Icc (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < singleEigenfun x := by
  rcases hx.1.eq_or_lt with rfl | hxpos
  · rw [singleEigenfun_zero]
    exact zero_lt_one
  · exact singleEigenfun_pos_on_Ioc x ⟨hxpos, hx.2⟩

/-- Upper bound `\phi_1(x) \le 1` for all `x ∈ [0, 1]`. -/
theorem singleEigenfun_le_one_on_Icc (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    singleEigenfun x ≤ 1 := by
  rw [singleEigenfun_eq_cosh_div_cosh]
  have hpos : 0 < Real.cosh (1 / 2) := Real.cosh_pos (1 / 2)
  rw [div_le_one hpos, Real.cosh_le_cosh]
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_le]
  constructor <;> linarith [hx.1, hx.2]

/-- The maximum value of `\phi_1` on `[0, 1]` is `1`, confirming `\|\phi_1\|_\infty = 1`. -/
theorem isGreatest_singleEigenfun_image_Icc :
    IsGreatest (singleEigenfun '' Set.Icc (0 : ℝ) 1) 1 := by
  refine ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one, singleEigenfun_zero⟩, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact singleEigenfun_le_one_on_Icc x hx

end PrincipalEigenfunction

section Benchmarks

/-- Benchmark positivity for `f(s) = 2s + s^2`, where `f'(0) = 2`. -/
theorem singlePrincipalEig_two_pos : 0 < singlePrincipalEig 2 :=
  singlePrincipalEig_pos (by norm_num)

/-- Benchmark formula for `f(s) = 0.1s - 0.1s^2 + s^3`, where `f'(0) = 1 / 10` and
`\lambda_1 = 10 \mu_1`. -/
theorem singlePrincipalEig_one_tenth_eq :
    singlePrincipalEig (1 / 10) = 10 * steklovEig1D := by
  rw [singlePrincipalEig_def]
  ring

/-- Derivative check and principal eigenvalue characterization for the benchmark nonlinearity
`f(s) = 2s + s^2`, where `f'(0) = 2`. -/
theorem isLeast_singlePrincipalEig_quad_benchmark :
    let f : ℝ → ℝ := fun s ↦ 2 * s + s ^ 2
    deriv f 0 = 2 ∧
      IsLeast {lam : ℝ | 0 < lam ∧ ∃ φ, IsNontrivialSingleEigenpair (deriv f 0) lam φ}
        (singlePrincipalEig 2) := by
  intro f
  have hder : deriv f 0 = 2 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    simpa [f] using (h1.fun_add h2).deriv
  exact ⟨hder, hder.symm ▸ isLeast_singlePrincipalEig (by norm_num)⟩

/-- Derivative check and principal eigenvalue characterization for the benchmark cubic
nonlinearity `f(s) = 0.1s - 0.1s^2 + s^3`, where `f'(0) = 1 / 10`. -/
theorem isLeast_singlePrincipalEig_cubic_benchmark :
    let f : ℝ → ℝ := fun s ↦ (1 / 10 : ℝ) * s - (1 / 10 : ℝ) * s ^ 2 + s ^ 3
    deriv f 0 = 1 / 10 ∧
      IsLeast {lam : ℝ | 0 < lam ∧ ∃ φ, IsNontrivialSingleEigenpair (deriv f 0) lam φ}
        (10 * steklovEig1D) := by
  intro f
  have hder : deriv f 0 = 1 / 10 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 10 : ℝ) * s) (1 / 10) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 10 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 10 : ℝ) * s ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 10 : ℝ)
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) 0 0 := by
      simpa using hasDerivAt_pow 3 (0 : ℝ)
    simpa [f] using ((h1.fun_sub h2).fun_add h3).deriv
  refine ⟨hder, ?_⟩
  rw [hder, ← singlePrincipalEig_one_tenth_eq]
  exact isLeast_singlePrincipalEig (by norm_num)

/-- Benchmark check for `f(s) = s^2`, where `f'(0) = 0` and no finite nontrivial eigenvalue
exists. -/
theorem not_exists_isNontrivialSingleEigenpair_sq_benchmark (lam : ℝ) :
    let f : ℝ → ℝ := fun s ↦ s ^ 2
    deriv f 0 = 0 ∧ ¬ ∃ φ, IsNontrivialSingleEigenpair (deriv f 0) lam φ := by
  intro f
  have hder : deriv f 0 = 0 := by simp [f]
  exact ⟨hder, hder.symm ▸ not_exists_isNontrivialSingleEigenpair_zero lam⟩

end Benchmarks

end Papers.arxiv_2509_08990
