module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ann Paterson, Jennifer Pestana, Victorita
   Dolean, "An Iterative Block Matrix Inversion (IBMI) Algorithm for Symmetric Positive Definite
   Matrices with Applications to Covariance Matrices", arXiv:2502.06377,
   https://arxiv.org/abs/2502.06377, DOI: https://doi.org/10.1137/25m1732076. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.MaternKernel
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import PaperLib.NumericalAnalysis.Approximation.Multiquadric

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel

/-!
# Covariance Kernels and Strict Positive Definiteness of Nodal Matrices

Formalization of the five Table 1 covariance kernels and the 1D/2D nodal covariance matrices from
Section 5 (Table 1 and lines 763--785) of Ann Paterson, Jennifer Pestana, and Victorita Dolean,
*An Iterative Block Matrix Inversion (IBMI) Algorithm for Symmetric Positive Definite Matrices with
Applications to Covariance Matrices* (`arXiv:2502.06377`).

## Main declarations

* **Matérn 5/2 closed form**: `maternCorrelation_five_halves`.
* **Table 1 covariance kernels**:
  - `expKernel`, `expKernel_def`, `expKernel_self`, `expKernel_symm`,
    `expKernel_eq_maternCorrelation`.
  - `rbfKernel`, `rbfKernel_def`, `rbfKernel_self`, `rbfKernel_symm`, `rbfKernel_neg_param`.
  - `iquadKernel`, `iquadKernel_def`, `iquadKernel_self`, `iquadKernel_symm`,
    `iquadKernel_eq_inverseMultiquadric`.
  - `matern32Kernel`, `matern32Kernel_def`, `matern32Kernel_self`, `matern32Kernel_symm`,
    `matern32Kernel_eq_maternCorrelation`.
  - `matern52Kernel`, `matern52Kernel_def`, `matern52Kernel_self`, `matern52Kernel_symm`,
    `matern52Kernel_eq_maternCorrelation`.
* **Strict positive definiteness**: `isStrictlyPosDef_maternCorrelation`,
  `isStrictlyPosDef_expKernel`, `isStrictlyPosDef_rbfKernel`,
  `not_isStrictlyPosDef_rbfKernel_zero`, `isStrictlyPosDef_iquadKernel`,
  `isStrictlyPosDef_matern32Kernel`, `isStrictlyPosDef_matern52Kernel`.
* **Nodal covariance matrices and 1D/2D grids**: `covMatrix`, `covMatrix_def`,
  `covMatrix_apply`, `posDef_covMatrix_of_isStrictlyPosDef`, `posDef_expCovMatrix`,
  `posDef_rbfCovMatrix`, `posDef_iquadCovMatrix`, `posDef_matern32CovMatrix`,
  `posDef_matern52CovMatrix`, `grid1D`, `grid1D_def`, `grid1D_apply`, `grid1D_injective`,
  `grid1D_zero`, `grid1D_last`, `grid2D`, `grid2D_def`, `grid2D_apply_zero`,
  `grid2D_apply_one`, `grid2D_injective`, and positive definiteness of all five Table 1
  covariance matrices on `grid1D p` and `grid2D m`.

## Source correspondence

* `Revised_IBMI_Paper.tex`:
  - Section 5, Table 1 (`\label{tab:kernels}`, lines 763--777): the five covariance kernels
    `expKernel`, `rbfKernel`, `iquadKernel`, `matern32Kernel`, and `matern52Kernel`, together
    with `maternCorrelation_five_halves`.
  - Section 5, lines 782--784: guarantee of symmetric positive definiteness for covariance
    matrices generated on equally-spaced 1D grids (`grid1D`) from `0` to `p^{0.9}` and regular
    2D grids (`grid2D`) from `0` to `p^{0.9/2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_06377

open Filter MeasureTheory Set
open scoped ComplexOrder Real

/-! ### 1. Half-Integer Matérn 5/2 Closed Form -/

/-- Half-integer Matérn closed form at smoothness `ν = 5 / 2`: for `0 < a` and `h : E`,
`M_{5/2, a}(h) = (1 + a * ‖h‖ + (a * ‖h‖)^2 / 3) * exp (-a * ‖h‖)`. -/
theorem maternCorrelation_five_halves {E : Type*} [NormedAddCommGroup E]
    {a : ℝ} (ha : 0 < a) (h : E) :
    Real.maternCorrelation (5 / 2) a h =
      (1 + a * ‖h‖ + (a * ‖h‖) ^ 2 / 3) * Real.exp (-a * ‖h‖) := by
  by_cases hh : h = 0
  · simp [hh]
  · rw [Real.maternCorrelation_of_ne_zero _ _ hh]
    set x : ℝ := a * ‖h‖
    have hx : 0 < x := mul_pos ha (norm_pos_iff.mpr hh)
    have hrec := Real.besselK_add_one_sub_besselK_sub_one (3 / 2) hx
    rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by ring,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by ring,
      show 2 * (3 / 2 : ℝ) = 3 by ring] at hrec
    have hK52 : Real.besselK (5 / 2) x =
        Real.sqrt (π / (2 * x)) * Real.exp (-x) * (1 + 3 / x + 3 / x ^ 2) := by
      have hk12 := Real.besselK_one_half hx
      have hk32 := Real.besselK_three_halves hx
      have hlin :
          Real.besselK (5 / 2) x = Real.besselK (1 / 2) x + 3 / x * Real.besselK (3 / 2) x := by
        linarith
      rw [hlin, hk12, hk32]
      field_simp [hx.ne']
      ring
    have hγ : Real.Gamma (5 / 2 : ℝ) = 3 * Real.sqrt π / 4 := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have h2 : (2 : ℝ) ^ (1 - (5 / 2 : ℝ)) = (2 * Real.sqrt 2)⁻¹ := by
      rw [show (1 : ℝ) - 5 / 2 = -(3 / 2) by ring, Real.rpow_neg zero_le_two,
        show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add two_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hx52 : x ^ (5 / 2 : ℝ) = x ^ 2 * Real.sqrt x := by
      rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_natCast,
        ← Real.sqrt_eq_rpow]
    rw [hK52, hγ, h2, hx52]
    have hsq : ((2 * Real.sqrt 2)⁻¹ / (3 * Real.sqrt π / 4) * Real.sqrt x *
        Real.sqrt (π / (2 * x))) ^ 2 = (1 / 3 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, inv_pow, mul_pow, div_pow, mul_pow,
        Real.sq_sqrt zero_le_two, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hx.le,
        Real.sq_sqrt (by positivity)]
      field_simp [Real.pi_ne_zero, hx.ne']
      norm_num
    have hpos : 0 < (2 * Real.sqrt 2)⁻¹ / (3 * Real.sqrt π / 4) * Real.sqrt x *
        Real.sqrt (π / (2 * x)) := by
      positivity
    have hprod : (2 * Real.sqrt 2)⁻¹ / (3 * Real.sqrt π / 4) * Real.sqrt x *
        Real.sqrt (π / (2 * x)) = 1 / 3 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
      · exact heq
      · linarith
    have hxmul : (1 / 3 : ℝ) * (x ^ 2 * (1 + 3 / x + 3 / x ^ 2)) = 1 + x + x ^ 2 / 3 := by
      field_simp [hx.ne']
      ring
    calc (2 * Real.sqrt 2)⁻¹ / (3 * Real.sqrt π / 4) * (x ^ 2 * Real.sqrt x) *
          (Real.sqrt (π / (2 * x)) * Real.exp (-x) * (1 + 3 / x + 3 / x ^ 2))
        = ((2 * Real.sqrt 2)⁻¹ / (3 * Real.sqrt π / 4) * Real.sqrt x *
            Real.sqrt (π / (2 * x))) * (x ^ 2 * (1 + 3 / x + 3 / x ^ 2)) * Real.exp (-x) := by
          ring
      _ = (1 + a * ‖h‖ + (a * ‖h‖) ^ 2 / 3) * Real.exp (-a * ‖h‖) := by
          rw [hprod, hxmul]
          simp [x, neg_mul]

/-! ### 2. Table 1 Covariance Kernels -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E]

/-- Exponential covariance kernel `K(x, y) = exp (-‖x - y‖ / 5)`. -/
noncomputable def expKernel (x y : E) : ℝ :=
  Real.exp (-‖x - y‖ / 5)

/-- Definitional formula for `expKernel`. -/
theorem expKernel_def (x y : E) :
    expKernel x y = Real.exp (-‖x - y‖ / 5) := by
  rfl

/-- Diagonal evaluation `expKernel x x = 1`. -/
@[simp, grind =]
theorem expKernel_self (x : E) : expKernel x x = 1 := by
  simp [expKernel_def]

/-- Symmetry `expKernel x y = expKernel y x`. -/
theorem expKernel_symm (x y : E) : expKernel x y = expKernel y x := by
  rw [expKernel_def, expKernel_def, norm_sub_rev]

/-- Strict positivity of `expKernel`. -/
theorem expKernel_pos (x y : E) : 0 < expKernel x y := by
  rw [expKernel_def]
  exact Real.exp_pos _

/-- Bridge identifying `expKernel x y` as the Matérn-`1/2` correlation with inverse scale
`a = 1 / 5`. -/
theorem expKernel_eq_maternCorrelation (x y : E) :
    expKernel x y = Real.maternCorrelation (1 / 2) (1 / 5) (x - y) := by
  rw [expKernel_def, Real.maternCorrelation_one_half (by norm_num : (0 : ℝ) < 1 / 5)]
  congr 1
  ring

/-- Radial basis function (squared-exponential / Gaussian) covariance kernel
`K(x, y) = exp (-‖x - y‖^2 / (2 * σ^2))`. -/
noncomputable def rbfKernel (σ : ℝ) (x y : E) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional formula for `rbfKernel`. -/
theorem rbfKernel_def (σ : ℝ) (x y : E) :
    rbfKernel σ x y = Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) := by
  rfl

/-- Diagonal evaluation `rbfKernel σ x x = 1`. -/
@[simp, grind =]
theorem rbfKernel_self (σ : ℝ) (x : E) : rbfKernel σ x x = 1 := by
  simp [rbfKernel_def]

/-- Parameter sign invariance `rbfKernel (-σ) x y = rbfKernel σ x y`. -/
@[simp, grind =]
theorem rbfKernel_neg_param (σ : ℝ) (x y : E) :
    rbfKernel (-σ) x y = rbfKernel σ x y := by
  simp [rbfKernel_def]

/-- Symmetry `rbfKernel σ x y = rbfKernel σ y x`. -/
theorem rbfKernel_symm (σ : ℝ) (x y : E) : rbfKernel σ x y = rbfKernel σ y x := by
  rw [rbfKernel_def, rbfKernel_def, norm_sub_rev]

/-- Strict positivity of `rbfKernel`. -/
theorem rbfKernel_pos (σ : ℝ) (x y : E) : 0 < rbfKernel σ x y := by
  rw [rbfKernel_def]
  exact Real.exp_pos _

/-- Sharpness of `σ ≠ 0`: on any nontrivial normed space `E`, `rbfKernel 0` collapses to the
constant kernel `1` and fails strict positive definiteness. -/
theorem not_isStrictlyPosDef_rbfKernel_zero [Nontrivial E] :
    ¬ Matrix.IsStrictlyPosDef (rbfKernel 0 : E → E → ℝ) := by
  have heq : (rbfKernel 0 : E → E → ℝ) = fun _ _ ↦ (1 : ℝ) := by
    ext x y
    simp [rbfKernel_def]
  rw [heq]
  exact Matrix.not_isStrictlyPosDef_const (1 : ℝ)

/-- Inverse quadratic covariance kernel `K(x, y) = (√(1 + ‖x - y‖^2))⁻¹`. -/
noncomputable def iquadKernel (x y : E) : ℝ :=
  (Real.sqrt (1 + ‖x - y‖ ^ 2))⁻¹

/-- Definitional formula for `iquadKernel`. -/
theorem iquadKernel_def (x y : E) :
    iquadKernel x y = (Real.sqrt (1 + ‖x - y‖ ^ 2))⁻¹ := by
  rfl

/-- Diagonal evaluation `iquadKernel x x = 1`. -/
@[simp, grind =]
theorem iquadKernel_self (x : E) : iquadKernel x x = 1 := by
  simp [iquadKernel_def]

/-- Symmetry `iquadKernel x y = iquadKernel y x`. -/
theorem iquadKernel_symm (x y : E) : iquadKernel x y = iquadKernel y x := by
  rw [iquadKernel_def, iquadKernel_def, norm_sub_rev]

/-- Strict positivity of `iquadKernel`. -/
theorem iquadKernel_pos (x y : E) : 0 < iquadKernel x y := by
  rw [iquadKernel_def]
  positivity

/-- Bridge identifying `iquadKernel x y` with `RadialBasis.inverseMultiquadric 1 ‖x - y‖`. -/
theorem iquadKernel_eq_inverseMultiquadric (x y : E) :
    iquadKernel x y = RadialBasis.inverseMultiquadric 1 ‖x - y‖ := by
  rw [iquadKernel_def, RadialBasis.inverseMultiquadric_eq_inv_sqrt, one_pow]

/-- Matérn `3/2` covariance kernel
`K(x, y) = (1 + √3 * ‖x - y‖ / τ) * exp (-(√3 * ‖x - y‖ / τ))`. -/
noncomputable def matern32Kernel (τ : ℝ) (x y : E) : ℝ :=
  (1 + Real.sqrt 3 * ‖x - y‖ / τ) * Real.exp (-(Real.sqrt 3 * ‖x - y‖ / τ))

/-- Definitional formula for `matern32Kernel`. -/
theorem matern32Kernel_def (τ : ℝ) (x y : E) :
    matern32Kernel τ x y =
      (1 + Real.sqrt 3 * ‖x - y‖ / τ) * Real.exp (-(Real.sqrt 3 * ‖x - y‖ / τ)) := by
  rfl

/-- Diagonal evaluation `matern32Kernel τ x x = 1`. -/
@[simp, grind =]
theorem matern32Kernel_self (τ : ℝ) (x : E) : matern32Kernel τ x x = 1 := by
  simp [matern32Kernel_def]

/-- Symmetry `matern32Kernel τ x y = matern32Kernel τ y x`. -/
theorem matern32Kernel_symm (τ : ℝ) (x y : E) :
    matern32Kernel τ x y = matern32Kernel τ y x := by
  rw [matern32Kernel_def, matern32Kernel_def, norm_sub_rev]

/-- Strict positivity of `matern32Kernel` for `0 < τ`. -/
theorem matern32Kernel_pos {τ : ℝ} (hτ : 0 < τ) (x y : E) : 0 < matern32Kernel τ x y := by
  rw [matern32Kernel_def]
  positivity

/-- Bridge identifying `matern32Kernel τ x y` as the Matérn-`3/2` correlation with inverse scale
`a = √3 / τ` for `0 < τ`. -/
theorem matern32Kernel_eq_maternCorrelation {τ : ℝ} (hτ : 0 < τ) (x y : E) :
    matern32Kernel τ x y = Real.maternCorrelation (3 / 2) (Real.sqrt 3 / τ) (x - y) := by
  have ha : 0 < Real.sqrt 3 / τ := div_pos (Real.sqrt_pos.mpr (by norm_num)) hτ
  rw [matern32Kernel_def, Real.maternCorrelation_three_halves ha (x - y)]
  congr 1
  · ring
  · congr 1
    ring

/-- Matérn `5/2` covariance kernel
`K(x, y) = (1 + √5 * ‖x - y‖ / τ + 5 * ‖x - y‖^2 / (3 * τ^2)) * exp (-(√5 * ‖x - y‖ / τ))`. -/
noncomputable def matern52Kernel (τ : ℝ) (x y : E) : ℝ :=
  (1 + Real.sqrt 5 * ‖x - y‖ / τ + 5 * ‖x - y‖ ^ 2 / (3 * τ ^ 2)) *
    Real.exp (-(Real.sqrt 5 * ‖x - y‖ / τ))

/-- Definitional formula for `matern52Kernel`. -/
theorem matern52Kernel_def (τ : ℝ) (x y : E) :
    matern52Kernel τ x y =
      (1 + Real.sqrt 5 * ‖x - y‖ / τ + 5 * ‖x - y‖ ^ 2 / (3 * τ ^ 2)) *
        Real.exp (-(Real.sqrt 5 * ‖x - y‖ / τ)) := by
  rfl

/-- Diagonal evaluation `matern52Kernel τ x x = 1`. -/
@[simp, grind =]
theorem matern52Kernel_self (τ : ℝ) (x : E) : matern52Kernel τ x x = 1 := by
  simp [matern52Kernel_def]

/-- Symmetry `matern52Kernel τ x y = matern52Kernel τ y x`. -/
theorem matern52Kernel_symm (τ : ℝ) (x y : E) :
    matern52Kernel τ x y = matern52Kernel τ y x := by
  rw [matern52Kernel_def, matern52Kernel_def, norm_sub_rev]

/-- Strict positivity of `matern52Kernel` for `0 < τ`. -/
theorem matern52Kernel_pos {τ : ℝ} (hτ : 0 < τ) (x y : E) : 0 < matern52Kernel τ x y := by
  rw [matern52Kernel_def]
  positivity

/-- Bridge identifying `matern52Kernel τ x y` as the Matérn-`5/2` correlation with inverse scale
`a = √5 / τ` for `0 < τ`. -/
theorem matern52Kernel_eq_maternCorrelation {τ : ℝ} (hτ : 0 < τ) (x y : E) :
    matern52Kernel τ x y = Real.maternCorrelation (5 / 2) (Real.sqrt 5 / τ) (x - y) := by
  have ha : 0 < Real.sqrt 5 / τ := div_pos (Real.sqrt_pos.mpr (by norm_num)) hτ
  rw [matern52Kernel_def, maternCorrelation_five_halves ha (x - y)]
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpoly : 1 + Real.sqrt 5 * ‖x - y‖ / τ + 5 * ‖x - y‖ ^ 2 / (3 * τ ^ 2) =
      1 + Real.sqrt 5 / τ * ‖x - y‖ + (Real.sqrt 5 / τ * ‖x - y‖) ^ 2 / 3 := by
    rw [mul_pow, div_pow, h5]
    ring
  rw [hpoly]
  congr 2
  ring

end Definitions

/-! ### 3. Strict Positive Definiteness of the Table 1 Kernels -/

section StrictPositiveDefiniteness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every Matérn correlation kernel `(x, y) ↦ M_{ν, a}(x - y)` (`0 < ν`, `0 < a`) is strictly
positive definite on every finite-dimensional real inner-product space `E`. -/
theorem isStrictlyPosDef_maternCorrelation {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) :
    Matrix.IsStrictlyPosDef fun x y : E ↦ Real.maternCorrelation ν a (x - y) := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hsub : TauCeti.IsStrictlyPositiveDefiniteSub
      (fun h : E ↦ (Real.maternCorrelation ν a h : ℂ)) :=
    (Real.isPositiveDefiniteSub_maternCorrelation hν ha).isStrictlyPositiveDefiniteSub_of_integrable
      (Complex.continuous_ofReal.comp (Real.continuous_maternCorrelation hν ha))
      (Real.integrable_maternCorrelation hν ha).ofReal ⟨0, by simp⟩
  exact (Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)).mp
    (TauCeti.isStrictlyPositiveDefiniteSub_iff.mp hsub)

/-- The exponential covariance kernel `expKernel` is strictly positive definite on every
finite-dimensional real inner-product space `E`. -/
theorem isStrictlyPosDef_expKernel :
    Matrix.IsStrictlyPosDef (expKernel : E → E → ℝ) := by
  have heq : (expKernel : E → E → ℝ) =
      fun x y : E ↦ Real.maternCorrelation (1 / 2) (1 / 5) (x - y) :=
    funext₂ expKernel_eq_maternCorrelation
  rw [heq]
  exact isStrictlyPosDef_maternCorrelation (by norm_num) (by norm_num)

/-- The Matérn `3/2` covariance kernel `matern32Kernel τ` (`0 < τ`) is strictly positive definite
on every finite-dimensional real inner-product space `E`. -/
theorem isStrictlyPosDef_matern32Kernel {τ : ℝ} (hτ : 0 < τ) :
    Matrix.IsStrictlyPosDef (matern32Kernel τ : E → E → ℝ) := by
  have heq : (matern32Kernel τ : E → E → ℝ) =
      fun x y : E ↦ Real.maternCorrelation (3 / 2) (Real.sqrt 3 / τ) (x - y) :=
    funext₂ (matern32Kernel_eq_maternCorrelation hτ)
  rw [heq]
  exact isStrictlyPosDef_maternCorrelation (by norm_num)
    (div_pos (Real.sqrt_pos.mpr (by norm_num)) hτ)

/-- The Matérn `5/2` covariance kernel `matern52Kernel τ` (`0 < τ`) is strictly positive definite
on every finite-dimensional real inner-product space `E`. -/
theorem isStrictlyPosDef_matern52Kernel {τ : ℝ} (hτ : 0 < τ) :
    Matrix.IsStrictlyPosDef (matern52Kernel τ : E → E → ℝ) := by
  have heq : (matern52Kernel τ : E → E → ℝ) =
      fun x y : E ↦ Real.maternCorrelation (5 / 2) (Real.sqrt 5 / τ) (x - y) :=
    funext₂ (matern52Kernel_eq_maternCorrelation hτ)
  rw [heq]
  exact isStrictlyPosDef_maternCorrelation (by norm_num)
    (div_pos (Real.sqrt_pos.mpr (by norm_num)) hτ)

/-- The RBF (Gaussian) covariance kernel `rbfKernel σ` (`σ ≠ 0`) is strictly positive definite on
every finite-dimensional real inner-product space `E`. -/
theorem isStrictlyPosDef_rbfKernel {σ : ℝ} (hσ : σ ≠ 0) :
    Matrix.IsStrictlyPosDef (rbfKernel σ : E → E → ℝ) := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set c : ℝ := (2 * σ ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (mul_pos zero_lt_two (sq_pos_of_ne_zero hσ))
  let F : E → ℂ := fun h ↦ Complex.exp (-(c * ‖h‖ ^ 2 : ℝ))
  have hF_psd : TauCeti.IsPositiveDefiniteSub F :=
    TauCeti.IsPositiveDefiniteSub.of_posSemidef (TauCeti.posSemidef_cexp_neg_mul_sq_norm hc.le)
  have hF_spd : TauCeti.IsStrictlyPositiveDefiniteSub F :=
    hF_psd.isStrictlyPositiveDefiniteSub_of_integrable
      (TauCeti.continuous_cexp_neg_mul_sq_norm c) (TauCeti.integrable_cexp_neg_mul_sq_norm hc)
      ⟨0, by simp [F]⟩
  have hmat : Matrix.IsStrictlyPosDef fun x y : E ↦ (rbfKernel σ x y : ℂ) := by
    have heq : (fun x y : E ↦ (rbfKernel σ x y : ℂ)) = fun x y : E ↦ F (x - y) := by
      ext x y
      simp only [F, rbfKernel_def, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg,
        Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
      congr 1
      dsimp [c]
      push_cast
      ring
    rw [heq]
    exact TauCeti.isStrictlyPositiveDefiniteSub_iff.mp hF_spd
  exact (Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)).mp hmat

private lemma inv_sqrt_one_add_sq_eq_integral (r : ℝ) :
    (Real.sqrt (1 + r ^ 2))⁻¹ =
      (2 / Real.sqrt Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) * Real.exp (-(t ^ 2 * r ^ 2)) := by
  set a : ℝ := Real.sqrt (1 + r ^ 2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hsub := integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u ^ 2)) 0 ha
  rw [mul_zero, smul_eq_mul] at hsub
  have hgauss : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa [div_one] using integral_gaussian_Ioi 1
  have hcongr : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) * Real.exp (-(t ^ 2 * r ^ 2))) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(a * t) ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← Real.exp_add]
    congr 1
    rw [mul_pow, ha_sq]
    ring
  rw [hcongr, hsub, hgauss]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- The inverse quadratic covariance kernel `iquadKernel` is strictly positive definite on every
finite-dimensional real inner-product space `E`. -/
theorem isStrictlyPosDef_iquadKernel :
    Matrix.IsStrictlyPosDef (iquadKernel : E → E → ℝ) := by
  refine Matrix.isStrictlyPosDef_iff_sum_pos.mpr
    ⟨fun x y ↦ by simpa using iquadKernel_symm x y, fun n x hx c hc ↦ ?_⟩
  let g : Fin n → Fin n → ℝ → ℝ := fun i j t ↦
    c i * (Real.exp (-t ^ 2) * Real.exp (-(t ^ 2 * ‖x i - x j‖ ^ 2))) * c j
  have hgauss : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Set.Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq one_pos).integrableOn
  have hg_int : ∀ i j : Fin n, IntegrableOn (g i j) (Set.Ioi 0) := fun i j ↦ by
    refine (hgauss.const_mul |c i * c j|).mono'
      (by fun_prop : Continuous (g i j)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hexp1 : 0 ≤ Real.exp (-t ^ 2) := (Real.exp_pos _).le
    have hexp2 : 0 ≤ Real.exp (-(t ^ 2 * ‖x i - x j‖ ^ 2)) := (Real.exp_pos _).le
    have hexp2_le : Real.exp (-(t ^ 2 * ‖x i - x j‖ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    rw [Real.norm_eq_abs]
    calc |g i j t| = |c i * c j| * (Real.exp (-t ^ 2) * Real.exp (-(t ^ 2 * ‖x i - x j‖ ^ 2))) := by
          simp only [g, abs_mul, abs_of_nonneg hexp1, abs_of_nonneg hexp2]
          ring
      _ ≤ |c i * c j| * (Real.exp (-t ^ 2) * 1) := by gcongr
      _ = |c i * c j| * Real.exp (-t ^ 2) := by ring
  let G : ℝ → ℝ := fun t ↦
    Real.exp (-t ^ 2) * ∑ i : Fin n, ∑ j : Fin n, c i * Real.exp (-(t ^ 2 * ‖x i - x j‖ ^ 2)) * c j
  have hG_eq : G = fun t ↦ ∑ i : Fin n, ∑ j : Fin n, g i j t := by
    ext t
    simp only [G, g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hG_int : IntegrableOn G (Set.Ioi 0) := by
    rw [hG_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hg_int i j
  have hsum_eq : (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℝ (c i) * iquadKernel (x i) (x j) * c j) =
      (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), G t := by
    calc (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℝ (c i) * iquadKernel (x i) (x j) * c j)
        = ∑ i : Fin n, ∑ j : Fin n,
            (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), g i j t := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [RCLike.conj_to_real, iquadKernel_def, inv_sqrt_one_add_sq_eq_integral]
          have hconst : (fun t : ℝ ↦ g i j t) = fun t ↦ (c i * c j) *
              (Real.exp (-t ^ 2) * Real.exp (-(t ^ 2 * ‖x i - x j‖ ^ 2))) := by
            ext t
            dsimp [g]
            ring
          rw [hconst, integral_const_mul]
          ring
      _ = (2 / Real.sqrt Real.pi) * ∑ i : Fin n, ∑ j : Fin n, ∫ t in Set.Ioi (0 : ℝ), g i j t := by
          simp_rw [← Finset.mul_sum]
      _ = (2 / Real.sqrt Real.pi) *
            ∑ i : Fin n, ∫ t in Set.Ioi (0 : ℝ), ∑ j : Fin n, g i j t := by
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦
            (integral_finsetSum Finset.univ fun j _ ↦ hg_int i j).symm
      _ = (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), G t := by
          rw [hG_eq]
          congr 1
          exact (integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hg_int i j).symm
  have hG_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < G t := fun t ht ↦ by
    set σ : ℝ := (Real.sqrt 2 * t)⁻¹
    have hσ : σ ≠ 0 := inv_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr zero_lt_two).ne' (ne_of_gt ht))
    have hquad :=
      (Matrix.isStrictlyPosDef_iff_sum_pos.mp (isStrictlyPosDef_rbfKernel (E := E) hσ)).2
        n x hx c hc
    have hrbf : ∀ u v : E, rbfKernel σ u v = Real.exp (-(t ^ 2 * ‖u - v‖ ^ 2)) := fun u v ↦ by
      rw [rbfKernel_def]
      congr 1
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      dsimp [σ]
      rw [inv_pow, mul_pow, hsq2]
      field_simp
    simp only [hrbf] at hquad
    exact mul_pos (Real.exp_pos _) hquad
  have hint_pos : 0 < ∫ t in Set.Ioi (0 : ℝ), G t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t ht ↦ (hG_pos t ht).le)
      hG_int]
    have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support G ∩ Set.Ioi (0 : ℝ) :=
      fun t ht ↦ ⟨(hG_pos t ht).ne', ht⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  rw [hsum_eq]
  exact mul_pos (by positivity) hint_pos

end StrictPositiveDefiniteness

/-! ### 4. Nodal Covariance Matrices and 1D / 2D Grids -/

section CovarianceMatrices

/-- The nodal covariance matrix `A_{i, j} = K(pts i, pts j)` generated by a scalar kernel `K` on a
finite family of nodes `pts : ι → E`. -/
def covMatrix {E ι : Type*} (K : E → E → ℝ) (pts : ι → E) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ K (pts i) (pts j)

/-- Definitional formula for `covMatrix`. -/
theorem covMatrix_def {E ι : Type*} (K : E → E → ℝ) (pts : ι → E) :
    covMatrix K pts = Matrix.of fun i j ↦ K (pts i) (pts j) := by
  rfl

/-- Entrywise evaluation `(covMatrix K pts) i j = K (pts i) (pts j)`. -/
@[simp, grind =]
theorem covMatrix_apply {E ι : Type*} (K : E → E → ℝ) (pts : ι → E) (i j : ι) :
    covMatrix K pts i j = K (pts i) (pts j) := by
  rfl

/-- Every nodal covariance matrix of a strictly positive-definite kernel at pairwise distinct nodes
is symmetric positive definite (`Matrix.PosDef`). -/
theorem posDef_covMatrix_of_isStrictlyPosDef {E ι : Type*} [Finite ι] {K : E → E → ℝ}
    (hK : Matrix.IsStrictlyPosDef K) {pts : ι → E} (hpts : Function.Injective pts) :
    (covMatrix K pts).PosDef := by
  rw [covMatrix_def]
  exact hK.posDef_submatrix hpts

section ConcreteNodalMatrices

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Finite ι]

/-- Positive definiteness of the nodal exponential covariance matrix for pairwise distinct nodes. -/
theorem posDef_expCovMatrix {pts : ι → E} (hpts : Function.Injective pts) :
    (covMatrix expKernel pts).PosDef :=
  posDef_covMatrix_of_isStrictlyPosDef isStrictlyPosDef_expKernel hpts

/-- Positive definiteness of the nodal RBF covariance matrix (`σ ≠ 0`) for pairwise distinct
nodes. -/
theorem posDef_rbfCovMatrix {σ : ℝ} (hσ : σ ≠ 0) {pts : ι → E} (hpts : Function.Injective pts) :
    (covMatrix (rbfKernel σ) pts).PosDef :=
  posDef_covMatrix_of_isStrictlyPosDef (isStrictlyPosDef_rbfKernel hσ) hpts

/-- Positive definiteness of the nodal inverse quadratic covariance matrix for pairwise distinct
nodes. -/
theorem posDef_iquadCovMatrix {pts : ι → E} (hpts : Function.Injective pts) :
    (covMatrix iquadKernel pts).PosDef :=
  posDef_covMatrix_of_isStrictlyPosDef isStrictlyPosDef_iquadKernel hpts

/-- Positive definiteness of the nodal Matérn `3/2` covariance matrix (`0 < τ`) for pairwise
distinct nodes. -/
theorem posDef_matern32CovMatrix {τ : ℝ} (hτ : 0 < τ) {pts : ι → E}
    (hpts : Function.Injective pts) :
    (covMatrix (matern32Kernel τ) pts).PosDef :=
  posDef_covMatrix_of_isStrictlyPosDef (isStrictlyPosDef_matern32Kernel hτ) hpts

/-- Positive definiteness of the nodal Matérn `5/2` covariance matrix (`0 < τ`) for pairwise
distinct nodes. -/
theorem posDef_matern52CovMatrix {τ : ℝ} (hτ : 0 < τ) {pts : ι → E}
    (hpts : Function.Injective pts) :
    (covMatrix (matern52Kernel τ) pts).PosDef :=
  posDef_covMatrix_of_isStrictlyPosDef (isStrictlyPosDef_matern52Kernel hτ) hpts

end ConcreteNodalMatrices

section Grids

private lemma eq_of_grid_coord_eq {n : ℕ} (hn : 2 ≤ n) {L : ℝ} (hL : 0 < L) {i j : Fin n}
    (heq : (i : ℝ) / ((n : ℝ) - 1) * L = (j : ℝ) / ((n : ℝ) - 1) * L) : i = j := by
  have hden : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hij : (i : ℝ) = (j : ℝ) := by
    have h1 := mul_right_cancel₀ hL.ne' heq
    exact div_left_inj₀ hden |>.mp h1
  exact Fin.ext (by exact_mod_cast hij)

/-- The 1D equally-spaced grid of `p` points from `0` to `p^{0.9}` in
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def grid1D (p : ℕ) (i : Fin p) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ (i : ℝ) / ((p : ℝ) - 1) * (p : ℝ) ^ (9 / 10 : ℝ)

/-- Definitional formula for `grid1D`. -/
theorem grid1D_def (p : ℕ) (i : Fin p) :
    grid1D p i =
      WithLp.toLp 2 fun _ : Fin 1 ↦ (i : ℝ) / ((p : ℝ) - 1) * (p : ℝ) ^ (9 / 10 : ℝ) := by
  rfl

/-- Coordinate evaluation of `grid1D`. -/
@[simp, grind =]
theorem grid1D_apply (p : ℕ) (i : Fin p) (k : Fin 1) :
    grid1D p i k = (i : ℝ) / ((p : ℝ) - 1) * (p : ℝ) ^ (9 / 10 : ℝ) := by
  rfl

/-- The 1D grid `grid1D p` is injective for every `p : ℕ`. -/
theorem grid1D_injective (p : ℕ) : Function.Injective (grid1D p) := by
  intro i j hij
  by_cases hp : p ≤ 1
  · have : Subsingleton (Fin p) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    exact Subsingleton.elim i j
  · have hp2 : 2 ≤ p := by omega
    have hL : 0 < (p : ℝ) ^ (9 / 10 : ℝ) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < p)) _
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij
    simp only [grid1D_apply] at hcoord
    exact eq_of_grid_coord_eq hp2 hL hcoord

/-- Left endpoint of `grid1D p`: for `0 < p`, the initial grid node sits at `0`. -/
theorem grid1D_zero {p : ℕ} (hp : 0 < p) : grid1D p ⟨0, hp⟩ 0 = 0 := by
  simp [grid1D_apply]

/-- Right endpoint of `grid1D p`: for `2 ≤ p`, the final grid node sits at `p^{0.9}`. -/
theorem grid1D_last {p : ℕ} (hp : 2 ≤ p) :
    grid1D p ⟨p - 1, by omega⟩ 0 = (p : ℝ) ^ (9 / 10 : ℝ) := by
  have hden : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  simp only [grid1D_apply, hcast, div_self hden, one_mul]

/-- The regular 2D grid of `m × m` points with equally-spaced coordinates from `0` to
`(m^2)^{0.9 / 2}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def grid2D (m : ℕ) (ij : Fin m × Fin m) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(ij.1 : ℝ) / ((m : ℝ) - 1) * ((m ^ 2 : ℕ) : ℝ) ^ ((9 / 10 : ℝ) / 2),
      (ij.2 : ℝ) / ((m : ℝ) - 1) * ((m ^ 2 : ℕ) : ℝ) ^ ((9 / 10 : ℝ) / 2)]

/-- Definitional formula for `grid2D`. -/
theorem grid2D_def (m : ℕ) (ij : Fin m × Fin m) :
    grid2D m ij =
      WithLp.toLp 2
        ![(ij.1 : ℝ) / ((m : ℝ) - 1) * ((m ^ 2 : ℕ) : ℝ) ^ ((9 / 10 : ℝ) / 2),
          (ij.2 : ℝ) / ((m : ℝ) - 1) * ((m ^ 2 : ℕ) : ℝ) ^ ((9 / 10 : ℝ) / 2)] := by
  rfl

/-- First coordinate evaluation of `grid2D`. -/
@[simp, grind =]
theorem grid2D_apply_zero (m : ℕ) (ij : Fin m × Fin m) :
    grid2D m ij 0 = (ij.1 : ℝ) / ((m : ℝ) - 1) * ((m ^ 2 : ℕ) : ℝ) ^ ((9 / 10 : ℝ) / 2) := by
  rfl

/-- Second coordinate evaluation of `grid2D`. -/
@[simp, grind =]
theorem grid2D_apply_one (m : ℕ) (ij : Fin m × Fin m) :
    grid2D m ij 1 = (ij.2 : ℝ) / ((m : ℝ) - 1) * ((m ^ 2 : ℕ) : ℝ) ^ ((9 / 10 : ℝ) / 2) := by
  rfl

/-- The 2D grid `grid2D m` is injective for every `m : ℕ`. -/
theorem grid2D_injective (m : ℕ) : Function.Injective (grid2D m) := by
  intro a b hab
  by_cases hm : m ≤ 1
  · have : Subsingleton (Fin m) := ⟨fun x y ↦ Fin.ext (by omega)⟩
    exact Prod.ext (Subsingleton.elim a.1 b.1) (Subsingleton.elim a.2 b.2)
  · have hm2 : 2 ≤ m := by omega
    have hm_pos : 0 < m ^ 2 := pow_pos (by omega) 2
    have hL : 0 < ((m ^ 2 : ℕ) : ℝ) ^ ((9 / 10 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hm_pos) _
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hab
    simp only [grid2D_apply_zero, grid2D_apply_one] at h0 h1
    exact Prod.ext (eq_of_grid_coord_eq hm2 hL h0) (eq_of_grid_coord_eq hm2 hL h1)

/-- Positive definiteness of the 1D nodal exponential covariance matrix on `grid1D p`. -/
theorem posDef_expCovMatrix_grid1D (p : ℕ) :
    (covMatrix expKernel (grid1D p)).PosDef :=
  posDef_expCovMatrix (grid1D_injective p)

/-- Positive definiteness of the 2D nodal exponential covariance matrix on `grid2D m`. -/
theorem posDef_expCovMatrix_grid2D (m : ℕ) :
    (covMatrix expKernel (grid2D m)).PosDef :=
  posDef_expCovMatrix (grid2D_injective m)

/-- Positive definiteness of the 1D nodal RBF covariance matrix (`σ ≠ 0`) on `grid1D p`. -/
theorem posDef_rbfCovMatrix_grid1D {σ : ℝ} (hσ : σ ≠ 0) (p : ℕ) :
    (covMatrix (rbfKernel σ) (grid1D p)).PosDef :=
  posDef_rbfCovMatrix hσ (grid1D_injective p)

/-- Positive definiteness of the 2D nodal RBF covariance matrix (`σ ≠ 0`) on `grid2D m`. -/
theorem posDef_rbfCovMatrix_grid2D {σ : ℝ} (hσ : σ ≠ 0) (m : ℕ) :
    (covMatrix (rbfKernel σ) (grid2D m)).PosDef :=
  posDef_rbfCovMatrix hσ (grid2D_injective m)

/-- Positive definiteness of the 1D nodal inverse quadratic covariance matrix on `grid1D p`. -/
theorem posDef_iquadCovMatrix_grid1D (p : ℕ) :
    (covMatrix iquadKernel (grid1D p)).PosDef :=
  posDef_iquadCovMatrix (grid1D_injective p)

/-- Positive definiteness of the 2D nodal inverse quadratic covariance matrix on `grid2D m`. -/
theorem posDef_iquadCovMatrix_grid2D (m : ℕ) :
    (covMatrix iquadKernel (grid2D m)).PosDef :=
  posDef_iquadCovMatrix (grid2D_injective m)

/-- Positive definiteness of the 1D nodal Matérn `3/2` covariance matrix (`0 < τ`) on `grid1D p`. -/
theorem posDef_matern32CovMatrix_grid1D {τ : ℝ} (hτ : 0 < τ) (p : ℕ) :
    (covMatrix (matern32Kernel τ) (grid1D p)).PosDef :=
  posDef_matern32CovMatrix hτ (grid1D_injective p)

/-- Positive definiteness of the 2D nodal Matérn `3/2` covariance matrix (`0 < τ`) on `grid2D m`. -/
theorem posDef_matern32CovMatrix_grid2D {τ : ℝ} (hτ : 0 < τ) (m : ℕ) :
    (covMatrix (matern32Kernel τ) (grid2D m)).PosDef :=
  posDef_matern32CovMatrix hτ (grid2D_injective m)

/-- Positive definiteness of the 1D nodal Matérn `5/2` covariance matrix (`0 < τ`) on `grid1D p`. -/
theorem posDef_matern52CovMatrix_grid1D {τ : ℝ} (hτ : 0 < τ) (p : ℕ) :
    (covMatrix (matern52Kernel τ) (grid1D p)).PosDef :=
  posDef_matern52CovMatrix hτ (grid1D_injective p)

/-- Positive definiteness of the 2D nodal Matérn `5/2` covariance matrix (`0 < τ`) on `grid2D m`. -/
theorem posDef_matern52CovMatrix_grid2D {τ : ℝ} (hτ : 0 < τ) (m : ℕ) :
    (covMatrix (matern52Kernel τ) (grid2D m)).PosDef :=
  posDef_matern52CovMatrix hτ (grid2D_injective m)

end Grids

end CovarianceMatrices

end Papers.arxiv_2502_06377
