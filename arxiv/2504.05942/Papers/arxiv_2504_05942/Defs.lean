module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaas Willems, Axel Klar, Giovanni Samaey,
   "Higher-Order Meshless Schemes for Hyperbolic Equations", arXiv:2504.05942,
   https://arxiv.org/abs/2504.05942, DOI: https://doi.org/10.1007/s10915-025-03124-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.MovingLeastSquares
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Moving Least Squares Generalised Finite Difference Foundations

This module formalizes the meshless Moving Least Squares (MLS) weights, neighbourhood stencils,
normal equations, closed-form gradient coefficients, solvability under non-collinearity,
variational optimality, and affine polynomial reproduction for Generalised Finite Difference
Methods (GFDMs) on irregular grids.

## Main declarations

* Gaussian weights & distance stencils: `gaussianWeight`, `gaussianWeight1D`,
  `gaussianWeight2D`, `ballStencil`.
* 1D linear MLS operators & exactness: `mls1DLinearDenom`, `mls1DLinearCoeff`,
  `mls1DLinearDeriv`, `mls1DLinearDenom_pos`, `sum_mls1DLinearCoeff_mul_dx`,
  `mls1DLinearDeriv_affine`.
* 2D linear MLS normal equations & closed-form coefficients: `mls2DObjective`, `mls2DSxx`,
  `mls2DSyy`, `mls2DSxy`, `mls2DDet`, `mls2DAlpha`, `mls2DBeta`, `mls2DDerivX`, `mls2DDerivY`,
  `mls2DDet_eq_half_sum_sq`, `mls2DDet_nonneg`, `mls2DDet_pos_of_noncollinear`,
  `mls2DDeriv_normalEq`, `mls2DDeriv_isLeast`, `mls2DDeriv_affine`.

## Source correspondence

`main.tex` (`arXiv:2504.05942`):
* `section:GFDMIntro` (`main.tex:69-74`): distance-threshold neighbour stencil `ballStencil`.
* `section:leastSquares` (`main.tex:75-98`), eqs. `(2)`–`(8)` (`eq:taylorExpansion`,
  `eq:minLeastSquares`, `eq:WeightFunction`, `eq:2DDerivatives`, `eq:2Dalfaij`,
  `eq:2Dbetaij`): `gaussianWeight`, `mls2DObjective`, `mls2DAlpha`, `mls2DBeta`,
  `mls2DDerivX`, `mls2DDerivY`, non-collinear solvability `mls2DDet_pos_of_noncollinear`,
  normal-equation optimality `mls2DDeriv_isLeast`, and affine reproduction `mls2DDeriv_affine`.

## Formalization notes

In `main.tex:96-97` (`eq:2Dalfaij`–`eq:2Dbetaij`), the cross-moment sum writes `w_{ij}` inside
`\sum_{k \in \mathcal{C}_i}`; `mls2DAlpha` and `mls2DBeta` use the consistent stencil weight
`w_k` inside `mls2DSxy` so that the normal equations (`main.tex:85-92`) hold. See
`Papers/arxiv_2504_05942/Errata.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2504_05942

/-! ### 1. Gaussian Weight Functions and Distance-Threshold Stencils -/

section WeightsAndStencils

/-- Exponential Gaussian weight `w(x, y) = exp(-α ‖x - y‖²)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussianWeight {d : ℕ} (α : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-α * ‖x - y‖ ^ 2)

/-- Definitional formula for `gaussianWeight`. -/
theorem gaussianWeight_def {d : ℕ} (α : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianWeight α x y = Real.exp (-α * ‖x - y‖ ^ 2) := rfl

/-- `gaussianWeight α x y` is strictly positive for all `α`, `x`, `y`. -/
theorem gaussianWeight_pos {d : ℕ} (α : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianWeight α x y :=
  Real.exp_pos _

/-- `gaussianWeight α x y` is nonnegative. -/
theorem gaussianWeight_nonneg {d : ℕ} (α : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussianWeight α x y :=
  (gaussianWeight_pos α x y).le

/-- Symmetry `gaussianWeight α x y = gaussianWeight α y x`. -/
theorem gaussianWeight_symm {d : ℕ} (α : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianWeight α x y = gaussianWeight α y x := by
  simp only [gaussianWeight_def, norm_sub_rev]

/-- At identical points `x = y`, `gaussianWeight α x x = 1`. -/
@[simp, grind =] theorem gaussianWeight_self {d : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianWeight α x x = 1 := by
  simp [gaussianWeight_def]

/-- One-dimensional Gaussian weight `w(x, y) = exp(-α (x - y)²)`. -/
noncomputable def gaussianWeight1D (α x y : ℝ) : ℝ :=
  Real.exp (-α * (x - y) ^ 2)

/-- Definitional formula for `gaussianWeight1D`. -/
theorem gaussianWeight1D_def (α x y : ℝ) :
    gaussianWeight1D α x y = Real.exp (-α * (x - y) ^ 2) := rfl

/-- `gaussianWeight1D` is strictly positive. -/
theorem gaussianWeight1D_pos (α x y : ℝ) : 0 < gaussianWeight1D α x y :=
  Real.exp_pos _

/-- Symmetry of `gaussianWeight1D`. -/
theorem gaussianWeight1D_symm (α x y : ℝ) : gaussianWeight1D α x y = gaussianWeight1D α y x := by
  simp only [gaussianWeight1D_def]; ring_nf

/-- Self-evaluation `gaussianWeight1D α x x = 1`. -/
@[simp, grind =] theorem gaussianWeight1D_self (α x : ℝ) : gaussianWeight1D α x x = 1 := by
  simp [gaussianWeight1D_def]

/-- Two-dimensional Gaussian weight `w((x₁, y₁), (x₂, y₂)) = exp(-α ((x₁ - x₂)² + (y₁ - y₂)²))`. -/
noncomputable def gaussianWeight2D (α x₁ y₁ x₂ y₂ : ℝ) : ℝ :=
  Real.exp (-α * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2))

/-- Definitional formula for `gaussianWeight2D`. -/
theorem gaussianWeight2D_def (α x₁ y₁ x₂ y₂ : ℝ) :
    gaussianWeight2D α x₁ y₁ x₂ y₂ = Real.exp (-α * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2)) := rfl

/-- `gaussianWeight2D` is strictly positive. -/
theorem gaussianWeight2D_pos (α x₁ y₁ x₂ y₂ : ℝ) : 0 < gaussianWeight2D α x₁ y₁ x₂ y₂ :=
  Real.exp_pos _

/-- Symmetry of `gaussianWeight2D`. -/
theorem gaussianWeight2D_symm (α x₁ y₁ x₂ y₂ : ℝ) :
    gaussianWeight2D α x₁ y₁ x₂ y₂ = gaussianWeight2D α x₂ y₂ x₁ y₁ := by
  simp only [gaussianWeight2D_def]; ring_nf

/-- Self-evaluation `gaussianWeight2D α x y x y = 1`. -/
@[simp, grind =] theorem gaussianWeight2D_self (α x y : ℝ) : gaussianWeight2D α x y x y = 1 := by
  simp [gaussianWeight2D_def]

/-- Distance-threshold neighbourhood stencil `C_i = {j ≠ i | dist (x i) (x j) < hmax}`. -/
noncomputable def ballStencil {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (hmax : ℝ) (i : ι) : Finset ι :=
  Finset.univ.filter fun j ↦ j ≠ i ∧ dist (x i) (x j) < hmax

/-- Membership characterization for `ballStencil`. -/
@[simp, grind =] theorem mem_ballStencil_iff {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (hmax : ℝ) (i j : ι) :
    j ∈ ballStencil x hmax i ↔ j ≠ i ∧ dist (x i) (x j) < hmax := by
  simp [ballStencil]

/-- A point is never a member of its own `ballStencil`. -/
theorem not_mem_ballStencil_self {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (hmax : ℝ) (i : ι) :
    i ∉ ballStencil x hmax i := by
  simp

/-- Symmetry of the distance-threshold neighbourhood relation `j ∈ C_i ↔ i ∈ C_j`. -/
theorem ballStencil_symm {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (hmax : ℝ) (i j : ι) :
    j ∈ ballStencil x hmax i ↔ i ∈ ballStencil x hmax j := by
  simp only [mem_ballStencil_iff, ne_comm, dist_comm]

end WeightsAndStencils

/-! ### 2. One-Dimensional Linear Moving Least Squares -/

section LinearMLS1D

variable {ι : Type*}

/-- Weighted second-moment denominator `∑_{k ∈ C} w_k (x_k - x_i)²` for 1D linear MLS. -/
def mls1DLinearDenom (x w : ι → ℝ) (C : Finset ι) (i : ι) : ℝ :=
  ∑ k ∈ C, w k * (x k - x i) ^ 2

/-- Definitional formula for `mls1DLinearDenom`. -/
theorem mls1DLinearDenom_def (x w : ι → ℝ) (C : Finset ι) (i : ι) :
    mls1DLinearDenom x w C i = ∑ k ∈ C, w k * (x k - x i) ^ 2 := rfl

/-- `mls1DLinearDenom` is nonnegative whenever stencil weights are nonnegative. -/
theorem mls1DLinearDenom_nonneg {x w : ι → ℝ} {C : Finset ι} (hw : ∀ k ∈ C, 0 ≤ w k) (i : ι) :
    0 ≤ mls1DLinearDenom x w C i :=
  Finset.sum_nonneg fun k hk ↦ mul_nonneg (hw k hk) (sq_nonneg _)

/-- `mls1DLinearDenom` is strictly positive whenever stencil weights are positive and at least
one neighbour has `x k ≠ x i`. -/
theorem mls1DLinearDenom_pos {x w : ι → ℝ} {C : Finset ι} (hw : ∀ k ∈ C, 0 < w k) {i : ι}
    (hex : ∃ k ∈ C, x k ≠ x i) : 0 < mls1DLinearDenom x w C i := by
  obtain ⟨k₀, hk₀, hne⟩ := hex
  refine Finset.sum_pos' (fun k hk ↦ mul_nonneg (hw k hk).le (sq_nonneg _)) ⟨k₀, hk₀, ?_⟩
  exact mul_pos (hw k₀ hk₀) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

/-- 1D linear MLS first-derivative coefficient `w_j (x_j - x_i) / ∑_{k ∈ C} w_k (x_k - x_i)²`. -/
noncomputable def mls1DLinearCoeff (x w : ι → ℝ) (C : Finset ι) (i j : ι) : ℝ :=
  w j * (x j - x i) / mls1DLinearDenom x w C i

/-- Definitional formula for `mls1DLinearCoeff`. -/
theorem mls1DLinearCoeff_def (x w : ι → ℝ) (C : Finset ι) (i j : ι) :
    mls1DLinearCoeff x w C i j = w j * (x j - x i) / mls1DLinearDenom x w C i := rfl

/-- 1D linear MLS discrete spatial derivative `∑_{j ∈ C} coeff_{ij} (u_j - u_i)`. -/
noncomputable def mls1DLinearDeriv (x w u : ι → ℝ) (C : Finset ι) (i : ι) : ℝ :=
  ∑ j ∈ C, mls1DLinearCoeff x w C i j * (u j - u i)

/-- Definitional formula for `mls1DLinearDeriv`. -/
theorem mls1DLinearDeriv_def (x w u : ι → ℝ) (C : Finset ι) (i : ι) :
    mls1DLinearDeriv x w u C i = ∑ j ∈ C, mls1DLinearCoeff x w C i j * (u j - u i) := rfl

/-- First-moment reproduction `∑_{j ∈ C} mls1DLinearCoeff x w C i j * (x j - x i) = 1`. -/
theorem sum_mls1DLinearCoeff_mul_dx {x w : ι → ℝ} {C : Finset ι} {i : ι}
    (hden : mls1DLinearDenom x w C i ≠ 0) :
    ∑ j ∈ C, mls1DLinearCoeff x w C i j * (x j - x i) = 1 := by
  have hterm : ∀ j ∈ C,
      mls1DLinearCoeff x w C i j * (x j - x i) =
        (w j * (x j - x i) ^ 2) / mls1DLinearDenom x w C i := fun j _ ↦ by
    rw [mls1DLinearCoeff_def]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← mls1DLinearDenom_def, div_self hden]

/-- Exact reproduction of the first derivative `c₁` on any 1D affine function `c₀ + c₁ * x`. -/
theorem mls1DLinearDeriv_affine {x w : ι → ℝ} {C : Finset ι} {i : ι}
    (hden : mls1DLinearDenom x w C i ≠ 0) (c₀ c₁ : ℝ) :
    mls1DLinearDeriv x w (fun k ↦ c₀ + c₁ * x k) C i = c₁ := by
  rw [mls1DLinearDeriv_def]
  have hterm : ∀ j ∈ C,
      mls1DLinearCoeff x w C i j * ((c₀ + c₁ * x j) - (c₀ + c₁ * x i)) =
        c₁ * (mls1DLinearCoeff x w C i j * (x j - x i)) := fun j _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_mls1DLinearCoeff_mul_dx hden, mul_one]

end LinearMLS1D

/-! ### 3. Two-Dimensional Linear Moving Least Squares Normal Equations and Reproduction -/

section LinearMLS2D

variable {ι : Type*}

/-- Weighted least-squares Taylor residual objective in 2D (`eq:minLeastSquares`). -/
def mls2DObjective (x y w u : ι → ℝ) (C : Finset ι) (i : ι) (ux uy : ℝ) : ℝ :=
  ∑ j ∈ C, w j * (u j - u i - (x j - x i) * ux - (y j - y i) * uy) ^ 2

/-- Definitional formula for `mls2DObjective`. -/
theorem mls2DObjective_def (x y w u : ι → ℝ) (C : Finset ι) (i : ι) (ux uy : ℝ) :
    mls2DObjective x y w u C i ux uy =
      ∑ j ∈ C, w j * (u j - u i - (x j - x i) * ux - (y j - y i) * uy) ^ 2 := rfl

/-- Weighted `Δx²` moment `∑_{k ∈ C} w_k (x_k - x_i)²`. -/
def mls2DSxx (x w : ι → ℝ) (C : Finset ι) (i : ι) : ℝ :=
  ∑ k ∈ C, w k * (x k - x i) ^ 2

/-- Weighted `Δy²` moment `∑_{k ∈ C} w_k (y_k - y_i)²`. -/
def mls2DSyy (y w : ι → ℝ) (C : Finset ι) (i : ι) : ℝ :=
  ∑ k ∈ C, w k * (y k - y i) ^ 2

/-- Weighted cross-moment `∑_{k ∈ C} w_k (x_k - x_i) (y_k - y_i)`. -/
def mls2DSxy (x y w : ι → ℝ) (C : Finset ι) (i : ι) : ℝ :=
  ∑ k ∈ C, w k * (x k - x i) * (y k - y i)

/-- Determinant `S_xx S_yy - S_xy²` of the 2D MLS normal-equation matrix. -/
def mls2DDet (x y w : ι → ℝ) (C : Finset ι) (i : ι) : ℝ :=
  mls2DSxx x w C i * mls2DSyy y w C i - (mls2DSxy x y w C i) ^ 2

/-- Definitional formula for `mls2DDet`. -/
theorem mls2DDet_def (x y w : ι → ℝ) (C : Finset ι) (i : ι) :
    mls2DDet x y w C i =
      mls2DSxx x w C i * mls2DSyy y w C i - (mls2DSxy x y w C i) ^ 2 := rfl

/-- Lagrange-Cauchy-Schwarz double-sum identity for `2 * mls2DDet`. -/
theorem mls2DDet_eq_half_sum_sq (x y w : ι → ℝ) (C : Finset ι) (i : ι) :
    2 * mls2DDet x y w C i =
      ∑ j ∈ C, ∑ k ∈ C,
        w j * w k * ((x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)) ^ 2 := by
  have h1 : mls2DSxx x w C i * mls2DSyy y w C i =
      ∑ j ∈ C, ∑ k ∈ C, w j * w k * (x j - x i) ^ 2 * (y k - y i) ^ 2 := by
    rw [mls2DSxx, mls2DSyy, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : mls2DSyy y w C i * mls2DSxx x w C i =
      ∑ j ∈ C, ∑ k ∈ C, w j * w k * (y j - y i) ^ 2 * (x k - x i) ^ 2 := by
    rw [mls2DSyy, mls2DSxx, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h3 : (mls2DSxy x y w C i) ^ 2 =
      ∑ j ∈ C, ∑ k ∈ C,
        w j * w k * (x j - x i) * (y j - y i) * (x k - x i) * (y k - y i) := by
    rw [sq, mls2DSxy, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hdet : 2 * mls2DDet x y w C i =
      mls2DSxx x w C i * mls2DSyy y w C i + mls2DSyy y w C i * mls2DSxx x w C i -
        2 * (mls2DSxy x y w C i) ^ 2 := by
    rw [mls2DDet_def]; ring
  rw [hdet, h1, h2, h3, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- `mls2DDet` is nonnegative whenever stencil weights are nonnegative. -/
theorem mls2DDet_nonneg {x y w : ι → ℝ} {C : Finset ι} (hw : ∀ j ∈ C, 0 ≤ w j) (i : ι) :
    0 ≤ mls2DDet x y w C i := by
  have h2 : 0 ≤ 2 * mls2DDet x y w C i := by
    rw [mls2DDet_eq_half_sum_sq]
    exact Finset.sum_nonneg fun j hj ↦ Finset.sum_nonneg fun k hk ↦
      mul_nonneg (mul_nonneg (hw j hj) (hw k hk)) (sq_nonneg _)
  linarith

/-- **Non-collinear solvability (`main.tex:98`)**: `mls2DDet` is strictly positive whenever stencil
weights are positive and `C` contains two neighbours whose displacement vectors from `(x i, y i)`
are not collinear. -/
theorem mls2DDet_pos_of_noncollinear {x y w : ι → ℝ} {C : Finset ι} (hw : ∀ j ∈ C, 0 < w j)
    {i : ι}
    (hnc : ∃ j₁ ∈ C, ∃ j₂ ∈ C,
      (x j₁ - x i) * (y j₂ - y i) ≠ (y j₁ - y i) * (x j₂ - x i)) :
    0 < mls2DDet x y w C i := by
  obtain ⟨j₁, hj₁, j₂, hj₂, hdet⟩ := hnc
  have h2 : 0 < 2 * mls2DDet x y w C i := by
    rw [mls2DDet_eq_half_sum_sq]
    refine Finset.sum_pos' (fun j hj ↦ Finset.sum_nonneg fun k hk ↦
      mul_nonneg (mul_nonneg (hw j hj).le (hw k hk).le) (sq_nonneg _)) ⟨j₁, hj₁, ?_⟩
    refine Finset.sum_pos' (fun k hk ↦
      mul_nonneg (mul_nonneg (hw j₁ hj₁).le (hw k hk).le) (sq_nonneg _)) ⟨j₂, hj₂, ?_⟩
    exact mul_pos (mul_pos (hw j₁ hj₁) (hw j₂ hj₂)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hdet))
  linarith

/-- Closed-form 2D MLS `x`-derivative weight `α_{ij}` (`eq:2Dalfaij`). -/
noncomputable def mls2DAlpha (x y w : ι → ℝ) (C : Finset ι) (i j : ι) : ℝ :=
  (mls2DSyy y w C i * (w j * (x j - x i)) - mls2DSxy x y w C i * (w j * (y j - y i))) /
    mls2DDet x y w C i

/-- Definitional formula for `mls2DAlpha`. -/
theorem mls2DAlpha_def (x y w : ι → ℝ) (C : Finset ι) (i j : ι) :
    mls2DAlpha x y w C i j =
      (mls2DSyy y w C i * (w j * (x j - x i)) - mls2DSxy x y w C i * (w j * (y j - y i))) /
        mls2DDet x y w C i := rfl

/-- Closed-form 2D MLS `y`-derivative weight `β_{ij}` (`eq:2Dbetaij`). -/
noncomputable def mls2DBeta (x y w : ι → ℝ) (C : Finset ι) (i j : ι) : ℝ :=
  (mls2DSxx x w C i * (w j * (y j - y i)) - mls2DSxy x y w C i * (w j * (x j - x i))) /
    mls2DDet x y w C i

/-- Definitional formula for `mls2DBeta`. -/
theorem mls2DBeta_def (x y w : ι → ℝ) (C : Finset ι) (i j : ι) :
    mls2DBeta x y w C i j =
      (mls2DSxx x w C i * (w j * (y j - y i)) - mls2DSxy x y w C i * (w j * (x j - x i))) /
        mls2DDet x y w C i := rfl

/-- 2D MLS approximation `∂_x \tilde{u}_i = ∑_{j ∈ C} α_{ij} (u_j - u_i)` (`eq:2DDerivatives`). -/
noncomputable def mls2DDerivX (x y w u : ι → ℝ) (C : Finset ι) (i : ι) : ℝ :=
  ∑ j ∈ C, mls2DAlpha x y w C i j * (u j - u i)

/-- Definitional formula for `mls2DDerivX`. -/
theorem mls2DDerivX_def (x y w u : ι → ℝ) (C : Finset ι) (i : ι) :
    mls2DDerivX x y w u C i = ∑ j ∈ C, mls2DAlpha x y w C i j * (u j - u i) := rfl

/-- 2D MLS approximation `∂_y \tilde{u}_i = ∑_{j ∈ C} β_{ij} (u_j - u_i)` (`eq:2DDerivatives`). -/
noncomputable def mls2DDerivY (x y w u : ι → ℝ) (C : Finset ι) (i : ι) : ℝ :=
  ∑ j ∈ C, mls2DBeta x y w C i j * (u j - u i)

/-- Definitional formula for `mls2DDerivY`. -/
theorem mls2DDerivY_def (x y w u : ι → ℝ) (C : Finset ι) (i : ι) :
    mls2DDerivY x y w u C i = ∑ j ∈ C, mls2DBeta x y w C i j * (u j - u i) := rfl

/-- First-moment reproduction `∑_{j ∈ C} α_{ij} (x_j - x_i) = 1`. -/
theorem sum_mls2DAlpha_mul_dx {x y w : ι → ℝ} {C : Finset ι} {i : ι}
    (hdet : mls2DDet x y w C i ≠ 0) :
    ∑ j ∈ C, mls2DAlpha x y w C i j * (x j - x i) = 1 := by
  have hterm : ∀ j ∈ C,
      mls2DAlpha x y w C i j * (x j - x i) =
        (mls2DSyy y w C i * (w j * (x j - x i) ^ 2) -
          mls2DSxy x y w C i * (w j * (x j - x i) * (y j - y i))) /
          mls2DDet x y w C i := fun j _ ↦ by
    rw [mls2DAlpha_def]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← mls2DSxx, ← mls2DSxy]
  have hnum : mls2DSyy y w C i * mls2DSxx x w C i -
      mls2DSxy x y w C i * mls2DSxy x y w C i = mls2DDet x y w C i := by
    rw [mls2DDet_def]; ring
  rw [hnum, div_self hdet]

/-- Cross-moment annihilation `∑_{j ∈ C} α_{ij} (y_j - y_i) = 0`. -/
theorem sum_mls2DAlpha_mul_dy (x y w : ι → ℝ) (C : Finset ι) (i : ι) :
    ∑ j ∈ C, mls2DAlpha x y w C i j * (y j - y i) = 0 := by
  have hterm : ∀ j ∈ C,
      mls2DAlpha x y w C i j * (y j - y i) =
        (mls2DSyy y w C i * (w j * (x j - x i) * (y j - y i)) -
          mls2DSxy x y w C i * (w j * (y j - y i) ^ 2)) /
          mls2DDet x y w C i := fun j _ ↦ by
    rw [mls2DAlpha_def]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← mls2DSxy, ← mls2DSyy]
  have hnum : mls2DSyy y w C i * mls2DSxy x y w C i -
      mls2DSxy x y w C i * mls2DSyy y w C i = 0 := by ring
  rw [hnum, zero_div]

/-- Cross-moment annihilation `∑_{j ∈ C} β_{ij} (x_j - x_i) = 0`. -/
theorem sum_mls2DBeta_mul_dx (x y w : ι → ℝ) (C : Finset ι) (i : ι) :
    ∑ j ∈ C, mls2DBeta x y w C i j * (x j - x i) = 0 := by
  have hterm : ∀ j ∈ C,
      mls2DBeta x y w C i j * (x j - x i) =
        (mls2DSxx x w C i * (w j * (x j - x i) * (y j - y i)) -
          mls2DSxy x y w C i * (w j * (x j - x i) ^ 2)) /
          mls2DDet x y w C i := fun j _ ↦ by
    rw [mls2DBeta_def]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← mls2DSxy, ← mls2DSxx]
  have hnum : mls2DSxx x w C i * mls2DSxy x y w C i -
      mls2DSxy x y w C i * mls2DSxx x w C i = 0 := by ring
  rw [hnum, zero_div]

/-- First-moment reproduction `∑_{j ∈ C} β_{ij} (y_j - y_i) = 1`. -/
theorem sum_mls2DBeta_mul_dy {x y w : ι → ℝ} {C : Finset ι} {i : ι}
    (hdet : mls2DDet x y w C i ≠ 0) :
    ∑ j ∈ C, mls2DBeta x y w C i j * (y j - y i) = 1 := by
  have hterm : ∀ j ∈ C,
      mls2DBeta x y w C i j * (y j - y i) =
        (mls2DSxx x w C i * (w j * (y j - y i) ^ 2) -
          mls2DSxy x y w C i * (w j * (x j - x i) * (y j - y i))) /
          mls2DDet x y w C i := fun j _ ↦ by
    rw [mls2DBeta_def]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← mls2DSyy, ← mls2DSxy]
  have hnum : mls2DSxx x w C i * mls2DSyy y w C i -
      mls2DSxy x y w C i * mls2DSxy x y w C i = mls2DDet x y w C i := by
    rw [mls2DDet_def]; ring
  rw [hnum, div_self hdet]

/-- **2D Normal equations (`main.tex:85-92`)**: `(mls2DDerivX, mls2DDerivY)` satisfies the 2×2
weighted least-squares normal system whenever `mls2DDet ≠ 0`. -/
theorem mls2DDeriv_normalEq {x y w : ι → ℝ} (u : ι → ℝ) {C : Finset ι} {i : ι}
    (hdet : mls2DDet x y w C i ≠ 0) :
    mls2DSxx x w C i * mls2DDerivX x y w u C i +
        mls2DSxy x y w C i * mls2DDerivY x y w u C i =
      ∑ j ∈ C, w j * (x j - x i) * (u j - u i) ∧
    mls2DSxy x y w C i * mls2DDerivX x y w u C i +
        mls2DSyy y w C i * mls2DDerivY x y w u C i =
      ∑ j ∈ C, w j * (y j - y i) * (u j - u i) := by
  constructor
  · rw [mls2DDerivX_def, mls2DDerivY_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ C,
        mls2DSxx x w C i * (mls2DAlpha x y w C i j * (u j - u i)) +
          mls2DSxy x y w C i * (mls2DBeta x y w C i j * (u j - u i)) =
        (mls2DDet x y w C i / mls2DDet x y w C i) *
          (w j * (x j - x i) * (u j - u i)) := fun j _ ↦ by
      rw [mls2DAlpha_def, mls2DBeta_def, mls2DDet_def]; ring
    rw [Finset.sum_congr rfl hterm, div_self hdet]
    exact Finset.sum_congr rfl fun j _ ↦ one_mul _
  · rw [mls2DDerivX_def, mls2DDerivY_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ C,
        mls2DSxy x y w C i * (mls2DAlpha x y w C i j * (u j - u i)) +
          mls2DSyy y w C i * (mls2DBeta x y w C i j * (u j - u i)) =
        (mls2DDet x y w C i / mls2DDet x y w C i) *
          (w j * (y j - y i) * (u j - u i)) := fun j _ ↦ by
      rw [mls2DAlpha_def, mls2DBeta_def, mls2DDet_def]; ring
    rw [Finset.sum_congr rfl hterm, div_self hdet]
    exact Finset.sum_congr rfl fun j _ ↦ one_mul _

/-- **Variational optimality (`eq:minLeastSquares`)**: `(mls2DDerivX, mls2DDerivY)` globally
minimizes `mls2DObjective x y w u C i` over all `(ux, uy) ∈ ℝ × ℝ`. -/
theorem mls2DDeriv_isLeast {x y w : ι → ℝ} (u : ι → ℝ) {C : Finset ι}
    (hw : ∀ j ∈ C, 0 ≤ w j) {i : ι} (hdet : mls2DDet x y w C i ≠ 0) (ux uy : ℝ) :
    mls2DObjective x y w u C i (mls2DDerivX x y w u C i) (mls2DDerivY x y w u C i) ≤
      mls2DObjective x y w u C i ux uy := by
  set ux0 := mls2DDerivX x y w u C i
  set uy0 := mls2DDerivY x y w u C i
  set dx := ux - ux0
  set dy := uy - uy0
  obtain ⟨hnx, hny⟩ := mls2DDeriv_normalEq u hdet
  change mls2DSxx x w C i * ux0 + mls2DSxy x y w C i * uy0 =
    ∑ j ∈ C, w j * (x j - x i) * (u j - u i) at hnx
  change mls2DSxy x y w C i * ux0 + mls2DSyy y w C i * uy0 =
    ∑ j ∈ C, w j * (y j - y i) * (u j - u i) at hny
  have hcross_x : ∑ j ∈ C,
      w j * (u j - u i - (x j - x i) * ux0 - (y j - y i) * uy0) * (x j - x i) = 0 := by
    have hrew : ∀ j ∈ C,
        w j * (u j - u i - (x j - x i) * ux0 - (y j - y i) * uy0) * (x j - x i) =
          w j * (x j - x i) * (u j - u i) -
            (ux0 * (w j * (x j - x i) ^ 2) + uy0 * (w j * (x j - x i) * (y j - y i))) :=
      fun j _ ↦ by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    change ∑ j ∈ C, w j * (x j - x i) * (u j - u i) -
      (ux0 * mls2DSxx x w C i + uy0 * mls2DSxy x y w C i) = 0
    linarith
  have hcross_y : ∑ j ∈ C,
      w j * (u j - u i - (x j - x i) * ux0 - (y j - y i) * uy0) * (y j - y i) = 0 := by
    have hrew : ∀ j ∈ C,
        w j * (u j - u i - (x j - x i) * ux0 - (y j - y i) * uy0) * (y j - y i) =
          w j * (y j - y i) * (u j - u i) -
            (ux0 * (w j * (x j - x i) * (y j - y i)) + uy0 * (w j * (y j - y i) ^ 2)) :=
      fun j _ ↦ by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    change ∑ j ∈ C, w j * (y j - y i) * (u j - u i) -
      (ux0 * mls2DSxy x y w C i + uy0 * mls2DSyy y w C i) = 0
    linarith
  have hexpand : mls2DObjective x y w u C i ux uy =
      mls2DObjective x y w u C i ux0 uy0 +
        ∑ j ∈ C, w j * ((x j - x i) * dx + (y j - y i) * dy) ^ 2 := by
    rw [mls2DObjective_def, mls2DObjective_def, ← Finset.sum_add_distrib]
    have hsplit : ∀ j ∈ C,
        w j * (u j - u i - (x j - x i) * ux - (y j - y i) * uy) ^ 2 =
          (w j * (u j - u i - (x j - x i) * ux0 - (y j - y i) * uy0) ^ 2 +
            w j * ((x j - x i) * dx + (y j - y i) * dy) ^ 2) -
          (2 * dx * (w j * (u j - u i - (x j - x i) * ux0 - (y j - y i) * uy0) * (x j - x i)) +
           2 * dy * (w j * (u j - u i - (x j - x i) * ux0 - (y j - y i) * uy0) * (y j - y i))) :=
      fun j _ ↦ by dsimp [dx, dy]; ring
    have hlin : ∑ j ∈ C,
        (2 * dx * (w j * (u j - u i - (x j - x i) * ux0 - (y j - y i) * uy0) * (x j - x i)) +
         2 * dy * (w j * (u j - u i - (x j - x i) * ux0 - (y j - y i) * uy0) * (y j - y i))) =
        0 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcross_x, hcross_y]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, hlin]
    ring
  rw [hexpand]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun j hj ↦ mul_nonneg (hw j hj) (sq_nonneg _))

/-- Exact reproduction of the gradient `(cx, cy)` on any 2D affine function
`c₀ + cx * x + cy * y`. -/
theorem mls2DDeriv_affine {x y w : ι → ℝ} {C : Finset ι} {i : ι}
    (hdet : mls2DDet x y w C i ≠ 0) (c₀ cx cy : ℝ) :
    mls2DDerivX x y w (fun k ↦ c₀ + cx * x k + cy * y k) C i = cx ∧
    mls2DDerivY x y w (fun k ↦ c₀ + cx * x k + cy * y k) C i = cy := by
  constructor
  · rw [mls2DDerivX_def]
    have hterm : ∀ j ∈ C,
        mls2DAlpha x y w C i j * ((c₀ + cx * x j + cy * y j) - (c₀ + cx * x i + cy * y i)) =
          cx * (mls2DAlpha x y w C i j * (x j - x i)) +
          cy * (mls2DAlpha x y w C i j * (y j - y i)) := fun j _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_mls2DAlpha_mul_dx hdet, sum_mls2DAlpha_mul_dy]
    ring
  · rw [mls2DDerivY_def]
    have hterm : ∀ j ∈ C,
        mls2DBeta x y w C i j * ((c₀ + cx * x j + cy * y j) - (c₀ + cx * x i + cy * y i)) =
          cx * (mls2DBeta x y w C i j * (x j - x i)) +
          cy * (mls2DBeta x y w C i j * (y j - y i)) := fun j _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_mls2DBeta_mul_dx, sum_mls2DBeta_mul_dy hdet]
    ring

/-- Bridge identifying `mls2DObjective` on centered data with `MovingLeastSquares.stdError`
on `α = C` with coordinate-difference basis `(x j - x i, y j - y i)`. -/
theorem mls2DObjective_eq_stdError {C : Finset ι} (x y w u : ι → ℝ) (i : ι) (ux uy : ℝ) :
    mls2DObjective x y w u C i ux uy =
      MovingLeastSquares.stdError
        (Fin.cases (motive := fun _ : Fin 2 ↦ C → ℝ)
          (fun j ↦ x j.1 - x i) (fun _ j ↦ y j.1 - y i))
        (fun j : C ↦ j)
        (fun j : C ↦ w j.1)
        (fun j : C ↦ u j.1 - u i)
        (Fin.cases (motive := fun _ : Fin 2 ↦ ℝ) ux (fun _ ↦ uy)) := by
  rw [mls2DObjective_def, MovingLeastSquares.stdError_def, ← Finset.sum_coe_sort C]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two, Fin.cases_zero, Fin.cases_zero,
    show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ, Fin.cases_succ]
  ring

end LinearMLS2D

end Papers.arxiv_2504_05942
