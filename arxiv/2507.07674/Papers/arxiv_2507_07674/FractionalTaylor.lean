module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Barsha Shaw and Md Abu Talhamainuddin Ansary,
"An Adaptive Order Caputo Fractional Gradient Descent Method for Multi-objective Optimization
Problems", arXiv:2507.07674 (v1), https://arxiv.org/abs/2507.07674. Original paper copyright (c)
2025 Barsha Shaw and Md Abu Talhamainuddin Ansary, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2507_07674.TwoSidedCaputo

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Smoothed Fractional Gradients and Quadratic Taylor Theory (`arxiv-2507.07674`)

Develops the multivariate Caputo and smoothed Caputo fractional gradient operators on
`EuclideanSpace ℝ ι`, the quadratic Taylor expansion analysis underlying the modified Caputo
Taylor smoothing, Section 2 Example 1, and compiling counterexamples clarifying statement
discrepancies in `AOCFGD.tex` (`arXiv:2507.07674v1`):

- **Multivariate Caputo and smoothed Caputo gradients**: `euclideanCoordSlice`, `caputoGradOrder`,
  `caputoGrad`, `taylorSmoothingCoeff`, `tikhonovWeight`, and `smoothedCaputoGrad`.
- **Quadratic Taylor smoothing (`\label{thm1}`)**: `quadraticTaylorObj`,
  `paperSmoothedTaylorObj`, `diagTikhonovTaylorObj`, Fréchet derivative and gradient of
  `quadraticTaylorObj`, and sharp repaired smoothing identities
  (`smoothedCaputoGrad_quadraticTaylorObj`, `smoothedCaputoGrad_eq_gradient_diagTikhonovTaylorObj`,
  `smoothedCaputoGrad_eq_gradient_paperSmoothedTaylorObj_of_isDiag`,
  `smoothedCaputoGrad_eq_gradient_of_tikhonovWeight_eq_zero`).
- **Section 2 Example 1 and counterexamples**: `exampleOneObj`, critical point and Caputo
  gradient nonvanishing (`caputoGrad_exampleOneObj_critical_ne_zero`), `tikhonovWeight` range
  counterexample (`tikhonovWeight_one_half_one_third`), and Lemma 2.1 counterexamples
  (`caputoGrad_paperSmoothedTaylorObj_ne_smoothedCaputoGrad`,
  `smoothedCaputoGrad_ne_gradient_paperSmoothedTaylorObj_nonDiag`).

## Main declarations

- `Papers.arxiv_2507_07674.euclideanCoordSlice`,
  `Papers.arxiv_2507_07674.caputoGradOrder`,
  `Papers.arxiv_2507_07674.caputoGrad`,
  `Papers.arxiv_2507_07674.taylorSmoothingCoeff`,
  `Papers.arxiv_2507_07674.tikhonovWeight`,
  `Papers.arxiv_2507_07674.smoothedCaputoGrad`.
- `Papers.arxiv_2507_07674.exampleOneObj`,
  `Papers.arxiv_2507_07674.gradient_exampleOneObj_eq_zero_iff`,
  `Papers.arxiv_2507_07674.exampleOneObj_critical_val`,
  `Papers.arxiv_2507_07674.caputoGrad_exampleOneObj_critical_ne_zero`.
- `Papers.arxiv_2507_07674.quadraticTaylorObj`,
  `Papers.arxiv_2507_07674.paperSmoothedTaylorObj`,
  `Papers.arxiv_2507_07674.diagTikhonovTaylorObj`,
  `Papers.arxiv_2507_07674.hasFDerivAt_quadraticTaylorObj`,
  `Papers.arxiv_2507_07674.gradient_quadraticTaylorObj`,
  `Papers.arxiv_2507_07674.smoothedCaputoGrad_quadraticTaylorObj`,
  `Papers.arxiv_2507_07674.smoothedCaputoGrad_eq_gradient_diagTikhonovTaylorObj`,
  `Papers.arxiv_2507_07674.smoothedCaputoGrad_eq_gradient_paperSmoothedTaylorObj_of_isDiag`,
  `Papers.arxiv_2507_07674.smoothedCaputoGrad_eq_gradient_of_tikhonovWeight_eq_zero`.
- `Papers.arxiv_2507_07674.caputoGrad_paperSmoothedTaylorObj_ne_smoothedCaputoGrad`,
  `Papers.arxiv_2507_07674.smoothedCaputoGrad_ne_gradient_paperSmoothedTaylorObj_nonDiag`.

## Source correspondence

* `AOCFGD.tex` (`arXiv:2507.07674v1`):
  - Section 2 (`\label{sec2}`, lines 97–104, 311): `caputoGradOrder`, `caputoGrad`,
    `smoothedCaputoGrad`.
  - Section 2, Example 1 (lines 106–111): `exampleOneObj`,
    `gradient_exampleOneObj_eq_zero_iff`, `exampleOneObj_critical_val`,
    `caputoGrad_exampleOneObj_critical_ne_zero`.
  - Section 2, Lemma 2.1 (`\label{thm1}`, lines 113–125): `taylorSmoothingCoeff`,
    `quadraticTaylorObj`, `paperSmoothedTaylorObj`, `diagTikhonovTaylorObj`,
    `smoothedCaputoGrad_quadraticTaylorObj`,
    `smoothedCaputoGrad_eq_gradient_diagTikhonovTaylorObj`,
    `smoothedCaputoGrad_eq_gradient_paperSmoothedTaylorObj_of_isDiag`,
    `smoothedCaputoGrad_eq_gradient_of_tikhonovWeight_eq_zero`.
  - Section 2, Tikhonov sequence definition (lines 132–135, 289): `tikhonovWeight`,
    `tikhonovWeight_nonneg`, `tikhonovWeight_one_half_one_third`.

-/

@[expose] public section

namespace Papers.arxiv_2507_07674

open Filter Set
open scoped Matrix RealInnerProductSpace

/-! ### Multivariate Caputo and Smoothed Caputo Fractional Gradients -/

section MultivariateGrad

/-- Replace the `i`-th coordinate of `x : EuclideanSpace ℝ ι` by `t : ℝ`. -/
noncomputable def euclideanCoordSlice {ι : Type*} [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) (i : ι) (t : ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (Function.update x.ofLp i t)

/-- Definitional unfolding of `euclideanCoordSlice`. -/
lemma euclideanCoordSlice_def {ι : Type*} [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) (i : ι) (t : ℝ) :
    euclideanCoordSlice x i t = WithLp.toLp 2 (Function.update x.ofLp i t) := rfl

@[simp, grind =] theorem euclideanCoordSlice_apply_same {ι : Type*} [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) (i : ι) (t : ℝ) :
    euclideanCoordSlice x i t i = t := by
  simp [euclideanCoordSlice_def]

@[simp, grind =] theorem euclideanCoordSlice_apply_of_ne {ι : Type*} [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) {i j : ι} (h : j ≠ i) (t : ℝ) :
    euclideanCoordSlice x i t j = x j := by
  simp [euclideanCoordSlice_def, h]

@[simp, grind =] theorem euclideanCoordSlice_self {ι : Type*} [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) (i : ι) :
    euclideanCoordSlice x i (x i) = x := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Higher-order multivariate Caputo fractional gradient of integer ceiling `n` and order `α`
anchored at `c : EuclideanSpace ℝ ι`. -/
noncomputable def caputoGradOrder {ι : Type*} [DecidableEq ι] (n : ℕ) (α : ℝ)
    (c : EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦
    twoSidedCaputoDerivOrder n α (c i) (fun t ↦ f (euclideanCoordSlice x i t)) (x i)

/-- Definitional unfolding of `caputoGradOrder`. -/
lemma caputoGradOrder_def {ι : Type*} [DecidableEq ι] (n : ℕ) (α : ℝ)
    (c : EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    caputoGradOrder n α c f x = WithLp.toLp 2 fun i ↦
      twoSidedCaputoDerivOrder n α (c i) (fun t ↦ f (euclideanCoordSlice x i t)) (x i) := rfl

@[simp, grind =] theorem caputoGradOrder_apply {ι : Type*} [DecidableEq ι] (n : ℕ) (α : ℝ)
    (c : EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    caputoGradOrder n α c f x i =
      twoSidedCaputoDerivOrder n α (c i) (fun t ↦ f (euclideanCoordSlice x i t)) (x i) := rfl

/-- Multivariate Caputo fractional gradient of order `α` anchored at `c : EuclideanSpace ℝ ι`. -/
noncomputable def caputoGrad {ι : Type*} [DecidableEq ι] (α : ℝ)
    (c : EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  caputoGradOrder 1 α c f x

/-- Definitional unfolding of `caputoGrad`. -/
lemma caputoGrad_def {ι : Type*} [DecidableEq ι] (α : ℝ)
    (c : EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    caputoGrad α c f x = caputoGradOrder 1 α c f x := rfl

@[simp, grind =] theorem caputoGrad_apply {ι : Type*} [DecidableEq ι] (α : ℝ)
    (c : EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    caputoGrad α c f x i =
      twoSidedCaputoDerivOrder 1 α (c i) (fun t ↦ f (euclideanCoordSlice x i t)) (x i) := rfl

/-- Coordinate-projection evaluation of `caputoGrad` on `y ↦ y i`. -/
theorem caputoGrad_coord_apply {ι : Type*} [DecidableEq ι] (α : ℝ)
    (c x : EuclideanSpace ℝ ι) (i : ι) :
    caputoGrad α c (fun y ↦ y i) x i = twoSidedCaputoDerivOrder 1 α (c i) (id : ℝ → ℝ) (x i) := by
  simp only [caputoGrad_apply, euclideanCoordSlice_apply_same]; rfl

/-- Fractional Taylor smoothing coefficient
`C_{2, α, β} = Γ(2 - α) Γ(2) / Γ(3 - α) + β`. -/
noncomputable def taylorSmoothingCoeff (α β : ℝ) : ℝ :=
  Real.Gamma (2 - α) * Real.Gamma 2 / Real.Gamma (3 - α) + β

/-- Definitional unfolding of `taylorSmoothingCoeff`. -/
lemma taylorSmoothingCoeff_def (α β : ℝ) :
    taylorSmoothingCoeff α β =
      Real.Gamma (2 - α) * Real.Gamma 2 / Real.Gamma (3 - α) + β := rfl

/-- Diagonal Tikhonov weight `γ_{α, β} = β - (1 - α) / (2 - α)`. -/
noncomputable def tikhonovWeight (α β : ℝ) : ℝ :=
  β - (1 - α) / (2 - α)

/-- Definitional unfolding of `tikhonovWeight`. -/
lemma tikhonovWeight_def (α β : ℝ) :
    tikhonovWeight α β = β - (1 - α) / (2 - α) := rfl

/-- Closed form `taylorSmoothingCoeff α β = 1 / (2 - α) + β` for `α < 2`. -/
theorem taylorSmoothingCoeff_eq {α : ℝ} (hα : α < 2) (β : ℝ) :
    taylorSmoothingCoeff α β = 1 / (2 - α) + β := by
  have h2α : 2 - α ≠ 0 := by linarith
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by simp
  have hG2α : Real.Gamma (2 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [taylorSmoothingCoeff_def, hG2, mul_one, show (3 : ℝ) - α = (2 - α) + 1 by ring,
    Real.Gamma_add_one h2α]
  field_simp [h2α, hG2α]

/-- Decomposition `taylorSmoothingCoeff α β = 1 + tikhonovWeight α β` for `α < 2`. -/
theorem taylorSmoothingCoeff_eq_one_add_tikhonovWeight {α : ℝ} (hα : α < 2) (β : ℝ) :
    taylorSmoothingCoeff α β = 1 + tikhonovWeight α β := by
  have h2α : 2 - α ≠ 0 := by linarith
  rw [taylorSmoothingCoeff_eq hα, tikhonovWeight_def]
  field_simp [h2α]
  ring

/-- Nonnegativity of `tikhonovWeight α β` when `(1 - α) / (2 - α) ≤ β`. -/
theorem tikhonovWeight_nonneg {α β : ℝ} (hβ : (1 - α) / (2 - α) ≤ β) :
    0 ≤ tikhonovWeight α β :=
  sub_nonneg.mpr hβ

/-- Witness showing `tikhonovWeight` attains `0` (hence ranges over `[0, ∞)`, not `[1, ∞)`). -/
theorem tikhonovWeight_one_half_one_third :
    tikhonovWeight (1 / 2) (1 / 3) = 0 := by
  rw [tikhonovWeight_def]
  norm_num

/-- Normalized smoothed Caputo fractional gradient operator
`diag(D^α I(x))⁻¹ (D^α f(x) + β diag(|x - c|) D^{1 + α} f(x))`. -/
noncomputable def smoothedCaputoGrad {ι : Type*} [DecidableEq ι] (α β : ℝ)
    (c : EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦
    (caputoGrad α c (fun y ↦ y i) x i)⁻¹ *
      (caputoGrad α c f x i + β * |x i - c i| * caputoGradOrder 2 (1 + α) c f x i)

/-- Definitional unfolding of `smoothedCaputoGrad`. -/
lemma smoothedCaputoGrad_def {ι : Type*} [DecidableEq ι] (α β : ℝ)
    (c : EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    smoothedCaputoGrad α β c f x = WithLp.toLp 2 fun i ↦
      (caputoGrad α c (fun y ↦ y i) x i)⁻¹ *
        (caputoGrad α c f x i + β * |x i - c i| * caputoGradOrder 2 (1 + α) c f x i) := rfl

@[simp, grind =] theorem smoothedCaputoGrad_apply {ι : Type*} [DecidableEq ι] (α β : ℝ)
    (c : EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    smoothedCaputoGrad α β c f x i =
      (caputoGrad α c (fun y ↦ y i) x i)⁻¹ *
        (caputoGrad α c f x i + β * |x i - c i| * caputoGradOrder 2 (1 + α) c f x i) := rfl

end MultivariateGrad

/-! ### Quadratic Taylor Expansions, Gradients, and Sharp Smoothed Caputo Identities -/

section QuadraticTaylor

/-- Second-order Taylor quadratic model anchored at `c`:
`f₀ + ⟪g₀, x - c⟫ + (1 / 2) ⟪x - c, H (x - c)⟫`. -/
noncomputable def quadraticTaylorObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (f₀ : ℝ) (g₀ : EuclideanSpace ℝ ι) (H : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  f₀ + ⟪g₀, x - c⟫ + (1 / 2 : ℝ) * ⟪x - c, H.toEuclideanLin (x - c)⟫

/-- Definitional unfolding of `quadraticTaylorObj`. -/
lemma quadraticTaylorObj_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (f₀ : ℝ) (g₀ : EuclideanSpace ℝ ι) (H : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    quadraticTaylorObj c f₀ g₀ H x =
      f₀ + ⟪g₀, x - c⟫ + (1 / 2 : ℝ) * ⟪x - c, H.toEuclideanLin (x - c)⟫ := rfl

/-- Modified quadratic Taylor smoothing model with uniform Hessian scaling
`taylorSmoothingCoeff α β • H`. -/
noncomputable def paperSmoothedTaylorObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α β : ℝ) (c : EuclideanSpace ℝ ι) (f₀ : ℝ) (g₀ : EuclideanSpace ℝ ι)
    (H : Matrix ι ι ℝ) : EuclideanSpace ℝ ι → ℝ :=
  quadraticTaylorObj c f₀ g₀ (taylorSmoothingCoeff α β • H)

/-- Definitional unfolding of `paperSmoothedTaylorObj`. -/
lemma paperSmoothedTaylorObj_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α β : ℝ) (c : EuclideanSpace ℝ ι) (f₀ : ℝ) (g₀ : EuclideanSpace ℝ ι)
    (H : Matrix ι ι ℝ) :
    paperSmoothedTaylorObj α β c f₀ g₀ H =
      quadraticTaylorObj c f₀ g₀ (taylorSmoothingCoeff α β • H) := rfl

@[simp, grind =] theorem paperSmoothedTaylorObj_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α β : ℝ) (c : EuclideanSpace ℝ ι) (f₀ : ℝ) (g₀ : EuclideanSpace ℝ ι)
    (H : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    paperSmoothedTaylorObj α β c f₀ g₀ H x =
      quadraticTaylorObj c f₀ g₀ (taylorSmoothingCoeff α β • H) x := rfl

/-- Diagonal Tikhonov-perturbed quadratic model with Hessian
`H + tikhonovWeight α β • Matrix.diagonal (Matrix.diag H)`. -/
noncomputable def diagTikhonovTaylorObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α β : ℝ) (c : EuclideanSpace ℝ ι) (f₀ : ℝ) (g₀ : EuclideanSpace ℝ ι)
    (H : Matrix ι ι ℝ) : EuclideanSpace ℝ ι → ℝ :=
  quadraticTaylorObj c f₀ g₀ (H + tikhonovWeight α β • Matrix.diagonal (Matrix.diag H))

/-- Definitional unfolding of `diagTikhonovTaylorObj`. -/
lemma diagTikhonovTaylorObj_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α β : ℝ) (c : EuclideanSpace ℝ ι) (f₀ : ℝ) (g₀ : EuclideanSpace ℝ ι)
    (H : Matrix ι ι ℝ) :
    diagTikhonovTaylorObj α β c f₀ g₀ H =
      quadraticTaylorObj c f₀ g₀ (H + tikhonovWeight α β • Matrix.diagonal (Matrix.diag H)) := rfl

@[simp, grind =] theorem diagTikhonovTaylorObj_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α β : ℝ) (c : EuclideanSpace ℝ ι) (f₀ : ℝ) (g₀ : EuclideanSpace ℝ ι)
    (H : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    diagTikhonovTaylorObj α β c f₀ g₀ H x =
      quadraticTaylorObj c f₀ g₀ (H + tikhonovWeight α β • Matrix.diagonal (Matrix.diag H)) x :=
  rfl

private lemma toEuclideanLin_apply_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (i : ι) :
    H.toEuclideanLin v i = ∑ j, H i j * v j := by
  rw [Matrix.toLpLin_apply]; rfl

private lemma inner_toEuclideanLin_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) (u v : EuclideanSpace ℝ ι) :
    ⟪u, H.toEuclideanLin v⟫ = ⟪H.toEuclideanLin u, v⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
  rw [dotProduct_comm (H *ᵥ v.ofLp) u.ofLp, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hH.eq, dotProduct_comm]

/-- Fréchet derivative of `quadraticTaylorObj c f₀ g₀ H` when `H` is symmetric. -/
theorem hasFDerivAt_quadraticTaylorObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c g₀ x : EuclideanSpace ℝ ι} {f₀ : ℝ} {H : Matrix ι ι ℝ} (hH : H.IsSymm) :
    HasFDerivAt (quadraticTaylorObj c f₀ g₀ H)
      (innerSL ℝ (g₀ + H.toEuclideanLin (x - c))) x := by
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y - c)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x :=
    (hasFDerivAt_id x).sub_const c
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ H.toEuclideanLin (y - c))
      H.toEuclideanLin.toContinuousLinearMap x := by
    have hL : HasFDerivAt H.toEuclideanLin.toContinuousLinearMap
        H.toEuclideanLin.toContinuousLinearMap (x - c) :=
      H.toEuclideanLin.toContinuousLinearMap.hasFDerivAt
    simpa [Function.comp_def] using hL.comp x hsub
  have hquad_raw := (hsub.inner ℝ hlin).const_mul (1 / 2 : ℝ)
  have hquad : HasFDerivAt
      (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪y - c, H.toEuclideanLin (y - c)⟫)
      (innerSL ℝ (H.toEuclideanLin (x - c))) x := by
    refine hquad_raw.congr_fderiv ?_
    ext y
    simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      LinearMap.coe_toContinuousLinearMap', smul_eq_mul, innerSL_apply_apply]
    rw [inner_toEuclideanLin_symm hH (x - c) y, real_inner_comm y (H.toEuclideanLin (x - c))]
    ring
  have hlin_term : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ⟪g₀, y - c⟫) (innerSL ℝ g₀) x :=
    ((hasFDerivAt_const g₀ x).inner ℝ hsub).congr_fderiv (by ext y; simp)
  have hsum := ((hasFDerivAt_const f₀ x).add hlin_term).add hquad
  refine hsum.congr_fderiv ?_
  ext y
  simp

/-- Exact gradient of `quadraticTaylorObj c f₀ g₀ H` when `H` is symmetric. -/
theorem gradient_quadraticTaylorObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c g₀ x : EuclideanSpace ℝ ι} {f₀ : ℝ} {H : Matrix ι ι ℝ} (hH : H.IsSymm) :
    gradient (quadraticTaylorObj c f₀ g₀ H) x = g₀ + H.toEuclideanLin (x - c) := by
  have hg : HasGradientAt (quadraticTaylorObj c f₀ g₀ H) (g₀ + H.toEuclideanLin (x - c)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
        (g₀ + H.toEuclideanLin (x - c)) = innerSL ℝ (g₀ + H.toEuclideanLin (x - c)) := by
      ext y; rfl
    rw [hdual]
    exact hasFDerivAt_quadraticTaylorObj hH
  exact hg.gradient

private lemma euclideanCoordSlice_sub_eq {ι : Type*} [DecidableEq ι]
    (c x : EuclideanSpace ℝ ι) (i : ι) (t : ℝ) :
    euclideanCoordSlice x i t - c =
      (euclideanCoordSlice x i (c i) - c) + (t - c i) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [EuclideanSpace.single]
  · simp [hj, EuclideanSpace.single]

/-- One-dimensional quadratic polynomial form of `quadraticTaylorObj c f₀ g₀ H` along the
coordinate slice `euclideanCoordSlice x i t` when `H` is symmetric. -/
theorem quadraticTaylorObj_euclideanCoordSlice {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c g₀ x : EuclideanSpace ℝ ι} {f₀ : ℝ} {H : Matrix ι ι ℝ} (hH : H.IsSymm)
    (i : ι) (t : ℝ) :
    quadraticTaylorObj c f₀ g₀ H (euclideanCoordSlice x i t) =
      (f₀ + ⟪g₀, euclideanCoordSlice x i (c i) - c⟫ +
          (1 / 2 : ℝ) * ⟪euclideanCoordSlice x i (c i) - c,
            H.toEuclideanLin (euclideanCoordSlice x i (c i) - c)⟫) +
        (g₀ i + ∑ j ∈ Finset.univ.erase i, H i j * (x j - c j)) * (t - c i) +
        (1 / 2 : ℝ) * H i i * (t - c i) ^ 2 := by
  let v : EuclideanSpace ℝ ι := euclideanCoordSlice x i (c i) - c
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i (1 : ℝ)
  have hy : euclideanCoordSlice x i t - c = v + (t - c i) • e :=
    euclideanCoordSlice_sub_eq c x i t
  have hge : ⟪g₀, e⟫ = g₀ i := by
    simp [e, EuclideanSpace.inner_single_right]
  have heHe : ⟪e, H.toEuclideanLin e⟫ = H i i := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul, toEuclideanLin_apply_coord]
    simp [e, EuclideanSpace.single]
  have heHv : ⟪e, H.toEuclideanLin v⟫ = ∑ j ∈ Finset.univ.erase i, H i j * (x j - c j) := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul, toEuclideanLin_apply_coord,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ H i j * v j) (Finset.mem_univ i)]
    have hvi : v i = 0 := by simp [v]
    rw [hvi, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [v, hne]
  have hvHe : ⟪v, H.toEuclideanLin e⟫ = ⟪e, H.toEuclideanLin v⟫ := by
    rw [inner_toEuclideanLin_symm hH, real_inner_comm]
  rw [quadraticTaylorObj_def, hy, inner_add_right, real_inner_smul_right, hge,
    map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    hvHe, heHv, heHe]
  ring

/-- **Repaired quadratic Taylor smoothing theorem**: for a symmetric Hessian `H`, `α ∈ (0, 1)`,
`β : ℝ`, and `∀ i, x i ≠ c i`, the smoothed Caputo fractional gradient of
`quadraticTaylorObj c f₀ g₀ H` equals the classical gradient plus a diagonal Tikhonov term
`tikhonovWeight α β • (Matrix.diagonal (Matrix.diag H)).toEuclideanLin (x - c)`. -/
theorem smoothedCaputoGrad_quadraticTaylorObj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c g₀ x : EuclideanSpace ℝ ι} {f₀ α β : ℝ} {H : Matrix ι ι ℝ}
    (hH : H.IsSymm) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hx : ∀ i, x i ≠ c i) :
    smoothedCaputoGrad α β c (quadraticTaylorObj c f₀ g₀ H) x =
      g₀ + H.toEuclideanLin (x - c) +
        tikhonovWeight α β • (Matrix.diagonal (Matrix.diag H)).toEuclideanLin (x - c) := by
  ext i
  rw [smoothedCaputoGrad_apply, caputoGrad_coord_apply, caputoGrad_apply, caputoGradOrder_apply]
  let a₀ : ℝ := f₀ + ⟪g₀, euclideanCoordSlice x i (c i) - c⟫ +
    (1 / 2 : ℝ) * ⟪euclideanCoordSlice x i (c i) - c,
      H.toEuclideanLin (euclideanCoordSlice x i (c i) - c)⟫
  let a₁ : ℝ := g₀ i + ∑ j ∈ Finset.univ.erase i, H i j * (x j - c j)
  let a₂ : ℝ := H i i
  have hslice : (fun t ↦ quadraticTaylorObj c f₀ g₀ H (euclideanCoordSlice x i t)) =
      fun t ↦ a₀ + a₁ * (t - c i) + (1 / 2 : ℝ) * a₂ * (t - c i) ^ 2 := by
    ext t
    exact quadraticTaylorObj_euclideanCoordSlice hH i t
  rw [hslice, twoSidedCaputoDerivOrder_quadratic_normalized hα (hx i)]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [toEuclideanLin_apply_coord H (x - c) i,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ H i j * (x - c) j) (Finset.mem_univ i),
    toEuclideanLin_apply_coord (Matrix.diagonal (Matrix.diag H)) (x - c) i]
  have hdiag : (∑ j : ι, Matrix.diagonal (Matrix.diag H) i j * (x - c) j) =
      H i i * (x i - c i) := by
    simp [Matrix.diagonal_apply]
  rw [hdiag]
  simp only [PiLp.sub_apply]
  dsimp only [a₁, a₂]
  rw [tikhonovWeight_def]
  have h2α : 2 - α ≠ 0 := by linarith [hα.2]
  field_simp [h2α]
  ring

/-- `smoothedCaputoGrad α β c (quadraticTaylorObj c f₀ g₀ H) x` coincides with the exact
gradient of the diagonal Tikhonov-perturbed quadratic model `diagTikhonovTaylorObj`. -/
theorem smoothedCaputoGrad_eq_gradient_diagTikhonovTaylorObj
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c g₀ x : EuclideanSpace ℝ ι} {f₀ α β : ℝ} {H : Matrix ι ι ℝ}
    (hH : H.IsSymm) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hx : ∀ i, x i ≠ c i) :
    smoothedCaputoGrad α β c (quadraticTaylorObj c f₀ g₀ H) x =
      gradient (diagTikhonovTaylorObj α β c f₀ g₀ H) x := by
  have hsymm : (H + tikhonovWeight α β • Matrix.diagonal (Matrix.diag H)).IsSymm :=
    hH.add ((Matrix.isSymm_diagonal (Matrix.diag H)).smul _)
  rw [diagTikhonovTaylorObj_def, gradient_quadraticTaylorObj hsymm,
    smoothedCaputoGrad_quadraticTaylorObj hH hα hx, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, add_assoc]

/-- When `H` is diagonal, `smoothedCaputoGrad` coincides with the gradient of
`paperSmoothedTaylorObj`. -/
theorem smoothedCaputoGrad_eq_gradient_paperSmoothedTaylorObj_of_isDiag
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c g₀ x : EuclideanSpace ℝ ι} {f₀ α β : ℝ} {H : Matrix ι ι ℝ}
    (hdiag : H.IsDiag) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hx : ∀ i, x i ≠ c i) :
    smoothedCaputoGrad α β c (quadraticTaylorObj c f₀ g₀ H) x =
      gradient (paperSmoothedTaylorObj α β c f₀ g₀ H) x := by
  have hH : H.IsSymm := hdiag.isSymm
  have hsmul : (taylorSmoothingCoeff α β • H).IsSymm := hH.smul _
  rw [paperSmoothedTaylorObj_def, gradient_quadraticTaylorObj hsmul,
    smoothedCaputoGrad_quadraticTaylorObj hH hα hx, hdiag.diagonal_diag,
    taylorSmoothingCoeff_eq_one_add_tikhonovWeight (by linarith [hα.2] : α < 2),
    add_smul, one_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, add_assoc]

/-- When `tikhonovWeight α β = 0` (i.e. `β = (1 - α) / (2 - α)`), `smoothedCaputoGrad`
recovers the exact classical gradient of `quadraticTaylorObj`. -/
theorem smoothedCaputoGrad_eq_gradient_of_tikhonovWeight_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c g₀ x : EuclideanSpace ℝ ι} {f₀ α β : ℝ} {H : Matrix ι ι ℝ}
    (hH : H.IsSymm) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : tikhonovWeight α β = 0)
    (hx : ∀ i, x i ≠ c i) :
    smoothedCaputoGrad α β c (quadraticTaylorObj c f₀ g₀ H) x =
      gradient (quadraticTaylorObj c f₀ g₀ H) x := by
  rw [smoothedCaputoGrad_quadraticTaylorObj hH hα hx, gradient_quadraticTaylorObj hH,
    hβ, zero_smul, add_zero]

end QuadraticTaylor

/-! ### Section 2 Example 1 and Counterexamples -/

section ExamplesAndCounterexamples

/-- Concrete two-variable quadratic objective
`f(x) = 4 x₀² + x₁² - 2 x₀ x₁ - 3 x₀ + 4 x₁` on `ℝ²`. -/
noncomputable def exampleOneObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 * (x 0) ^ 2 + (x 1) ^ 2 - 2 * (x 0) * (x 1) - 3 * (x 0) + 4 * (x 1)

/-- Definitional unfolding of `exampleOneObj`. -/
lemma exampleOneObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    exampleOneObj x =
      4 * (x 0) ^ 2 + (x 1) ^ 2 - 2 * (x 0) * (x 1) - 3 * (x 0) + 4 * (x 1) := rfl

private lemma exampleOneObj_eq_quadraticTaylorObj :
    exampleOneObj =
      quadraticTaylorObj 0 0 (WithLp.toLp 2 ![-3, 4])
        (Matrix.of ![![(8 : ℝ), -2], ![-2, 2]]) := by
  ext x
  rw [exampleOneObj_def, quadraticTaylorObj_def, sub_zero, zero_add,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_two, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
  ring

/-- Unique classical critical point `(-1 / 6, -13 / 6)` of `exampleOneObj`. -/
theorem gradient_exampleOneObj_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    gradient exampleOneObj x = 0 ↔ x = WithLp.toLp 2 ![-1 / 6, -13 / 6] := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![8, -2], ![-2, 2]]
  have hH : H.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  rw [exampleOneObj_eq_quadraticTaylorObj, gradient_quadraticTaylorObj hH]
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    rw [PiLp.add_apply, PiLp.zero_apply, sub_zero, toEuclideanLin_apply_coord,
      Fin.sum_univ_two] at h0 h1
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      H] at h0 h1
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [Fin.isValue, Matrix.cons_val_zero]; linarith
    · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  · rintro rfl
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [PiLp.add_apply, PiLp.zero_apply, sub_zero, toEuclideanLin_apply_coord, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, H]
      norm_num
    · rw [PiLp.add_apply, PiLp.zero_apply, sub_zero, toEuclideanLin_apply_coord, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, H]
      norm_num

/-- Optimal value `exampleOneObj (-1 / 6, -13 / 6) = -49 / 12` at the classical critical point. -/
theorem exampleOneObj_critical_val :
    exampleOneObj (WithLp.toLp 2 ![-1 / 6, -13 / 6]) = -49 / 12 := by
  rw [exampleOneObj_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- At the classical critical point `(-1 / 6, -13 / 6)`, the Caputo fractional gradient of
`exampleOneObj` of order `1 / 2` anchored at `0` does not vanish. -/
theorem caputoGrad_exampleOneObj_critical_ne_zero :
    caputoGrad (1 / 2) 0 exampleOneObj (WithLp.toLp 2 ![-1 / 6, -13 / 6]) ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  rw [caputoGrad_apply, PiLp.zero_apply] at h0
  have hslice : (fun t : ℝ ↦ exampleOneObj
      (euclideanCoordSlice (WithLp.toLp 2 ![-1 / 6, -13 / 6]) 0 t)) =
      fun t ↦ (169 / 36 + 4 * (-13 / 6)) + (4 / 3) * (t - 0) + (1 / 2 : ℝ) * 8 * (t - 0) ^ 2 := by
    ext t
    rw [exampleOneObj_def]
    simp only [Fin.isValue, euclideanCoordSlice_apply_same,
      euclideanCoordSlice_apply_of_ne (WithLp.toLp 2 ![-1 / 6, -13 / 6])
        (by decide : (1 : Fin 2) ≠ 0) t,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hα : (1 / 2 : ℝ) < 1 := by norm_num
  change twoSidedCaputoDerivOrder 1 (1 / 2) 0
      (fun t ↦ exampleOneObj (euclideanCoordSlice (WithLp.toLp 2 ![-1 / 6, -13 / 6]) 0 t))
      (-1 / 6) = 0 at h0
  rw [hslice, twoSidedCaputoDerivOrder_one_quadratic hα] at h0
  have hG3 : Real.Gamma (3 - (1 / 2 : ℝ)) = (3 / 2 : ℝ) * Real.Gamma (2 - (1 / 2 : ℝ)) := by
    rw [show (3 : ℝ) - 1 / 2 = (2 - 1 / 2) + 1 by ring, Real.Gamma_add_one (by norm_num)]
    ring
  have hG2 : Real.Gamma (2 - (1 / 2 : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hrpow : |-1 / 6 - (0 : ℝ)| ^ (1 - (1 / 2 : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) _).ne'
  rw [hG3] at h0
  field_simp [hG2, hrpow] at h0
  norm_num at h0

/-- Counterexample showing `caputoGrad` applied to `paperSmoothedTaylorObj` does not agree with
`smoothedCaputoGrad` applied to `quadraticTaylorObj`, even in dimension `1` with `H = 1`,
`α = 1 / 2`, `β = 0`, `c = 0`, and `x = 1 > c`. -/
theorem caputoGrad_paperSmoothedTaylorObj_ne_smoothedCaputoGrad :
    caputoGrad (1 / 2) 0
        (paperSmoothedTaylorObj (1 / 2) 0 0 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (WithLp.toLp 2 ![1]) ≠
      smoothedCaputoGrad (1 / 2) 0 0
        (quadraticTaylorObj 0 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (WithLp.toLp 2 ![1]) := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  have h1diag : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsDiag := Matrix.isDiag_one
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx : ∀ i : Fin 1, (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) i ≠
      (0 : EuclideanSpace ℝ (Fin 1)) i := by
    intro i; fin_cases i; norm_num
  have hrhs : smoothedCaputoGrad (1 / 2) 0 0
      (quadraticTaylorObj 0 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (WithLp.toLp 2 ![1]) 0 = 2 / 3 := by
    rw [smoothedCaputoGrad_eq_gradient_paperSmoothedTaylorObj_of_isDiag h1diag hα hx,
      paperSmoothedTaylorObj_def, gradient_quadraticTaylorObj (h1diag.isSymm.smul _),
      taylorSmoothingCoeff_eq (by norm_num), PiLp.add_apply, PiLp.zero_apply, zero_add, sub_zero,
      toEuclideanLin_apply_coord, Fin.sum_univ_one]
    simp
    norm_num
  have hlhs : caputoGrad (1 / 2) 0
      (paperSmoothedTaylorObj (1 / 2) 0 0 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (WithLp.toLp 2 ![1]) 0 = 8 / (9 * Real.sqrt Real.pi) := by
    rw [caputoGrad_apply]
    have hslice : (fun t : ℝ ↦ paperSmoothedTaylorObj (1 / 2) 0 0 0 0
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (euclideanCoordSlice (WithLp.toLp 2 ![1]) 0 t)) =
        (1 / 3 : ℝ) • fun t ↦ (t - 0) ^ 2 := by
      ext t
      rw [paperSmoothedTaylorObj_apply, quadraticTaylorObj_def,
        taylorSmoothingCoeff_eq (by norm_num), sub_zero, zero_add,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, dotProduct,
        Fin.sum_univ_one, Fin.sum_univ_one, toEuclideanLin_apply_coord, Fin.sum_univ_one]
      simp only [Fin.isValue, PiLp.zero_apply, mul_zero, zero_add, Matrix.smul_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.one_apply_eq, euclideanCoordSlice_apply_same]
      ring
    change twoSidedCaputoDerivOrder 1 (1 / 2) 0
        (fun t ↦ paperSmoothedTaylorObj (1 / 2) 0 0 0 0
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (euclideanCoordSlice (WithLp.toLp 2 ![1]) 0 t)) 1 = _
    rw [hslice, twoSidedCaputoDerivOrder_const_smul,
      twoSidedCaputoDerivOrder_one_sq_sub_const (by norm_num)]
    have hG5 : Real.Gamma (3 - (1 / 2 : ℝ)) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      rw [show (3 : ℝ) - 1 / 2 = (3 / 2 : ℝ) + 1 by ring, Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by ring, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    rw [hG5]
    norm_num
    ring
  rw [hlhs, hrhs] at h0
  have hsqpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_eq : Real.sqrt Real.pi = 4 / 3 := by
    field_simp [hsqpi.ne'] at h0
    linarith
  have hpi_eq : Real.pi = 16 / 9 := by
    calc Real.pi = (Real.sqrt Real.pi) ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
      _ = (4 / 3) ^ 2 := by rw [hsqrt_eq]
      _ = 16 / 9 := by norm_num
  linarith [Real.pi_gt_three]

/-- Counterexample showing that for a symmetric Hessian with nonzero off-diagonal entries,
`smoothedCaputoGrad` of `quadraticTaylorObj` differs from the gradient of `paperSmoothedTaylorObj`.
Specifically, on `ℝ²` with antidiagonal `2 × 2` swap matrix `H`, `α = 1 / 2`, `β = 1`, `c = 0`,
and `x = (1, 1) > c`, the smoothed Caputo gradient is `(1, 1)` whereas `∇(paperSmoothedTaylorObj)`
is `(5 / 3, 5 / 3)`. -/
theorem smoothedCaputoGrad_ne_gradient_paperSmoothedTaylorObj_nonDiag :
    smoothedCaputoGrad (1 / 2) 1 0
        (quadraticTaylorObj 0 0 0 (Matrix.of ![![(0 : ℝ), 1], ![1, 0]]))
        (WithLp.toLp 2 ![1, 1]) ≠
      gradient
        (paperSmoothedTaylorObj (1 / 2) 1 0 0 0 (Matrix.of ![![(0 : ℝ), 1], ![1, 0]]))
        (WithLp.toLp 2 ![1, 1]) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hH : H.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx : ∀ i : Fin 2, (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) i ≠
      (0 : EuclideanSpace ℝ (Fin 2)) i := by
    intro i; fin_cases i <;> norm_num
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  rw [smoothedCaputoGrad_quadraticTaylorObj hH hα hx, paperSmoothedTaylorObj_def,
    gradient_quadraticTaylorObj (hH.smul _), taylorSmoothingCoeff_eq (by norm_num),
    PiLp.add_apply, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    sub_zero, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord,
    toEuclideanLin_apply_coord, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h0
  simp only [PiLp.zero_apply, zero_add, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.diagonal_apply, Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    tikhonovWeight_def, H] at h0
  norm_num at h0

end ExamplesAndCounterexamples

end Papers.arxiv_2507_07674
