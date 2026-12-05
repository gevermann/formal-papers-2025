module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Malena Sabaté Landman, "Flexible inner-product free Krylov methods for inverse problems",
arXiv:2510.18853 (v1), https://arxiv.org/abs/2510.18853v1. Original paper copyright (c) 2025 the
author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspacePreconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.TikhonovInfluence
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Variational Regularization, Quadratic Tangent Majorants, and Weighted Pseudoinverses

Formalization of Sections 2 and 5 of Malena Sabaté Landman,
*Flexible inner-product free Krylov methods for inverse problems* (`arXiv:2510.18853v1`,
`main.tex`), under standard Lean axioms.

## Main declarations

- **Variational & IRW objectives (`\eqref{eq:var}`–`\eqref{eq:MM_std}`)**: `variationalObj`,
  `irwFunctional`, `irwMajorantQuad`, `nonneg_const_of_irwMajorant`,
  `IsQuadraticAffine`, `IsQuadTangentMajorant`,
  `irwMajorantQuad_isQuadraticAffine`, `ker_inter_eq_bot_of_isUnit`,
  `irwMajorantQuad_inv_mul_eq_tikhonovObjective`,
  `isLeast_irwMajorantQuad_iff_isLeast_tikhonovObjective`.
- **Smoothed $\ell_p$ regularization (`\eqref{eq:w_l1}`, §5.1)**: `lpSmoothReg`,
  `lpWeightDiag`, `posDef_lpWeightDiag`, `isUnit_lpWeightDiag`,
  `isQuadTangentMajorant_lpSmoothReg`.
- **$\mathbf{A}$-weighted pseudoinverse & oblique projectors (`\eqref{eq:Apseudo}`,
  `\eqref{eq:MM_w_std}`, `\eqref{eq_F_square}`, `\eqref{1DD}`, §5.2)**:
  `aWeightedObliqueProj`, `aWeightedPinv`, `mul_aWeightedPinv`,
  `transpose_mul_aWeightedPinv`, `aWeightedObliqueProj_mul_right`,
  `norm_toEuclideanLin_aWeightedPinv_add_sq`,
  `isLeast_irwMajorantQuad_iff_aWeightedPinv`, `schurObliqueProj`,
  `schurObliqueProj_mul_self`, `schurObliqueProj_mul_mul`,
  `transpose_mul_schurObliqueProj`, `schur_elim_iff`, `diffMat1D`,
  `ker_toEuclideanLin_diffMat1D`, `rank_diffMat1D`.
- **Projected Tikhonov & WGCV (`\eqref{Asolve}`, `\eqref{eq:wgcv}`, §5.3)**:
  `genTikhonovObjective`, `genTikhonovMatrix` (reusing `Matrix.genTikhonovRegMatrix`),
  `genTikhonovObjective_sub`, `isLeast_genTikhonovObjective`,
  `genTikhonovObjective_eq_iff`, `isLeast_genTikhonovObjective_iff_normal_eq`,
  `counterexample_asolve_lam_sq`, `mulVec_genTikhonovMatrix_sub_eq`,
  `toEuclideanLin_genTikhonovMatrix_sub_eq`, `wgcv_numerator_eq`.

## Formalization notes

- Formalization note on `\eqref{eq:var}`, `\eqref{eq:w_l1}` (§5.1): matching the gradient of `R`
  with `‖W^{p,\tau}(L x) L x‖_2^2` fixes the factor `2 / p` in `lpSmoothReg`.
- Formalization note on `\eqref{Asolve}` (§5.3): the source writes `λ ‖L_k y‖_2^2` alongside
  `λ^2 L_k^T L_k`; `counterexample_asolve_lam_sq` exhibits the failure of this literal `λ` vs
  `λ^2` mismatch, while `genTikhonovMatrix` (an `abbrev` for `Matrix.genTikhonovRegMatrix`)
  uses one nonnegative parameter `μ` consistently.
- Formalization note on `\eqref{eq_F_square}` (§2): for square `A ∈ ℝ^{n × n}`, `P` lies in
  `ℝ^{n × n}` (printed `ℝ^{n × b}`).
-/

public section

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2510_18853

open Matrix

section Helpers

private lemma toEuclideanLin_mul_apply {m k n : Type*} [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (A : Matrix m k ℝ) (B : Matrix k n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [toEuclideanLin, toLpLin_mul_same]

private lemma toEuclideanLin_inv_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M.det) (x : EuclideanSpace ℝ n) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin x) = x := by
  rw [← toEuclideanLin_mul_apply, nonsing_inv_mul M hM, toEuclideanLin, toLpLin_one,
    LinearMap.id_apply]

private lemma toEuclideanLin_mul_inv_self {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M.det) (x : EuclideanSpace ℝ n) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin x) = x := by
  rw [← toEuclideanLin_mul_apply, mul_nonsing_inv M hM, toEuclideanLin, toLpLin_one,
    LinearMap.id_apply]

private lemma inner_toEuclideanLin_left {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_eq_transpose_of_trivial]

private lemma inner_toEuclideanLin_right {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    ⟪y, A.toEuclideanLin x⟫_ℝ = ⟪Aᵀ.toEuclideanLin y, x⟫_ℝ := by
  rw [real_inner_comm, inner_toEuclideanLin_left, real_inner_comm]

private lemma inner_toEuclideanLin_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin x‖ ^ 2 = ⟪x, (Aᵀ * A).toEuclideanLin x⟫_ℝ := by
  classical
  rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, toEuclideanLin_mul_apply]

end Helpers

/-! ### 1. Variational Objectives, Quadratic Tangent Majorants, and Standard Form -/

section VariationalObjectives

variable {m d n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Variational regularization objective `‖A x - b‖₂² + lam * R x` for system matrix `A`,
right-hand side `b`, regularization parameter `lam`, and penalty functional `R`. -/
noncomputable def variationalObj (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (R : EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  ‖A.toEuclideanLin x - b‖ ^ 2 + lam * R x

/-- Definitional expansion of `variationalObj`. -/
theorem variationalObj_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (R : EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n) :
    variationalObj A b lam R x = ‖A.toEuclideanLin x - b‖ ^ 2 + lam * R x := by rfl

@[simp, grind =] theorem variationalObj_zero_param (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (R : EuclideanSpace ℝ n → ℝ) (x : EuclideanSpace ℝ n) :
    variationalObj A b 0 R x = ‖A.toEuclideanLin x - b‖ ^ 2 := by simp [variationalObj_def]

@[simp, grind =] theorem variationalObj_zero_reg (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (lam : ℝ) (x : EuclideanSpace ℝ n) :
    variationalObj A b lam 0 x = ‖A.toEuclideanLin x - b‖ ^ 2 := by simp [variationalObj_def]

/-- Iteratively reweighted variational functional
`‖A x - b‖₂² + lam * ‖W (L x) (L x)‖₂²`. -/
noncomputable def irwFunctional [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (L : Matrix d n ℝ) (W : EuclideanSpace ℝ d → Matrix d d ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  ‖A.toEuclideanLin x - b‖ ^ 2 +
    lam * ‖(W (L.toEuclideanLin x)).toEuclideanLin (L.toEuclideanLin x)‖ ^ 2

/-- Definitional expansion of `irwFunctional`. -/
theorem irwFunctional_def [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (L : Matrix d n ℝ) (W : EuclideanSpace ℝ d → Matrix d d ℝ) (x : EuclideanSpace ℝ n) :
    irwFunctional A b lam L W x = ‖A.toEuclideanLin x - b‖ ^ 2 +
      lam * ‖(W (L.toEuclideanLin x)).toEuclideanLin (L.toEuclideanLin x)‖ ^ 2 := by rfl

@[simp, grind =] theorem irwFunctional_zero_eq [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (L : Matrix d n ℝ) (W : EuclideanSpace ℝ d → Matrix d d ℝ) :
    irwFunctional A b lam L W 0 = ‖b‖ ^ 2 := by simp [irwFunctional_def]

@[simp, grind =] theorem irwFunctional_zero_param [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix d n ℝ)
    (W : EuclideanSpace ℝ d → Matrix d d ℝ) (x : EuclideanSpace ℝ n) :
    irwFunctional A b 0 L W x = ‖A.toEuclideanLin x - b‖ ^ 2 := by simp [irwFunctional_def]

/-- Quadratic majorant functional `‖A x - b‖₂² + lam * ‖(W_k * L) x‖₂² + c_k`. -/
noncomputable def irwMajorantQuad [Fintype d] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (lam : ℝ) (L : Matrix d n ℝ) (W_k : Matrix d d ℝ) (c_k : ℝ)
    (x : EuclideanSpace ℝ n) : ℝ :=
  ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖(W_k * L).toEuclideanLin x‖ ^ 2 + c_k

/-- Definitional expansion of `irwMajorantQuad`. -/
theorem irwMajorantQuad_def [Fintype d] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (L : Matrix d n ℝ) (W_k : Matrix d d ℝ) (c_k : ℝ) (x : EuclideanSpace ℝ n) :
    irwMajorantQuad A b lam L W_k c_k x =
      ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖(W_k * L).toEuclideanLin x‖ ^ 2 + c_k := by rfl

@[simp, grind =] theorem irwMajorantQuad_zero_eq [Fintype d]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (L : Matrix d n ℝ) (W_k : Matrix d d ℝ) (c_k : ℝ) :
    irwMajorantQuad A b lam L W_k c_k 0 = ‖b‖ ^ 2 + c_k := by simp [irwMajorantQuad_def]

@[simp, grind =] theorem irwMajorantQuad_zero_param [Fintype d]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix d n ℝ) (W_k : Matrix d d ℝ)
    (c_k : ℝ) (x : EuclideanSpace ℝ n) :
    irwMajorantQuad A b 0 L W_k c_k x = ‖A.toEuclideanLin x - b‖ ^ 2 + c_k := by
  simp [irwMajorantQuad_def]

/-- Any global upper bound of `irwFunctional` by `irwMajorantQuad` forces `0 ≤ c_k`,
obtained by evaluating both functionals at `x = 0`. -/
theorem nonneg_const_of_irwMajorant [Fintype d] [DecidableEq d]
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {lam : ℝ} {L : Matrix d n ℝ}
    {W : EuclideanSpace ℝ d → Matrix d d ℝ} {W_k : Matrix d d ℝ} {c_k : ℝ}
    (hmaj : ∀ x, irwFunctional A b lam L W x ≤ irwMajorantQuad A b lam L W_k c_k x) :
    0 ≤ c_k := by
  have h0 := hmaj 0; simp only [irwFunctional_zero_eq, irwMajorantQuad_zero_eq] at h0; linarith

end VariationalObjectives

section QuadraticMajorant

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real-valued function on `EuclideanSpace ℝ n` is *quadratic-affine* if it has the form
`x ↦ ⟪x, Q x⟫ + ⟪l, x⟫ + c` for a symmetric matrix `Q`, vector `l`, and scalar `c`. -/
@[expose] def IsQuadraticAffine (g : EuclideanSpace ℝ n → ℝ) : Prop :=
  ∃ (Q : Matrix n n ℝ) (l : EuclideanSpace ℝ n) (c : ℝ),
    Q.IsSymm ∧ ∀ x, g x = ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪l, x⟫_ℝ + c

/-- Definitional expansion of `IsQuadraticAffine`. -/
theorem isQuadraticAffine_def (g : EuclideanSpace ℝ n → ℝ) :
    IsQuadraticAffine g ↔
      ∃ (Q : Matrix n n ℝ) (l : EuclideanSpace ℝ n) (c : ℝ),
        Q.IsSymm ∧ ∀ x, g x = ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪l, x⟫_ℝ + c := Iff.rfl

@[grind =] theorem isQuadraticAffine_iff {g : EuclideanSpace ℝ n → ℝ} :
    IsQuadraticAffine g ↔
      ∃ (Q : Matrix n n ℝ) (l : EuclideanSpace ℝ n) (c : ℝ),
        Q.IsSymm ∧ ∀ x, g x = ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪l, x⟫_ℝ + c := Iff.rfl

/-- `g` is a *quadratic tangent majorant* of `f` at `xBar` if `g` is quadratic-affine, globally
dominates `f`, matches the value of `f` at `xBar`, and `f` is differentiable at `xBar` with
`fderiv ℝ g xBar = fderiv ℝ f xBar`. -/
@[expose]
def IsQuadTangentMajorant (f g : EuclideanSpace ℝ n → ℝ) (xBar : EuclideanSpace ℝ n) : Prop :=
  IsQuadraticAffine g ∧ (∀ x, f x ≤ g x) ∧ g xBar = f xBar ∧
    fderiv ℝ g xBar = fderiv ℝ f xBar ∧ DifferentiableAt ℝ f xBar

/-- Definitional expansion of `IsQuadTangentMajorant`. -/
theorem isQuadTangentMajorant_def (f g : EuclideanSpace ℝ n → ℝ) (xBar : EuclideanSpace ℝ n) :
    IsQuadTangentMajorant f g xBar ↔
      IsQuadraticAffine g ∧ (∀ x, f x ≤ g x) ∧ g xBar = f xBar ∧
        fderiv ℝ g xBar = fderiv ℝ f xBar ∧ DifferentiableAt ℝ f xBar := Iff.rfl

@[grind =] theorem isQuadTangentMajorant_iff {f g : EuclideanSpace ℝ n → ℝ}
    {xBar : EuclideanSpace ℝ n} :
    IsQuadTangentMajorant f g xBar ↔
      IsQuadraticAffine g ∧ (∀ x, f x ≤ g x) ∧ g xBar = f xBar ∧
        fderiv ℝ g xBar = fderiv ℝ f xBar ∧ DifferentiableAt ℝ f xBar := Iff.rfl

/-- A quadratic tangent majorant `g` of `f` at `xBar` yields a genuine Fréchet derivative
`HasFDerivAt f (fderiv ℝ g xBar) xBar`. -/
theorem IsQuadTangentMajorant.hasFDerivAt {f g : EuclideanSpace ℝ n → ℝ} {xBar : EuclideanSpace ℝ n}
    (h : IsQuadTangentMajorant f g xBar) : HasFDerivAt f (fderiv ℝ g xBar) xBar := by
  rw [h.2.2.2.1]
  exact h.2.2.2.2.hasFDerivAt

example : ¬ IsQuadTangentMajorant (fun x : EuclideanSpace ℝ (Fin 1) ↦ -‖x‖) 0 0 := by
  intro h
  let L := fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ -‖x‖) 0
  have ho := h.2.2.2.2.hasFDerivAt.isLittleO
  obtain ⟨δ, hδ, hbound⟩ :=
    Metric.eventually_nhds_iff.mp (ho.bound (by norm_num : (0 : ℝ) < 1 / 2))
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have he : ‖e‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg e), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [e]
  let t : ℝ := δ / 2
  have ht : 0 < t := half_pos hδ
  have htd : t < δ := half_lt_self hδ
  let y : EuclideanSpace ℝ (Fin 1) := t • e
  have hy_norm : ‖y‖ = t := by simp [y, norm_smul, he, abs_of_pos ht]
  have hy_dist : dist y 0 < δ := by rw [dist_zero_right, hy_norm]; exact htd
  have hny_dist : dist (-y) 0 < δ := by rw [dist_zero_right, norm_neg, hy_norm]; exact htd
  have hy := hbound hy_dist
  have hny := hbound hny_dist
  simp only [sub_zero, norm_zero, neg_zero, norm_neg, map_neg, sub_neg_eq_add,
    Real.norm_eq_abs] at hy hny
  have hsum : |(-‖y‖ - L y) + (-‖y‖ + L y)| = 2 * ‖y‖ := by
    rw [show (-‖y‖ - L y) + (-‖y‖ + L y) = -(2 * ‖y‖) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  have htri := (abs_add_le (-‖y‖ - L y) (-‖y‖ + L y)).trans (add_le_add hy hny)
  rw [hsum] at htri
  linarith [hy_norm, ht]

/-- `irwMajorantQuad` is always quadratic-affine on `EuclideanSpace ℝ n`. -/
theorem irwMajorantQuad_isQuadraticAffine {m d : Type*} [Fintype m] [Fintype d]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (L : Matrix d n ℝ) (W_k : Matrix d d ℝ) (c_k : ℝ) :
    IsQuadraticAffine (irwMajorantQuad A b lam L W_k c_k) := by
  classical
  let M := W_k * L
  let Q : Matrix n n ℝ := Aᵀ * A + lam • (Mᵀ * M)
  let l : EuclideanSpace ℝ n := (-2 : ℝ) • Aᵀ.toEuclideanLin b
  have hQ : Q.IsSymm := by
    rw [Matrix.IsSymm, transpose_add, transpose_smul, transpose_mul, transpose_transpose,
      transpose_mul, transpose_transpose]
  refine ⟨Q, l, ‖b‖ ^ 2 + c_k, hQ, fun x ↦ ?_⟩
  have h1 : ‖A.toEuclideanLin x - b‖ ^ 2 =
      ⟪x, (Aᵀ * A).toEuclideanLin x⟫_ℝ - 2 * ⟪Aᵀ.toEuclideanLin b, x⟫_ℝ + ‖b‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_toEuclideanLin_self, inner_toEuclideanLin_left,
      real_inner_comm x (Aᵀ.toEuclideanLin b)]
  have hQ_apply : ⟪x, Q.toEuclideanLin x⟫_ℝ =
      ⟪x, (Aᵀ * A).toEuclideanLin x⟫_ℝ + lam * ⟪x, (Mᵀ * M).toEuclideanLin x⟫_ℝ := by
    simp only [Q, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right]
  have hl_apply : ⟪l, x⟫_ℝ = (-2 : ℝ) * ⟪Aᵀ.toEuclideanLin b, x⟫_ℝ := by simp [l, inner_smul_left]
  rw [irwMajorantQuad_def, h1, show W_k * L = M from rfl, inner_toEuclideanLin_self M x, hQ_apply,
    hl_apply]
  ring

end QuadraticMajorant

section KernelAndStandardForm

/-- Left multiplication by an invertible matrix preserves the Euclidean kernel of `L`. -/
theorem ker_toEuclideanLin_mul_of_isUnit_left {d n : Type*} [Fintype d] [Fintype n]
    [DecidableEq d] [DecidableEq n] {W_k : Matrix d d ℝ} (hW : IsUnit W_k) (L : Matrix d n ℝ) :
    LinearMap.ker (W_k * L).toEuclideanLin = LinearMap.ker L.toEuclideanLin := by
  have hdet : IsUnit W_k.det := (isUnit_iff_isUnit_det W_k).mp hW
  ext x
  simp only [LinearMap.mem_ker, toEuclideanLin_mul_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have hinv := congrArg W_k⁻¹.toEuclideanLin h
  rwa [map_zero, toEuclideanLin_inv_mul_self hdet] at hinv

/-- If `ker A ∩ ker L = ⊥` and `W_k` is invertible, then `ker A ∩ ker (W_k * L) = ⊥`. -/
theorem ker_inter_eq_bot_of_isUnit {m d n : Type*} [Fintype d] [Fintype n]
    [DecidableEq d] [DecidableEq n] (A : Matrix m n ℝ) {L : Matrix d n ℝ} {W_k : Matrix d d ℝ}
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥)
    (hW : IsUnit W_k) :
    LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (W_k * L).toEuclideanLin = ⊥ := by
  rw [ker_toEuclideanLin_mul_of_isUnit_left hW L]; exact hker

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Standard-form transformation `\eqref{eq:MM_std}`: when `L` and `W_k` are square invertible,
substituting `x = (W_k * L)⁻¹ s` converts `irwMajorantQuad A b lam L W_k 0 x` into the
standard-form Tikhonov objective `‖(A * (W_k * L)⁻¹) s - b‖² + lam * ‖s‖²`. -/
theorem irwMajorantQuad_inv_mul_eq_tikhonovObjective
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    {L W_k : Matrix n n ℝ} (hL : IsUnit L) (hW : IsUnit W_k) (s : EuclideanSpace ℝ n) :
    irwMajorantQuad A b lam L W_k 0 ((W_k * L)⁻¹.toEuclideanLin s) =
      ‖(A * (W_k * L)⁻¹).toEuclideanLin s - b‖ ^ 2 + lam * ‖s‖ ^ 2 := by
  have hdet : IsUnit (W_k * L).det := (isUnit_iff_isUnit_det _).mp (hW.mul hL)
  rw [irwMajorantQuad_def, ← toEuclideanLin_mul_apply, toEuclideanLin_mul_inv_self hdet, add_zero]

/-- Standard-form equivalence of `IsLeast` minimizers between `\eqref{eq:MM}` and
`\eqref{eq:MM_std}` when `L` and `W_k` are invertible. -/
theorem isLeast_irwMajorantQuad_iff_isLeast_tikhonovObjective
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    {L W_k : Matrix n n ℝ} (hL : IsUnit L) (hW : IsUnit W_k) (s : EuclideanSpace ℝ n) :
    IsLeast (Set.range (irwMajorantQuad A b lam L W_k 0))
        (irwMajorantQuad A b lam L W_k 0 ((W_k * L)⁻¹.toEuclideanLin s)) ↔
      IsLeast (Set.range ((A * (W_k * L)⁻¹).tikhonovObjective b lam))
        ((A * (W_k * L)⁻¹).tikhonovObjective b lam s) := by
  have hdet : IsUnit (W_k * L).det := (isUnit_iff_isUnit_det _).mp (hW.mul hL)
  have hval (u : EuclideanSpace ℝ n) :
      irwMajorantQuad A b lam L W_k 0 ((W_k * L)⁻¹.toEuclideanLin u) =
        (A * (W_k * L)⁻¹).tikhonovObjective b lam u := by
    rw [irwMajorantQuad_inv_mul_eq_tikhonovObjective A b lam hL hW u, tikhonovObjective_def]
  have hrange :
      Set.range (irwMajorantQuad A b lam L W_k 0) =
        Set.range ((A * (W_k * L)⁻¹).tikhonovObjective b lam) := by
    ext r; constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(W_k * L).toEuclideanLin x, by rw [← hval, toEuclideanLin_inv_mul_self hdet]⟩
    · rintro ⟨u, rfl⟩; exact ⟨(W_k * L)⁻¹.toEuclideanLin u, hval u⟩
  rw [hrange, hval]

end KernelAndStandardForm

/-! ### 2. Smoothed $\ell_p$ Regularization and Quadratic Tangent Majorization -/

section LpWeightDiagDefs

variable {d : Type*} [DecidableEq d]

/-- Diagonal IRW weight matrix `W^{p, tau}(z) = diag((z_i ^ 2 + tau ^ 2) ^ ((p - 2) / 4))`. -/
noncomputable def lpWeightDiag (p tau : ℝ) (z : EuclideanSpace ℝ d) : Matrix d d ℝ :=
  Matrix.diagonal fun i ↦ ((z.ofLp i) ^ 2 + tau ^ 2) ^ ((p - 2) / 4)

/-- Definitional expansion of `lpWeightDiag`. -/
theorem lpWeightDiag_def (p tau : ℝ) (z : EuclideanSpace ℝ d) :
    lpWeightDiag p tau z =
      Matrix.diagonal fun i ↦ ((z.ofLp i) ^ 2 + tau ^ 2) ^ ((p - 2) / 4) := by rfl

@[simp, grind =] theorem lpWeightDiag_apply_self (p tau : ℝ) (z : EuclideanSpace ℝ d) (i : d) :
    lpWeightDiag p tau z i i = ((z.ofLp i) ^ 2 + tau ^ 2) ^ ((p - 2) / 4) := by
  simp [lpWeightDiag_def]

/-- For nonzero smoothing `tau ≠ 0`, `lpWeightDiag p tau z` is positive definite. -/
theorem posDef_lpWeightDiag (p : ℝ) {tau : ℝ} (htau : tau ≠ 0)
    (z : EuclideanSpace ℝ d) : (lpWeightDiag p tau z).PosDef := by
  rw [lpWeightDiag_def, posDef_diagonal_iff]
  exact fun i ↦
    Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero htau)) _

/-- For nonzero smoothing `tau ≠ 0`, `lpWeightDiag p tau z` is nonsingular (`IsUnit`). -/
theorem isUnit_lpWeightDiag [Fintype d] (p : ℝ) {tau : ℝ} (htau : tau ≠ 0)
    (z : EuclideanSpace ℝ d) : IsUnit (lpWeightDiag p tau z) :=
  (posDef_lpWeightDiag p htau z).isUnit

end LpWeightDiagDefs

section LpSmoothMajorization

variable {d n : Type*} [Fintype d] [Fintype n] [DecidableEq n]

/-- Smoothed $\ell_p$ variational regularizer
`(2 / p) * ∑ i, ((L x)_i ^ 2 + tau ^ 2) ^ (p / 2)`. -/
noncomputable def lpSmoothReg (p tau : ℝ) (L : Matrix d n ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  (2 / p) * ∑ i : d, (((L.toEuclideanLin x).ofLp i) ^ 2 + tau ^ 2) ^ (p / 2)

/-- Definitional expansion of `lpSmoothReg`. -/
theorem lpSmoothReg_def (p tau : ℝ) (L : Matrix d n ℝ) (x : EuclideanSpace ℝ n) :
    lpSmoothReg p tau L x =
      (2 / p) * ∑ i : d, (((L.toEuclideanLin x).ofLp i) ^ 2 + tau ^ 2) ^ (p / 2) := by rfl

private lemma norm_sq_lpWeightDiag_mul [DecidableEq d] (p tau : ℝ) (L : Matrix d n ℝ)
    (xBar x : EuclideanSpace ℝ n) :
    ‖(lpWeightDiag p tau (L.toEuclideanLin xBar) * L).toEuclideanLin x‖ ^ 2 =
      ∑ i : d, (((L.toEuclideanLin xBar).ofLp i) ^ 2 + tau ^ 2) ^ ((p - 2) / 2) *
        ((L.toEuclideanLin x).ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : ((lpWeightDiag p tau (L.toEuclideanLin xBar) * L).toEuclideanLin x).ofLp i =
      (((L.toEuclideanLin xBar).ofLp i) ^ 2 + tau ^ 2) ^ ((p - 2) / 4) *
        (L.toEuclideanLin x).ofLp i := by
    rw [toEuclideanLin_mul_apply, toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp,
      lpWeightDiag_def, mulVec_diagonal]
  rw [hcomp, Real.norm_eq_abs, sq_abs, mul_pow]
  have hpos : 0 ≤ ((L.toEuclideanLin xBar).ofLp i) ^ 2 + tau ^ 2 := by positivity
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos]; congr 2; push_cast; ring

private lemma lpSmoothReg_scalar_ineq {p a aBar : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    (ha : 0 < a) (haBar : 0 < aBar) :
    (2 / p) * a ^ (p / 2) ≤ aBar ^ ((p - 2) / 2) * a + (2 / p - 1) * aBar ^ (p / 2) := by
  rcases hp2.eq_or_lt with rfl | hlt
  · simp
  · have ham := Real.geom_mean_le_arith_mean2_weighted (by positivity) (by linarith)
      ha.le haBar.le (by ring : p / 2 + (1 - p / 2) = 1)
    have hmul := mul_le_mul_of_nonneg_left ham
      (mul_pos (div_pos two_pos hp0) (Real.rpow_pos_of_pos haBar ((p - 2) / 2))).le
    have hpow0 : aBar ^ ((p - 2) / 2) * aBar ^ (1 - p / 2) = 1 := by
      rw [← Real.rpow_add haBar, show (p - 2) / 2 + (1 - p / 2) = 0 by ring, Real.rpow_zero]
    have hpow1 : aBar ^ ((p - 2) / 2) * aBar = aBar ^ (p / 2) := by
      conv_lhs => enter [2]; rw [← Real.rpow_one aBar]
      rw [← Real.rpow_add haBar, show (p - 2) / 2 + 1 = p / 2 by ring]
    have hpne : p ≠ 0 := hp0.ne'
    have hleft : (2 / p) * aBar ^ ((p - 2) / 2) * (a ^ (p / 2) * aBar ^ (1 - p / 2)) =
        (2 / p) * a ^ (p / 2) := by
      rw [show (2 / p) * aBar ^ ((p - 2) / 2) * (a ^ (p / 2) * aBar ^ (1 - p / 2)) =
        (2 / p) * a ^ (p / 2) * (aBar ^ ((p - 2) / 2) * aBar ^ (1 - p / 2)) by ring, hpow0, mul_one]
    have hright : (2 / p) * aBar ^ ((p - 2) / 2) * ((p / 2) * a + (1 - p / 2) * aBar) =
        aBar ^ ((p - 2) / 2) * a + (2 / p - 1) * aBar ^ (p / 2) := by
      rw [show (2 / p) * aBar ^ ((p - 2) / 2) * ((p / 2) * a + (1 - p / 2) * aBar) =
          ((2 / p) * (p / 2)) * (aBar ^ ((p - 2) / 2) * a) +
            ((2 / p) * (1 - p / 2)) * (aBar ^ ((p - 2) / 2) * aBar) by ring, hpow1]
      field_simp
    rwa [hleft, hright] at hmul

private lemma hasFDerivAt_lpSmoothReg {p tau : ℝ} (hp : p ≠ 0) (htau : tau ≠ 0)
    (L : Matrix d n ℝ) (xBar : EuclideanSpace ℝ n) :
    HasFDerivAt (lpSmoothReg p tau L)
      (∑ i : d,
        (2 * (L.toEuclideanLin xBar).ofLp i *
          (((L.toEuclideanLin xBar).ofLp i) ^ 2 + tau ^ 2) ^ ((p - 2) / 2)) •
        ((EuclideanSpace.proj i).toContinuousLinearMap.comp
          L.toEuclideanLin.toContinuousLinearMap)) xBar := by
  have hterm (i : d) :
      HasFDerivAt
        (fun x : EuclideanSpace ℝ n ↦
          (((L.toEuclideanLin x).ofLp i) ^ 2 + tau ^ 2) ^ (p / 2))
        ((p * (L.toEuclideanLin xBar).ofLp i *
          (((L.toEuclideanLin xBar).ofLp i) ^ 2 + tau ^ 2) ^ ((p - 2) / 2)) •
          ((EuclideanSpace.proj i).toContinuousLinearMap.comp
            L.toEuclideanLin.toContinuousLinearMap)) xBar := by
    let φ := (EuclideanSpace.proj i).toContinuousLinearMap.comp
      L.toEuclideanLin.toContinuousLinearMap
    have hpos : ((L.toEuclideanLin xBar).ofLp i) ^ 2 + tau ^ 2 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero htau)).ne'
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + tau ^ 2)
        (2 * (L.toEuclideanLin xBar).ofLp i) ((L.toEuclideanLin xBar).ofLp i) := by
      simpa using (hasDerivAt_pow 2 ((L.toEuclideanLin xBar).ofLp i)).add_const (tau ^ 2)
    have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ (p / 2))
        ((p / 2) * (((L.toEuclideanLin xBar).ofLp i) ^ 2 + tau ^ 2) ^ (p / 2 - 1))
        (((L.toEuclideanLin xBar).ofLp i) ^ 2 + tau ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl hpos)
    have hcomp := (hrpow.comp ((L.toEuclideanLin xBar).ofLp i) hsq).comp_hasFDerivAt xBar
      φ.hasFDerivAt
    have hcoef : (p / 2) * (((L.toEuclideanLin xBar).ofLp i) ^ 2 + tau ^ 2) ^ (p / 2 - 1) *
        (2 * (L.toEuclideanLin xBar).ofLp i) = p * (L.toEuclideanLin xBar).ofLp i *
          (((L.toEuclideanLin xBar).ofLp i) ^ 2 + tau ^ 2) ^ ((p - 2) / 2) := by
      rw [show p / 2 - 1 = (p - 2) / 2 by ring]; ring
    rwa [hcoef] at hcomp
  have hsum : HasFDerivAt
      (fun x : EuclideanSpace ℝ n ↦
        ∑ i : d, (((L.toEuclideanLin x).ofLp i) ^ 2 + tau ^ 2) ^ (p / 2))
      (∑ i : d, (p * (L.toEuclideanLin xBar).ofLp i *
          (((L.toEuclideanLin xBar).ofLp i) ^ 2 + tau ^ 2) ^ ((p - 2) / 2)) •
          ((EuclideanSpace.proj i).toContinuousLinearMap.comp
            L.toEuclideanLin.toContinuousLinearMap)) xBar := HasFDerivAt.fun_sum fun i _ ↦ hterm i
  rw [show lpSmoothReg p tau L = fun x ↦
      (2 / p) * ∑ i : d, (((L.toEuclideanLin x).ofLp i) ^ 2 + tau ^ 2) ^ (p / 2) from rfl]
  convert hsum.const_mul (2 / p) using 1
  ext v; simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp

private lemma hasFDerivAt_weight_norm_sq [DecidableEq d] (p tau : ℝ) (L : Matrix d n ℝ)
    (xBar : EuclideanSpace ℝ n) :
    HasFDerivAt
      (fun x : EuclideanSpace ℝ n ↦
        ‖(lpWeightDiag p tau (L.toEuclideanLin xBar) * L).toEuclideanLin x‖ ^ 2)
      (∑ i : d,
        (2 * (L.toEuclideanLin xBar).ofLp i *
          (((L.toEuclideanLin xBar).ofLp i) ^ 2 + tau ^ 2) ^ ((p - 2) / 2)) •
        ((EuclideanSpace.proj i).toContinuousLinearMap.comp
          L.toEuclideanLin.toContinuousLinearMap)) xBar := by
  rw [show (fun x ↦ ‖(lpWeightDiag p tau (L.toEuclideanLin xBar) * L).toEuclideanLin x‖ ^ 2) =
      fun x ↦ ∑ i : d, (((L.toEuclideanLin xBar).ofLp i) ^ 2 + tau ^ 2) ^ ((p - 2) / 2) *
        ((L.toEuclideanLin x).ofLp i) ^ 2 from
      funext fun x ↦ norm_sq_lpWeightDiag_mul p tau L xBar x]
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  let φ := (EuclideanSpace.proj i).toContinuousLinearMap.comp
    L.toEuclideanLin.toContinuousLinearMap
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ n ↦ ((L.toEuclideanLin x).ofLp i) ^ 2)
      ((2 * (L.toEuclideanLin xBar).ofLp i) • φ) xBar := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * φ xBar) (φ xBar) := by
      simpa using hasDerivAt_pow 2 (φ xBar)
    exact hpow.comp_hasFDerivAt xBar φ.hasFDerivAt
  convert hsq.const_mul ((((L.toEuclideanLin xBar).ofLp i) ^ 2 + tau ^ 2) ^ ((p - 2) / 2)) using 1
  ext v; simp only [smul_apply, smul_eq_mul, φ]; ring

/-- **Quadratic tangent majorant theorem for smoothed $\ell_p$ regularization (`0 < p ≤ 2`)**:
for `0 < p`, `p ≤ 2`, `tau ≠ 0`, and `0 ≤ lam`, `irwMajorantQuad` with diagonal weight matrix
`W_k = lpWeightDiag p tau (L xBar)` and explicit constant
`c_k = lam * (lpSmoothReg p tau L xBar - ‖(W_k * L) xBar‖²)` satisfies `0 ≤ c_k` and is a genuine
`IsQuadTangentMajorant` of `variationalObj A b lam (lpSmoothReg p tau L)` at `xBar`. -/
theorem isQuadTangentMajorant_lpSmoothReg {m : Type*} [Fintype m] [DecidableEq d]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) {lam p tau : ℝ}
    (hlam : 0 ≤ lam) (hp0 : 0 < p) (hp2 : p ≤ 2) (htau : tau ≠ 0)
    (L : Matrix d n ℝ) (xBar : EuclideanSpace ℝ n) :
    let W_k := lpWeightDiag p tau (L.toEuclideanLin xBar)
    let c_k := lam * (lpSmoothReg p tau L xBar - ‖(W_k * L).toEuclideanLin xBar‖ ^ 2)
    0 ≤ c_k ∧
      IsQuadTangentMajorant (variationalObj A b lam (lpSmoothReg p tau L))
        (irwMajorantQuad A b lam L W_k c_k) xBar := by
  intro W_k c_k
  have hdiff_eq :
      lpSmoothReg p tau L xBar - ‖(W_k * L).toEuclideanLin xBar‖ ^ 2 =
        ∑ i : d,
          ((2 / p - 1) * (((L.toEuclideanLin xBar).ofLp i) ^ 2 + tau ^ 2) ^ (p / 2) +
            tau ^ 2 * (((L.toEuclideanLin xBar).ofLp i) ^ 2 + tau ^ 2) ^ ((p - 2) / 2)) := by
    rw [lpSmoothReg_def, norm_sq_lpWeightDiag_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set z := (L.toEuclideanLin xBar).ofLp i
    set aBar := z ^ 2 + tau ^ 2
    have haBar : 0 < aBar := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero htau)
    have hpow : aBar ^ ((p - 2) / 2) * aBar = aBar ^ (p / 2) := by
      conv_lhs => enter [2]; rw [← Real.rpow_one aBar]
      rw [← Real.rpow_add haBar, show (p - 2) / 2 + 1 = p / 2 by ring]
    rw [show z ^ 2 = aBar - tau ^ 2 by simp only [aBar]; ring, mul_sub,
      show (2 / p) * aBar ^ (p / 2) - (aBar ^ ((p - 2) / 2) * aBar -
        aBar ^ ((p - 2) / 2) * tau ^ 2) = (2 / p) * aBar ^ (p / 2) -
        aBar ^ ((p - 2) / 2) * aBar + tau ^ 2 * aBar ^ ((p - 2) / 2) by ring, hpow]
    ring
  have hc_nonneg : 0 ≤ c_k := by
    dsimp only [c_k]; rw [hdiff_eq]
    refine mul_nonneg hlam (Finset.sum_nonneg fun i _ ↦ ?_)
    have h2p : 0 ≤ 2 / p - 1 := sub_nonneg.mpr ((one_le_div hp0).mpr hp2)
    have hpos : 0 ≤ ((L.toEuclideanLin xBar).ofLp i) ^ 2 + tau ^ 2 := by positivity
    positivity
  refine ⟨hc_nonneg, irwMajorantQuad_isQuadraticAffine A b lam L W_k c_k, ?_, ?_, ?_⟩
  · intro x
    rw [variationalObj_def, irwMajorantQuad_def]
    have hreg : lpSmoothReg p tau L x ≤
        ‖(W_k * L).toEuclideanLin x‖ ^ 2 +
          (lpSmoothReg p tau L xBar - ‖(W_k * L).toEuclideanLin xBar‖ ^ 2) := by
      rw [hdiff_eq, lpSmoothReg_def, norm_sq_lpWeightDiag_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      set u := (L.toEuclideanLin x).ofLp i
      set a := u ^ 2 + tau ^ 2
      set aBar := ((L.toEuclideanLin xBar).ofLp i) ^ 2 + tau ^ 2
      have ha : 0 < a := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero htau)
      have haBar : 0 < aBar := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero htau)
      have hsc := lpSmoothReg_scalar_ineq hp0 hp2 ha haBar
      rw [show aBar ^ ((p - 2) / 2) * a + (2 / p - 1) * aBar ^ (p / 2) =
          aBar ^ ((p - 2) / 2) * u ^ 2 +
            ((2 / p - 1) * aBar ^ (p / 2) + tau ^ 2 * aBar ^ ((p - 2) / 2)) by
          simp only [a]; ring] at hsc
      exact hsc
    have hlam_reg := mul_le_mul_of_nonneg_left hreg hlam
    dsimp only [c_k]; linarith
  · simp only [variationalObj_def, irwMajorantQuad_def, c_k]; ring
  · have hdata : HasFDerivAt (fun x : EuclideanSpace ℝ n ↦ ‖A.toEuclideanLin x - b‖ ^ 2)
        (2 • (innerSL ℝ (A.toEuclideanLin xBar - b)).comp A.toEuclideanLin.toContinuousLinearMap)
        xBar :=
      (A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.sub_const b).norm_sq
    obtain ⟨D, hReg, hQuad⟩ : ∃ D,
        HasFDerivAt (lpSmoothReg p tau L) D xBar ∧
        HasFDerivAt (fun x ↦ ‖(W_k * L).toEuclideanLin x‖ ^ 2) D xBar :=
      ⟨_, hasFDerivAt_lpSmoothReg hp0.ne' htau L xBar, hasFDerivAt_weight_norm_sq p tau L xBar⟩
    have hf : HasFDerivAt (variationalObj A b lam (lpSmoothReg p tau L))
        ((2 • (innerSL ℝ (A.toEuclideanLin xBar - b)).comp
          A.toEuclideanLin.toContinuousLinearMap) + lam • D) xBar := hdata.add (hReg.const_mul lam)
    have hg : HasFDerivAt (irwMajorantQuad A b lam L W_k c_k)
        ((2 • (innerSL ℝ (A.toEuclideanLin xBar - b)).comp
          A.toEuclideanLin.toContinuousLinearMap) + lam • D) xBar :=
      (hdata.add (hQuad.const_mul lam)).add_const c_k
    exact ⟨by rw [hf.fderiv, hg.fderiv], hf.differentiableAt⟩

end LpSmoothMajorization

/-! ### 3. $\mathbf{A}$-Weighted Pseudoinverse, Oblique Projector, and 1D Difference Matrix -/

section AWeightedPseudoinverse

variable {m d n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n]

/-- Oblique projector `E = 1 - K * (A * K).pinv * A` onto the `A`-orthogonal complement of
`range K` (`\eqref{eq:Apseudo}`). -/
noncomputable def aWeightedObliqueProj (A : Matrix m n ℝ) (K : Matrix n p ℝ) : Matrix n n ℝ :=
  1 - K * (A * K).pinv * A

/-- Definitional expansion of `aWeightedObliqueProj`. -/
theorem aWeightedObliqueProj_def (A : Matrix m n ℝ) (K : Matrix n p ℝ) :
    aWeightedObliqueProj A K = 1 - K * (A * K).pinv * A := by rfl

/-- `aWeightedObliqueProj` is idempotent: `E * E = E`. -/
@[simp, grind =] theorem aWeightedObliqueProj_mul_self (A : Matrix m n ℝ) (K : Matrix n p ℝ) :
    aWeightedObliqueProj A K * aWeightedObliqueProj A K = aWeightedObliqueProj A K := by
  rw [aWeightedObliqueProj_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  have hpen : (K * (A * K).pinv * A) * (K * (A * K).pinv * A) = K * (A * K).pinv * A := by
    calc (K * (A * K).pinv * A) * (K * (A * K).pinv * A)
        = K * ((A * K).pinv * (A * K) * (A * K).pinv) * A := by simp only [Matrix.mul_assoc]
      _ = K * (A * K).pinv * A := by rw [pinv_mul_self_mul_pinv]
  simp only [Matrix.one_mul, Matrix.mul_one, hpen, sub_self, sub_zero]

/-- `A`-weighted pseudoinverse `B_A^\dagger = (1 - K * (A * K).pinv * A) * B.pinv`
(`\eqref{eq:Apseudo}`). -/
noncomputable def aWeightedPinv [Fintype d] (A : Matrix m n ℝ) (B : Matrix d n ℝ)
    (K : Matrix n p ℝ) : Matrix n d ℝ :=
  (1 - K * (A * K).pinv * A) * B.pinv

/-- Definitional expansion of `aWeightedPinv`. -/
theorem aWeightedPinv_def [Fintype d] (A : Matrix m n ℝ) (B : Matrix d n ℝ) (K : Matrix n p ℝ) :
    aWeightedPinv A B K = (1 - K * (A * K).pinv * A) * B.pinv := by rfl

/-- Expression of `aWeightedPinv` as `aWeightedObliqueProj A K * B.pinv`. -/
theorem aWeightedPinv_eq_obliqueProj_mul [Fintype d] (A : Matrix m n ℝ) (B : Matrix d n ℝ)
    (K : Matrix n p ℝ) :
    aWeightedPinv A B K = aWeightedObliqueProj A K * B.pinv := by rfl

/-- If `range K = ker B`, then `B * aWeightedPinv A B K = B * B.pinv`. -/
theorem mul_aWeightedPinv [Fintype d] [DecidableEq p] (A : Matrix m n ℝ) {B : Matrix d n ℝ}
    {K : Matrix n p ℝ} (hK : LinearMap.range K.toEuclideanLin = LinearMap.ker B.toEuclideanLin) :
    B * aWeightedPinv A B K = B * B.pinv := by
  have hBK : B * K = 0 := by
    refine toEuclideanLin.injective (LinearMap.ext fun z ↦ ?_)
    rw [map_zero, LinearMap.zero_apply, toEuclideanLin_mul_apply]
    exact LinearMap.mem_ker.mp (hK.le ⟨z, rfl⟩)
  rw [aWeightedPinv_def, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one]
  simp only [← Matrix.mul_assoc, hBK, Matrix.zero_mul, sub_zero]

/-- Orthogonality of `A * aWeightedPinv A B K` to `range (A * K)`:
`(A * K)ᵀ * (A * aWeightedPinv A B K) = 0`. -/
@[grind =] theorem transpose_mul_aWeightedPinv [Fintype d] (A : Matrix m n ℝ)
    (B : Matrix d n ℝ) (K : Matrix n p ℝ) :
    (A * K)ᵀ * (A * aWeightedPinv A B K) = 0 := by
  have hAK : (A * K)ᵀ * (A * K) * (A * K).pinv = (A * K)ᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      conjTranspose_mul_self_mul_pinv (A * K)
  calc (A * K)ᵀ * (A * aWeightedPinv A B K)
      = ((A * K)ᵀ * (A - A * K * (A * K).pinv * A)) * B.pinv := by
          rw [aWeightedPinv_def, ← Matrix.mul_assoc A, Matrix.mul_sub, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = ((A * K)ᵀ * A - ((A * K)ᵀ * (A * K) * (A * K).pinv) * A) * B.pinv := by
          rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hAK, sub_self, Matrix.zero_mul]

/-- When `range K = ker B`, `ker A ∩ ker B = ⊥`, and `K.mulVec` is injective, `A * K` has
injective `mulVec` and `aWeightedObliqueProj A K * K = 0`. -/
theorem aWeightedObliqueProj_mul_right [DecidableEq p] (A : Matrix m n ℝ)
    {B : Matrix d n ℝ} {K : Matrix n p ℝ}
    (hK : LinearMap.range K.toEuclideanLin = LinearMap.ker B.toEuclideanLin)
    (hKinj : Function.Injective K.mulVec)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker B.toEuclideanLin = ⊥) :
    Function.Injective (A * K).mulVec ∧ aWeightedObliqueProj A K * K = 0 := by
  have hAKinj : Function.Injective (A * K).mulVec := by
    intro y₁ y₂ hy
    have h0 : (A * K) *ᵥ (y₁ - y₂) = 0 := by rw [mulVec_sub, hy, sub_self]
    have hmem : K.toEuclideanLin (WithLp.toLp 2 (y₁ - y₂)) ∈
        LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker B.toEuclideanLin := by
      refine ⟨LinearMap.mem_ker.mpr (WithLp.ofLp_injective 2 ?_), hK.le ⟨_, rfl⟩⟩
      simpa [toEuclideanLin, toLpLin_apply, mulVec_mulVec] using h0
    rw [hker, Submodule.mem_bot] at hmem
    have hKy : K *ᵥ y₁ = K *ᵥ y₂ := sub_eq_zero.mp <| by
      rw [← mulVec_sub]; exact congrArg WithLp.ofLp hmem
    exact hKinj hKy
  refine ⟨hAKinj, ?_⟩
  have hdet : IsUnit ((A * K)ᵀ * (A * K)).det := by
    rw [← isUnit_iff_isUnit_det]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (isUnit_conjTranspose_mul_self_iff_mulVec_injective (A * K)).mpr hAKinj
  have hpinv : (A * K).pinv * (A * K) = 1 := by
    rw [pinv_eq_of_mulVec_injective hAKinj]
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      nonsing_inv_mul ((A * K)ᵀ * (A * K)) hdet
  rw [aWeightedObliqueProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc K _ A,
    Matrix.mul_assoc K _ K, Matrix.mul_assoc (A * K).pinv A K, hpinv, Matrix.mul_one, sub_self]

/-- **Pythagorean orthogonal decomposition for `\eqref{eq:MM_w_std}`**: for
`x_A = K ((A * K).pinv b)` and all `s, y`,
`‖A (B_A^† s + K y) - b‖² = ‖A (B_A^† s) - (b - A x_A)‖² + ‖A (K y - x_A)‖²`. -/
theorem norm_toEuclideanLin_aWeightedPinv_add_sq [Fintype d] [DecidableEq d] [DecidableEq m]
    [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix d n ℝ) (K : Matrix n p ℝ)
    (b : EuclideanSpace ℝ m) (s : EuclideanSpace ℝ d) (y : EuclideanSpace ℝ p) :
    let x_A := K.toEuclideanLin ((A * K).pinv.toEuclideanLin b)
    ‖A.toEuclideanLin ((aWeightedPinv A B K).toEuclideanLin s + K.toEuclideanLin y) - b‖ ^ 2 =
      ‖A.toEuclideanLin ((aWeightedPinv A B K).toEuclideanLin s) - (b - A.toEuclideanLin x_A)‖ ^ 2 +
        ‖A.toEuclideanLin (K.toEuclideanLin y - x_A)‖ ^ 2 := by
  intro x_A
  set u := A.toEuclideanLin ((aWeightedPinv A B K).toEuclideanLin s) - (b - A.toEuclideanLin x_A)
  set v := A.toEuclideanLin (K.toEuclideanLin y - x_A)
  have hsplit :
      A.toEuclideanLin ((aWeightedPinv A B K).toEuclideanLin s + K.toEuclideanLin y) - b =
        u + v := by
    dsimp only [u, v]; rw [map_add, map_sub]; abel
  have hv : v = (A * K).toEuclideanLin (y - (A * K).pinv.toEuclideanLin b) := by
    dsimp only [v, x_A]; rw [← map_sub, toEuclideanLin_mul_apply]
  have horth1 : ⟪A.toEuclideanLin ((aWeightedPinv A B K).toEuclideanLin s), v⟫_ℝ = 0 := by
    rw [hv, inner_toEuclideanLin_right, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
      Matrix.mul_assoc, transpose_mul_aWeightedPinv, map_zero, LinearMap.zero_apply,
      inner_zero_left]
  have horth2 : ⟪b - A.toEuclideanLin x_A, v⟫_ℝ = 0 := by
    have hb : b - A.toEuclideanLin x_A = (1 - (A * K) * (A * K).pinv).toEuclideanLin b := by
      dsimp only [x_A]
      rw [map_sub, LinearMap.sub_apply, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
        ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, Matrix.mul_assoc]
    have hprod : (A * K)ᵀ * (1 - (A * K) * (A * K).pinv) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one]
      have hpinv : (A * K)ᵀ * ((A * K) * (A * K).pinv) = (A * K)ᵀ := by
        simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
          conjTranspose_mul_self_mul_pinv (A * K)
      rw [hpinv, sub_self]
    rw [hb, hv, inner_toEuclideanLin_right, ← toEuclideanLin_mul_apply, hprod, map_zero,
      LinearMap.zero_apply, inner_zero_left]
  have horth : ⟪u, v⟫_ℝ = 0 := by dsimp only [u]; rw [inner_sub_left, horth1, horth2, sub_zero]
  rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) u v horth, ← sq,
    ← sq]

private lemma exists_decomp_of_range_eq_ker [Fintype d] [DecidableEq d] [DecidableEq p]
    (A : Matrix m n ℝ) (B : Matrix d n ℝ) (K : Matrix n p ℝ)
    (hK : LinearMap.range K.toEuclideanLin = LinearMap.ker B.toEuclideanLin)
    (x : EuclideanSpace ℝ n) :
    ∃ y : EuclideanSpace ℝ p,
      x = (aWeightedPinv A B K).toEuclideanLin (B.toEuclideanLin x) + K.toEuclideanLin y := by
  have hmem : x - (aWeightedPinv A B K).toEuclideanLin (B.toEuclideanLin x) ∈
      LinearMap.ker B.toEuclideanLin := by
    rw [LinearMap.mem_ker, map_sub, ← toEuclideanLin_mul_apply, mul_aWeightedPinv A hK,
      toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
      mul_pinv_mul_self, sub_self]
  rw [← hK, LinearMap.mem_range] at hmem
  obtain ⟨y, hy⟩ := hmem
  exact ⟨y, by rw [hy, add_sub_cancel]⟩

private lemma standard_form_of_s [Fintype d] [DecidableEq d] [DecidableEq m] [DecidableEq p]
    (A : Matrix m n ℝ) (B : Matrix d n ℝ) (K : Matrix n p ℝ)
    (hK : LinearMap.range K.toEuclideanLin = LinearMap.ker B.toEuclideanLin)
    (b : EuclideanSpace ℝ m) (lam : ℝ) (s : EuclideanSpace ℝ d) :
    let x_A := K.toEuclideanLin ((A * K).pinv.toEuclideanLin b)
    let x := (aWeightedPinv A B K).toEuclideanLin s + x_A
    ‖A.toEuclideanLin ((aWeightedPinv A B K).toEuclideanLin s) -
        (b - A.toEuclideanLin x_A)‖ ^ 2 + lam * ‖s‖ ^ 2 =
      ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖B.toEuclideanLin x‖ ^ 2 +
        lam * ‖(1 - B * B.pinv).toEuclideanLin s‖ ^ 2 := by
  intro x_A x
  have hxA_ker : B.toEuclideanLin x_A = 0 :=
    LinearMap.mem_ker.mp (hK.le ⟨(A * K).pinv.toEuclideanLin b, rfl⟩)
  have hBx : B.toEuclideanLin x = (B * B.pinv).toEuclideanLin s := by
    dsimp only [x]
    rw [map_add, hxA_ker, add_zero, ← toEuclideanLin_mul_apply, mul_aWeightedPinv A hK]
  have hs_split : ‖s‖ ^ 2 =
      ‖(B * B.pinv).toEuclideanLin s‖ ^ 2 + ‖(1 - B * B.pinv).toEuclideanLin s‖ ^ 2 := by
    have hsum : s = (B * B.pinv).toEuclideanLin s + (1 - B * B.pinv).toEuclideanLin s := by
      rw [← LinearMap.add_apply, ← map_add, add_sub_cancel, toEuclideanLin, toLpLin_one,
        LinearMap.id_apply]
    have horth : ⟪(B * B.pinv).toEuclideanLin s, (1 - B * B.pinv).toEuclideanLin s⟫_ℝ = 0 := by
      have hsym : (B * B.pinv)ᵀ = B * B.pinv := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv B).eq
      have hprod : (B * B.pinv)ᵀ * (1 - B * B.pinv) = 0 := by
        rw [hsym, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc B B.pinv,
          ← Matrix.mul_assoc B.pinv B B.pinv, pinv_mul_self_mul_pinv, sub_self]
      rw [inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply, hprod, map_zero,
        LinearMap.zero_apply, inner_zero_right]
    conv_lhs => rw [hsum]
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ horth, ← sq, ← sq]
  have hres : ‖A.toEuclideanLin x - b‖ ^ 2 =
      ‖A.toEuclideanLin ((aWeightedPinv A B K).toEuclideanLin s) -
        (b - A.toEuclideanLin x_A)‖ ^ 2 := by
    rw [show x = (aWeightedPinv A B K).toEuclideanLin s +
        K.toEuclideanLin ((A * K).pinv.toEuclideanLin b) from rfl,
      norm_toEuclideanLin_aWeightedPinv_add_sq]
    simp [x_A]
  rw [hres, hBx, hs_split]; ring

/-- **Equivalence of `\eqref{eq:MM}` and `\eqref{eq:MM_w_std}`**: under `range K = ker B` and
`0 ≤ lam`, a vector `x` minimizes `‖A x - b‖² + lam * ‖B x‖²` iff `s = B x` minimizes
`‖A B_A^† s - (b - A x_A)‖² + lam * ‖s‖²` with the same objective value, and conversely a
minimizer `s` of `\eqref{eq:MM_w_std}` yields a minimizer `x = B_A^† s + x_A` of `\eqref{eq:MM}`
with the same value; moreover, if `ker A ∩ ker B = ⊥`, every minimizer `x` of `\eqref{eq:MM}`
satisfies `x = B_A^† (B x) + x_A`. -/
theorem isLeast_irwMajorantQuad_iff_aWeightedPinv [Fintype d] [DecidableEq d] [DecidableEq m]
    [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix d n ℝ) (K : Matrix n p ℝ)
    (b : EuclideanSpace ℝ m) {lam : ℝ} (hlam : 0 ≤ lam)
    (hK : LinearMap.range K.toEuclideanLin = LinearMap.ker B.toEuclideanLin) :
    let x_A := K.toEuclideanLin ((A * K).pinv.toEuclideanLin b)
    let f : EuclideanSpace ℝ n → ℝ := fun x ↦
      ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖B.toEuclideanLin x‖ ^ 2
    let g : EuclideanSpace ℝ d → ℝ := fun s ↦
      ‖A.toEuclideanLin ((aWeightedPinv A B K).toEuclideanLin s) -
        (b - A.toEuclideanLin x_A)‖ ^ 2 + lam * ‖s‖ ^ 2
    (∀ x, g (B.toEuclideanLin x) ≤ f x) ∧
    (∀ s, f ((aWeightedPinv A B K).toEuclideanLin s + x_A) ≤ g s) ∧
    (∀ x, IsLeast (Set.range f) (f x) →
      IsLeast (Set.range g) (g (B.toEuclideanLin x)) ∧ f x = g (B.toEuclideanLin x)) ∧
    (∀ s, IsLeast (Set.range g) (g s) →
      IsLeast (Set.range f) (f ((aWeightedPinv A B K).toEuclideanLin s + x_A)) ∧
        g s = f ((aWeightedPinv A B K).toEuclideanLin s + x_A)) ∧
    (LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker B.toEuclideanLin = ⊥ →
      ∀ x, IsLeast (Set.range f) (f x) →
        x = (aWeightedPinv A B K).toEuclideanLin (B.toEuclideanLin x) + x_A) := by
  intro x_A f g
  have hle1 : ∀ x, g (B.toEuclideanLin x) ≤ f x := fun x ↦ by
    obtain ⟨y, hy⟩ := exists_decomp_of_range_eq_ker A B K hK x
    have hnorm := norm_toEuclideanLin_aWeightedPinv_add_sq A B K b (B.toEuclideanLin x) y
    dsimp only at hnorm; rw [← hy] at hnorm; dsimp only [f, g]; rw [hnorm]
    linarith [sq_nonneg ‖A.toEuclideanLin (K.toEuclideanLin y - x_A)‖]
  have hle2 : ∀ s, f ((aWeightedPinv A B K).toEuclideanLin s + x_A) ≤ g s := fun s ↦ by
    have hs := standard_form_of_s A B K hK b lam s
    dsimp only at hs; dsimp only [f, g]
    have hnn : 0 ≤ lam * ‖(1 - B * B.pinv).toEuclideanLin s‖ ^ 2 := by positivity
    linarith
  refine ⟨hle1, hle2, ?_, ?_, ?_⟩
  · intro x hx
    have heq := le_antisymm ((hx.2 ⟨_, rfl⟩).trans (hle2 _)) (hle1 x)
    refine ⟨⟨⟨B.toEuclideanLin x, rfl⟩, ?_⟩, heq⟩
    rintro _ ⟨s, rfl⟩; exact heq ▸ (hx.2 ⟨_, rfl⟩).trans (hle2 s)
  · intro s hs
    have heq := le_antisymm ((hs.2 ⟨_, rfl⟩).trans (hle1 _)) (hle2 s)
    refine ⟨⟨⟨_, rfl⟩, ?_⟩, heq⟩
    rintro _ ⟨x, rfl⟩; exact heq ▸ (hs.2 ⟨_, rfl⟩).trans (hle1 x)
  · intro hker x hx
    obtain ⟨y, hy⟩ := exists_decomp_of_range_eq_ker A B K hK x
    have hnorm := norm_toEuclideanLin_aWeightedPinv_add_sq A B K b (B.toEuclideanLin x) y
    dsimp only at hnorm; rw [← hy] at hnorm
    have hmin : f x ≤ g (B.toEuclideanLin x) := (hx.2 ⟨_, rfl⟩).trans (hle2 _)
    have hzero : ‖A.toEuclideanLin (K.toEuclideanLin y - x_A)‖ ^ 2 = 0 := by
      have hnn := sq_nonneg ‖A.toEuclideanLin (K.toEuclideanLin y - x_A)‖
      dsimp only [f, g] at hmin; linarith
    have hsub0 : K.toEuclideanLin y - x_A = 0 := by
      have hm : K.toEuclideanLin y - x_A ∈
          LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker B.toEuclideanLin :=
        ⟨LinearMap.mem_ker.mpr (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)),
          Submodule.sub_mem _ (hK.le ⟨y, rfl⟩) (hK.le ⟨(A * K).pinv.toEuclideanLin b, rfl⟩)⟩
      rwa [hker, Submodule.mem_bot] at hm
    conv_lhs => rw [hy, sub_eq_zero.mp hsub0]

end AWeightedPseudoinverse

section SchurObliqueProjector

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

/-- Schur-complement oblique projector `P = 1 - A * K * (Kᵀ * A * K)⁻¹ * Kᵀ`
(`\eqref{eq_F_square}`). -/
noncomputable def schurObliqueProj (A : Matrix n n ℝ) (K : Matrix n p ℝ) : Matrix n n ℝ :=
  1 - A * K * (Kᵀ * A * K)⁻¹ * Kᵀ

/-- Definitional expansion of `schurObliqueProj`. -/
theorem schurObliqueProj_def (A : Matrix n n ℝ) (K : Matrix n p ℝ) :
    schurObliqueProj A K = 1 - A * K * (Kᵀ * A * K)⁻¹ * Kᵀ := by rfl

/-- When `Kᵀ * A * K` is invertible, `schurObliqueProj A K * (A * K) = 0`. -/
theorem schurObliqueProj_mul_mul {A : Matrix n n ℝ} {K : Matrix n p ℝ}
    (hKAK : IsUnit (Kᵀ * A * K)) : schurObliqueProj A K * (A * K) = 0 := by
  have hdet : IsUnit (Kᵀ * A * K).det := (isUnit_iff_isUnit_det _).mp hKAK
  calc schurObliqueProj A K * (A * K)
      = A * K - A * K * ((Kᵀ * A * K)⁻¹ * (Kᵀ * A * K)) := by
          rw [schurObliqueProj_def, Matrix.sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [nonsing_inv_mul _ hdet, Matrix.mul_one, sub_self]

/-- When `Kᵀ * A * K` is invertible, `Kᵀ * schurObliqueProj A K = 0`. -/
theorem transpose_mul_schurObliqueProj {A : Matrix n n ℝ} {K : Matrix n p ℝ}
    (hKAK : IsUnit (Kᵀ * A * K)) : Kᵀ * schurObliqueProj A K = 0 := by
  have hdet : IsUnit (Kᵀ * A * K).det := (isUnit_iff_isUnit_det _).mp hKAK
  calc Kᵀ * schurObliqueProj A K
      = Kᵀ - ((Kᵀ * A * K) * (Kᵀ * A * K)⁻¹) * Kᵀ := by
          rw [schurObliqueProj_def, Matrix.mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [mul_nonsing_inv _ hdet, Matrix.one_mul, sub_self]

/-- When `Kᵀ * A * K` is invertible, `schurObliqueProj A K` is idempotent: `P * P = P`. -/
theorem schurObliqueProj_mul_self {A : Matrix n n ℝ} {K : Matrix n p ℝ}
    (hKAK : IsUnit (Kᵀ * A * K)) :
    schurObliqueProj A K * schurObliqueProj A K = schurObliqueProj A K := by
  have hmul : schurObliqueProj A K * (A * K * (Kᵀ * A * K)⁻¹ * Kᵀ) = 0 := by
    calc schurObliqueProj A K * (A * K * (Kᵀ * A * K)⁻¹ * Kᵀ)
        = (schurObliqueProj A K * (A * K)) * (Kᵀ * A * K)⁻¹ * Kᵀ := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [schurObliqueProj_mul_mul hKAK, Matrix.zero_mul, Matrix.zero_mul]
  calc schurObliqueProj A K * schurObliqueProj A K
      = schurObliqueProj A K * 1 -
          schurObliqueProj A K * (A * K * (Kᵀ * A * K)⁻¹ * Kᵀ) := by
          rw [schurObliqueProj_def, Matrix.mul_sub]
    _ = schurObliqueProj A K := by rw [Matrix.mul_one, hmul, sub_zero]

/-- **Schur-complement elimination `\eqref{eq_F_square}`**: when `Kᵀ * A * K` is invertible, the
left-preconditioned augmented system `[L.pinvᵀ; Kᵀ] A (M s + K s_A) = [L.pinvᵀ; Kᵀ] b` is
equivalent to solving `s_A = (Kᵀ * A * K)⁻¹ Kᵀ (b - A M s)` and the Schur-reduced system
`(L.pinvᵀ * P * A * M) s = (L.pinvᵀ * P) b` with `P = schurObliqueProj A K`. -/
theorem schur_elim_iff {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix n n ℝ} {K : Matrix n p ℝ} (hKAK : IsUnit (Kᵀ * A * K))
    (L : Matrix d n ℝ) (M : Matrix n d ℝ) (b : EuclideanSpace ℝ n)
    (s : EuclideanSpace ℝ d) (s_A : EuclideanSpace ℝ p) :
    ((L.pinv)ᵀ.toEuclideanLin (A.toEuclideanLin (M.toEuclideanLin s + K.toEuclideanLin s_A)) =
        (L.pinv)ᵀ.toEuclideanLin b ∧
      Kᵀ.toEuclideanLin (A.toEuclideanLin (M.toEuclideanLin s + K.toEuclideanLin s_A)) =
        Kᵀ.toEuclideanLin b) ↔
      (s_A = (Kᵀ * A * K)⁻¹.toEuclideanLin
          (Kᵀ.toEuclideanLin (b - A.toEuclideanLin (M.toEuclideanLin s))) ∧
        ((L.pinv)ᵀ * schurObliqueProj A K * A * M).toEuclideanLin s =
          ((L.pinv)ᵀ * schurObliqueProj A K).toEuclideanLin b) := by
  have hdet : IsUnit (Kᵀ * A * K).det := (isUnit_iff_isUnit_det _).mp hKAK
  have hKeq : Kᵀ.toEuclideanLin (A.toEuclideanLin (M.toEuclideanLin s + K.toEuclideanLin s_A)) =
      Kᵀ.toEuclideanLin b ↔
      s_A = (Kᵀ * A * K)⁻¹.toEuclideanLin
        (Kᵀ.toEuclideanLin (b - A.toEuclideanLin (M.toEuclideanLin s))) := by
    have hsplit :
        Kᵀ.toEuclideanLin (A.toEuclideanLin (M.toEuclideanLin s + K.toEuclideanLin s_A)) =
          Kᵀ.toEuclideanLin (A.toEuclideanLin (M.toEuclideanLin s)) +
            (Kᵀ * A * K).toEuclideanLin s_A := by
      rw [map_add, map_add]; congr 1; simp only [← toEuclideanLin_mul_apply, Matrix.mul_assoc]
    rw [hsplit]; constructor
    · intro h
      have hsub : (Kᵀ * A * K).toEuclideanLin s_A =
          Kᵀ.toEuclideanLin (b - A.toEuclideanLin (M.toEuclideanLin s)) := by
        rw [map_sub]; exact eq_sub_of_add_eq' h
      have hinv := congrArg (Kᵀ * A * K)⁻¹.toEuclideanLin hsub
      rwa [toEuclideanLin_inv_mul_self hdet] at hinv
    · intro hsA; rw [hsA, toEuclideanLin_mul_inv_self hdet, map_sub]; abel
  have hres (hsA : s_A = (Kᵀ * A * K)⁻¹.toEuclideanLin
      (Kᵀ.toEuclideanLin (b - A.toEuclideanLin (M.toEuclideanLin s)))) :
      A.toEuclideanLin (M.toEuclideanLin s + K.toEuclideanLin s_A) - b =
        (schurObliqueProj A K).toEuclideanLin (A.toEuclideanLin (M.toEuclideanLin s) - b) := by
    have hAK : A.toEuclideanLin (K.toEuclideanLin s_A) =
        (A * K * (Kᵀ * A * K)⁻¹ * Kᵀ).toEuclideanLin
          (b - A.toEuclideanLin (M.toEuclideanLin s)) := by
      rw [hsA]; simp only [← toEuclideanLin_mul_apply, Matrix.mul_assoc]
    have hPsub := map_sub toEuclideanLin (1 : Matrix n n ℝ) (A * K * (Kᵀ * A * K)⁻¹ * Kᵀ)
    have hP : (schurObliqueProj A K).toEuclideanLin (A.toEuclideanLin (M.toEuclideanLin s) - b) =
        (A.toEuclideanLin (M.toEuclideanLin s) - b) -
          (A * K * (Kᵀ * A * K)⁻¹ * Kᵀ).toEuclideanLin
            (A.toEuclideanLin (M.toEuclideanLin s) - b) := by
      rw [schurObliqueProj_def, hPsub, LinearMap.sub_apply, toEuclideanLin, toLpLin_one,
        LinearMap.id_apply]
    rw [map_add, hAK, hP, ← neg_sub b (A.toEuclideanLin (M.toEuclideanLin s)), map_neg]; abel
  have hlin_eq :
      (L.pinv)ᵀ.toEuclideanLin
          ((schurObliqueProj A K).toEuclideanLin (A.toEuclideanLin (M.toEuclideanLin s) - b)) =
        ((L.pinv)ᵀ * schurObliqueProj A K * A * M).toEuclideanLin s -
          ((L.pinv)ᵀ * schurObliqueProj A K).toEuclideanLin b := by
    rw [map_sub, map_sub, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
      ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, Matrix.mul_assoc, Matrix.mul_assoc]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hKeq.mp h2, ?_⟩
    have h1' : (L.pinv)ᵀ.toEuclideanLin
        (A.toEuclideanLin (M.toEuclideanLin s + K.toEuclideanLin s_A) - b) = 0 := by
      rw [map_sub, h1, sub_self]
    rwa [hres (hKeq.mp h2), hlin_eq, sub_eq_zero] at h1'
  · rintro ⟨hsA, h1⟩
    refine ⟨?_, hKeq.mpr hsA⟩
    have h0 : (L.pinv)ᵀ.toEuclideanLin
        (A.toEuclideanLin (M.toEuclideanLin s + K.toEuclideanLin s_A) - b) = 0 := by
      rw [hres hsA, hlin_eq, h1, sub_self]
    rwa [map_sub, sub_eq_zero] at h0

end SchurObliqueProjector

section DiffMat1D

/-- 1D discrete gradient (forward-difference) matrix `D₁ ∈ ℝ^{(n - 1) × n}` (`\eqref{1DD}`),
with `D₁ i i = 1` and `D₁ i (i + 1) = -1`. -/
def diffMat1D (n : ℕ) : Matrix (Fin (n - 1)) (Fin n) ℝ :=
  Matrix.of fun (i : Fin (n - 1)) (j : Fin n) ↦
    if (j : ℕ) = (i : ℕ) then (1 : ℝ) else if (j : ℕ) = (i : ℕ) + 1 then -1 else 0

/-- Definitional expansion of `diffMat1D`. -/
theorem diffMat1D_def (n : ℕ) :
    diffMat1D n = Matrix.of fun (i : Fin (n - 1)) (j : Fin n) ↦
      if (j : ℕ) = (i : ℕ) then (1 : ℝ) else if (j : ℕ) = (i : ℕ) + 1 then -1 else 0 := by rfl

@[simp, grind =] theorem diffMat1D_apply (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    diffMat1D n i j =
      if (j : ℕ) = (i : ℕ) then (1 : ℝ) else if (j : ℕ) = (i : ℕ) + 1 then -1 else 0 := by rfl

private lemma diffMat1D_mulVec_apply (n : ℕ) (x : Fin n → ℝ) (i : Fin (n - 1)) :
    (diffMat1D n *ᵥ x) i = x ⟨i, by omega⟩ - x ⟨(i : ℕ) + 1, by omega⟩ := by
  have hi1 : (⟨(i : ℕ), by omega⟩ : Fin n) ≠ ⟨(i : ℕ) + 1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; simp only at hv; omega
  rw [mulVec, dotProduct, Finset.sum_eq_add ⟨i, by omega⟩ ⟨(i : ℕ) + 1, by omega⟩ hi1]
  · simp [diffMat1D_apply]; ring
  · rintro j _ ⟨hj1, hj2⟩
    have hne1 : (j : ℕ) ≠ i := fun h ↦ hj1 (Fin.ext h)
    have hne2 : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hj2 (Fin.ext h)
    simp [diffMat1D_apply, hne1, hne2]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- For `1 ≤ n`, the kernel of `(diffMat1D n).toEuclideanLin` is the 1-dimensional subspace of
constant vectors `ℝ ∙ (1, ..., 1)`. -/
theorem ker_toEuclideanLin_diffMat1D {n : ℕ} (hn : 1 ≤ n) :
    LinearMap.ker (diffMat1D n).toEuclideanLin = ℝ ∙ WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := by
  ext x; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]; constructor
  · intro hx
    have hstep (k : ℕ) (hk : k < n) : x.ofLp ⟨k, hk⟩ = x.ofLp ⟨0, hn⟩ := by
      induction k with
      | zero => rfl
      | succ m ih =>
        have hm : m < n - 1 := by omega
        have hdiff := congrFun (congrArg WithLp.ofLp hx) ⟨m, hm⟩
        change (diffMat1D n *ᵥ x.ofLp) ⟨m, hm⟩ = 0 at hdiff
        rw [diffMat1D_mulVec_apply] at hdiff; linarith [ih (by omega)]
    refine ⟨x.ofLp ⟨0, hn⟩, WithLp.ofLp_injective 2 (funext fun j ↦ ?_)⟩
    simpa [smul_eq_mul, mul_one] using (hstep j.1 j.2).symm
  · rintro ⟨c, rfl⟩
    apply WithLp.ofLp_injective 2; ext i
    change (diffMat1D n *ᵥ (c • fun _ : Fin n ↦ (1 : ℝ))) i = 0
    rw [diffMat1D_mulVec_apply]; simp

/-- The 1D discrete gradient matrix `diffMat1D n` has full row rank `n - 1`. -/
theorem rank_diffMat1D (n : ℕ) : (diffMat1D n).rank = n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim (diffMat1D 0) 0, rank_zero]
  · have hsum := (diffMat1D n).toEuclideanLin.finrank_range_add_finrank_ker
    rw [← (diffMat1D n).rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace,
      Fintype.card_fin, ker_toEuclideanLin_diffMat1D hn] at hsum
    have hones_ne : WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
      have h0 := congrFun (congrArg WithLp.ofLp h) ⟨0, hn⟩; simp at h0
    rw [finrank_span_singleton hones_ne] at hsum; omega

end DiffMat1D

/-! ### 4. Projected Generalized Tikhonov Optimality and WGCV Residual Identity -/

section GeneralizedTikhonovWGCV

variable {m d n : Type*} [Fintype m] [Fintype d] [Fintype n] [DecidableEq n]

/-- Generalized Tikhonov objective `‖A_k y - b_k‖² + μ * ‖L_k y‖²` (`\eqref{Asolve}`). -/
noncomputable def genTikhonovObjective (A_k : Matrix m n ℝ) (L_k : Matrix d n ℝ)
    (b_k : EuclideanSpace ℝ m) (μ : ℝ) (y : EuclideanSpace ℝ n) : ℝ :=
  ‖A_k.toEuclideanLin y - b_k‖ ^ 2 + μ * ‖L_k.toEuclideanLin y‖ ^ 2

/-- Definitional expansion of `genTikhonovObjective`. -/
theorem genTikhonovObjective_def (A_k : Matrix m n ℝ) (L_k : Matrix d n ℝ)
    (b_k : EuclideanSpace ℝ m) (μ : ℝ) (y : EuclideanSpace ℝ n) :
    genTikhonovObjective A_k L_k b_k μ y =
      ‖A_k.toEuclideanLin y - b_k‖ ^ 2 + μ * ‖L_k.toEuclideanLin y‖ ^ 2 := by rfl

/-- Generalized Tikhonov regularized inverse matrix `(A_kᵀ * A_k + μ • (L_kᵀ * L_k))⁻¹ * A_kᵀ`
(`\eqref{Asolve}`), reusing `Matrix.genTikhonovRegMatrix`. -/
noncomputable abbrev genTikhonovMatrix (A_k : Matrix m n ℝ) (L_k : Matrix d n ℝ) (μ : ℝ) :
    Matrix n m ℝ :=
  Matrix.genTikhonovRegMatrix A_k L_k μ

/-- Definitional expansion of `genTikhonovMatrix`. -/
theorem genTikhonovMatrix_def (A_k : Matrix m n ℝ) (L_k : Matrix d n ℝ) (μ : ℝ) :
    genTikhonovMatrix A_k L_k μ = (A_kᵀ * A_k + μ • (L_kᵀ * L_k))⁻¹ * A_kᵀ :=
  Matrix.genTikhonovRegMatrix_def A_k L_k μ

private lemma genTikhonovMatrix_stationary_eq [DecidableEq m] [DecidableEq d]
    (A_k : Matrix m n ℝ) (L_k : Matrix d n ℝ) (b_k : EuclideanSpace ℝ m) {μ : ℝ}
    (hunit : IsUnit (A_kᵀ * A_k + μ • (L_kᵀ * L_k))) :
    let y_k := (genTikhonovMatrix A_k L_k μ).toEuclideanLin b_k
    A_kᵀ.toEuclideanLin (A_k.toEuclideanLin y_k - b_k) +
        μ • L_kᵀ.toEuclideanLin (L_k.toEuclideanLin y_k) = 0 := by
  intro y_k
  have hdet : IsUnit (A_kᵀ * A_k + μ • (L_kᵀ * L_k)).det :=
    (isUnit_iff_isUnit_det _).mp hunit
  have hmul : (A_kᵀ * A_k + μ • (L_kᵀ * L_k)) * genTikhonovMatrix A_k L_k μ = A_kᵀ := by
    rw [genTikhonovMatrix_def, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hlin : (A_kᵀ * A_k + μ • (L_kᵀ * L_k)).toEuclideanLin y_k = A_kᵀ.toEuclideanLin b_k := by
    dsimp only [y_k]; rw [← toEuclideanLin_mul_apply, hmul]
  have hexp : (A_kᵀ * A_k + μ • (L_kᵀ * L_k)).toEuclideanLin y_k =
      A_kᵀ.toEuclideanLin (A_k.toEuclideanLin y_k) +
        μ • L_kᵀ.toEuclideanLin (L_k.toEuclideanLin y_k) := by
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  rw [map_sub, sub_add_eq_add_sub, ← hexp, hlin, sub_self]

/-- **Exact quadratic excess identity for generalized Tikhonov regularization**: whenever
`A_kᵀ * A_k + μ • (L_kᵀ * L_k)` is invertible and `y_k = (genTikhonovMatrix A_k L_k μ) b_k`,
every `y` satisfies `obj y - obj y_k = ‖A_k (y - y_k)‖² + μ * ‖L_k (y - y_k)‖²`. -/
theorem genTikhonovObjective_sub [DecidableEq m] (A_k : Matrix m n ℝ) (L_k : Matrix d n ℝ)
    (b_k : EuclideanSpace ℝ m) {μ : ℝ}
    (hunit : IsUnit (A_kᵀ * A_k + μ • (L_kᵀ * L_k))) (y : EuclideanSpace ℝ n) :
    let y_k := (genTikhonovMatrix A_k L_k μ).toEuclideanLin b_k
    genTikhonovObjective A_k L_k b_k μ y - genTikhonovObjective A_k L_k b_k μ y_k =
      ‖A_k.toEuclideanLin (y - y_k)‖ ^ 2 + μ * ‖L_k.toEuclideanLin (y - y_k)‖ ^ 2 := by
  classical
  intro y_k
  set v := y - y_k
  have hy : y = y_k + v := (add_sub_cancel y_k y).symm
  have hstat := genTikhonovMatrix_stationary_eq A_k L_k b_k hunit
  dsimp only at hstat
  have hinner : ⟪A_k.toEuclideanLin y_k - b_k, A_k.toEuclideanLin v⟫_ℝ +
      μ * ⟪L_k.toEuclideanLin y_k, L_k.toEuclideanLin v⟫_ℝ = 0 := by
    have h0 : ⟪v, A_kᵀ.toEuclideanLin (A_k.toEuclideanLin y_k - b_k) +
        μ • L_kᵀ.toEuclideanLin (L_k.toEuclideanLin y_k)⟫_ℝ = 0 := by rw [hstat, inner_zero_right]
    rw [inner_add_right, inner_smul_right, ← inner_toEuclideanLin_left,
      ← inner_toEuclideanLin_left] at h0
    rw [real_inner_comm] at h0; nth_rw 2 [real_inner_comm] at h0; exact h0
  have h1 : ‖A_k.toEuclideanLin y - b_k‖ ^ 2 =
      ‖A_k.toEuclideanLin y_k - b_k‖ ^ 2 +
        2 * ⟪A_k.toEuclideanLin y_k - b_k, A_k.toEuclideanLin v⟫_ℝ +
        ‖A_k.toEuclideanLin v‖ ^ 2 := by
    rw [show A_k.toEuclideanLin y - b_k =
        (A_k.toEuclideanLin y_k - b_k) + A_k.toEuclideanLin v by rw [hy, map_add]; abel,
      norm_add_sq_real]
  have h2 : ‖L_k.toEuclideanLin y‖ ^ 2 =
      ‖L_k.toEuclideanLin y_k‖ ^ 2 +
        2 * ⟪L_k.toEuclideanLin y_k, L_k.toEuclideanLin v⟫_ℝ + ‖L_k.toEuclideanLin v‖ ^ 2 := by
    rw [show L_k.toEuclideanLin y = L_k.toEuclideanLin y_k + L_k.toEuclideanLin v by
      rw [hy, map_add], norm_add_sq_real]
  dsimp only [genTikhonovObjective]; rw [h1, h2]; linarith

/-- For `0 ≤ μ` and invertible normal matrix `A_kᵀ * A_k + μ • (L_kᵀ * L_k)`,
`y_k = (genTikhonovMatrix A_k L_k μ).toEuclideanLin b_k` globally minimizes
`genTikhonovObjective A_k L_k b_k μ`. -/
theorem isLeast_genTikhonovObjective [DecidableEq m] (A_k : Matrix m n ℝ) (L_k : Matrix d n ℝ)
    (b_k : EuclideanSpace ℝ m) {μ : ℝ} (hμ : 0 ≤ μ)
    (hunit : IsUnit (A_kᵀ * A_k + μ • (L_kᵀ * L_k))) :
    IsLeast (Set.range (genTikhonovObjective A_k L_k b_k μ))
      (genTikhonovObjective A_k L_k b_k μ ((genTikhonovMatrix A_k L_k μ).toEuclideanLin b_k)) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hid := genTikhonovObjective_sub A_k L_k b_k hunit y
  dsimp only at hid
  have hnn : 0 ≤ ‖A_k.toEuclideanLin (y - (genTikhonovMatrix A_k L_k μ).toEuclideanLin b_k)‖ ^ 2 +
      μ * ‖L_k.toEuclideanLin (y - (genTikhonovMatrix A_k L_k μ).toEuclideanLin b_k)‖ ^ 2 := by
    positivity
  linarith

/-- Unique attainment of the generalized Tikhonov minimum: for `0 ≤ μ` and invertible
`A_kᵀ * A_k + μ • (L_kᵀ * L_k)`, `obj y = obj y_k` iff `y = y_k`. -/
theorem genTikhonovObjective_eq_iff [DecidableEq m] (A_k : Matrix m n ℝ) (L_k : Matrix d n ℝ)
    (b_k : EuclideanSpace ℝ m) {μ : ℝ} (hμ : 0 ≤ μ)
    (hunit : IsUnit (A_kᵀ * A_k + μ • (L_kᵀ * L_k))) (y : EuclideanSpace ℝ n) :
    genTikhonovObjective A_k L_k b_k μ y =
      genTikhonovObjective A_k L_k b_k μ ((genTikhonovMatrix A_k L_k μ).toEuclideanLin b_k) ↔
      y = (genTikhonovMatrix A_k L_k μ).toEuclideanLin b_k := by
  classical
  set y_k := (genTikhonovMatrix A_k L_k μ).toEuclideanLin b_k
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg _ h⟩
  have hid := genTikhonovObjective_sub A_k L_k b_k hunit y
  dsimp only at hid; rw [heq, sub_self] at hid
  have h1 := sq_nonneg ‖A_k.toEuclideanLin (y - y_k)‖
  have h2 : 0 ≤ μ * ‖L_k.toEuclideanLin (y - y_k)‖ ^ 2 := by positivity
  have hA0 : A_k.toEuclideanLin (y - y_k) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hL0 : μ • L_k.toEuclideanLin (y - y_k) = 0 := by
    rcases mul_eq_zero.mp (by linarith : μ * ‖L_k.toEuclideanLin (y - y_k)‖ ^ 2 = 0) with
      rfl | hnorm0
    · simp
    · rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0), smul_zero]
  have hH0 : (A_kᵀ * A_k + μ • (L_kᵀ * L_k)).toEuclideanLin (y - y_k) = 0 := by
    have hA' : (A_kᵀ * A_k).toEuclideanLin (y - y_k) = 0 := by
      rw [toEuclideanLin_mul_apply, hA0, map_zero]
    have hL' : (μ • (L_kᵀ * L_k)).toEuclideanLin (y - y_k) = 0 := by
      rw [map_smul, LinearMap.smul_apply, toEuclideanLin_mul_apply, ← map_smul, hL0, map_zero]
    rw [map_add, LinearMap.add_apply, hA', hL', add_zero]
  have hdet : IsUnit (A_kᵀ * A_k + μ • (L_kᵀ * L_k)).det := (isUnit_iff_isUnit_det _).mp hunit
  have hinv := congrArg (A_kᵀ * A_k + μ • (L_kᵀ * L_k))⁻¹.toEuclideanLin hH0
  rw [map_zero, toEuclideanLin_inv_mul_self hdet] at hinv
  exact sub_eq_zero.mp hinv

/-- Normal-equation optimality characterization for `\eqref{Asolve}`: when `0 ≤ μ` and
`A_kᵀ * A_k + μ • (L_kᵀ * L_k)` is invertible, `y` minimizes
`genTikhonovObjective A_k L_k b_k μ` iff `(A_kᵀ * A_k + μ • (L_kᵀ * L_k)) y = A_kᵀ b_k` iff
`y = (genTikhonovMatrix A_k L_k μ) b_k`. -/
theorem isLeast_genTikhonovObjective_iff_normal_eq [DecidableEq m] (A_k : Matrix m n ℝ)
    (L_k : Matrix d n ℝ) (b_k : EuclideanSpace ℝ m) {μ : ℝ} (hμ : 0 ≤ μ)
    (hunit : IsUnit (A_kᵀ * A_k + μ • (L_kᵀ * L_k))) (y : EuclideanSpace ℝ n) :
    List.TFAE [
      IsLeast (Set.range (genTikhonovObjective A_k L_k b_k μ))
        (genTikhonovObjective A_k L_k b_k μ y),
      (A_kᵀ * A_k + μ • (L_kᵀ * L_k)).toEuclideanLin y = A_kᵀ.toEuclideanLin b_k,
      y = (genTikhonovMatrix A_k L_k μ).toEuclideanLin b_k] := by
  have hdet : IsUnit (A_kᵀ * A_k + μ • (L_kᵀ * L_k)).det := (isUnit_iff_isUnit_det _).mp hunit
  tfae_have 1 ↔ 3 := by
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ isLeast_genTikhonovObjective A_k L_k b_k hμ hunit⟩
    have heq := le_antisymm (hy.2 ⟨_, rfl⟩)
      ((isLeast_genTikhonovObjective A_k L_k b_k hμ hunit).2 ⟨y, rfl⟩)
    exact (genTikhonovObjective_eq_iff A_k L_k b_k hμ hunit y).mp heq
  tfae_have 2 ↔ 3 := by
    constructor
    · intro h
      have hinv := congrArg (A_kᵀ * A_k + μ • (L_kᵀ * L_k))⁻¹.toEuclideanLin h
      rwa [toEuclideanLin_inv_mul_self hdet, ← toEuclideanLin_mul_apply] at hinv
    · intro hy
      rw [hy, genTikhonovMatrix_def, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
        mul_nonsing_inv _ hdet, Matrix.one_mul]
  tfae_finish

/-- Counterexample showing that Eq. `\eqref{Asolve}` (`main.tex:478`) as literally written —
with `λ` in the objective `‖A_k y - b_k‖₂² + λ ‖L_k y‖₂²` and `λ²` in the closed-form matrix
`(A_kᵀ * A_k + λ² • (L_kᵀ * L_k))⁻¹ * A_kᵀ * b_k` — fails to minimize the objective: for
`A_k = L_k = 1`, `b_k = ![1]`, and `lam = 2`, the true minimizer `y_min` gives objective value
`2 / 3`, whereas the literal formula `y_lit` gives `18 / 25 > 2 / 3` and is not a minimizer. -/
theorem counterexample_asolve_lam_sq :
    let A_k : Matrix (Fin 1) (Fin 1) ℝ := 1
    let L_k : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b_k : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let lam : ℝ := 2
    let y_min : EuclideanSpace ℝ (Fin 1) := (genTikhonovMatrix A_k L_k lam).toEuclideanLin b_k
    let y_lit : EuclideanSpace ℝ (Fin 1) :=
      (genTikhonovMatrix A_k L_k (lam ^ 2)).toEuclideanLin b_k
    0 < lam ∧
    IsUnit (A_kᵀ * A_k + lam • (L_kᵀ * L_k)) ∧
    IsUnit (A_kᵀ * A_k + (lam ^ 2) • (L_kᵀ * L_k)) ∧
    genTikhonovObjective A_k L_k b_k lam y_min < genTikhonovObjective A_k L_k b_k lam y_lit ∧
    ¬ IsLeast (Set.range (genTikhonovObjective A_k L_k b_k lam))
      (genTikhonovObjective A_k L_k b_k lam y_lit) := by
  intro A_k L_k b_k lam y_min y_lit
  have hlam : 0 < lam := by norm_num [lam]
  have hM (c : ℝ) (hc : 0 < c) :
      IsUnit (A_kᵀ * A_k + c • (L_kᵀ * L_k)) ∧
        genTikhonovMatrix A_k L_k c = (1 + c)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hsum : A_kᵀ * A_k + c • (L_kᵀ * L_k) = (1 + c) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      dsimp only [A_k, L_k]
      rw [Matrix.transpose_one, Matrix.mul_one, add_smul, one_smul]
    have hne : (1 + c) ≠ 0 := by linarith
    have hmul : ((1 + c) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * ((1 + c)⁻¹ • 1) = 1 := by
      rw [smul_mul_smul_comm, Matrix.mul_one, mul_inv_cancel₀ hne, one_smul]
    have hmul' : ((1 + c)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * ((1 + c) • 1) = 1 := by
      rw [smul_mul_smul_comm, Matrix.mul_one, inv_mul_cancel₀ hne, one_smul]
    have hunit : IsUnit (A_kᵀ * A_k + c • (L_kᵀ * L_k)) := by
      rw [hsum]
      exact ⟨⟨(1 + c) • 1, (1 + c)⁻¹ • 1, hmul, hmul'⟩, rfl⟩
    have hdet : IsUnit ((1 + c) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det :=
      (isUnit_iff_isUnit_det _).mp (hsum ▸ hunit)
    have hinv : ((1 + c) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (1 + c)⁻¹ • 1 := by
      calc
        ((1 + c) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹
            = ((1 + c) • 1)⁻¹ * (((1 + c) • 1) * ((1 + c)⁻¹ • 1)) := by
                rw [hmul, Matrix.mul_one]
        _ = (((1 + c) • 1)⁻¹ * ((1 + c) • 1)) * ((1 + c)⁻¹ • 1) := by rw [Matrix.mul_assoc]
        _ = (1 + c)⁻¹ • 1 := by rw [nonsing_inv_mul _ hdet, Matrix.one_mul]
    refine ⟨hunit, ?_⟩
    rw [genTikhonovMatrix_def, hsum, hinv, show A_kᵀ = 1 from Matrix.transpose_one, Matrix.mul_one]
  obtain ⟨hunit_min, hmat_min⟩ := hM lam hlam
  obtain ⟨hunit_lit, hmat_lit⟩ := hM (lam ^ 2) (sq_pos_of_pos hlam)
  have hbnorm : ‖b_k‖ ^ 2 = 1 := by simp [b_k, EuclideanSpace.norm_sq_eq]
  have hobj (t : ℝ) :
      genTikhonovObjective A_k L_k b_k lam (t • b_k) = (t - 1) ^ 2 + lam * t ^ 2 := by
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (t • b_k) = t • b_k := by
      rw [toEuclideanLin, toLpLin_one, LinearMap.id_apply]
    dsimp only [genTikhonovObjective, A_k, L_k]
    rw [h1, show t • b_k - b_k = (t - 1) • b_k by rw [sub_smul, one_smul],
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs, hbnorm, mul_one, mul_one]
  have hy_min : y_min = (1 + lam)⁻¹ • b_k := by
    dsimp only [y_min]
    rw [hmat_min, map_smul, LinearMap.smul_apply, toEuclideanLin, toLpLin_one,
      LinearMap.id_apply]
  have hy_lit : y_lit = (1 + lam ^ 2)⁻¹ • b_k := by
    dsimp only [y_lit]
    rw [hmat_lit, map_smul, LinearMap.smul_apply, toEuclideanLin, toLpLin_one,
      LinearMap.id_apply]
  have hval_min : genTikhonovObjective A_k L_k b_k lam y_min = 2 / 3 := by
    rw [hy_min, hobj]
    norm_num [lam]
  have hval_lit : genTikhonovObjective A_k L_k b_k lam y_lit = 18 / 25 := by
    rw [hy_lit, hobj]
    norm_num [lam]
  have hlt : genTikhonovObjective A_k L_k b_k lam y_min <
      genTikhonovObjective A_k L_k b_k lam y_lit := by
    rw [hval_min, hval_lit]
    norm_num
  refine ⟨hlam, hunit_min, hunit_lit, hlt, ?_⟩
  intro hleast
  exact not_le_of_gt hlt (hleast.2 ⟨y_min, rfl⟩)

/-- Coordinate `mulVec` residual identity in `\eqref{eq:wgcv}`:
`A_k *ᵥ ((genTikhonovMatrix A_k L_k μ) *ᵥ b_k) - b_k =
  (A_k * genTikhonovMatrix A_k L_k μ - 1) *ᵥ b_k`. -/
theorem mulVec_genTikhonovMatrix_sub_eq [DecidableEq m] (A_k : Matrix m n ℝ) (L_k : Matrix d n ℝ)
    (b_k : m → ℝ) (μ : ℝ) :
    A_k *ᵥ ((genTikhonovMatrix A_k L_k μ) *ᵥ b_k) - b_k =
      (A_k * genTikhonovMatrix A_k L_k μ - 1) *ᵥ b_k := by
  rw [mulVec_mulVec, sub_mulVec, one_mulVec]

/-- Euclidean residual identity in `\eqref{eq:wgcv}`:
`A_k ((genTikhonovMatrix A_k L_k μ) b_k) - b_k = (A_k * genTikhonovMatrix A_k L_k μ - 1) b_k`. -/
theorem toEuclideanLin_genTikhonovMatrix_sub_eq [DecidableEq m] (A_k : Matrix m n ℝ)
    (L_k : Matrix d n ℝ) (b_k : EuclideanSpace ℝ m) (μ : ℝ) :
    A_k.toEuclideanLin ((genTikhonovMatrix A_k L_k μ).toEuclideanLin b_k) - b_k =
      (A_k * genTikhonovMatrix A_k L_k μ - 1).toEuclideanLin b_k :=
  WithLp.ofLp_injective 2 (mulVec_genTikhonovMatrix_sub_eq A_k L_k b_k.ofLp μ)

/-- Exact WGCV objective identity `\eqref{eq:wgcv}`: for any weight `ω` and scalar `k_num`,
`k_num * ‖A_k y_k - b_k‖² / tr(1 - ω • A_k A_{k,μ}^†)² =
  k_num * ‖(A_k A_{k,μ}^† - 1) b_k‖² / tr(1 - ω • A_k A_{k,μ}^†)²`. -/
theorem wgcv_numerator_eq [DecidableEq m] (A_k : Matrix m n ℝ) (L_k : Matrix d n ℝ)
    (b_k : EuclideanSpace ℝ m) (μ ω k_num : ℝ) :
    let y_k := (genTikhonovMatrix A_k L_k μ).toEuclideanLin b_k
    let H := A_k * genTikhonovMatrix A_k L_k μ
    k_num * ‖A_k.toEuclideanLin y_k - b_k‖ ^ 2 / (1 - ω • H).trace ^ 2 =
      k_num * ‖(H - 1).toEuclideanLin b_k‖ ^ 2 / (1 - ω • H).trace ^ 2 := by
  intro y_k H
  rw [show A_k.toEuclideanLin y_k - b_k = (H - 1).toEuclideanLin b_k from
    toEuclideanLin_genTikhonovMatrix_sub_eq A_k L_k b_k μ]

end GeneralizedTikhonovWGCV

end Papers.arxiv_2510_18853
