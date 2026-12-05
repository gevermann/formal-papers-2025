module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kira van Treek, Javier F. Peña, Juan C.
   Vera, Luis F. Zuluaga, "Linear Convergence and Error Bounds for Optimization Without Strong
   Convexity", arXiv:2510.27540, https://arxiv.org/abs/2510.27540. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2510_27540.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Smoothness and Quadratic Optimization Errata Counterexamples

Self-contained compiling counterexamples on canonical Euclidean spaces (`Euc 1`, `Euc 2`)
documenting gradient-descent smoothness and PSD quadratic optimization discrepancies in
`LC_EB_PLQ_arXiv.tex` (`arXiv:2510.27540v1`), verified under
standard Lean axioms (companion proximal-splitting, ADMM, and Proposition 5 counterexamples live
in `Papers/arxiv_2510_27540/PLQErrataExamples.lean`):

1. **Reciprocal smoothness constant**:
   For $f_1(x) = \|x\|^2$ on $\mathbb{R}^1$ and $\lambda = 4$, $\nabla f_1(x) = 2x$ is
   $(\lambda / 2)$-Lipschitz (since $\lambda / 2 = 2$), yet $F_{GD}(x) = x - 4 \nabla f_1(x) = -7x$
   is neither nonexpansive nor $(1/2)$-averaged (the true Baillon--Haddad smoothness modulus is
   the reciprocal $2 / \lambda = 1 / 2$).
2. **Strong convexity without Lipschitz smoothness (`\label{prop:linconv}`, item (ii))**:
   For $f_2(x) = \frac{1}{2} x_0^2 + x_0^4$ on $\mathbb{R}^1$, $f_2$ is differentiable and
   $1$-strongly convex, and $\lambda = 1 \in (0, 2/\mu)$, yet $F_{GD}(x) = -4 x_0^3$ is neither
   nonexpansive nor $(1/2)$-averaged because $\nabla f_2$ is not globally Lipschitz.
3. **Feasibility vs. existence of an optimal solution for PSD QP**:
   For $n = m = 2$, $Q = \mathrm{diag}(1, 0) \succeq 0$ ($Q \ne 0$, $\lambda_{\max}(Q) = 1$),
   $c = (0, -1)^\top$, $A = -I_2$, $b = 0$, $\gamma = 1/2$, and $\alpha = 1/2$, the feasible set
   $X = \mathbb{R}_+^2$ is nonempty and $\gamma \lambda_{\max}(Q) = 1/2 < 1$, yet the objective is
   unbounded below on $X$, no optimal solution exists, $\mathcal{F}_{F_{DR}} = \emptyset$, and
   the Douglas--Rachford iterates diverge.
4. **Condition-number-only rates for singular PSD QP (`\label{lem:subGzP.QP}`(ii), Remark 1)**:
For $Q = \mathrm{diag}(0, 1) \succeq 0$ ($\kappa^+(Q) = 1$),
   $c = 0$, $b = 0$, $A = \begin{pmatrix} 1 & 10 \\ -1 & 0 \end{pmatrix}$, $\gamma = 1/2$,
   $0$ is the unique minimizer and $\mathcal{F}_{F_{DR}} = \{0\}$, yet
   $G_\emptyset^{-1}(0) \not\subseteq P_\emptyset = X$ and all claimed rates/EB bounds fail.

## Main declarations

- `errataGradFun`, `lipschitzWith_gradient_errataGradFun`,
  `not_isNonexpansive_gdOp_errataGradFun`, `not_isAveragedOp_gdOp_errataGradFun`.
- `errataQuarticFun`, `strongConvexOn_errataQuarticFun`,
  `not_exists_lipschitzWith_gradient_errataQuarticFun`,
  `not_isNonexpansive_gdOp_errataQuarticFun`, `not_isAveragedOp_gdOp_errataQuarticFun`.
- `errataQPMatrix`, `errataQPLinear`, `errataQPFeasibleSet`, `errataQPObj`, `errataQPDrOp`,
  `errataQPObj_unboundedBelow`, `not_exists_isMinOn_errataQPObj`, `errataQPDrOp_eq_of_mem`,
  `fixSet_errataQPDrOp_eq_empty`, `not_tendsto_iterate_errataQPDrOp_zero`.
- `errata2Q`, `errata2A`, `errata2FeasibleSet`, `errata2Obj`, `isMinOn_errata2Obj_zero`,
  `eq_zero_of_mem_errata2FeasibleSet_isMinOn`, `errata2DrOp`, `errata2AdmmDrOp`,
  `proxOp_errata2Obj`, `proxOp_charIndicator_errata2FeasibleSet_eq_self`, `errata2DrOp_eq_of_mem`,
  `fixSet_errata2DrOp_eq_singleton_zero`, `errata2GEmpty`,
  `not_subset_errata2GEmpty_preimage_zero`, `errata2TestPt`,
  `not_hasLocalErrorBound_errata2DrOp`, `not_hasLinearConvergenceOn_errata2AdmmDrOp`.

## Source correspondence

- `LC_EB_PLQ_arXiv.tex` (`arXiv:2510.27540v1`):
  - Section 1: `errataGradFun`, `not_isNonexpansive_gdOp_errataGradFun`,
    `not_isAveragedOp_gdOp_errataGradFun`.
  - Section 4.2 (`\label{prop:linconv}` (ii)): `errataQuarticFun`,
    `strongConvexOn_errataQuarticFun`, `not_isNonexpansive_gdOp_errataQuarticFun`,
    `not_isAveragedOp_gdOp_errataQuarticFun`.
  - Section 4.4: `errataQPMatrix`, `errataQPLinear`,
    `errataQPFeasibleSet`, `errataQPObj`, `errataQPDrOp`, `fixSet_errataQPDrOp_eq_empty`,
    `not_tendsto_iterate_errataQPDrOp_zero`.
  - Section 4.4 (`\label{lem:subGzP.QP}` (ii), Remark 1): `errata2Q`,
    `errata2A`, `errata2FeasibleSet`, `errata2Obj`, `fixSet_errata2DrOp_eq_singleton_zero`,
    `errata2GEmpty`, `not_subset_errata2GEmpty_preimage_zero`, `not_hasLocalErrorBound_errata2DrOp`,
    `not_hasLinearConvergenceOn_errata2AdmmDrOp`.
-/

@[expose] public section

open Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped ENNReal NNReal InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2510_27540

/-! ### 1. Reciprocal Smoothness Constant in Gradient Descent Averagedness -/

/-- Quadratic test function $f_1(x) = \|x\|^2$ on $\mathbb{R}^1$. -/
noncomputable def errataGradFun (x : Euc 1) : ℝ :=
  ‖x‖ ^ 2

/-- Definitional unfolding for `errataGradFun`. -/
theorem errataGradFun_def :
    errataGradFun = fun x : Euc 1 ↦ ‖x‖ ^ 2 :=
  rfl

/-- Evaluation lemma for `errataGradFun`. -/
@[simp]
theorem errataGradFun_apply (x : Euc 1) :
    errataGradFun x = ‖x‖ ^ 2 :=
  rfl

/-- Exact gradient of $f_1(x) = \|x\|^2$. -/
theorem hasGradientAt_errataGradFun (x : Euc 1) :
    HasGradientAt errataGradFun ((2 : ℝ) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  simpa [errataGradFun_def, two_smul] using (hasFDerivAt_id x).norm_sq

/-- $f_1$ is everywhere differentiable on $\mathbb{R}^1$. -/
theorem differentiable_errataGradFun :
    Differentiable ℝ errataGradFun :=
  fun x ↦ (hasGradientAt_errataGradFun x).differentiableAt

/-- Closed-form gradient $\nabla f_1(x) = 2x$. -/
@[simp]
theorem gradient_errataGradFun (x : Euc 1) :
    gradient errataGradFun x = (2 : ℝ) • x :=
  (hasGradientAt_errataGradFun x).gradient

/-- $f_1$ is globally convex on $\mathbb{R}^1$. -/
theorem convexOn_errataGradFun :
    ConvexOn ℝ Set.univ errataGradFun := by
  refine (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_errataGradFun x)).mpr ?_
  intro x _ y _
  simp only [errataGradFun_apply, inner_smul_left, RCLike.conj_to_real,
    inner_sub_right, real_inner_self_eq_norm_sq]
  have hsq : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hsq
  linarith [real_inner_comm x y]

/-- $\nabla f_1$ is $(\lambda / 2)$-Lipschitz for $\lambda = 4$ (since $\lambda / 2 = 2$). -/
theorem lipschitzWith_gradient_errataGradFun :
    LipschitzWith (Real.toNNReal (4 / 2)) (gradient errataGradFun) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  have h2 : ((Real.toNNReal (4 / 2) : ℝ≥0) : ℝ) = 2 := by norm_num
  rw [h2, gradient_errataGradFun, gradient_errataGradFun, ← smul_sub, norm_smul]
  norm_num

/-- For $\lambda = 4$, the gradient descent operator is $F_{GD}(x) = -7x$. -/
theorem gdOp_errataGradFun (x : Euc 1) :
    gdOp errataGradFun 4 x = (-7 : ℝ) • x := by
  rw [gdOp_apply, gradient_errataGradFun]
  module

/-- For $\lambda = 4$, $F_{GD}$ is not nonexpansive despite $\nabla f_1$ being
$(\lambda/2)$-Lipschitz. -/
theorem not_isNonexpansive_gdOp_errataGradFun :
    ¬ IsNonexpansive (gdOp errataGradFun 4) := by
  intro hne
  let e : Euc 1 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hle := hne e 0
  rw [gdOp_errataGradFun, gdOp_errataGradFun, smul_zero, sub_zero, sub_zero, norm_smul, he] at hle
  norm_num at hle

/-- Consequently, $F_{GD}$ is not $(1/2)$-averaged for $\lambda = 4$. -/
theorem not_isAveragedOp_gdOp_errataGradFun :
    ¬ IsAveragedOp (1 / 2) (gdOp errataGradFun 4) :=
  fun havg ↦ not_isNonexpansive_gdOp_errataGradFun havg.isNonexpansive

/-! ### 2. Strong Convexity Without Smoothness in Gradient Descent Averagedness -/

/-- Quartic strongly convex test function $f_2(x) = \frac{1}{2} x_0^2 + x_0^4$ on $\mathbb{R}^1$. -/
noncomputable def errataQuarticFun (x : Euc 1) : ℝ :=
  (1 / 2 : ℝ) * (x 0) ^ 2 + (x 0) ^ 4

/-- Definitional unfolding for `errataQuarticFun`. -/
theorem errataQuarticFun_def :
    errataQuarticFun = fun x : Euc 1 ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + (x 0) ^ 4 :=
  rfl

/-- Evaluation lemma for `errataQuarticFun`. -/
@[simp]
theorem errataQuarticFun_apply (x : Euc 1) :
    errataQuarticFun x = (1 / 2 : ℝ) * (x 0) ^ 2 + (x 0) ^ 4 :=
  rfl

private theorem hasFDerivAt_eucOne_zero (x : Euc 1) :
    HasFDerivAt (fun z : Euc 1 ↦ z 0) (EuclideanSpace.proj 0 : Euc 1 →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt

/-- Exact gradient $\nabla f_2(x) = (x_0 + 4 x_0^3)$ on $\mathbb{R}^1$. -/
theorem hasGradientAt_errataQuarticFun (x : Euc 1) :
    HasGradientAt errataQuarticFun (WithLp.toLp 2 ![x 0 + 4 * (x 0) ^ 3]) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have h0 := hasFDerivAt_eucOne_zero x
  have hsq : HasFDerivAt (fun z : Euc 1 ↦ (1 / 2 : ℝ) * (z 0) ^ 2)
      ((x 0) • (EuclideanSpace.proj 0 : Euc 1 →L[ℝ] ℝ)) x := by
    convert (h0.pow 2).const_mul (1 / 2 : ℝ) using 1
    ext v
    simp [EuclideanSpace.proj]
    ring
  have hq : HasFDerivAt (fun z : Euc 1 ↦ (z 0) ^ 4)
      ((4 * (x 0) ^ 3) • (EuclideanSpace.proj 0 : Euc 1 →L[ℝ] ℝ)) x := by
    convert h0.pow 4 using 1
    ext v
    simp [EuclideanSpace.proj]
  have hsum := hsq.fun_add hq
  have hderiv : innerSL ℝ (WithLp.toLp 2 ![x 0 + 4 * (x 0) ^ 3]) =
      (x 0) • (EuclideanSpace.proj 0 : Euc 1 →L[ℝ] ℝ) +
        (4 * (x 0) ^ 3) • (EuclideanSpace.proj 0 : Euc 1 →L[ℝ] ℝ) := by
    ext v
    simp [innerSL_apply_apply, PiLp.inner_apply, EuclideanSpace.proj]
    ring
  rwa [hderiv]

/-- $f_2$ is everywhere differentiable on $\mathbb{R}^1$. -/
theorem differentiable_errataQuarticFun :
    Differentiable ℝ errataQuarticFun :=
  fun x ↦ (hasGradientAt_errataQuarticFun x).differentiableAt

/-- Closed-form gradient $\nabla f_2(x) = (x_0 + 4 x_0^3)$. -/
@[simp]
theorem gradient_errataQuarticFun (x : Euc 1) :
    gradient errataQuarticFun x = WithLp.toLp 2 ![x 0 + 4 * (x 0) ^ 3] :=
  (hasGradientAt_errataQuarticFun x).gradient

/-- $f_2(x) - \frac{1}{2}\|x\|^2 = x_0^4$ is convex on $\mathbb{R}^1$. -/
theorem convexOn_sub_half_norm_sq_errataQuarticFun :
    ConvexOn ℝ Set.univ (fun x : Euc 1 ↦ errataQuarticFun x - (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [errataQuarticFun_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
    Real.norm_eq_abs, sq_abs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsq : (a * x 0 + b * y 0) ^ 2 ≤ a * (x 0) ^ 2 + b * (y 0) ^ 2 := by
    have h1 : (a * x 0 + b * y 0) ^ 2 =
        (a + b) * (a * (x 0) ^ 2 + b * (y 0) ^ 2) - a * b * (x 0 - y 0) ^ 2 := by ring
    rw [h1, hab, one_mul]
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0)]
  have h4_1 : ((a * x 0 + b * y 0) ^ 2) ^ 2 ≤ (a * (x 0) ^ 2 + b * (y 0) ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (a * x 0 + b * y 0), sq_nonneg (a * (x 0) ^ 2 + b * (y 0) ^ 2)]
  have h4_2 : (a * (x 0) ^ 2 + b * (y 0) ^ 2) ^ 2 ≤ a * ((x 0) ^ 2) ^ 2 + b * ((y 0) ^ 2) ^ 2 := by
    have h2 : (a * (x 0) ^ 2 + b * (y 0) ^ 2) ^ 2 =
        (a + b) * (a * ((x 0) ^ 2) ^ 2 + b * ((y 0) ^ 2) ^ 2) -
          a * b * ((x 0) ^ 2 - (y 0) ^ 2) ^ 2 := by ring
    rw [h2, hab, one_mul]
    nlinarith [mul_nonneg ha hb, sq_nonneg ((x 0) ^ 2 - (y 0) ^ 2)]
  linarith [show (a * x 0 + b * y 0) ^ 4 = ((a * x 0 + b * y 0) ^ 2) ^ 2 by ring,
    show (x 0) ^ 4 = ((x 0) ^ 2) ^ 2 by ring,
    show (y 0) ^ 4 = ((y 0) ^ 2) ^ 2 by ring]

/-- $f_2$ is $1$-strongly convex on $\mathbb{R}^1$. -/
theorem strongConvexOn_errataQuarticFun :
    StrongConvexOn Set.univ 1 errataQuarticFun := by
  refine (strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_errataQuarticFun x)).mpr ?_
  intro x _ y _
  simp only [errataQuarticFun_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, sq_abs]
  have h4 : 0 ≤ (y 0 - x 0) ^ 2 * ((y 0 + x 0) ^ 2 + 2 * (x 0) ^ 2) := by positivity
  linarith

/-- $\nabla f_2$ is not globally Lipschitz for any constant $L \ge 0$. -/
theorem not_exists_lipschitzWith_gradient_errataQuarticFun :
    ¬ ∃ L : ℝ≥0, LipschitzWith L (gradient errataQuarticFun) := by
  rintro ⟨L, hL⟩
  rw [lipschitzWith_iff_norm_sub_le] at hL
  let n : ℕ := Nat.ceil (L : ℝ) + 2
  let x : Euc 1 := WithLp.toLp 2 ![(n : ℝ)]
  have hle := hL x 0
  have hx0 : x 0 = (n : ℝ) := rfl
  have hnorm_x : ‖x‖ = (n : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    simp [hx0, Real.sqrt_sq (Nat.cast_nonneg n)]
  have hnorm_g : ‖gradient errataQuarticFun x - gradient errataQuarticFun 0‖ =
      (n : ℝ) + 4 * (n : ℝ) ^ 3 := by
    rw [gradient_errataQuarticFun, gradient_errataQuarticFun, EuclideanSpace.norm_eq]
    have hpos : 0 ≤ (n : ℝ) + 4 * (n : ℝ) ^ 3 := by positivity
    simp [hx0, Real.sqrt_sq hpos]
  rw [hnorm_g, sub_zero, hnorm_x] at hle
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_add_left 2 _
  have hnL : (L : ℝ) ≤ (n : ℝ) :=
    (Nat.le_ceil (L : ℝ)).trans (by exact_mod_cast Nat.le_add_right _ 2)
  have hLn : (L : ℝ) * (n : ℝ) ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hnL (by linarith)
  have hnn : (n : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hn3 : 0 < (n : ℝ) ^ 3 := by positivity
  linarith

/-- For $\lambda = 1$, $F_{GD}(x) = (-4 x_0^3)$. -/
theorem gdOp_errataQuarticFun (x : Euc 1) :
    gdOp errataQuarticFun 1 x = WithLp.toLp 2 ![-4 * (x 0) ^ 3] := by
  ext i
  fin_cases i
  simp [gdOp_apply]

/-- For $\mu = 1$ and $\lambda = 1 \in (0, 2/\mu)$, $F_{GD}$ is not nonexpansive. -/
theorem not_isNonexpansive_gdOp_errataQuarticFun :
    ¬ IsNonexpansive (gdOp errataQuarticFun 1) := by
  intro hne
  let x : Euc 1 := WithLp.toLp 2 ![1]
  have hx : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x]
  have hgx : ‖gdOp errataQuarticFun 1 x‖ = 4 := by
    rw [gdOp_errataQuarticFun, EuclideanSpace.norm_eq]
    simp [x]
  have hg0 : gdOp errataQuarticFun 1 0 = 0 := by
    ext i
    fin_cases i
    simp
  have hle := hne x 0
  rw [hg0, sub_zero, sub_zero, hx, hgx] at hle
  norm_num at hle

/-- Consequently, $F_{GD}$ is not $(\lambda \mu / 2) = (1/2)$-averaged. -/
theorem not_isAveragedOp_gdOp_errataQuarticFun :
    ¬ IsAveragedOp (1 / 2) (gdOp errataQuarticFun 1) :=
  fun havg ↦ not_isNonexpansive_gdOp_errataQuarticFun havg.isNonexpansive

/-! ### 3. Feasibility vs. Optimal Solution Existence in PSD Quadratic Optimization -/

/-- Positive semidefinite matrix $Q = \mathrm{diag}(1, 0) \in \mathbb{R}^{2 \times 2}$. -/
def errataQPMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 0]

/-- Definitional unfolding for `errataQPMatrix`. -/
theorem errataQPMatrix_def :
    errataQPMatrix = Matrix.diagonal ![1, 0] :=
  rfl

/-- Linear objective vector $c = (0, -1)^\top \in \mathbb{R}^2$. -/
def errataQPLinear : Euc 2 :=
  WithLp.toLp 2 ![0, -1]

/-- Definitional unfolding for `errataQPLinear`. -/
theorem errataQPLinear_def :
    errataQPLinear = WithLp.toLp 2 ![0, -1] :=
  rfl

/-- Constraint matrix $A = -I_2 \in \mathbb{R}^{2 \times 2}$. -/
def errataQPConstraintMat : Matrix (Fin 2) (Fin 2) ℝ :=
  -1

/-- Definitional unfolding for `errataQPConstraintMat`. -/
theorem errataQPConstraintMat_def :
    errataQPConstraintMat = (-1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  rfl

/-- Constraint right-hand side $b = 0 \in \mathbb{R}^2$. -/
def errataQPConstraintRhs : Fin 2 → ℝ :=
  0

/-- Definitional unfolding for `errataQPConstraintRhs`. -/
theorem errataQPConstraintRhs_def :
    errataQPConstraintRhs = (0 : Fin 2 → ℝ) :=
  rfl

/-- Feasible region $X = \{x \in \mathbb{R}^2 : Ax \le b\} = \mathbb{R}_+^2$. -/
def errataQPFeasibleSet : Set (Euc 2) :=
  {x : Euc 2 | ∀ i, (errataQPConstraintMat *ᵥ x.ofLp) i ≤ errataQPConstraintRhs i}

/-- Definitional unfolding for `errataQPFeasibleSet`. -/
theorem errataQPFeasibleSet_def :
    errataQPFeasibleSet =
      {x : Euc 2 | ∀ i, (errataQPConstraintMat *ᵥ x.ofLp) i ≤ errataQPConstraintRhs i} :=
  rfl

/-- Quadratic objective $g(z) = \frac{1}{2} z^\top Q z + c^\top z$ as an extended-real function. -/
noncomputable def errataQPObj (z : Euc 2) : EReal :=
  (((1 / 2 : ℝ) * ⟪z, errataQPMatrix.toEuclideanLin z⟫_ℝ + ⟪errataQPLinear, z⟫_ℝ : ℝ) : EReal)

/-- Definitional unfolding for `errataQPObj`. -/
theorem errataQPObj_def :
    errataQPObj = fun z : Euc 2 ↦
      (((1 / 2 : ℝ) * ⟪z, errataQPMatrix.toEuclideanLin z⟫_ℝ +
        ⟪errataQPLinear, z⟫_ℝ : ℝ) : EReal) :=
  rfl

private theorem inner_errataQPMatrix_eq (z : Euc 2) :
    ⟪z, errataQPMatrix.toEuclideanLin z⟫_ℝ = (z 0) ^ 2 := by
  rw [real_inner_comm]
  have hre := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) (![(1 : ℝ), 0]) z
  simpa [errataQPMatrix_def, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hre

private theorem inner_errataQPLinear_eq (z : Euc 2) :
    ⟪errataQPLinear, z⟫_ℝ = -z 1 := by
  simp [errataQPLinear_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]

/-- Coordinate evaluation of `errataQPObj`. -/
@[simp]
theorem errataQPObj_apply (z : Euc 2) :
    errataQPObj z = (((1 / 2 : ℝ) * (z 0) ^ 2 - z 1 : ℝ) : EReal) := by
  rw [errataQPObj_def]
  dsimp only
  rw [inner_errataQPMatrix_eq, inner_errataQPLinear_eq]
  congr 1

/-- Douglas--Rachford operator $F_{DR}$ for the PSD QP with $\gamma = 1/2$ and $\alpha = 1/2$. -/
noncomputable def errataQPDrOp : Euc 2 → Euc 2 :=
  drOp (VariationalAnalysis.charIndicator errataQPFeasibleSet) errataQPObj (1 / 2) (1 / 2)

/-- Definitional unfolding for `errataQPDrOp`. -/
theorem errataQPDrOp_def :
    errataQPDrOp =
      drOp (VariationalAnalysis.charIndicator errataQPFeasibleSet) errataQPObj (1 / 2) (1 / 2) :=
  rfl

/-- Evaluation lemma for `errataQPDrOp`. -/
@[simp]
theorem errataQPDrOp_apply (x : Euc 2) :
    errataQPDrOp x =
      drOp (VariationalAnalysis.charIndicator errataQPFeasibleSet) errataQPObj (1 / 2) (1 / 2) x :=
  rfl

/-- $Q = \mathrm{diag}(1, 0)$ is symmetric. -/
theorem errataQPMatrix_isSymm :
    errataQPMatrix.IsSymm :=
  Matrix.isSymm_diagonal _

/-- $Q = \mathrm{diag}(1, 0)$ is nonzero. -/
theorem errataQPMatrix_ne_zero :
    errataQPMatrix ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [errataQPMatrix_def] at h00

/-- $Q = \mathrm{diag}(1, 0)$ is positive semidefinite. -/
theorem errataQPMatrix_posSemidef :
    errataQPMatrix.PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [errataQPMatrix_def]
  · suffices h : 0 ≤ x 0 * x 0 by
      simpa [errataQPMatrix_def, Finsupp.sum_fintype, Fin.sum_univ_two] using h
    exact mul_self_nonneg (x 0)

/-- Quadratic form nonnegativity $\langle x, Qx \rangle \ge 0$ for all $x \in \mathbb{R}^2$. -/
theorem inner_errataQPMatrix_nonneg (x : Euc 2) :
    0 ≤ ⟪x, errataQPMatrix.toEuclideanLin x⟫_ℝ := by
  rw [inner_errataQPMatrix_eq]
  exact sq_nonneg _

/-- Membership characterization $x \in X \iff \forall i, 0 \le x_i$. -/
@[simp]
theorem mem_errataQPFeasibleSet_iff (x : Euc 2) :
    x ∈ errataQPFeasibleSet ↔ ∀ i : Fin 2, 0 ≤ x i := by
  simp only [errataQPFeasibleSet_def, errataQPConstraintMat_def, errataQPConstraintRhs_def,
    mem_ofPred_eq, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply,
    neg_nonpos]

/-- $0 \in X$, so the feasible set is nonempty. -/
theorem errataQPFeasibleSet_nonempty :
    errataQPFeasibleSet.Nonempty :=
  ⟨0, by simp⟩

/-- $X = \mathbb{R}_+^2$ is a convex polyhedron. -/
theorem isConvexPolyhedron_errataQPFeasibleSet :
    TauCeti.IsConvexPolyhedron errataQPFeasibleSet := by
  have heq : errataQPFeasibleSet =
      {x : Euc 2 | ∀ i : Fin 2, ⟪-EuclideanSpace.single i 1, x⟫_ℝ ≤ 0} := by
    ext x
    simp [inner_neg_left, EuclideanSpace.inner_single_left]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_halfspaceInter _ _

/-- $X$ is closed. -/
theorem isClosed_errataQPFeasibleSet :
    IsClosed errataQPFeasibleSet :=
  isConvexPolyhedron_errataQPFeasibleSet.isClosed

/-- $X$ is convex. -/
theorem convex_errataQPFeasibleSet :
    Convex ℝ errataQPFeasibleSet :=
  isConvexPolyhedron_errataQPFeasibleSet.convex

/-- The QP objective is unbounded below on the feasible set $X$. -/
theorem errataQPObj_unboundedBelow :
    ∀ M : ℝ, ∃ x ∈ errataQPFeasibleSet, errataQPObj x < (M : EReal) := by
  intro M
  let t : ℝ := max 0 (-M + 1)
  refine ⟨WithLp.toLp 2 ![0, t], ?_, ?_⟩
  · rw [mem_errataQPFeasibleSet_iff]
    intro i
    fin_cases i
    · simp
    · exact le_max_left 0 _
  · rw [errataQPObj_apply, EReal.coe_lt_coe_iff]
    have ht : -M + 1 ≤ t := le_max_right 0 _
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith

/-- Consequently, no optimal solution exists on $X$. -/
theorem not_exists_isMinOn_errataQPObj :
    ¬ ∃ xStar ∈ errataQPFeasibleSet,
      IsMinOn (fun z : Euc 2 ↦
        (1 / 2 : ℝ) * ⟪z, errataQPMatrix.toEuclideanLin z⟫_ℝ + ⟪errataQPLinear, z⟫_ℝ)
        errataQPFeasibleSet xStar := by
  rintro ⟨xStar, _, hmin⟩
  let fReal : Euc 2 → ℝ := fun z ↦
    (1 / 2 : ℝ) * ⟪z, errataQPMatrix.toEuclideanLin z⟫_ℝ + ⟪errataQPLinear, z⟫_ℝ
  obtain ⟨x, hxX, hxlt⟩ := errataQPObj_unboundedBelow (fReal xStar)
  have hle : fReal xStar ≤ fReal x := hmin hxX
  have hobj : errataQPObj x = (fReal x : EReal) := errataQPObj_def ▸ rfl
  rw [hobj, EReal.coe_lt_coe_iff] at hxlt
  linarith

private theorem inGamma0_charIndicator_errataQPFeasibleSet :
    VariationalAnalysis.InGamma0 (VariationalAnalysis.charIndicator errataQPFeasibleSet) :=
  VariationalAnalysis.inGamma0_charIndicator_iff.mpr
    ⟨errataQPFeasibleSet_nonempty, isClosed_errataQPFeasibleSet, convex_errataQPFeasibleSet⟩

private theorem inGamma0_errataQPObj :
    VariationalAnalysis.InGamma0 errataQPObj := by
  have hreal_cont : Continuous (fun z : Euc 2 ↦ (1 / 2 : ℝ) * (z 0) ^ 2 - z 1) := by
    have hc0 : Continuous (fun z : Euc 2 ↦ z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
    have hc1 : Continuous (fun z : Euc 2 ↦ z 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
    fun_prop
  have heq : errataQPObj = fun z : Euc 2 ↦
      (((1 / 2 : ℝ) * (z 0) ^ 2 - z 1 : ℝ) : EReal) := funext errataQPObj_apply
  refine ⟨⟨fun z ↦ ?_, ⟨0, by simp⟩⟩, ?_, ?_⟩
  · rw [errataQPObj_apply]
    exact EReal.coe_ne_bot _
  · rw [heq]
    exact (continuous_coe_real_ereal.comp hreal_cont).lowerSemicontinuous
  · intro p hp q hq a b ha hb hab
    simp only [mem_ofPred_eq, errataQPObj_apply, EReal.coe_le_coe_iff,
      Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
    have hsq : (a * p.1 0 + b * q.1 0) ^ 2 ≤ a * (p.1 0) ^ 2 + b * (q.1 0) ^ 2 := by
      have h1 : (a * p.1 0 + b * q.1 0) ^ 2 =
          (a + b) * (a * (p.1 0) ^ 2 + b * (q.1 0) ^ 2) - a * b * (p.1 0 - q.1 0) ^ 2 := by ring
      rw [h1, hab, one_mul]
      nlinarith [mul_nonneg ha hb, sq_nonneg (p.1 0 - q.1 0)]
    nlinarith

/-- Explicit proximal operator
$\mathrm{prox}_{\frac{1}{2}\delta_X}(x) = (\max(x_0, 0), \max(x_1, 0))$. -/
theorem proxOp_charIndicator_errataQPFeasibleSet (x : Euc 2) :
    proxOp (VariationalAnalysis.charIndicator errataQPFeasibleSet) (1 / 2) x =
      WithLp.toLp 2 ![max (x 0) 0, max (x 1) 0] := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  rw [proxOp_apply_of_pos _ hhalf]
  symm
  let τ : ℝ≥0 := ⟨1 / 2, hhalf.le⟩
  change _ = VariationalAnalysis.proximalOp _ τ _
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    inGamma0_charIndicator_errataQPFeasibleSet.1 inGamma0_charIndicator_errataQPFeasibleSet.2.2
    inGamma0_charIndicator_errataQPFeasibleSet.2.1 hhalf]
  rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_errataQPFeasibleSet_iff]
    intro i
    fin_cases i <;> simp
  · intro z hz
    rw [mem_errataQPFeasibleSet_iff] at hz
    have hτ : (τ : ℝ) = 1 / 2 := rfl
    rw [hτ]
    simp only [innerₗ_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h0 : (1 / 2 : ℝ)⁻¹ * (x 0 - max (x 0) 0) * (z 0 - max (x 0) 0) ≤ 0 := by
      rcases le_total 0 (x 0) with hx0 | hx0
      · simp [max_eq_left hx0]
      · have hz0 := hz 0
        rw [max_eq_right hx0]
        nlinarith
    have h1 : (1 / 2 : ℝ)⁻¹ * (x 1 - max (x 1) 0) * (z 1 - max (x 1) 0) ≤ 0 := by
      rcases le_total 0 (x 1) with hx1 | hx1
      · simp [max_eq_left hx1]
      · have hz1 := hz 1
        rw [max_eq_right hx1]
        nlinarith
    linarith

/-- On $X$, $\mathrm{prox}_{\frac{1}{2}\delta_X}(x) = \Pi_X(x) = x$. -/
theorem proxOp_charIndicator_errataQPFeasibleSet_of_mem {x : Euc 2}
    (hx : x ∈ errataQPFeasibleSet) :
    proxOp (VariationalAnalysis.charIndicator errataQPFeasibleSet) (1 / 2) x =
      projPoly errataQPFeasibleSet errataQPFeasibleSet_nonempty isClosed_errataQPFeasibleSet
        convex_errataQPFeasibleSet x := by
  rw [proxOp_charIndicator_errataQPFeasibleSet, projPoly_def,
    GameTheory.hilbertProjection_eq_self _ _ _ hx]
  rw [mem_errataQPFeasibleSet_iff] at hx
  ext i
  fin_cases i
  · exact max_eq_left (hx 0)
  · exact max_eq_left (hx 1)

/-- Explicit proximal operator
$\mathrm{prox}_{\frac{1}{2} g}(u) = (\frac{2}{3} u_0, u_1 + \frac{1}{2})$. -/
theorem proxOp_errataQPObj (u : Euc 2) :
    proxOp errataQPObj (1 / 2) u = WithLp.toLp 2 ![(2 / 3 : ℝ) * u 0, u 1 + 1 / 2] := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  rw [proxOp_apply_of_pos _ hhalf]
  symm
  let τ : ℝ≥0 := ⟨1 / 2, hhalf.le⟩
  let p : Euc 2 := WithLp.toLp 2 ![(2 / 3 : ℝ) * u 0, u 1 + 1 / 2]
  change p = VariationalAnalysis.proximalOp _ τ _
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    inGamma0_errataQPObj.1 inGamma0_errataQPObj.2.2 inGamma0_errataQPObj.2.1 hhalf]
  rw [TauCeti.subdifferential_eq_iInter (B := innerₗ (Euc 2)) (errataQPObj_apply p)]
  rw [mem_iInter]
  intro z
  rw [mem_ofPred_eq, errataQPObj_apply, EReal.coe_le_coe_iff]
  have hτ : (τ : ℝ) = 1 / 2 := rfl
  rw [hτ]
  simp only [innerₗ_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.sum_univ_two, p,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsq : 0 ≤ (1 / 2 : ℝ) * (z 0 - (2 / 3 : ℝ) * u 0) ^ 2 := by positivity
  linarith

/-- On the feasible set $X$, $F_{DR}(x) = (\frac{2}{3} x_0, x_1 + \frac{1}{2})$. -/
theorem errataQPDrOp_eq_of_mem {x : Euc 2} (hx : x ∈ errataQPFeasibleSet) :
    errataQPDrOp x = WithLp.toLp 2 ![(2 / 3 : ℝ) * x 0, x 1 + 1 / 2] := by
  rw [mem_errataQPFeasibleSet_iff] at hx
  have hprox_f :
      proxOp (VariationalAnalysis.charIndicator errataQPFeasibleSet) (1 / 2) x = x := by
    rw [proxOp_charIndicator_errataQPFeasibleSet]
    ext i
    fin_cases i
    · exact max_eq_left (hx 0)
    · exact max_eq_left (hx 1)
  have href_f :
      reflectOp (VariationalAnalysis.charIndicator errataQPFeasibleSet) (1 / 2) x = x := by
    rw [reflectOp_apply, hprox_f]
    module
  rw [errataQPDrOp_apply, drOp_apply, prOp_apply, href_f, reflectOp_apply, proxOp_errataQPObj]
  ext i
  fin_cases i <;> simp <;> ring

/-- The fixed-point set $\mathcal{F}_{F_{DR}}$ is empty. -/
theorem fixSet_errataQPDrOp_eq_empty :
    fixSet errataQPDrOp = ∅ := by
  ext x
  simp only [mem_fixSet_iff, mem_empty_iff_false, iff_false]
  intro hfix
  have h1 := congr_arg (fun v : Euc 2 ↦ v 1) hfix
  simp only [errataQPDrOp_apply, drOp_apply, prOp_apply, reflectOp_apply,
    proxOp_errataQPObj, proxOp_charIndicator_errataQPFeasibleSet,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
  have hmax : x 1 ≤ max (x 1) 0 := le_max_left (x 1) 0
  linarith

/-- The non-totalized error-bound condition (requiring $\mathcal{F}_{F_{DR}} \ne \emptyset$)
fails. -/
theorem not_nonempty_fixSet_and_hasLocalErrorBound_errataQPDrOp :
    ¬ ((fixSet errataQPDrOp).Nonempty ∧ ∃ R K, HasLocalErrorBound errataQPDrOp R K) := by
  rintro ⟨hne, _⟩
  rw [fixSet_errataQPDrOp_eq_empty] at hne
  exact Set.not_nonempty_empty hne

/-- Starting at $0 \in X$, the second coordinate of $F_{DR}^k(0)$ grows as $k / 2$. -/
theorem iterate_errataQPDrOp_zero_apply_one (k : ℕ) :
    (errataQPDrOp^[k] 0) 1 = (k : ℝ) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hmem : errataQPDrOp^[k] 0 ∈ errataQPFeasibleSet := by
      have h0 : ∀ n : ℕ, errataQPDrOp^[n] 0 ∈ errataQPFeasibleSet := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Function.iterate_succ_apply', errataQPDrOp_eq_of_mem ihn,
            mem_errataQPFeasibleSet_iff]
          rw [mem_errataQPFeasibleSet_iff] at ihn
          intro i
          fin_cases i
          · simp [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) (ihn 0)]
          · simp
            linarith [ihn 1]
      exact h0 k
    rw [errataQPDrOp_eq_of_mem hmem]
    simp [ih]
    ring

/-- The Douglas--Rachford iterates starting at $0 \in X$ do not converge to any point. -/
theorem not_tendsto_iterate_errataQPDrOp_zero :
    ¬ ∃ xStar : Euc 2, Tendsto (fun k ↦ errataQPDrOp^[k] 0) atTop (𝓝 xStar) := by
  rintro ⟨xStar, hlim⟩
  have h1 : Tendsto (fun k ↦ (errataQPDrOp^[k] 0) 1) atTop (𝓝 (xStar 1)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.tendsto xStar).comp hlim
  have h1' : Tendsto (fun k : ℕ ↦ (k : ℝ) / 2) atTop (𝓝 (xStar 1)) := by
    simpa [iterate_errataQPDrOp_zero_apply_one] using h1
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (xStar 1 + 1))
  have hev := (tendsto_order.1 h1').2 (xStar 1 + 1) (by linarith)
  obtain ⟨k, hkN, hkl⟩ := (hev.and (eventually_ge_atTop N)).exists
  have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkl
  linarith

/-! ### 4. Condition-Number-Only Rates for Singular PSD Quadratic Optimization -/

/-- Positive semidefinite singular matrix $Q = \mathrm{diag}(0, 1) \in \mathbb{R}^{2 \times 2}$. -/
def errata2Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]

/-- Definitional unfolding for `errata2Q`. -/
theorem errata2Q_def : errata2Q = Matrix.diagonal ![0, 1] := rfl

/-- $Q = \mathrm{diag}(0, 1)$ is symmetric. -/
theorem errata2Q_isSymm : errata2Q.IsSymm := Matrix.isSymm_diagonal _

/-- $Q^\top = Q$. -/
theorem errata2Q_transpose : errata2Qᵀ = errata2Q := errata2Q_isSymm

/-- $Q = \mathrm{diag}(0, 1)$ is Hermitian as a real matrix. -/
theorem errata2Q_isHermitian : errata2Q.IsHermitian := Matrix.isHermitian_diagonal _

/-- $Q = \mathrm{diag}(0, 1)$ is nonzero. -/
theorem errata2Q_ne_zero : errata2Q ≠ 0 := fun h ↦ by
  have h11 := congr_fun (congr_fun h 1) 1; simp [errata2Q_def] at h11

/-- $Q = \mathrm{diag}(0, 1)$ is positive semidefinite. -/
theorem errata2Q_posSemidef : errata2Q.PosSemidef := ⟨errata2Q_isHermitian, fun x ↦ by
  simpa [errata2Q_def, Finsupp.sum_fintype, Fin.sum_univ_two] using mul_self_nonneg (x 1)⟩

private theorem errata2Q_charpoly_roots : errata2Q.charpoly.roots = ({0, 1} : Multiset ℝ) := by
  have hcp : errata2Q.charpoly =
      (Polynomial.X - Polynomial.C (0 : ℝ)) * (Polynomial.X - Polynomial.C (1 : ℝ)) := by
    rw [errata2Q_def, Matrix.charpoly_diagonal, Fin.prod_univ_two]; rfl
  rw [hcp, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 0)
    (Polynomial.X_sub_C_ne_zero 1)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl

/-- Ordered eigenvalues of $Q = \mathrm{diag}(0, 1)$ are $\lambda_0 = 1$ and $\lambda_1 = 0$. -/
theorem errata2Q_eigenvalues₀ :
    errata2Q_isHermitian.eigenvalues₀ 0 = 1 ∧ errata2Q_isHermitian.eigenvalues₀ 1 = 0 := by
  set e0 := errata2Q_isHermitian.eigenvalues₀ (0 : Fin (Fintype.card (Fin 2)))
  set e1 := errata2Q_isHermitian.eigenvalues₀ (1 : Fin (Fintype.card (Fin 2)))
  have hp : ({0, 1} : Multiset ℝ) = Multiset.ofList [e0, e1] := by
    simpa [Finset.univ_fin2, errata2Q_charpoly_roots,
      show Fin.cast (Fintype.card_fin 2).symm 1 = 1 from rfl, e0, e1] using
      errata2Q_isHermitian.roots_charpoly_eq_eigenvalues₀
  have hmem : ∀ x ∈ Multiset.ofList [e0, e1], x = 0 ∨ x = 1 := fun x hx ↦ by
    rw [← hp] at hx; simpa [Multiset.insert_eq_cons] using hx
  have hs : (0 : ℝ) + 1 = e0 + e1 := by simpa using congr_arg Multiset.sum hp
  have ha := errata2Q_isHermitian.eigenvalues₀_antitone (Fin.zero_le (1 : Fin _))
  rcases hmem e0 (by simp) with h0 | h0 <;> rcases hmem e1 (by simp) with h1 | h1 <;>
    exact ⟨by linarith, by linarith⟩

/-- The real spectrum of $Q = \mathrm{diag}(0, 1)$ is $\{0, 1\}$. -/
theorem spectrum_errata2Q : spectrum ℝ errata2Q = ({0, 1} : Set ℝ) := by
  rw [errata2Q_isHermitian.spectrum_real_eq_range_eigenvalues]
  have hp : ({0, 1} : Multiset ℝ) = {errata2Q_isHermitian.eigenvalues 0,
      errata2Q_isHermitian.eigenvalues 1} := by
    simpa [Finset.univ_fin2, errata2Q_charpoly_roots] using
      errata2Q_isHermitian.roots_charpoly_eq_eigenvalues
  ext x; simpa [Fin.exists_fin_two, eq_comm] using
    (show x ∈ ({_, _} : Multiset ℝ) ↔ x ∈ ({0, 1} : Multiset ℝ) by rw [← hp])

/-- Largest eigenvalue $\lambda_{\max}(Q) = 1$ (so $\gamma \lambda_{\max}(Q) = 1/2 < 1$). -/
theorem errata2Q_maxEigenvalue_eq_one : sSup (spectrum ℝ errata2Q) = 1 := by
  rw [spectrum_errata2Q]
  exact le_antisymm (csSup_le (by simp) fun x hx ↦ by rcases hx with rfl | rfl <;> norm_num)
    (le_csSup (by simp) (by simp))

/-- Smallest positive eigenvalue $\lambda_{\min}^+(Q) = 1$. -/
theorem errata2Q_minPosEigenvalue_eq_one : sInf {μ ∈ spectrum ℝ errata2Q | 0 < μ} = 1 := by
  rw [show {μ ∈ spectrum ℝ errata2Q | 0 < μ} = ({1} : Set ℝ) by
    rw [spectrum_errata2Q]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, _⟩ ↦ by rcases hx with rfl | rfl <;> linarith,
      fun h ↦ ⟨Or.inr h, by linarith⟩⟩, csInf_singleton]

/-- Generalized condition number $\kappa^+(Q) = \lambda_{\max}(Q) / \lambda_{\min}^+(Q) = 1$. -/
theorem errata2Q_condPos_eq_one :
    sSup (spectrum ℝ errata2Q) / sInf {μ ∈ spectrum ℝ errata2Q | 0 < μ} = 1 := by
  rw [errata2Q_maxEigenvalue_eq_one, errata2Q_minPosEigenvalue_eq_one, div_one]

/-- Constraint matrix $A = \begin{pmatrix} 1 & 10 \\ -1 & 0 \end{pmatrix}$. -/
def errata2A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 10; -1, 0]

/-- Definitional unfolding for `errata2A`. -/
theorem errata2A_def : errata2A = !![1, 10; -1, 0] := rfl

/-- Feasible set $X = \{x \in \mathbb{R}^2 : Ax \le 0\}$. -/
def errata2FeasibleSet : Set (Euc 2) := {x | ∀ i : Fin 2, (errata2A *ᵥ x.ofLp) i ≤ 0}

/-- Definitional unfolding for `errata2FeasibleSet`. -/
theorem errata2FeasibleSet_def :
    errata2FeasibleSet = {x : Euc 2 | ∀ i : Fin 2, (errata2A *ᵥ x.ofLp) i ≤ 0} := rfl

/-- Membership characterization $x \in X \iff 0 \le x_0 \land x_0 + 10 x_1 \le 0$. -/
@[simp]
theorem mem_errata2FeasibleSet_iff (x : Euc 2) :
    x ∈ errata2FeasibleSet ↔ 0 ≤ x 0 ∧ x 0 + 10 * x 1 ≤ 0 := by
  simp only [errata2FeasibleSet_def, errata2A_def, mem_ofPred_eq, Fin.forall_fin_two,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- $X$ is a convex polyhedron. -/
theorem isConvexPolyhedron_errata2FeasibleSet :
    TauCeti.IsConvexPolyhedron errata2FeasibleSet := by
  let a : Fin 2 → Euc 2 := ![WithLp.toLp 2 ![1, 10], WithLp.toLp 2 ![-1, 0]]
  rw [show errata2FeasibleSet = {x : Euc 2 | ∀ i : Fin 2, ⟪a i, x⟫_ℝ ≤ 0} by
    ext x; simp only [mem_errata2FeasibleSet_iff, mem_ofPred_eq, Fin.forall_fin_two, a,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩]
  exact TauCeti.isConvexPolyhedron_halfspaceInter a 0

/-- $0 \in X$, so $X$ is nonempty. -/
theorem errata2FeasibleSet_nonempty : errata2FeasibleSet.Nonempty := ⟨0, by simp⟩

/-- $X$ is closed. -/
theorem isClosed_errata2FeasibleSet : IsClosed errata2FeasibleSet :=
  isConvexPolyhedron_errata2FeasibleSet.isClosed

/-- $X$ is convex. -/
theorem convex_errata2FeasibleSet : Convex ℝ errata2FeasibleSet :=
  isConvexPolyhedron_errata2FeasibleSet.convex

/-- Quadratic objective $g(z) = \frac{1}{2} z^\top Q z$ (with $c = 0$, $b = 0$). -/
noncomputable def errata2Obj (z : Euc 2) : EReal :=
  (((1 / 2 : ℝ) * ⟪z, errata2Q.toEuclideanLin z⟫_ℝ : ℝ) : EReal)

/-- Definitional unfolding for `errata2Obj`. -/
theorem errata2Obj_def : errata2Obj =
    fun z : Euc 2 ↦ (((1 / 2 : ℝ) * ⟪z, errata2Q.toEuclideanLin z⟫_ℝ : ℝ) : EReal) := rfl

/-- Coordinate evaluation $g(z) = \frac{1}{2} z_1^2$. -/
@[simp]
theorem errata2Obj_apply (z : Euc 2) :
    errata2Obj z = (((1 / 2 : ℝ) * (z 1) ^ 2 : ℝ) : EReal) := by
  rw [errata2Obj_def]; dsimp only; congr 2; rw [real_inner_comm]
  simpa [errata2Q_def, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using
    Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) (![(0 : ℝ), 1]) z

/-- $0 \in X$ minimizes `errata2Obj` on $X$. -/
theorem isMinOn_errata2Obj_zero : IsMinOn errata2Obj errata2FeasibleSet 0 := by
  rw [isMinOn_iff]; intro x _; simp only [errata2Obj_apply, EReal.coe_le_coe_iff,
    PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  exact mul_nonneg (by norm_num) (sq_nonneg _)

/-- $0$ is the unique minimizer of `errata2Obj` on $X$. -/
theorem eq_zero_of_mem_errata2FeasibleSet_isMinOn {x : Euc 2} (hx : x ∈ errata2FeasibleSet)
    (hmin : IsMinOn errata2Obj errata2FeasibleSet x) : x = 0 := by
  have hle : errata2Obj x ≤ errata2Obj 0 := hmin (by simp)
  simp only [errata2Obj_apply, EReal.coe_le_coe_iff, PiLp.zero_apply, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hle
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1)]
  rw [mem_errata2FeasibleSet_iff, hx1, mul_zero, add_zero] at hx
  ext i; fin_cases i <;> first | exact le_antisymm hx.2 hx.1 | exact hx1

/-- Douglas--Rachford operator $F_{DR}$ for the singular PSD QP at $\gamma = 1/2$. -/
noncomputable def errata2DrOp (α : ℝ) : Euc 2 → Euc 2 :=
  drOp (VariationalAnalysis.charIndicator errata2FeasibleSet) errata2Obj (1 / 2) α

/-- Evaluation lemma for `errata2DrOp`. -/
@[simp]
theorem errata2DrOp_apply (α : ℝ) (x : Euc 2) : errata2DrOp α x =
    drOp (VariationalAnalysis.charIndicator errata2FeasibleSet) errata2Obj (1 / 2) α x := rfl

/-- ADMM/Douglas--Rachford operator $F_{ADMM} = F_{DR}|_{\alpha = 1/2}$. -/
noncomputable def errata2AdmmDrOp : Euc 2 → Euc 2 := errata2DrOp (1 / 2)

/-- Definitional unfolding for `errata2AdmmDrOp`. -/
theorem errata2AdmmDrOp_def : errata2AdmmDrOp = errata2DrOp (1 / 2) := rfl

private theorem inGamma0_errata2Obj : VariationalAnalysis.InGamma0 errata2Obj := by
  have hc : Continuous (fun z : Euc 2 ↦ (1 / 2 : ℝ) * (z 1) ^ 2) :=
    continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.pow 2)
  refine ⟨⟨fun z ↦ by rw [errata2Obj_apply]; exact EReal.coe_ne_bot _, ⟨0, by simp⟩⟩, by
    rw [show errata2Obj = _ from funext errata2Obj_apply]
    exact (continuous_coe_real_ereal.comp hc).lowerSemicontinuous, fun p hp q hq a b ha hb
      hab ↦ ?_⟩
  simp only [mem_ofPred_eq, errata2Obj_apply, EReal.coe_le_coe_iff, Prod.fst_add,
    Prod.smul_fst, Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hp hq ⊢
  rw [show (a * p.1 1 + b * q.1 1) ^ 2 = (a + b) * (a * (p.1 1) ^ 2 + b * (q.1 1) ^ 2) -
    a * b * (p.1 1 - q.1 1) ^ 2 by ring, hab, one_mul]
  nlinarith [mul_nonneg ha hb, sq_nonneg (p.1 1 - q.1 1)]

/-- Explicit proximal operator $\mathrm{prox}_{\frac{1}{2} g}(u) = (u_0, \frac{2}{3} u_1)$. -/
theorem proxOp_errata2Obj (u : Euc 2) :
    proxOp errata2Obj (1 / 2) u = WithLp.toLp 2 ![u 0, (2 / 3 : ℝ) * u 1] := by
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  let τ : ℝ≥0 := ⟨1 / 2, hh.le⟩; let p : Euc 2 := WithLp.toLp 2 ![u 0, (2 / 3 : ℝ) * u 1]
  rw [proxOp_apply_of_pos _ hh]; symm; change p = VariationalAnalysis.proximalOp _ τ _
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential inGamma0_errata2Obj.1
    inGamma0_errata2Obj.2.2 inGamma0_errata2Obj.2.1 hh,
    TauCeti.subdifferential_eq_iInter (B := innerₗ (Euc 2)) (errata2Obj_apply p), mem_iInter]
  intro z; simp only [mem_ofPred_eq, errata2Obj_apply, EReal.coe_le_coe_iff,
    show (τ : ℝ) = 1 / 2 from rfl, innerₗ_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.sum_univ_two, p,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith [show 0 ≤ (1 / 2 : ℝ) * (z 1 - (2 / 3 : ℝ) * u 1) ^ 2 by positivity]

/-- For every $w \in \mathbb{R}^2$, $\mathrm{prox}_{\frac{1}{2}\delta_X}(w) = \Pi_X(w)$. -/
theorem proxOp_charIndicator_errata2FeasibleSet_eq_projPoly (w : Euc 2) :
    proxOp (VariationalAnalysis.charIndicator errata2FeasibleSet) (1 / 2) w =
      projPoly errata2FeasibleSet errata2FeasibleSet_nonempty isClosed_errata2FeasibleSet
        convex_errata2FeasibleSet w := by
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hG := VariationalAnalysis.inGamma0_charIndicator_iff.mpr
    ⟨errata2FeasibleSet_nonempty, isClosed_errata2FeasibleSet, convex_errata2FeasibleSet⟩
  let τ : ℝ≥0 := ⟨1 / 2, hh.le⟩
  rw [proxOp_apply_of_pos _ hh, projPoly_def]; symm
  change _ = VariationalAnalysis.proximalOp _ τ _
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hG.1 hG.2.2 hG.2.1 hh,
    VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  refine ⟨GameTheory.hilbertProjection_mem _ _ _ _ w, fun z hz ↦ ?_⟩
  have hle := GameTheory.inner_hilbertProjection_le_zero errata2FeasibleSet_nonempty
    isClosed_errata2FeasibleSet.isComplete convex_errata2FeasibleSet w hz
  rw [innerₗ_apply_apply, show (τ : ℝ) = 1 / 2 from rfl, inner_smul_right,
    real_inner_comm]; linarith

/-- On $X$, $\mathrm{prox}_{\frac{1}{2}\delta_X}(x) = x$. -/
theorem proxOp_charIndicator_errata2FeasibleSet_eq_self {x : Euc 2}
    (hx : x ∈ errata2FeasibleSet) :
    proxOp (VariationalAnalysis.charIndicator errata2FeasibleSet) (1 / 2) x = x := by
  rw [proxOp_charIndicator_errata2FeasibleSet_eq_projPoly, projPoly_def]
  exact GameTheory.hilbertProjection_eq_self _ _ _ hx

/-- On $X$, $F_{DR}(x) = (x_0, (1 - \frac{2\alpha}{3}) x_1)$. -/
theorem errata2DrOp_eq_of_mem (α : ℝ) {x : Euc 2} (hx : x ∈ errata2FeasibleSet) :
    errata2DrOp α x = WithLp.toLp 2 ![x 0, (1 - 2 * α / 3) * x 1] := by
  rw [errata2DrOp_apply, drOp_apply, prOp_apply, reflectOp_apply, reflectOp_apply,
    proxOp_charIndicator_errata2FeasibleSet_eq_self hx, show (2 : ℝ) • x - x = x by module,
    proxOp_errata2Obj]
  ext i; fin_cases i <;> simp <;> ring

/-- For every $\alpha \in (0, 1)$, the fixed-point set of $F_{DR}$ is the singleton $\{0\}$. -/
theorem fixSet_errata2DrOp_eq_singleton_zero {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    fixSet (errata2DrOp α) = {0} := by
  ext w; rw [Set.mem_singleton_iff, mem_fixSet_iff]
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · rw [errata2DrOp_apply, drOp_apply] at hw
    have hpr : prOp (VariationalAnalysis.charIndicator errata2FeasibleSet)
        errata2Obj (1 / 2) w = w := by
      refine sub_eq_zero.mp ((smul_eq_zero.mp ?_).resolve_left hα.1.ne')
      rw [← sub_eq_zero] at hw; convert hw using 1; module
    let x := proxOp (VariationalAnalysis.charIndicator errata2FeasibleSet) (1 / 2) w
    rw [prOp_apply, reflectOp_apply, reflectOp_apply] at hpr
    have hpg : proxOp errata2Obj (1 / 2) ((2 : ℝ) • x - w) = x := by
      refine smul_right_injective (Euc 2) (by norm_num : (2 : ℝ) ≠ 0) ?_
      rw [← sub_eq_zero] at hpr ⊢; convert hpr using 1; module
    rw [proxOp_errata2Obj] at hpg
    have hg0 := congr_arg (fun v : Euc 2 ↦ v 0) hpg
    have hg1 := congr_arg (fun v : Euc 2 ↦ v 1) hpg
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg0 hg1
    have hxp : x = GameTheory.hilbertProjection errata2FeasibleSet errata2FeasibleSet_nonempty
        isClosed_errata2FeasibleSet.isComplete convex_errata2FeasibleSet w :=
      (proxOp_charIndicator_errata2FeasibleSet_eq_projPoly w).trans (projPoly_def _ _ _ _ _)
    have hxm := hxp ▸ GameTheory.hilbertProjection_mem _ _ _ _ w
    have hin : ⟪w - x, (0 : Euc 2) - x⟫_ℝ ≤ 0 :=
      hxp ▸ GameTheory.inner_hilbertProjection_le_zero errata2FeasibleSet_nonempty
        isClosed_errata2FeasibleSet.isComplete convex_errata2FeasibleSet w (by simp)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
      PiLp.zero_apply, Fin.sum_univ_two, show w 0 = x 0 by linarith,
      show w 1 = (1 / 2 : ℝ) * x 1 by linarith] at hin
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1)]
    rw [mem_errata2FeasibleSet_iff, hx1, mul_zero, add_zero] at hxm
    ext i; fin_cases i <;> simp [show w 0 = 0 by linarith [hxm.1, hxm.2],
      show w 1 = 0 by linarith]
  · subst hw; rw [errata2DrOp_eq_of_mem α (by simp)]; ext i; fin_cases i <;> simp

/-- Affine piece $G_\emptyset(w) = 2\alpha(I - (\frac{1}{2}Q + I)^{-1})w$ for $J = \emptyset$. -/
noncomputable def errata2GEmpty (α : ℝ) : Euc 2 →ᴬ[ℝ] Euc 2 :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![0, 2 * α / 3])).toContinuousAffineMap

/-- Definitional unfolding for `errata2GEmpty`. -/
theorem errata2GEmpty_def (α : ℝ) : errata2GEmpty α =
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![0, 2 * α / 3])).toContinuousAffineMap :=
  rfl

/-- Evaluation lemma $G_\emptyset(w) = (0, \frac{2\alpha}{3} w_1)$. -/
@[simp]
theorem errata2GEmpty_apply (α : ℝ) (w : Euc 2) :
    errata2GEmpty α w = WithLp.toLp 2 ![0, (2 * α / 3) * w 1] := by
  rw [errata2GEmpty_def]
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![0, 2 * α / 3]) w = _
  ext i; rw [Matrix.toEuclideanCLM_apply_apply]; fin_cases i <;> simp [Fin.sum_univ_two]

/-- `errata2GEmpty α` equals $2\alpha(I - (\frac{1}{2}Q + I)^{-1})$. -/
theorem errata2GEmpty_eq_two_smul_sub_inv (α : ℝ) (w : Euc 2) :
    errata2GEmpty α w = (2 * α) • (w - ((1 / 2 : ℝ) • errata2Q + 1)⁻¹.toEuclideanLin w) := by
  have hinv : ((1 / 2 : ℝ) • errata2Q + 1)⁻¹ = Matrix.diagonal ![1, (2 / 3 : ℝ)] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [errata2Q_def, Matrix.mul_apply]; norm_num)
  rw [hinv, errata2GEmpty_apply]; ext i; rw [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
    ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  fin_cases i <;> simp [Fin.sum_univ_two]; ring

/-- On $P_\emptyset = X$, $G_\emptyset(x) = x - F_{DR}(x)$. -/
theorem errata2GEmpty_eq_sub_drOp_of_mem (α : ℝ) {x : Euc 2} (hx : x ∈ errata2FeasibleSet) :
    errata2GEmpty α x = x - errata2DrOp α x := by
  rw [errata2GEmpty_apply, errata2DrOp_eq_of_mem α hx]; ext i
  fin_cases i <;> [simp; (simp; ring)]

/-- $0 \in G_\emptyset^{-1}(0) \cap P_\emptyset$, so the intersection is nonempty. -/
theorem zero_mem_errata2GEmpty_preimage_inter_feasibleSet (α : ℝ) :
    (0 : Euc 2) ∈ errata2GEmpty α ⁻¹' {0} ∩ errata2FeasibleSet :=
  ⟨by simp only [Set.mem_preimage, Set.mem_singleton_iff, errata2GEmpty_apply,
    PiLp.zero_apply, mul_zero]; ext i; fin_cases i <;> simp, by simp⟩

/-- The point $(1, 0)$ lies in $G_\emptyset^{-1}(0)$ yet not in $P_\emptyset = X$. -/
theorem basisZero_mem_errata2GEmpty_and_notMem (α : ℝ) :
    WithLp.toLp 2 ![1, 0] ∈ errata2GEmpty α ⁻¹' {0} ∧
      WithLp.toLp 2 ![1, 0] ∉ errata2FeasibleSet :=
  ⟨by simp only [Set.mem_preimage, Set.mem_singleton_iff, errata2GEmpty_apply,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero]; ext i; fin_cases i <;> simp, by simp⟩

/-- Refutation of `\label{lem:subGzP.QP}`(ii): $G_\emptyset^{-1}(0) \cap P_\emptyset \ne
\emptyset$, yet $G_\emptyset^{-1}(0) \not\subseteq P_\emptyset$. -/
theorem not_subset_errata2GEmpty_preimage_zero (α : ℝ) :
    ¬ (errata2GEmpty α ⁻¹' {0} ⊆ errata2FeasibleSet) :=
  fun h ↦ (basisZero_mem_errata2GEmpty_and_notMem α).2
    (h (basisZero_mem_errata2GEmpty_and_notMem α).1)

/-- Ray of feasible test points $w_t = (10t, -t) \in X$ for $t > 0$. -/
def errata2TestPt (t : ℝ) : Euc 2 := WithLp.toLp 2 ![10 * t, -t]

/-- Evaluation lemma for `errata2TestPt`. -/
@[simp]
theorem errata2TestPt_apply (t : ℝ) : errata2TestPt t = WithLp.toLp 2 ![10 * t, -t] := rfl

/-- For $t > 0$, $w_t \in X$. -/
theorem errata2TestPt_mem_errata2FeasibleSet {t : ℝ} (ht : 0 < t) :
    errata2TestPt t ∈ errata2FeasibleSet := by
  simp only [errata2TestPt_apply, mem_errata2FeasibleSet_iff, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨by linarith, by linarith⟩

/-- Distance from $w_t$ to $\mathcal{F}_{F_{DR}} = \{0\}$ is $\sqrt{101}\,t$. -/
theorem infDist_errata2TestPt_fixSet {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ}
    (ht : 0 < t) :
    Metric.infDist (errata2TestPt t) (fixSet (errata2DrOp α)) = Real.sqrt 101 * t := by
  simp only [fixSet_errata2DrOp_eq_singleton_zero hα, Metric.infDist_singleton, dist_zero_right,
    EuclideanSpace.norm_eq, Fin.sum_univ_two, errata2TestPt_apply, Real.norm_eq_abs, sq_abs,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show (10 * t) ^ 2 + (-t) ^ 2 = 101 * t ^ 2 by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq ht.le]

/-- Residual norm $\|F_{DR}(w_t) - w_t\| = \frac{2\alpha}{3} t$ for $t > 0$, $\alpha \in (0, 1)$. -/
theorem norm_errata2DrOp_sub_errata2TestPt {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ}
    (ht : 0 < t) :
    ‖errata2DrOp α (errata2TestPt t) - errata2TestPt t‖ = (2 * α / 3) * t := by
  rw [errata2DrOp_eq_of_mem α (errata2TestPt_mem_errata2FeasibleSet ht)]
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, errata2TestPt_apply, PiLp.sub_apply,
    Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show (10 * t - 10 * t) ^ 2 + ((1 - 2 * α / 3) * -t - -t) ^ 2 = ((2 * α / 3) * t) ^ 2 by
    ring, Real.sqrt_sq (mul_nonneg (by linarith [hα.1]) ht.le)]

/-- Squared norm $\|F_{DR}(w_t)\|^2 = (100 + (1 - \frac{2\alpha}{3})^2) t^2$ for $t > 0$. -/
theorem norm_sq_errata2DrOp_errata2TestPt (α : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖errata2DrOp α (errata2TestPt t)‖ ^ 2 = (100 + (1 - 2 * α / 3) ^ 2) * t ^ 2 := by
  rw [errata2DrOp_eq_of_mem α (errata2TestPt_mem_errata2FeasibleSet ht)]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, errata2TestPt_apply, Real.norm_eq_abs,
    sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

private theorem errata2TestPt_radius_setup {α R : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hR : 0 < R) :
    0 < min 1 (R / 20) ∧ 10 < Real.sqrt 101 ∧
      Metric.infDist (errata2TestPt (min 1 (R / 20))) (fixSet (errata2DrOp α)) ≤ R := by
  have ht : 0 < min 1 (R / 20) := lt_min one_pos (by linarith)
  have hle : 20 * min 1 (R / 20) ≤ R := by have := min_le_right 1 (R / 20); linarith
  have hsq : Real.sqrt 101 ^ 2 = 101 := Real.sq_sqrt (by norm_num)
  refine ⟨ht, by nlinarith [Real.sqrt_nonneg 101], ?_⟩
  rw [infDist_errata2TestPt_fixSet hα ht]
  nlinarith [show Real.sqrt 101 < 20 by nlinarith [Real.sqrt_nonneg 101]]

/-- Refutation of the local error-bound constant in `\label{thm:QP}` and its Remark for all
$\alpha \in (0, 1)$ and $R > 0$ (both $3/(2\alpha)$ and $3/\alpha$ fail). -/
theorem not_hasLocalErrorBound_errata2DrOp {α R : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hR : 0 < R) :
    ¬ HasLocalErrorBound (errata2DrOp α) R (3 / (2 * α)) ∧
      ¬ HasLocalErrorBound (errata2DrOp α) R (3 / α) := by
  obtain ⟨ht, hgt, hle⟩ := errata2TestPt_radius_setup hα hR; set t := min 1 (R / 20)
  have hα0 : α ≠ 0 := hα.1.ne'; refine ⟨fun heb ↦ ?_, fun heb ↦ ?_⟩
  · have hb := heb.2.2 (errata2TestPt t) hle
    rw [infDist_errata2TestPt_fixSet hα ht, norm_errata2DrOp_sub_errata2TestPt hα ht,
      show 3 / (2 * α) * ((2 * α / 3) * t) = t by field_simp [hα0]] at hb; nlinarith
  · have hb := heb.2.2 (errata2TestPt t) hle
    rw [infDist_errata2TestPt_fixSet hα ht, norm_errata2DrOp_sub_errata2TestPt hα ht,
      show 3 / α * ((2 * α / 3) * t) = 2 * t by field_simp [hα0]] at hb; nlinarith

/-- Refutation of the linear convergence rates in `\label{thm:QP}` and its Remark for ADMM
($\alpha = 1/2$): for all $R > 0$, both $\rho = 17/18$ and $\rho = 71/72$ fail. -/
theorem not_hasLinearConvergenceOn_errata2AdmmDrOp {R : ℝ} (hR : 0 < R) :
    ¬ HasLinearConvergenceOn errata2AdmmDrOp R (17 / 18) ∧
      ¬ HasLinearConvergenceOn errata2AdmmDrOp R (71 / 72) := by
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨ht, _, hle⟩ := errata2TestPt_radius_setup hα hR; set t := min 1 (R / 20)
  have hbad : ∀ {ρ : ℝ}, HasLinearConvergenceOn errata2AdmmDrOp R ρ → 904 / 9 ≤ ρ ^ 2 * 101 := by
    intro ρ hlc
    have hs := hlc.2.2.2 (errata2TestPt t) (by simpa [errata2AdmmDrOp_def] using hle)
    rw [show Metric.infDist (errata2TestPt t) (fixSet errata2AdmmDrOp) = Real.sqrt 101 * t by
      simpa [errata2AdmmDrOp_def] using infDist_errata2TestPt_fixSet hα ht, errata2AdmmDrOp_def,
      fixSet_errata2DrOp_eq_singleton_zero hα, Metric.infDist_singleton, dist_zero_right] at hs
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hs 2
    rw [norm_sq_errata2DrOp_errata2TestPt (1 / 2) ht, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num)] at hsq
    nlinarith [sq_pos_of_pos ht]
  exact ⟨fun h ↦ by linarith [hbad h], fun h ↦ by linarith [hbad h]⟩

end Papers.arxiv_2510_27540
