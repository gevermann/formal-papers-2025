module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Gonçalves, Max L. N.
   Gonçalves, Jefferson G. Melo, "A Cubic Regularization Method for Multiobjective
   Optimization", arXiv:2506.08181 (v1), https://arxiv.org/abs/2506.08181. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Optimization.Multiobjective.SteepestDescent
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Core Definitions, Standing Assumptions, and Pareto Criticality for M-CRM

This module formalizes the foundational Euclidean Hessian operators, standing regularity and
lower-boundedness assumptions, first-order Pareto criticality characterizations, objective-scaling
invariance, and `ε`-approximate Pareto criticality from `arXiv:2506.08181v1` over
`EuclideanSpace ℝ (Fin n)` with `m` real-valued criteria, proved under standard Lean axioms:

- **Euclidean Hessian operators and standing assumptions**: continuous linear map wrapper
  `toEuclideanCLM` for `n × n` real matrices on `EuclideanSpace ℝ (Fin n)` with transpose-adjoint
  identity and Frobenius column-norm operator bound `norm_op_le_sqrt_sum_norm_single_sq`; the
  Hilbert-space Hessian operator `hessianOp` (`fderiv ℝ (gradient f) x`) with bilinear evaluation,
  self-adjoint symmetry under `C^2` regularity, and matrix bridge `toEuclideanCLM_hessianMatrix`;
  Lipschitz Hessian regularity `HasLipschitzHessian`, uniform Lipschitz constant
  `maxLipschitzConst`, and componentwise lower boundedness `HasLowerBound`.
- **Pareto criticality, descent directions, scaling invariance, and approximate criticality**:
  directional-maximum characterization `isParetoCritical_iff_max_inner_nonneg` of
  `Multiobjective.IsParetoCritical`, necessity under `Multiobjective.IsLocallyWeaklyEfficient` and
  `Multiobjective.IsLocallyEfficient`, existence of a `Multiobjective.StronglyDominates` descent
  direction at differentiable non-critical points, invariance of Pareto criticality under positive
  per-objective rescaling (including `ℓ^∞`-gradient normalization), and `ε`-approximate Pareto
  criticality `IsApproxParetoCritical`.

## Main declarations

- `Papers.arxiv_2506_08181.toEuclideanCLM`, `Papers.arxiv_2506_08181.hessianOp`,
  `Papers.arxiv_2506_08181.HasLipschitzHessian`, `Papers.arxiv_2506_08181.maxLipschitzConst`,
  `Papers.arxiv_2506_08181.HasLowerBound`
- `Papers.arxiv_2506_08181.isParetoCritical_iff_max_inner_nonneg`,
  `Papers.arxiv_2506_08181.max_inner_nonneg_of_isLocallyWeaklyEfficient`,
  `Papers.arxiv_2506_08181.max_inner_nonneg_of_isLocallyEfficient`,
  `Papers.arxiv_2506_08181.exists_descent_direction_of_not_isParetoCritical`
- `Papers.arxiv_2506_08181.isParetoCritical_scale_iff`,
  `Papers.arxiv_2506_08181.isParetoCritical_inv_max_one_infNorm_iff`,
  `Papers.arxiv_2506_08181.IsApproxParetoCritical`

## Source correspondence

Anchored to `manuscript_mcrm.tex` (`arXiv:2506.08181v1`):
- Problem `\label{vectorproblem}` and assumptions **(A1)**–**(A2)** (lines 239–252):
  `toEuclideanCLM`, `hessianOp`, `HasLipschitzHessian`, `maxLipschitzConst`, `HasLowerBound`.
- Pareto criticality `\label{CQ}` and descent direction (lines 255–264, 329–330):
  `isParetoCritical_iff_max_inner_nonneg`, `max_inner_nonneg_of_isLocallyWeaklyEfficient`,
  `max_inner_nonneg_of_isLocallyEfficient`, `exists_descent_direction_of_not_isParetoCritical`.
- Section 4 positive objective-scaling invariance (lines 1292–1294):
  `isParetoCritical_scale_iff`, `isParetoCritical_inv_max_one_infNorm_iff`.
- Definition 2.1 (`\label{def:aprSol}`, lines 336–338): `IsApproxParetoCritical`,
  `IsApproxParetoCritical.mono`, `isApproxParetoCritical_zero_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_08181

open Filter Set
open scoped Topology BigOperators RealInnerProductSpace InnerProductSpace Gradient ContDiff Matrix

/-! ### 1. Euclidean Hessian Operator, Matrix Bridge, and Standing Assumptions -/

section EuclideanHessianAndAssumptions

/-- Continuous linear endomorphism of `EuclideanSpace ℝ (Fin n)` induced by an `n × n` real
matrix `A`. -/
noncomputable def toEuclideanCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

/-- Definitional unfolding of `toEuclideanCLM`. -/
theorem toEuclideanCLM_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    toEuclideanCLM A = (Matrix.toEuclideanLin A).toContinuousLinearMap := by
  rfl

/-- Evaluation of `toEuclideanCLM A` on a vector `v` via matrix-vector multiplication. -/
@[simp, grind =]
theorem toEuclideanCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    toEuclideanCLM A v = WithLp.toLp 2 (A *ᵥ v.ofLp) := by
  rfl

/-- Additivity of `toEuclideanCLM`. -/
theorem toEuclideanCLM_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    toEuclideanCLM (A + B) = toEuclideanCLM A + toEuclideanCLM B := by
  ext v i
  simp [toEuclideanCLM_apply, Matrix.add_mulVec]

/-- Subtraction linearity of `toEuclideanCLM`. -/
theorem toEuclideanCLM_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    toEuclideanCLM (A - B) = toEuclideanCLM A - toEuclideanCLM B := by
  ext v i
  simp [toEuclideanCLM_apply, Matrix.sub_mulVec]

/-- Scalar homogeneity of `toEuclideanCLM`. -/
theorem toEuclideanCLM_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    toEuclideanCLM (c • A) = c • toEuclideanCLM A := by
  ext v i
  simp [toEuclideanCLM_apply, Matrix.smul_mulVec]

/-- The continuous linear operator of the transpose matrix `A.transpose` equals the Hilbert
adjoint of `toEuclideanCLM A`. -/
theorem toEuclideanCLM_transpose_eq_adjoint {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    toEuclideanCLM A.transpose = (toEuclideanCLM A).adjoint := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  simp only [toEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  calc
    v.ofLp ⬝ᵥ (A.transpose *ᵥ u.ofLp)
        = (v.ofLp ᵥ* A.transpose) ⬝ᵥ u.ofLp :=
          Matrix.dotProduct_mulVec v.ofLp A.transpose u.ofLp
    _ = (A *ᵥ v.ofLp) ⬝ᵥ u.ofLp := by rw [Matrix.vecMul_transpose]

/-- Operator-norm bound on `EuclideanSpace ℝ (Fin n)` by the Euclidean norm of the columns
`B (EuclideanSpace.single i 1)` (the Frobenius norm upper bound). -/
theorem norm_op_le_sqrt_sum_norm_single_sq {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ‖B‖ ≤ Real.sqrt (∑ i : Fin n, ‖B (EuclideanSpace.single i 1)‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound B (Real.sqrt_nonneg _) fun v ↦ ?_
  have hv_sum : ∑ i : Fin n, v.ofLp i • EuclideanSpace.single i (1 : ℝ) = v := by
    ext j
    simp [Pi.single_apply]
  have hv_norm_sq : ∑ i : Fin n, (v.ofLp i) ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have htri : ‖B v‖ ≤ ∑ i : Fin n, |v.ofLp i| * ‖B (EuclideanSpace.single i 1)‖ := by
    conv_lhs => rw [← hv_sum, map_sum]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [map_smul, norm_smul, Real.norm_eq_abs]
  have hcs :
      (∑ i : Fin n, |v.ofLp i| * ‖B (EuclideanSpace.single i 1)‖) ^ 2 ≤
        (∑ i : Fin n, (v.ofLp i) ^ 2) * ∑ i : Fin n, ‖B (EuclideanSpace.single i 1)‖ ^ 2 := by
    simpa only [sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ |v.ofLp i|)
        (fun i ↦ ‖B (EuclideanSpace.single i 1)‖)
  rw [hv_norm_sq] at hcs
  have hsq :
      ‖B v‖ ^ 2 ≤ (Real.sqrt (∑ i : Fin n, ‖B (EuclideanSpace.single i 1)‖ ^ 2) * ‖v‖) ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin n, ‖B (EuclideanSpace.single i 1)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have htri_sq :
        ‖B v‖ ^ 2 ≤ (∑ i : Fin n, |v.ofLp i| * ‖B (EuclideanSpace.single i 1)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    calc
      ‖B v‖ ^ 2 ≤ ‖v‖ ^ 2 * ∑ i : Fin n, ‖B (EuclideanSpace.single i 1)‖ ^ 2 :=
        htri_sq.trans hcs
      _ = (Real.sqrt (∑ i : Fin n, ‖B (EuclideanSpace.single i 1)‖ ^ 2) * ‖v‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hnn, mul_comm]
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).2

/-- The Hilbert-space Hessian operator `∇² f(x)` of a scalar function
`f : EuclideanSpace ℝ (Fin n) → ℝ` at `x`, defined as the Fréchet derivative of `gradient f`. -/
noncomputable def hessianOp {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (gradient f) x

/-- Definitional unfolding of `hessianOp`. -/
theorem hessianOp_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianOp f x = fderiv ℝ (gradient f) x := by
  rfl

/-- Evaluation of `hessianOp f x` on a direction `u`. -/
@[simp, grind =]
theorem hessianOp_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u : EuclideanSpace ℝ (Fin n)) :
    hessianOp f x u = fderiv ℝ (gradient f) x u := by
  rfl

/-- Inner-product representation of the second Fréchet derivative via `hessianOp`: whenever
`fderiv ℝ f` is differentiable at `x`, `⟪hessianOp f x u, v⟫_ℝ = fderiv ℝ (fderiv ℝ f) x u v`. -/
theorem inner_hessianOp_eq_fderiv_fderiv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hdiff : DifferentiableAt ℝ (fderiv ℝ f) x)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪hessianOp f x u, v⟫_ℝ = fderiv ℝ (fderiv ℝ f) x u v := by
  let toDualInv :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
  have hgrad : gradient f = toDualInv ∘ fderiv ℝ f := by
    ext y
    rfl
  rw [hessianOp_apply, hgrad, (toDualInv.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply]
  change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ (fderiv ℝ f) x u), v⟫_ℝ = fderiv ℝ (fderiv ℝ f) x u v
  exact InnerProductSpace.toDual_symm_apply

/-- Symmetry (self-adjointness) of `hessianOp f x` when `f` is twice continuously differentiable
at `x`. -/
theorem isSelfAdjoint_hessianOp {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    IsSelfAdjoint (hessianOp f x) := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  rw [ContinuousLinearMap.coe_coe, inner_hessianOp_eq_fderiv_fderiv hdiff u v,
    real_inner_comm, inner_hessianOp_eq_fderiv_fderiv hdiff v u]
  exact hf.isSymmSndFDerivAt (by norm_num) u v

/-- Bridge identifying the continuous linear operator of `Optimization.hessianMatrix f x` with
`hessianOp f x` when `f` is twice continuously differentiable at `x`. -/
theorem toEuclideanCLM_hessianMatrix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    toEuclideanCLM (Optimization.hessianMatrix f x) = hessianOp f x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : (Optimization.hessianMatrix f x).IsSymm := Optimization.hessianMatrix_isSymm hf
  ext u k
  have hu : ∑ j : Fin n, u.ofLp j • EuclideanSpace.single j (1 : ℝ) = u := by
    ext j
    simp [Pi.single_apply]
  conv_rhs => rw [← hu, hessianOp_apply, map_sum]
  simp only [toEuclideanCLM_apply, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ) fun j _ ↦ ?_
  rw [← Optimization.hessianMatrix_eq_fderiv_gradient hdiff j k, hsymm.apply k j, mul_comm]

/-- Standing Lipschitz-Hessian regularity assumption on a multiobjective map
`F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ`: every component `F · j` is twice continuously
differentiable and its Hessian operator is `L_vec j`-Lipschitz continuous with `0 ≤ L_vec j`. -/
def HasLipschitzHessian {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (L_vec : Fin m → ℝ) : Prop :=
  ∀ j : Fin m, ContDiff ℝ 2 (fun y ↦ F y j) ∧ 0 ≤ L_vec j ∧
    ∀ y z : EuclideanSpace ℝ (Fin n),
      ‖hessianOp (fun w ↦ F w j) y - hessianOp (fun w ↦ F w j) z‖ ≤ L_vec j * ‖y - z‖

/-- Definitional unfolding of `HasLipschitzHessian`. -/
theorem hasLipschitzHessian_def {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (L_vec : Fin m → ℝ) :
    HasLipschitzHessian F L_vec =
      (∀ j : Fin m, ContDiff ℝ 2 (fun y ↦ F y j) ∧ 0 ≤ L_vec j ∧
        ∀ y z : EuclideanSpace ℝ (Fin n),
          ‖hessianOp (fun w ↦ F w j) y - hessianOp (fun w ↦ F w j) z‖ ≤ L_vec j * ‖y - z‖) := by
  rfl

/-- Logical characterization of `HasLipschitzHessian`. -/
@[simp, grind =]
theorem hasLipschitzHessian_iff {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {L_vec : Fin m → ℝ} :
    HasLipschitzHessian F L_vec ↔
      ∀ j : Fin m, ContDiff ℝ 2 (fun y ↦ F y j) ∧ 0 ≤ L_vec j ∧
        ∀ y z : EuclideanSpace ℝ (Fin n),
          ‖hessianOp (fun w ↦ F w j) y - hessianOp (fun w ↦ F w j) z‖ ≤ L_vec j * ‖y - z‖ := by
  rfl

/-- Componentwise `C^2` regularity extracted from `HasLipschitzHessian`. -/
theorem HasLipschitzHessian.contDiff {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {L_vec : Fin m → ℝ} (hF : HasLipschitzHessian F L_vec) (j : Fin m) :
    ContDiff ℝ 2 (fun y ↦ F y j) :=
  (hasLipschitzHessian_iff.mp hF j).1

/-- Componentwise nonnegativity `0 ≤ L_vec j` extracted from `HasLipschitzHessian`. -/
theorem HasLipschitzHessian.nonneg {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {L_vec : Fin m → ℝ} (hF : HasLipschitzHessian F L_vec) (j : Fin m) :
    0 ≤ L_vec j :=
  (hasLipschitzHessian_iff.mp hF j).2.1

/-- Componentwise operator-norm Lipschitz bound extracted from `HasLipschitzHessian`. -/
theorem HasLipschitzHessian.lipschitz {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {L_vec : Fin m → ℝ} (hF : HasLipschitzHessian F L_vec) (j : Fin m)
    (y z : EuclideanSpace ℝ (Fin n)) :
    ‖hessianOp (fun w ↦ F w j) y - hessianOp (fun w ↦ F w j) z‖ ≤ L_vec j * ‖y - z‖ :=
  (hasLipschitzHessian_iff.mp hF j).2.2 y z

/-- On a positive-dimensional space (`[NeZero n]`), nonnegativity `0 ≤ L_vec j` follows
automatically from `ContDiff ℝ 2` and the Hessian Lipschitz bound. -/
theorem hasLipschitzHessian_of_lipschitz {n m : ℕ} [NeZero n]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {L_vec : Fin m → ℝ}
    (hcd : ∀ j : Fin m, ContDiff ℝ 2 (fun y ↦ F y j))
    (hlip : ∀ (j : Fin m) (y z : EuclideanSpace ℝ (Fin n)),
      ‖hessianOp (fun w ↦ F w j) y - hessianOp (fun w ↦ F w j) z‖ ≤ L_vec j * ‖y - z‖) :
    HasLipschitzHessian F L_vec := by
  rw [hasLipschitzHessian_iff]
  intro j
  refine ⟨hcd j, ?_, hlip j⟩
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have h0 := hlip j e0 0
  rw [sub_zero, he0, mul_one] at h0
  exact (norm_nonneg _).trans h0

/-- The uniform Hessian Lipschitz constant `L := max_{j} L_vec j` across all `m` objectives. -/
noncomputable def maxLipschitzConst {m : ℕ} [NeZero m] (L_vec : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty L_vec

/-- Definitional unfolding of `maxLipschitzConst`. -/
theorem maxLipschitzConst_def {m : ℕ} [NeZero m] (L_vec : Fin m → ℝ) :
    maxLipschitzConst L_vec = Finset.univ.sup' Finset.univ_nonempty L_vec := by
  rfl

/-- Evaluation formula for `maxLipschitzConst`. -/
@[simp, grind =]
theorem maxLipschitzConst_apply {m : ℕ} [NeZero m] (L_vec : Fin m → ℝ) :
    maxLipschitzConst L_vec = Finset.univ.sup' Finset.univ_nonempty L_vec := by
  rfl

/-- Every component constant `L_vec j` is bounded above by `maxLipschitzConst L_vec`. -/
theorem le_maxLipschitzConst {m : ℕ} [NeZero m] (L_vec : Fin m → ℝ) (j : Fin m) :
    L_vec j ≤ maxLipschitzConst L_vec := by
  rw [maxLipschitzConst_apply]
  exact Finset.le_sup' L_vec (Finset.mem_univ j)

/-- Nonnegativity of `maxLipschitzConst L_vec` when all `L_vec j` are nonnegative. -/
theorem maxLipschitzConst_nonneg {m : ℕ} [NeZero m] {L_vec : Fin m → ℝ}
    (hL : ∀ j : Fin m, 0 ≤ L_vec j) :
    0 ≤ maxLipschitzConst L_vec :=
  (hL ⟨0, NeZero.pos m⟩).trans (le_maxLipschitzConst L_vec ⟨0, NeZero.pos m⟩)

/-- Standing lower-boundedness assumption on `F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ`: each
component `F · j` is bounded below on `ℝ^n` by `F_star j`. -/
def HasLowerBound {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (F_star : Fin m → ℝ) : Prop :=
  ∀ (j : Fin m) (y : EuclideanSpace ℝ (Fin n)), F_star j ≤ F y j

/-- Definitional unfolding of `HasLowerBound`. -/
theorem hasLowerBound_def {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (F_star : Fin m → ℝ) :
    HasLowerBound F F_star = ∀ (j : Fin m) (y : EuclideanSpace ℝ (Fin n)), F_star j ≤ F y j := by
  rfl

/-- Logical characterization of `HasLowerBound`. -/
@[simp, grind =]
theorem hasLowerBound_iff {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {F_star : Fin m → ℝ} :
    HasLowerBound F F_star ↔ ∀ (j : Fin m) (y : EuclideanSpace ℝ (Fin n)), F_star j ≤ F y j := by
  rfl

end EuclideanHessianAndAssumptions

/-! ### 2. Pareto Criticality, Descent Directions, Scaling Invariance, and Approximate Solutions -/

section ParetoCriticalityAndApprox

/-- Directional-maximum characterization of Pareto criticality: for finitely many objectives
`[NeZero m]`, `Multiobjective.IsParetoCritical F x` holds if and only if
`max_j ⟪gradient (fun z ↦ F z j) x, y - x⟫_ℝ ≥ 0` for every `y`. -/
theorem isParetoCritical_iff_max_inner_nonneg {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Multiobjective.IsParetoCritical F x ↔
      ∀ y : EuclideanSpace ℝ (Fin n),
        0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦
          ⟪gradient (fun z ↦ F z j) x, y - x⟫_ℝ := by
  constructor
  · intro hcrit y
    rw [Multiobjective.isParetoCritical_iff_gradient] at hcrit
    obtain ⟨lam, hnn, hsum, hgrad0⟩ := hcrit
    have hzero : ∑ j : Fin m, lam j * ⟪gradient (fun z ↦ F z j) x, y - x⟫_ℝ = 0 := by
      have h0 : ⟪∑ j : Fin m, lam j • gradient (fun z ↦ F z j) x, y - x⟫_ℝ = 0 := by
        rw [hgrad0, inner_zero_left]
      simpa only [sum_inner, inner_smul_left, starRingEnd_apply, star_trivial] using h0
    have hle : ∑ j : Fin m, lam j * ⟪gradient (fun z ↦ F z j) x, y - x⟫_ℝ ≤
        Finset.univ.sup' Finset.univ_nonempty fun j ↦
          ⟪gradient (fun z ↦ F z j) x, y - x⟫_ℝ := by
      calc
        ∑ j : Fin m, lam j * ⟪gradient (fun z ↦ F z j) x, y - x⟫_ℝ
            ≤ ∑ j : Fin m, lam j *
                (Finset.univ.sup' Finset.univ_nonempty fun k ↦
                  ⟪gradient (fun z ↦ F z k) x, y - x⟫_ℝ) :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left
                  (Finset.le_sup' (fun k ↦ ⟪gradient (fun z ↦ F z k) x, y - x⟫_ℝ)
                    (Finset.mem_univ j))
                  (hnn j)
        _ = (∑ j : Fin m, lam j) *
              (Finset.univ.sup' Finset.univ_nonempty fun k ↦
                ⟪gradient (fun z ↦ F z k) x, y - x⟫_ℝ) := (Finset.sum_mul _ _ _).symm
        _ = Finset.univ.sup' Finset.univ_nonempty fun k ↦
              ⟪gradient (fun z ↦ F z k) x, y - x⟫_ℝ := by rw [hsum, one_mul]
    linarith
  · intro hmax
    let : Nonempty (Fin m) := ⟨⟨0, NeZero.pos m⟩⟩
    rw [Multiobjective.isParetoCritical_iff_mem_convexHull_gradient,
      ← Multiobjective.steepestDescentDir_eq_zero_iff]
    have hspec := hmax (x + Multiobjective.steepestDescentDir (fun j ↦ gradient (fun z ↦ F z j) x))
    rw [add_sub_cancel_left, Multiobjective.sup'_inner_steepestDescentDir] at hspec
    have hnorm0 :
        ‖Multiobjective.steepestDescentDir (fun j ↦ gradient (fun z ↦ F z j) x)‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

/-- Necessity of the directional-maximum Pareto criticality condition for unconstrained local weak
Pareto efficiency when each component is Fréchet differentiable at `x`. -/
theorem max_inner_nonneg_of_isLocallyWeaklyEfficient {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hloc : Multiobjective.IsLocallyWeaklyEfficient Set.univ F x)
    (hdiff : ∀ j : Fin m, DifferentiableAt ℝ (fun z ↦ F z j) x)
    (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪gradient (fun z ↦ F z j) x, y - x⟫_ℝ :=
  (isParetoCritical_iff_max_inner_nonneg F x).mp (hloc.isParetoCritical hdiff) y

/-- Necessity of the directional-maximum Pareto criticality condition for unconstrained local
Pareto efficiency when each component is Fréchet differentiable at `x`. -/
theorem max_inner_nonneg_of_isLocallyEfficient {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hloc : Multiobjective.IsLocallyEfficient Set.univ F x)
    (hdiff : ∀ j : Fin m, DifferentiableAt ℝ (fun z ↦ F z j) x)
    (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪gradient (fun z ↦ F z j) x, y - x⟫_ℝ :=
  max_inner_nonneg_of_isLocallyWeaklyEfficient hloc.isLocallyWeaklyEfficient hdiff y

/-- Existence of a strong-dominance descent direction at any differentiable non-critical point: if
`¬ Multiobjective.IsParetoCritical F x`, there exist `y` and `ε > 0` such that
`F (x + t • (y - x)) j < F x j` for all `j` and all `t ∈ (0, ε]`. -/
theorem exists_descent_direction_of_not_isParetoCritical {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hdiff : ∀ j : Fin m, DifferentiableAt ℝ (fun z ↦ F z j) x)
    (hnot : ¬ Multiobjective.IsParetoCritical F x) :
    ∃ y : EuclideanSpace ℝ (Fin n), ∃ ε > 0, ∀ t ∈ Set.Ioc (0 : ℝ) ε,
      Multiobjective.StronglyDominates (F (x + t • (y - x))) (F x) := by
  have hnot_max := mt (isParetoCritical_iff_max_inner_nonneg F x).mpr hnot
  push Not at hnot_max
  obtain ⟨y, hy⟩ := hnot_max
  have hneg : ∀ j : Fin m, ⟪gradient (fun z ↦ F z j) x, y - x⟫_ℝ < 0 := fun j ↦
    (Finset.le_sup' (fun k : Fin m ↦ ⟪gradient (fun z ↦ F z k) x, y - x⟫_ℝ)
      (Finset.mem_univ j)).trans_lt hy
  have hev_j : ∀ j : Fin m, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), F (x + t • (y - x)) j < F x j := by
    intro j
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (y - x)).const_add x
    have hf0 : HasFDerivAt (fun z ↦ F z j)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (gradient (fun z ↦ F z j) x)) (x + (0 : ℝ) • (y - x)) := by
      simpa only [zero_smul, add_zero] using (hdiff j).hasGradientAt.hasFDerivAt
    have hderiv : HasDerivAt (fun t : ℝ ↦ F (x + t • (y - x)) j)
        ⟪gradient (fun z ↦ F z j) x, y - x⟫_ℝ 0 := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hf0.comp_hasDerivAt 0 hpath
    have hslope := hderiv.tendsto_slope_zero_right
    have hmem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        t⁻¹ • (F (x + t • (y - x)) j - F (x + (0 : ℝ) • (y - x)) j) < 0 := by
      simpa only [zero_add] using hslope.eventually (gt_mem_nhds (hneg j))
    filter_upwards [hmem, self_mem_nhdsWithin] with t ht ht_pos
    simp only [Set.mem_Ioi] at ht_pos
    simp only [zero_smul, add_zero, smul_eq_mul] at ht
    have hmul := mul_lt_mul_of_pos_left ht ht_pos
    rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul, mul_zero] at hmul
    linarith
  have hev_all : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      Multiobjective.StronglyDominates (F (x + t • (y - x))) (F x) :=
    Filter.eventually_all.mpr hev_j
  obtain ⟨η, hη_pos, hIoo⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev_all
  refine ⟨y, η / 2, half_pos hη_pos, fun t ht ↦ hIoo ⟨ht.1, ht.2.trans_lt (half_lt_self hη_pos)⟩⟩

/-- Invariance of Pareto criticality under positive per-objective scaling `y ↦ (j ↦ γ j * F y j)`
when `0 < γ j` for every `j`. -/
theorem isParetoCritical_scale_iff {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {γ : Fin m → ℝ} (hγ : ∀ j : Fin m, 0 < γ j)
    {x : EuclideanSpace ℝ (Fin n)} (hdiff : ∀ j : Fin m, DifferentiableAt ℝ (fun y ↦ F y j) x) :
    Multiobjective.IsParetoCritical (fun y j ↦ γ j * F y j) x ↔
      Multiobjective.IsParetoCritical F x := by
  have hscale :
      (fun j : Fin m ↦ gradient (fun y ↦ γ j * F y j) x) =
        fun j : Fin m ↦ γ j • gradient (fun y ↦ F y j) x := by
    funext j
    have hg : HasGradientAt (fun y ↦ γ j * F y j) (γ j • gradient (fun y ↦ F y j) x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_gradient]
      exact (hdiff j).hasFDerivAt.const_mul (γ j)
    exact hg.gradient
  rw [Multiobjective.isParetoCritical_iff_mem_convexHull_gradient,
    Multiobjective.isParetoCritical_iff_mem_convexHull_gradient, hscale]
  exact Multiobjective.zero_mem_convexHull_smul_iff hγ

/-- Invariance of Pareto criticality under the positive objective normalization
`γ j = (max 1 ‖(gradient (fun z ↦ F z j) x₀).ofLp‖)⁻¹`. -/
theorem isParetoCritical_inv_max_one_infNorm_iff {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hdiff : ∀ j : Fin m, DifferentiableAt ℝ (fun y ↦ F y j) x) :
    Multiobjective.IsParetoCritical
        (fun y j ↦ (max (1 : ℝ) ‖(gradient (fun z ↦ F z j) x₀).ofLp‖)⁻¹ * F y j) x ↔
      Multiobjective.IsParetoCritical F x :=
  isParetoCritical_scale_iff
    (fun _ ↦ inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) hdiff

/-- Predicate that `x` is an `ε`-approximate Pareto critical point of `F`: there exist probability
simplex weights `lam : Fin m → ℝ` (`0 ≤ lam j`, `∑ j, lam j = 1`) such that
`‖∑ j, lam j • gradient (fun y ↦ F y j) x‖ ≤ ε`. -/
def IsApproxParetoCritical {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ lam : Fin m → ℝ, (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1 ∧
    ‖∑ j, lam j • gradient (fun y ↦ F y j) x‖ ≤ ε

/-- Definitional unfolding of `IsApproxParetoCritical`. -/
theorem isApproxParetoCritical_def {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsApproxParetoCritical F ε x =
      (∃ lam : Fin m → ℝ, (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1 ∧
        ‖∑ j, lam j • gradient (fun y ↦ F y j) x‖ ≤ ε) := by
  rfl

/-- Logical characterization of `IsApproxParetoCritical`. -/
@[simp, grind =]
theorem isApproxParetoCritical_iff {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    IsApproxParetoCritical F ε x ↔
      ∃ lam : Fin m → ℝ, (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1 ∧
        ‖∑ j, lam j • gradient (fun y ↦ F y j) x‖ ≤ ε := by
  rfl

/-- Monotonicity of `IsApproxParetoCritical` in the tolerance `ε`. -/
theorem IsApproxParetoCritical.mono {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {ε₁ ε₂ : ℝ} {x : EuclideanSpace ℝ (Fin n)} (h : IsApproxParetoCritical F ε₁ x)
    (hle : ε₁ ≤ ε₂) : IsApproxParetoCritical F ε₂ x := by
  obtain ⟨lam, hnn, hsum, hnorm⟩ := isApproxParetoCritical_iff.mp h
  exact isApproxParetoCritical_iff.mpr ⟨lam, hnn, hsum, hnorm.trans hle⟩

/-- At tolerance `ε = 0`, `IsApproxParetoCritical F 0 x` is equivalent to exact
`Multiobjective.IsParetoCritical F x`. -/
theorem isApproxParetoCritical_zero_iff {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsApproxParetoCritical F 0 x ↔ Multiobjective.IsParetoCritical F x := by
  rw [isApproxParetoCritical_iff, Multiobjective.isParetoCritical_iff_gradient]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [norm_le_zero_iff]

end ParetoCriticalityAndApprox

end Papers.arxiv_2506_08181
