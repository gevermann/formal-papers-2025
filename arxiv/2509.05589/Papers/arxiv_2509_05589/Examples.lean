module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Watanjeet Singh, Sumit Chandok,
   "Convergence analysis for pseudo-monotone variational inequality problem involving
   projections onto a moving ball", arXiv:2509.05589v1, https://arxiv.org/abs/2509.05589v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2509_05589.Convergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Analytical Ellipsoid Constraints, Polynomial Counterexamples, and Arctan-Tridiagonal Convergence

This module formalizes Section 4 of Watanjeet Singh and Sumit Chandok, *"Convergence analysis for
pseudo-monotone variational inequality problem involving projections onto a moving ball"*,
`arXiv:2509.05589v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_05589.ellipsoidFun`,
  `Papers.arxiv_2509_05589.ellipsoidSet`,
  `Papers.arxiv_2509_05589.feasibleSet_ellipsoidFun_eq`,
  `Papers.arxiv_2509_05589.gradient_ellipsoidFun`,
  `Papers.arxiv_2509_05589.contDiff_ellipsoidFun`,
  `Papers.arxiv_2509_05589.convexOn_ellipsoidFun`,
  `Papers.arxiv_2509_05589.isLipschitzContinuousWith_gradient_ellipsoidFun`,
  `Papers.arxiv_2509_05589.isLipschitzContinuousWith_opNorm_gradient_ellipsoidFun`,
  `Papers.arxiv_2509_05589.ellipsoidFun_center_neg`,
  `Papers.arxiv_2509_05589.matrixOp`,
  `Papers.arxiv_2509_05589.mem_ellipsoidSet_matrixOp_iff`: the symmetric positive semidefinite
  ellipsoid quadratic `f(x) = (1 / 2) * (⟪x - t, T (x - t)⟫_ℝ - u ^ 2)`, its exact gradient
  `T (x - t)`, smoothness, global convexity, exact `‖T‖`-Lipschitz gradient bound, Slater
  condition at `x = t`, and `Matrix.PosSemidef` bridges.
- `Papers.arxiv_2509_05589.example1Op`,
  `Papers.arxiv_2509_05589.exists_isLipschitzContinuousOnWith_example1Op_of_isBounded`,
  `Papers.arxiv_2509_05589.not_isLipschitzContinuousWith_example1Op`,
  `Papers.arxiv_2509_05589.not_isPseudoMonotoneOperator_example1Op`,
  `Papers.arxiv_2509_05589.not_isPseudoMonotoneOperatorOn_ellipsoid_example1Op`: the
  four-dimensional quadratic operator of Example 4.1, its Lipschitz continuity on any bounded
  domain, and counterexamples refuting global Lipschitz continuity and pseudo-monotonicity on
  `ℝ⁴`, `ℝ⁴_+`, and centered Euclidean balls.
- `Papers.arxiv_2509_05589.example2Matrix`, `Papers.arxiv_2509_05589.tridiagM`,
  `Papers.arxiv_2509_05589.matrixOp_example2Matrix_eq_tridiagM`,
  `Papers.arxiv_2509_05589.arctanVec`, `Papers.arxiv_2509_05589.example2Op`,
  `Papers.arxiv_2509_05589.isStronglyMonotoneOperatorOn_example2Op`,
  `Papers.arxiv_2509_05589.isPseudoMonotoneOperatorOn_example2Op`,
  `Papers.arxiv_2509_05589.isLipschitzContinuousOnWith_example2Op`,
  `Papers.arxiv_2509_05589.existsUnique_viSolSet_example2Op`,
  `Papers.arxiv_2509_05589.exists_mem_viSolSet_and_tendsto_algoX_example2Op`,
  `Papers.arxiv_2509_05589.exists_mem_viSolSet_and_tendsto_algoX_example2Op_matrix`,
  `Papers.arxiv_2509_05589.exists_mem_viSolSet_and_tendsto_algoX_example2Op_paper_params`,
  `Papers.arxiv_2509_05589.exists_mem_viSolSet_and_tendsto_algoX_example2Op_concrete`: the
  `n`-dimensional arctan-tridiagonal operator of Example 4.2, unconditional proofs of `3`-strong
  monotonicity, `8`-Lipschitz continuity, unique solvability, and end-to-end moving-ball
  convergence (including `Matrix.PosSemidef` with `L_f = ‖matrixOp T‖` and a hypothesis-free
  concrete `n = 1000` specialization).

## Source correspondence

- Ellipsoid feasible set and smooth convex representation (`watarxv1.tex`, lines 417–430, 460):
  `ellipsoidFun`, `ellipsoidSet`, `feasibleSet_ellipsoidFun_eq`, `gradient_ellipsoidFun`,
  `contDiff_ellipsoidFun`, `convexOn_ellipsoidFun`,
  `isLipschitzContinuousWith_gradient_ellipsoidFun`,
  `isLipschitzContinuousWith_opNorm_gradient_ellipsoidFun`, `ellipsoidFun_center_neg`,
  `center_mem_ellipsoidSet`, `matrixOp`, `matrixOp_symm`, `matrixOp_psd`,
  `mem_ellipsoidSet_matrixOp_iff`, `opNorm_matrixOp_pos_of_ne_zero`.
- Example 4.1 (`\label{example1}`, lines 407–440): `example1Op`,
  `exists_isLipschitzContinuousOnWith_example1Op_of_isBounded`,
  `not_isLipschitzContinuousWith_example1Op`, `not_isPseudoMonotoneOperator_example1Op`,
  `not_isPseudoMonotoneOperatorOn_ellipsoid_example1Op`.
- Example 4.2 (`\label{example2}`, lines 443–475): `example2Matrix`, `tridiagM`,
  `matrixOp_example2Matrix_eq_tridiagM`, `arctanVec`, `negOnesVec`, `example2Op`,
  `isStronglyMonotoneOperatorOn_example2Op`, `isPseudoMonotoneOperatorOn_example2Op`,
  `isLipschitzContinuousOnWith_example2Op`, `isLipschitzContinuousWith_example2Op`,
  `existsUnique_viSolSet_example2Op`, `exists_mem_viSolSet_and_tendsto_algoX_example2Op`,
  `exists_mem_viSolSet_and_tendsto_algoX_example2Op_matrix`,
  `exists_mem_viSolSet_and_tendsto_algoX_example2Op_paper_params`,
  `exists_mem_viSolSet_and_tendsto_algoX_example2Op_concrete`.

## Formalization Notes

In Example 4.1 (`\label{example1}`, `arXiv:2509.05589v1`, lines 408–421), `example1Op` is
Lipschitz continuous on any bounded subset `C ⊆ ℝ⁴`
(`exists_isLipschitzContinuousOnWith_example1Op_of_isBounded`), rather than globally on `ℝ⁴`
(`not_isLipschitzContinuousWith_example1Op`). Moreover, it is not pseudo-monotone on `ℝ⁴` or
`ℝ⁴_+` (`not_isPseudoMonotoneOperator_example1Op`), nor on any centered Euclidean ball
`{x | ‖x‖ ^ 2 ≤ u ^ 2}` of radius `u > 0`
(`not_isPseudoMonotoneOperatorOn_ellipsoid_example1Op`), e.g. at `x = 0` and
`y = (0, 0, u / 4, -3 u / 4)`.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2509_05589

/-! ### Symmetric PSD Ellipsoid Constraint Representation -/

section EllipsoidConstraint

variable {n : ℕ}

/-- Smooth convex representation `f(x) = (1 / 2) * (⟪x - t, T (x - t)⟫_ℝ - u ^ 2)` of the
ellipsoid `{x | ⟪x - t, T (x - t)⟫_ℝ ≤ u ^ 2}` associated with a linear operator
`T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)`, center `t`, and radius `u`. -/
noncomputable def ellipsoidFun (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) (u : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * (inner ℝ (x - t) (T (x - t)) - u ^ 2)

/-- Definitional formula for `ellipsoidFun`. -/
theorem ellipsoidFun_def (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    ellipsoidFun T t u = fun x ↦ (1 / 2 : ℝ) * (inner ℝ (x - t) (T (x - t)) - u ^ 2) := rfl

/-- Pointwise evaluation formula for `ellipsoidFun`. -/
@[simp, grind =]
theorem ellipsoidFun_apply (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) (u : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ellipsoidFun T t u x = (1 / 2 : ℝ) * (inner ℝ (x - t) (T (x - t)) - u ^ 2) := rfl

/-- Ellipsoid sublevel set `{x | ⟪x - t, T (x - t)⟫_ℝ ≤ u ^ 2}` centered at `t`. -/
def ellipsoidSet (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) (u : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | inner ℝ (x - t) (T (x - t)) ≤ u ^ 2}

/-- Definitional formula for `ellipsoidSet`. -/
theorem ellipsoidSet_def (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    ellipsoidSet T t u = {x | inner ℝ (x - t) (T (x - t)) ≤ u ^ 2} := rfl

/-- Pointwise membership characterization of `ellipsoidSet`. -/
@[simp, grind =]
theorem mem_ellipsoidSet_iff {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {t : EuclideanSpace ℝ (Fin n)} {u : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ellipsoidSet T t u ↔ inner ℝ (x - t) (T (x - t)) ≤ u ^ 2 := Iff.rfl

/-- Identification `feasibleSet (ellipsoidFun T t u) = ellipsoidSet T t u`. -/
theorem feasibleSet_ellipsoidFun_eq
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    feasibleSet (ellipsoidFun T t u) = ellipsoidSet T t u := by
  ext x; simp only [mem_feasibleSet_iff, mem_ellipsoidSet_iff, ellipsoidFun_apply]
  constructor <;> intro h <;> linarith

/-- Exact Fréchet derivative of `ellipsoidFun T t u` when `T` is symmetric. -/
theorem hasFDerivAt_ellipsoidFun
    {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hT_sym : ∀ v w, inner ℝ v (T w) = inner ℝ (T v) w)
    (t : EuclideanSpace ℝ (Fin n)) (u : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (ellipsoidFun T t u) (innerSL ℝ (T (x - t))) x := by
  have hshift : HasFDerivAt (fun z ↦ z - t) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).sub_const t
  have hTshift : HasFDerivAt (fun z ↦ T (z - t)) T x := T.hasFDerivAt.comp x hshift
  have hquad := HasFDerivAt.inner ℝ hshift hTshift
  have hlin := ((hquad.sub_const (u ^ 2)).const_mul (1 / 2 : ℝ))
  refine (show HasFDerivAt (ellipsoidFun T t u) _ x from hlin).congr_fderiv ?_
  ext w
  simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    smul_eq_mul]
  rw [hT_sym (x - t) w, real_inner_comm (T (x - t)) w]
  ring

/-- Exact gradient formula `gradient (ellipsoidFun T t u) x = T (x - t)` for symmetric `T`. -/
theorem gradient_ellipsoidFun {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hT_sym : ∀ v w, inner ℝ v (T w) = inner ℝ (T v) w)
    (t : EuclideanSpace ℝ (Fin n)) (u : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (ellipsoidFun T t u) x = T (x - t) :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_ellipsoidFun hT_sym t u x)).gradient

/-- Smoothness `ContDiff ℝ 1 (ellipsoidFun T t u)` for every bounded linear operator `T`. -/
theorem contDiff_ellipsoidFun (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) (u : ℝ) : ContDiff ℝ 1 (ellipsoidFun T t u) := by
  have hshift : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ x - t) :=
    contDiff_id.sub contDiff_const
  exact contDiff_const.mul ((ContDiff.inner ℝ hshift (T.contDiff.comp hshift)).sub contDiff_const)

/-- Global convexity of `ellipsoidFun T t u` whenever `T` is symmetric positive semidefinite. -/
theorem convexOn_ellipsoidFun {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hT_sym : ∀ v w, inner ℝ v (T w) = inner ℝ (T v) w)
    (hT_psd : ∀ v, 0 ≤ inner ℝ v (T v))
    (t : EuclideanSpace ℝ (Fin n)) (u : ℝ) : ConvexOn ℝ Set.univ (ellipsoidFun T t u) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set u₀ := x - t; set v₀ := y - t
  have hcomb : (a • x + b • y) - t = a • u₀ + b • v₀ := by
    rw [show t = (a + b) • t by rw [hab, one_smul], add_smul]
    change (a • x + b • y) - (a • t + b • t) = a • (x - t) + b • (y - t)
    rw [smul_sub, smul_sub]; abel
  have hT_comb : T (a • u₀ + b • v₀) = a • T u₀ + b • T v₀ := by rw [map_add, map_smul, map_smul]
  have hsym : inner ℝ u₀ (T v₀) = inner ℝ v₀ (T u₀) := by
    rw [hT_sym u₀ v₀, real_inner_comm]
  have hdiff_id : inner ℝ (u₀ - v₀) (T (u₀ - v₀)) =
      inner ℝ u₀ (T u₀) - 2 * inner ℝ u₀ (T v₀) + inner ℝ v₀ (T v₀) := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym]; ring
  have hcomb_id : inner ℝ (a • u₀ + b • v₀) (T (a • u₀ + b • v₀)) =
      a ^ 2 * inner ℝ u₀ (T u₀) + 2 * a * b * inner ℝ u₀ (T v₀) +
        b ^ 2 * inner ℝ v₀ (T v₀) := by
    rw [hT_comb, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, hsym]; ring
  have hnonneg : 0 ≤ a * b * inner ℝ (u₀ - v₀) (T (u₀ - v₀)) :=
    mul_nonneg (mul_nonneg ha hb) (hT_psd (u₀ - v₀))
  have ha2 : a ^ 2 = a - a * b := by
    calc a ^ 2 = a * a := sq a
      _ = a * (1 - b) := by rw [show a = 1 - b by linarith]
      _ = a - a * b := by ring
  have hb2 : b ^ 2 = b - a * b := by
    calc b ^ 2 = b * b := sq b
      _ = b * (1 - a) := by rw [show b = 1 - a by linarith]
      _ = b - a * b := by ring
  have hexp_ab : a * inner ℝ u₀ (T u₀) + b * inner ℝ v₀ (T v₀) -
      inner ℝ (a • u₀ + b • v₀) (T (a • u₀ + b • v₀)) =
      a * b * inner ℝ (u₀ - v₀) (T (u₀ - v₀)) := by
    rw [hcomb_id, hdiff_id, ha2, hb2]; ring
  have hmain : inner ℝ (a • u₀ + b • v₀) (T (a • u₀ + b • v₀)) ≤
      a * inner ℝ u₀ (T u₀) + b * inner ℝ v₀ (T v₀) := by linarith
  have hel1 : ellipsoidFun T t u x = (1 / 2 : ℝ) * (inner ℝ u₀ (T u₀) - u ^ 2) := rfl
  have hel2 : ellipsoidFun T t u y = (1 / 2 : ℝ) * (inner ℝ v₀ (T v₀) - u ^ 2) := rfl
  have hel3 : ellipsoidFun T t u (a • x + b • y) =
      (1 / 2 : ℝ) * (inner ℝ (a • u₀ + b • v₀) (T (a • u₀ + b • v₀)) - u ^ 2) := by
    simp only [ellipsoidFun_apply, hcomb]
  rw [hel1, hel2, hel3, smul_eq_mul, smul_eq_mul]
  nlinarith

/-- Gradient Lipschitz bound for `ellipsoidFun T t u`: for any `Lf > 0` with `‖T‖ ≤ Lf`,
`IsLipschitzContinuousWith Lf (gradient (ellipsoidFun T t u))`. -/
theorem isLipschitzContinuousWith_gradient_ellipsoidFun
    {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hT_sym : ∀ v w, inner ℝ v (T w) = inner ℝ (T v) w)
    (t : EuclideanSpace ℝ (Fin n)) (u : ℝ) {Lf : ℝ} (hLf_pos : 0 < Lf) (hTLf : ‖T‖ ≤ Lf) :
    IsLipschitzContinuousWith Lf (gradient (ellipsoidFun T t u)) :=
  ⟨hLf_pos, fun x y ↦ by
    rw [gradient_ellipsoidFun hT_sym, gradient_ellipsoidFun hT_sym, ← map_sub,
      show (x - t) - (y - t) = x - y by abel]
    exact (T.le_opNorm (x - y)).trans (mul_le_mul_of_nonneg_right hTLf (norm_nonneg _))⟩

/-- Exact `‖T‖`-Lipschitz continuity of `gradient (ellipsoidFun T t u)` for any nonzero symmetric
bounded linear operator `T ≠ 0`. -/
theorem isLipschitzContinuousWith_opNorm_gradient_ellipsoidFun
    {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hT_sym : ∀ v w, inner ℝ v (T w) = inner ℝ (T v) w) (hT_ne : T ≠ 0)
    (t : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    IsLipschitzContinuousWith ‖T‖ (gradient (ellipsoidFun T t u)) :=
  isLipschitzContinuousWith_gradient_ellipsoidFun hT_sym t u (norm_pos_iff.mpr hT_ne) le_rfl

/-- Slater condition at the ellipsoid center `t`: `ellipsoidFun T t u t < 0` whenever `0 < u`. -/
theorem ellipsoidFun_center_neg (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) {u : ℝ} (hu : 0 < u) :
    ellipsoidFun T t u t < 0 := by
  simp only [ellipsoidFun_apply, sub_self, map_zero, inner_zero_left, zero_sub]
  nlinarith [sq_pos_of_pos hu]

/-- Membership of the center `t` in `ellipsoidSet T t u`. -/
theorem center_mem_ellipsoidSet (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) (u : ℝ) : t ∈ ellipsoidSet T t u := by
  simp only [mem_ellipsoidSet_iff, sub_self, map_zero, inner_zero_left, sq_nonneg]

/-- Continuous linear operator on `EuclideanSpace ℝ (Fin n)` induced by a matrix `M`. -/
noncomputable def matrixOp (M : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (M.mulVec v.ofLp)
      map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c v ↦ by ext i; simp [Matrix.mulVec_smul] }

/-- Coordinatewise evaluation of `matrixOp`. -/
@[simp, grind =]
theorem matrixOp_apply (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    matrixOp M v = WithLp.toLp 2 (M.mulVec v.ofLp) := rfl

/-- The identity matrix induces `ContinuousLinearMap.id` via `matrixOp`. -/
@[simp, grind =]
theorem matrixOp_one :
    matrixOp (1 : Matrix (Fin n) (Fin n) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext v i; simp [matrixOp_apply]

/-- Symmetry of `matrixOp M` when `M` is Hermitian (`Mᴴ = M`, i.e. symmetric over `ℝ`). -/
theorem matrixOp_symm {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (v w : EuclideanSpace ℝ (Fin n)) :
    inner ℝ v (matrixOp M w) = inner ℝ (matrixOp M v) w := by
  have hMt : Matrix.transpose M = M := by simpa [Matrix.IsHermitian] using hM
  simp only [matrixOp_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMt,
    dotProduct_comm]

/-- Positive semidefiniteness of `matrixOp M` when `M` is `Matrix.PosSemidef`. -/
theorem matrixOp_psd {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ inner ℝ v (matrixOp M v) := by
  simpa [matrixOp_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
    hM.dotProduct_mulVec_nonneg v.ofLp

/-- Direct matrix quadratic-form characterization `(x - t)' M (x - t) ≤ u ^ 2` of
`ellipsoidSet (matrixOp M) t u`. -/
theorem mem_ellipsoidSet_matrixOp_iff {M : Matrix (Fin n) (Fin n) ℝ}
    {t : EuclideanSpace ℝ (Fin n)} {u : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ellipsoidSet (matrixOp M) t u ↔
      dotProduct (x.ofLp - t.ofLp) (M.mulVec (x.ofLp - t.ofLp)) ≤ u ^ 2 := by
  simp [mem_ellipsoidSet_iff, matrixOp_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]

/-- Strict positivity of the operator norm `‖matrixOp M‖` for any nonzero matrix `M ≠ 0`. -/
theorem opNorm_matrixOp_pos_of_ne_zero {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ≠ 0) :
    0 < ‖matrixOp M‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ hM ?_
  ext i j
  have hv := congrArg (fun f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
    (f (WithLp.toLp 2 (Pi.single j (1 : ℝ)))) i) h0
  simpa [matrixOp_apply, Matrix.mulVec, dotProduct] using hv

end EllipsoidConstraint

/-! ### Four-Dimensional Quadratic Operator and Counterexamples -/

section Example1

/-- Four-dimensional quadratic-affine operator `example1Op : ℝ⁴ → ℝ⁴`. -/
def example1Op (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    3 * x 0 ^ 2 + 2 * x 0 * x 1 + 2 * x 1 ^ 2 + x 2 + 3 * x 3 - 6,
    2 * x 0 ^ 2 + x 0 + x 1 ^ 2 + 10 * x 2 + 2 * x 3 - 2,
    3 * x 0 ^ 2 + x 0 * x 1 + 2 * x 1 ^ 2 + 2 * x 2 + 9 * x 3 - 9,
    x 0 ^ 2 + 3 * x 1 ^ 2 + 2 * x 2 + 3 * x 3 - 3
  ]

/-- Definitional formula for `example1Op`. -/
theorem example1Op_def (x : EuclideanSpace ℝ (Fin 4)) :
    example1Op x = WithLp.toLp 2 ![
      3 * x 0 ^ 2 + 2 * x 0 * x 1 + 2 * x 1 ^ 2 + x 2 + 3 * x 3 - 6,
      2 * x 0 ^ 2 + x 0 + x 1 ^ 2 + 10 * x 2 + 2 * x 3 - 2,
      3 * x 0 ^ 2 + x 0 * x 1 + 2 * x 1 ^ 2 + 2 * x 2 + 9 * x 3 - 9,
      x 0 ^ 2 + 3 * x 1 ^ 2 + 2 * x 2 + 3 * x 3 - 3
    ] := rfl

private theorem norm_sq_fin4 (v : EuclideanSpace ℝ (Fin 4)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_four]
  simp [Real.norm_eq_abs, sq_abs]

private theorem inner_fin4 (u v : EuclideanSpace ℝ (Fin 4)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  simp [mul_comm]

private theorem abs_add5_le (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  linarith [abs_add_le (a + b + c + d) e, abs_add_le (a + b + c) d, abs_add_le (a + b) c,
    abs_add_le a b]

/-- Lipschitz continuity of `example1Op` on any bounded subset `C ⊆ EuclideanSpace ℝ (Fin 4)`
(in particular on any compact ellipsoid). -/
theorem exists_isLipschitzContinuousOnWith_example1Op_of_isBounded
    {C : Set (EuclideanSpace ℝ (Fin 4))} (hC : Bornology.IsBounded C) :
    ∃ L : ℝ, IsLipschitzContinuousOnWith L C example1Op := by
  obtain ⟨r, hr⟩ := hC.subset_closedBall 0
  set R : ℝ := max r 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  refine ⟨28 * R + 26, by positivity, fun x hx y hy ↦ ?_⟩
  have hsub : C ⊆ Metric.closedBall 0 R :=
    hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 1))
  have hcoord : ∀ (z : EuclideanSpace ℝ (Fin 4)) (i : Fin 4),
      z ∈ Metric.closedBall 0 R → |z i| ≤ R := fun z i hz ↦ by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le z i).trans (mem_closedBall_zero_iff.mp hz)
  have hd : ∀ i : Fin 4, |x i - y i| ≤ ‖x - y‖ := fun i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
  have hx0 := hcoord x 0 (hsub hx); have hy0 := hcoord y 0 (hsub hy)
  have hx1 := hcoord x 1 (hsub hx); have hy1 := hcoord y 1 (hsub hy)
  have hd0 := hd 0; have hd1 := hd 1; have hd2 := hd 2; have hd3 := hd 3
  have hq00 : |x 0 ^ 2 - y 0 ^ 2| ≤ 2 * R * ‖x - y‖ := by
    rw [show x 0 ^ 2 - y 0 ^ 2 = (x 0 + y 0) * (x 0 - y 0) by ring, abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) hd0 (abs_nonneg _) (by positivity)
  have hq11 : |x 1 ^ 2 - y 1 ^ 2| ≤ 2 * R * ‖x - y‖ := by
    rw [show x 1 ^ 2 - y 1 ^ 2 = (x 1 + y 1) * (x 1 - y 1) by ring, abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) hd1 (abs_nonneg _) (by positivity)
  have hq01 : |x 0 * x 1 - y 0 * y 1| ≤ 2 * R * ‖x - y‖ := by
    rw [show x 0 * x 1 - y 0 * y 1 = x 0 * (x 1 - y 1) + y 1 * (x 0 - y 0) by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    linarith [mul_le_mul hx0 hd1 (abs_nonneg _) hR_pos.le,
      mul_le_mul hy1 hd0 (abs_nonneg _) hR_pos.le]
  set w := example1Op x - example1Op y; have hnn : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hw0 : |w 0| ≤ (14 * R + 13) * ‖x - y‖ := by
    have h := abs_add5_le (3 * (x 0 ^ 2 - y 0 ^ 2)) (2 * (x 0 * x 1 - y 0 * y 1))
      (2 * (x 1 ^ 2 - y 1 ^ 2)) (x 2 - y 2) (3 * (x 3 - y 3))
    rw [show w 0 = 3 * (x 0 ^ 2 - y 0 ^ 2) + 2 * (x 0 * x 1 - y 0 * y 1) +
      2 * (x 1 ^ 2 - y 1 ^ 2) + (x 2 - y 2) + 3 * (x 3 - y 3) by simp [w, example1Op]; ring]
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h; nlinarith
  have hw1 : |w 1| ≤ (14 * R + 13) * ‖x - y‖ := by
    have h := abs_add5_le (2 * (x 0 ^ 2 - y 0 ^ 2)) (x 0 - y 0) (x 1 ^ 2 - y 1 ^ 2)
      (10 * (x 2 - y 2)) (2 * (x 3 - y 3))
    rw [show w 1 = 2 * (x 0 ^ 2 - y 0 ^ 2) + (x 0 - y 0) + (x 1 ^ 2 - y 1 ^ 2) +
      10 * (x 2 - y 2) + 2 * (x 3 - y 3) by simp [w, example1Op]; ring]
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 10)] at h; nlinarith
  have hw2 : |w 2| ≤ (14 * R + 13) * ‖x - y‖ := by
    have h := abs_add5_le (3 * (x 0 ^ 2 - y 0 ^ 2)) (x 0 * x 1 - y 0 * y 1)
      (2 * (x 1 ^ 2 - y 1 ^ 2)) (2 * (x 2 - y 2)) (9 * (x 3 - y 3))
    rw [show w 2 = 3 * (x 0 ^ 2 - y 0 ^ 2) + (x 0 * x 1 - y 0 * y 1) +
      2 * (x 1 ^ 2 - y 1 ^ 2) + 2 * (x 2 - y 2) + 9 * (x 3 - y 3) by simp [w, example1Op]; ring]
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 9)] at h
    nlinarith
  have hw3 : |w 3| ≤ (14 * R + 13) * ‖x - y‖ := by
    have h := abs_add5_le (x 0 ^ 2 - y 0 ^ 2) (3 * (x 1 ^ 2 - y 1 ^ 2))
      (2 * (x 2 - y 2)) (3 * (x 3 - y 3)) 0
    rw [show w 3 = (x 0 ^ 2 - y 0 ^ 2) + 3 * (x 1 ^ 2 - y 1 ^ 2) +
      2 * (x 2 - y 2) + (3 * (x 3 - y 3)) + 0 by simp [w, example1Op]; ring]
    simp only [abs_mul, abs_zero, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h; nlinarith
  have hsq : ‖w‖ ^ 2 ≤ ((28 * R + 26) * ‖x - y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
      show ((28 * R + 26) * ‖x - y‖) ^ 2 = 4 * ((14 * R + 13) * ‖x - y‖) ^ 2 by ring]
    simp only [Real.norm_eq_abs, sq_abs]
    have s0 := mul_self_le_mul_self (abs_nonneg _) hw0
    have s1 := mul_self_le_mul_self (abs_nonneg _) hw1
    have s2 := mul_self_le_mul_self (abs_nonneg _) hw2
    have s3 := mul_self_le_mul_self (abs_nonneg _) hw3
    rw [← sq, ← sq, sq_abs] at s0 s1 s2 s3; linarith
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h

/-- Refutation of global Lipschitz continuity for `example1Op` on `ℝ⁴`. -/
theorem not_isLipschitzContinuousWith_example1Op (L : ℝ) :
    ¬ IsLipschitzContinuousWith L example1Op := by
  intro ⟨hL, hlip⟩
  let x : EuclideanSpace ℝ (Fin 4) := !₂[L + 1, 0, 0, 0]
  have hbound := hlip x 0
  have hnorm_x : ‖x - 0‖ = L + 1 := by
    rw [sub_zero, ← Real.sqrt_sq (norm_nonneg x), norm_sq_fin4]
    have hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = (L + 1) ^ 2 := by simp [x]
    rw [hx, Real.sqrt_sq (by linarith)]
  have hnorm_Ax_ge : 3 * (L + 1) ^ 2 ≤ ‖example1Op x - example1Op 0‖ := by
    have h1 := PiLp.norm_apply_le (example1Op x - example1Op 0) 0
    have hval : (example1Op x - example1Op 0) 0 = 3 * (L + 1) ^ 2 := by
      simp [example1Op, x]
    rw [hval, Real.norm_of_nonneg (by positivity)] at h1
    exact h1
  rw [hnorm_x] at hbound
  nlinarith

/-- Refutation of pseudo-monotonicity of `example1Op` on `ℝ⁴` (and on `ℝ⁴_+`), witnessed at
`x = (0, 0, 0, 1)` and `y = (0, 0, 1, 0)`. -/
theorem not_isPseudoMonotoneOperator_example1Op :
    ¬ IsPseudoMonotoneOperator example1Op := by
  intro hpm
  let x : EuclideanSpace ℝ (Fin 4) := !₂[0, 0, 0, 1]
  let y : EuclideanSpace ℝ (Fin 4) := !₂[0, 0, 1, 0]
  have h1 : 0 ≤ inner ℝ (example1Op x) (y - x) := by
    rw [inner_fin4]; simp [example1Op, x, y]
  have h2 := hpm x y h1
  rw [inner_fin4] at h2
  simp [example1Op, x, y] at h2
  linarith

/-- Refutation of pseudo-monotonicity of `example1Op` on every centered Euclidean ball
`ellipsoidSet (ContinuousLinearMap.id ℝ _) 0 u = {x | ‖x‖ ^ 2 ≤ u ^ 2}` of radius `u > 0`,
witnessed by `x = 0` and `y = (0, 0, u / 4, -3 u / 4)`. -/
theorem not_isPseudoMonotoneOperatorOn_ellipsoid_example1Op {u : ℝ} (hu : 0 < u) :
    ¬ GameTheory.IsPseudoMonotoneOperatorOn
      (ellipsoidSet (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) 0 u) example1Op := by
  intro hpm
  let x : EuclideanSpace ℝ (Fin 4) := 0
  let y : EuclideanSpace ℝ (Fin 4) := !₂[0, 0, u / 4, -(3 * u / 4)]
  have hx : x ∈ ellipsoidSet (ContinuousLinearMap.id ℝ _) 0 u := center_mem_ellipsoidSet _ 0 u
  have hy : y ∈ ellipsoidSet (ContinuousLinearMap.id ℝ _) 0 u := by
    rw [mem_ellipsoidSet_iff, sub_zero, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
      norm_sq_fin4]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [sq_nonneg u]
  have h1 : 0 ≤ inner ℝ (example1Op x) (y - x) := by
    rw [inner_fin4]; simp [example1Op, x, y]; linarith
  have h2 := hpm x hx y hy h1
  rw [inner_fin4] at h2
  simp only [example1Op, x, y, sub_zero, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h2
  nlinarith [sq_pos_of_pos hu]

end Example1

/-! ### Arctan-Tridiagonal Operator, Unconditional Verification, and End-to-End Convergence -/

section Example2

variable {n : ℕ}

/-- Linear shift-left helper `(shiftLeft v)_i = v_{i+1}` (zero at `i = n - 1`). -/
private def shiftLeftVec (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if h : i.1 + 1 < n then v ⟨i.1 + 1, h⟩ else 0

/-- Linear shift-right helper `(shiftRight v)_i = v_{i-1}` (zero at `i = 0`). -/
private def shiftRightVec (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0

/-- Sum reindexing lemma: `∑ i : Fin n, f (i + 1) = ∑ i : Fin n, f (i - 1)`. -/
private theorem sum_succ_eq_sum_pred (g : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, if h : i.1 + 1 < n then g i ⟨i.1 + 1, h⟩ else 0) =
      ∑ i : Fin n, if h : 0 < i.1 then g ⟨i.1 - 1, by omega⟩ i else 0 := by
  have hf1 : (∑ i : Fin n, if h : i.1 + 1 < n then g i ⟨i.1 + 1, h⟩ else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 + 1 < n),
        if h : i.1 + 1 < n then g i ⟨i.1 + 1, h⟩ else 0 := by
    symm; refine Finset.sum_filter_of_ne fun i _ hne ↦ by by_contra hnot; simp [hnot] at hne
  have hf2 : (∑ i : Fin n, if h : 0 < i.1 then g ⟨i.1 - 1, by omega⟩ i else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1),
        if h : 0 < i.1 then g ⟨i.1 - 1, by omega⟩ i else 0 := by
    symm; refine Finset.sum_filter_of_ne fun i _ hne ↦ by by_contra hnot; simp [hnot] at hne
  rw [hf1, hf2]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.1 + 1, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    (fun j hj ↦ ⟨⟨j.1 - 1, by
        have := (Finset.mem_filter.mp hj).2; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hjpos : 0 < j.1 := (Finset.mem_filter.mp hj).2
        change (j.1 - 1) + 1 < n; omega⟩,
      Fin.ext (by
        have hjpos : 0 < j.1 := (Finset.mem_filter.mp hj).2
        change j.1 - 1 + 1 = j.1; omega)⟩)
    (fun i hi ↦ by
      have hi1 : i.1 + 1 < n := (Finset.mem_filter.mp hi).2
      have hi2 : 0 < i.1 + 1 := Nat.succ_pos _
      rw [dite_eq_left_of_eq_true (eq_true hi1), dite_eq_left_of_eq_true (eq_true hi2)]
      simp only [Nat.add_sub_cancel])

private theorem norm_shiftLeftVec_le (v : EuclideanSpace ℝ (Fin n)) :
    ‖shiftLeftVec v‖ ≤ ‖v‖ := by
  have hsq : ‖shiftLeftVec v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have h1 : (∑ i : Fin n, ‖shiftLeftVec v i‖ ^ 2) =
        ∑ i : Fin n, if h : i.1 + 1 < n then ‖v ⟨i.1 + 1, h⟩‖ ^ 2 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : i.1 + 1 < n <;> simp [shiftLeftVec, hi]
    rw [h1, sum_succ_eq_sum_pred (fun _ j ↦ ‖v j‖ ^ 2)]
    exact Finset.sum_le_sum fun i _ ↦ by
      by_cases hi : 0 < i.1 <;> simp [hi, sq_nonneg]
  nlinarith [norm_nonneg (shiftLeftVec v), norm_nonneg v]

private theorem norm_shiftRightVec_le (v : EuclideanSpace ℝ (Fin n)) :
    ‖shiftRightVec v‖ ≤ ‖v‖ := by
  have hsq : ‖shiftRightVec v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have h1 : (∑ i : Fin n, ‖shiftRightVec v i‖ ^ 2) =
        ∑ i : Fin n, if h : 0 < i.1 then ‖v ⟨i.1 - 1, by omega⟩‖ ^ 2 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : 0 < i.1 <;> simp [shiftRightVec, hi]
    rw [h1, ← sum_succ_eq_sum_pred (fun j _ ↦ ‖v j‖ ^ 2)]
    exact Finset.sum_le_sum fun i _ ↦ by
      by_cases hi : i.1 + 1 < n <;> simp [hi, sq_nonneg]
  nlinarith [norm_nonneg (shiftRightVec v), norm_nonneg v]

/-- The `n × n` tridiagonal matrix with `4` on the main diagonal, `-2` on the superdiagonal, and
`1` on the subdiagonal. -/
def example2Matrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then 4
    else if i.1 + 1 = j.1 then -2
    else if j.1 + 1 = i.1 then 1
    else 0

/-- Definitional formula for `example2Matrix`. -/
theorem example2Matrix_def (n : ℕ) :
    example2Matrix n = Matrix.of fun i j ↦
      if i.1 = j.1 then 4
      else if i.1 + 1 = j.1 then -2
      else if j.1 + 1 = i.1 then 1
      else 0 := rfl

/-- Tridiagonal linear operator `v ↦ M v` with `4` on the diagonal, `-2` on the superdiagonal, and
`1` on the subdiagonal. -/
def tridiagM (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    4 * v i - (if h : i.1 + 1 < n then 2 * v ⟨i.1 + 1, h⟩ else 0) +
      (if _h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0)

/-- Componentwise arctangent map `(arctanVec x)_i = Real.arctan (x_i)`. -/
noncomputable def arctanVec (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ Real.arctan (x i)

/-- Constant vector `(-1, …, -1)'` in `EuclideanSpace ℝ (Fin n)`. -/
def negOnesVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ (-1 : ℝ)

/-- Nonlinear arctan-tridiagonal operator `example2Op x = arctanVec x + tridiagM x + negOnesVec`. -/
noncomputable def example2Op (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  arctanVec x + tridiagM x + negOnesVec

/-- Definitional formula for `example2Op`. -/
theorem example2Op_def (x : EuclideanSpace ℝ (Fin n)) :
    example2Op x = arctanVec x + tridiagM x + negOnesVec := rfl

/-- Coordinatewise formula for `tridiagM`. -/
@[simp, grind =]
theorem tridiagM_apply (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    tridiagM v i = 4 * v i - (if h : i.1 + 1 < n then 2 * v ⟨i.1 + 1, h⟩ else 0) +
      (if _h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0) := rfl

/-- Identification `matrixOp (example2Matrix n) v = tridiagM v` between multiplication by the
tridiagonal matrix `example2Matrix n` and `tridiagM`. -/
theorem matrixOp_example2Matrix_eq_tridiagM (v : EuclideanSpace ℝ (Fin n)) :
    matrixOp (example2Matrix n) v = tridiagM v := by
  ext i
  simp only [matrixOp_apply, tridiagM_apply, Matrix.mulVec, dotProduct, example2Matrix,
    Matrix.of_apply]
  have hsplit : ∀ j : Fin n,
      (if i.1 = j.1 then (4 : ℝ) else if i.1 + 1 = j.1 then -2
        else if j.1 + 1 = i.1 then 1 else 0) * v j =
      (if j = i then 4 * v j else 0) - (if i.1 + 1 = j.1 then 2 * v j else 0) +
        (if j.1 + 1 = i.1 then v j else 0) := fun j ↦ by
    have hij : (i.1 = j.1) ↔ (j = i) := ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by rw [h]⟩
    by_cases h1 : i.1 = j.1
    · simp [h1, hij.mp h1]
    · by_cases h2 : i.1 + 1 = j.1
      · have h3 : ¬(j.1 + 1 = i.1) := by omega
        simp [h1, show j ≠ i from mt hij.mpr h1, h2, h3]
      · by_cases h3 : j.1 + 1 = i.1 <;> simp [h1, show j ≠ i from mt hij.mpr h1, h2, h3]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  congr 1
  · congr 1
    by_cases hi : i.1 + 1 < n
    · rw [dite_eq_left_of_eq_true (eq_true hi), Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
      · simp
      · intro j _ hj
        exact ite_eq_right_iff.mpr fun h : i.1 + 1 = j.1 ↦ False.elim (hj (Fin.ext h.symm))
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [dite_eq_right_of_eq_false (eq_false hi), Finset.sum_eq_zero]
      intro j _; exact ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)
  · by_cases hi0 : 0 < i.1
    · rw [dite_eq_left_of_eq_true (eq_true hi0), Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · simp [show i.1 - 1 + 1 = i.1 by omega]
      · intro j _ hj
        exact ite_eq_right_iff.mpr fun h : j.1 + 1 = i.1 ↦
          False.elim (hj (Fin.ext (by change j.1 = i.1 - 1; omega)))
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [dite_eq_right_of_eq_false (eq_false hi0), Finset.sum_eq_zero]
      intro j _; exact ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)

/-- Coordinatewise formula for `arctanVec`. -/
@[simp, grind =]
theorem arctanVec_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    arctanVec x i = Real.arctan (x i) := rfl

/-- Coordinatewise formula for `negOnesVec`. -/
@[simp, grind =]
theorem negOnesVec_apply (i : Fin n) : negOnesVec (n := n) i = -1 := rfl

/-- Linearity of `tridiagM`: `tridiagM u - tridiagM v = tridiagM (u - v)`. -/
theorem tridiagM_sub (u v : EuclideanSpace ℝ (Fin n)) :
    tridiagM u - tridiagM v = tridiagM (u - v) := by
  ext i; simp only [PiLp.sub_apply, tridiagM_apply]; split_ifs <;> ring

/-- Decomposition `tridiagM v = 4 • v - 2 • shiftLeftVec v + shiftRightVec v`. -/
private theorem tridiagM_eq_shift (v : EuclideanSpace ℝ (Fin n)) :
    tridiagM v = (4 : ℝ) • v - (2 : ℝ) • shiftLeftVec v + shiftRightVec v := by
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, tridiagM_apply,
    shiftLeftVec, shiftRightVec]
  split_ifs <;> ring

/-- Global `7`-Lipschitz / operator-norm bound `‖tridiagM v‖ ≤ 7 * ‖v‖`. -/
theorem norm_tridiagM_le (v : EuclideanSpace ℝ (Fin n)) : ‖tridiagM v‖ ≤ 7 * ‖v‖ := by
  rw [tridiagM_eq_shift]
  have h1 := norm_add_le ((4 : ℝ) • v - (2 : ℝ) • shiftLeftVec v) (shiftRightVec v)
  have h2 := norm_sub_le ((4 : ℝ) • v) ((2 : ℝ) • shiftLeftVec v)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_smul,
    Real.norm_of_nonneg (by norm_num)] at h2
  linarith [norm_shiftLeftVec_le v, norm_shiftRightVec_le v]

/-- Upper bound on the adjacent cross-product sum:
`∑ i, (if h : i + 1 < n then v_{i+1} * v_i else 0) ≤ ∑ i, v_i ^ 2`. -/
private theorem sum_adj_mul_le_sum_sq (v : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, if h : i.1 + 1 < n then v ⟨i.1 + 1, h⟩ * v i else 0) ≤
      ∑ i : Fin n, v i ^ 2 := by
  have h1 := Finset.sum_le_sum (s := Finset.univ)
    (f := fun i : Fin n ↦ if h : i.1 + 1 < n then v ⟨i.1 + 1, h⟩ * v i else 0)
    (g := fun i : Fin n ↦
      (if _ : i.1 + 1 < n then (1 / 2 : ℝ) * v i ^ 2 else 0) +
        (if h : i.1 + 1 < n then (1 / 2 : ℝ) * v ⟨i.1 + 1, h⟩ ^ 2 else 0))
    fun i _ ↦ by
      split_ifs with hi
      · nlinarith [sq_nonneg (v i - v ⟨i.1 + 1, hi⟩)]
      · norm_num
  have hsum1 : (∑ i : Fin n, if _ : i.1 + 1 < n then (1 / 2 : ℝ) * v i ^ 2 else 0) ≤
      (1 / 2 : ℝ) * ∑ i : Fin n, v i ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs <;> nlinarith [sq_nonneg (v i)]
  have hsum2 : (∑ i : Fin n, if h : i.1 + 1 < n then (1 / 2 : ℝ) * v ⟨i.1 + 1, h⟩ ^ 2 else 0) ≤
      (1 / 2 : ℝ) * ∑ i : Fin n, v i ^ 2 := by
    rw [sum_succ_eq_sum_pred (fun _ j ↦ (1 / 2 : ℝ) * v j ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs <;> nlinarith [sq_nonneg (v i)]
  rw [Finset.sum_add_distrib] at h1
  linarith

/-- Strong monotonicity quadratic lower bound `3 * ‖v‖ ^ 2 ≤ ⟪tridiagM v, v⟫_ℝ` for all
`v : EuclideanSpace ℝ (Fin n)` and all `n : ℕ`. -/
theorem three_mul_norm_sq_le_inner_tridiagM (v : EuclideanSpace ℝ (Fin n)) :
    3 * ‖v‖ ^ 2 ≤ inner ℝ (tridiagM v) v := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hcross := sum_adj_mul_le_sum_sq v
  have hrev := sum_succ_eq_sum_pred (fun i j : Fin n ↦ v i * v j)
  have hexp : ∑ i : Fin n, star (v i) * tridiagM v i =
      4 * ∑ i : Fin n, v i ^ 2 -
        2 * (∑ i : Fin n, if h : i.1 + 1 < n then v ⟨i.1 + 1, h⟩ * v i else 0) +
        (∑ i : Fin n, if _h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ * v i else 0) := by
    have hpt : ∀ i : Fin n, star (v i) * tridiagM v i =
        4 * v i ^ 2 - (if h : i.1 + 1 < n then 2 * (v ⟨i.1 + 1, h⟩ * v i) else 0) +
          (if _h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ * v i else 0) := fun i ↦ by
      simp only [star_trivial, tridiagM_apply]; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1; congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  have hrev' : (∑ i : Fin n, if h : i.1 + 1 < n then v ⟨i.1 + 1, h⟩ * v i else 0) =
      ∑ i : Fin n, if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ * v i else 0 := by
    simpa only [mul_comm] using hrev
  have hsq_norm : ∀ i : Fin n, ‖v i‖ ^ 2 = v i ^ 2 := fun i ↦ by
    rw [Real.norm_eq_abs, sq_abs]
  simp_rw [hsq_norm, star_trivial] at hexp ⊢
  linarith

/-- Scalar `1`-Lipschitz of `Real.arctan`: `|Real.arctan a - Real.arctan b| ≤ |a - b|`. -/
private theorem abs_arctan_sub_le (a b : ℝ) : |Real.arctan a - Real.arctan b| ≤ |a - b| := by
  have hbound : ∀ x ∈ Set.univ, ‖(1 : ℝ) / (1 + x ^ 2)‖ ≤ 1 := fun x _ ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith [sq_nonneg x]) (by positivity)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.arctan)
    (f' := fun x ↦ 1 / (1 + x ^ 2)) (fun x _ ↦ (Real.hasDerivAt_arctan x).hasDerivWithinAt)
    hbound convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa only [Real.norm_eq_abs, one_mul] using h

/-- Monotonicity and `1`-Lipschitz continuity of `arctanVec` on `EuclideanSpace ℝ (Fin n)`. -/
theorem arctanVec_monotone_and_lipschitz (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ inner ℝ (arctanVec x - arctanVec y) (x - y) ∧ ‖arctanVec x - arctanVec y‖ ≤ ‖x - y‖ := by
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [star_trivial, PiLp.sub_apply, arctanVec_apply]
    rcases le_total (x i) (y i) with hxy | hyx
    · have ha : Real.arctan (x i) ≤ Real.arctan (y i) := Real.arctan_mono hxy
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy) (sub_nonpos.mpr ha)
    · have ha : Real.arctan (y i) ≤ Real.arctan (x i) := Real.arctan_mono hyx
      exact mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr ha)
  · have hsq : ‖arctanVec x - arctanVec y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [PiLp.sub_apply, arctanVec_apply, Real.norm_eq_abs, sq_abs]
      exact sq_le_sq.mpr (by simpa only [abs_abs] using abs_arctan_sub_le (x i) (y i))
    nlinarith [norm_nonneg (arctanVec x - arctanVec y), norm_nonneg (x - y)]

/-- `3`-strong monotonicity of `example2Op` on every subset `C` of `EuclideanSpace ℝ (Fin n)`. -/
theorem isStronglyMonotoneOperatorOn_example2Op (C : Set (EuclideanSpace ℝ (Fin n))) :
    GameTheory.IsStronglyMonotoneOperatorOn C 3 example2Op := by
  intro x _ y _
  rw [show example2Op x - example2Op y =
      (arctanVec x - arctanVec y) + tridiagM (x - y) by
    dsimp only [example2Op]; rw [← tridiagM_sub]; abel, inner_add_left]
  linarith [(arctanVec_monotone_and_lipschitz x y).1,
    three_mul_norm_sq_le_inner_tridiagM (x - y)]

/-- Pseudo-monotonicity of `example2Op` on every subset `C` of `EuclideanSpace ℝ (Fin n)`. -/
theorem isPseudoMonotoneOperatorOn_example2Op (C : Set (EuclideanSpace ℝ (Fin n))) :
    GameTheory.IsPseudoMonotoneOperatorOn C example2Op :=
  (isStronglyMonotoneOperatorOn_example2Op C).isPseudoMonotoneOperatorOn (by norm_num)

/-- Global `8`-Lipschitz continuity (and `C`-restricted `8`-Lipschitz continuity) of
`example2Op`. -/
theorem isLipschitzContinuousOnWith_example2Op (C : Set (EuclideanSpace ℝ (Fin n))) :
    IsLipschitzContinuousOnWith 8 C example2Op := by
  refine ⟨by norm_num, fun x _ y _ ↦ ?_⟩
  rw [show example2Op x - example2Op y =
      (arctanVec x - arctanVec y) + tridiagM (x - y) by
    dsimp only [example2Op]; rw [← tridiagM_sub]; abel]
  exact (norm_add_le _ _).trans (by
    linarith [(arctanVec_monotone_and_lipschitz x y).2, norm_tridiagM_le (x - y)])

/-- Global `8`-Lipschitz continuity of `example2Op` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isLipschitzContinuousWith_example2Op :
    IsLipschitzContinuousWith (8 : ℝ) (example2Op (n := n)) :=
  ⟨by norm_num, fun x y ↦
    (isLipschitzContinuousOnWith_example2Op Set.univ).norm_sub_le (Set.mem_univ x)
      (Set.mem_univ y)⟩

/-- Unique existence of a variational inequality solution `VI(ellipsoidSet T t u, example2Op)`
for any symmetric positive semidefinite bounded linear operator `T`, center `t`, and `u : ℝ`. -/
theorem existsUnique_viSolSet_example2Op
    {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hT_sym : ∀ v w, inner ℝ v (T w) = inner ℝ (T v) w)
    (hT_psd : ∀ v, 0 ≤ inner ℝ v (T v))
    (t : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    ∃! xStar, xStar ∈ GameTheory.viSolSet (ellipsoidSet T t u) example2Op := by
  have hne : (ellipsoidSet T t u).Nonempty := ⟨t, center_mem_ellipsoidSet T t u⟩
  have hcomp : IsComplete (ellipsoidSet T t u) := by
    rw [← feasibleSet_ellipsoidFun_eq T t u]
    exact (isClosed_feasibleSet (contDiff_ellipsoidFun T t u).continuous).isComplete
  have hconv : Convex ℝ (ellipsoidSet T t u) := by
    rw [← feasibleSet_ellipsoidFun_eq T t u]
    exact convex_feasibleSet (convexOn_ellipsoidFun hT_sym hT_psd t u)
  simpa only [GameTheory.mem_viSolSet_iff] using
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      hne hcomp hconv (α := 3) (L := 8) (by norm_num) (by norm_num)
      (isStronglyMonotoneOperatorOn_example2Op (ellipsoidSet T t u))
      fun x hx y hy ↦
        (isLipschitzContinuousOnWith_example2Op (ellipsoidSet T t u)).norm_sub_le hx hy

/-- End-to-end moving-ball convergence for `example2Op` on `ellipsoidSet T t u`: for every
dimension `n : ℕ`, symmetric positive semidefinite operator `T`, center `t`, radius `u > 0`,
gradient Lipschitz bound `Lf ≥ ‖T‖` (`Lf > 0`), and step parameters `μ, δ ∈ (0, 1)`, `σ > 0`,
`γ ∈ (0, 2)` starting at `t`, the iterate sequence `algoX ...` converges to the unique solution
of `VI(ellipsoidSet T t u, example2Op)`. -/
theorem exists_mem_viSolSet_and_tendsto_algoX_example2Op
    {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hT_sym : ∀ v w, inner ℝ v (T w) = inner ℝ (T v) w)
    (hT_psd : ∀ v, 0 ≤ inner ℝ v (T v))
    (t : EuclideanSpace ℝ (Fin n)) {u Lf μ δ σ γ : ℝ} (hu : 0 < u)
    (hLf_pos : 0 < Lf) (hTLf : ‖T‖ ≤ Lf)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    ∃ p ∈ GameTheory.viSolSet (ellipsoidSet T t u) example2Op,
      Tendsto (algoX (ellipsoidFun T t u) Lf example2Op μ δ σ γ t) atTop (𝓝 p) := by
  have hf_diff := contDiff_ellipsoidFun T t u
  have hf_conv := convexOn_ellipsoidFun hT_sym hT_psd t u
  have hLf := isLipschitzContinuousWith_gradient_ellipsoidFun hT_sym t u hLf_pos hTLf
  have hSlater : ∃ xHat, ellipsoidFun T t u xHat < 0 := ⟨t, ellipsoidFun_center_neg T t hu⟩
  obtain ⟨xStar, hxStar, _⟩ := existsUnique_viSolSet_example2Op hT_sym hT_psd t u
  rw [← feasibleSet_ellipsoidFun_eq T t u] at hxStar ⊢
  exact exists_mem_viSolSet_and_tendsto_algoX hf_diff hf_conv hLf
    (isPseudoMonotoneOperatorOn_example2Op _) (isLipschitzContinuousOnWith_example2Op _)
    hSlater ⟨xStar, hxStar⟩ hμ hδ hσ hγ
    (mem_feasibleSet_iff.mpr (ellipsoidFun_center_neg T t hu).le)

/-- End-to-end moving-ball convergence for `example2Op` parameterized directly by a nonzero
positive semidefinite matrix `M : Matrix (Fin n) (Fin n) ℝ` using the exact gradient Lipschitz
constant `Lf = ‖matrixOp M‖`. -/
theorem exists_mem_viSolSet_and_tendsto_algoX_example2Op_matrix
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (hM_ne : M ≠ 0)
    (t : EuclideanSpace ℝ (Fin n)) {u μ δ σ γ : ℝ} (hu : 0 < u)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 2) :
    ∃ p ∈ GameTheory.viSolSet (ellipsoidSet (matrixOp M) t u) example2Op,
      Tendsto (algoX (ellipsoidFun (matrixOp M) t u) ‖matrixOp M‖ example2Op μ δ σ γ t)
        atTop (𝓝 p) :=
  exists_mem_viSolSet_and_tendsto_algoX_example2Op (matrixOp_symm hM.isHermitian)
    (matrixOp_psd hM) t hu (opNorm_matrixOp_pos_of_ne_zero hM_ne) le_rfl hμ hδ hσ hγ

/-- Specialization of `exists_mem_viSolSet_and_tendsto_algoX_example2Op` to dimension `n = 1000`
and benchmark parameters `μ = 1 / 100`, `δ = 1 / 2000`, `σ = 7`, `γ = 99 / 100`. -/
theorem exists_mem_viSolSet_and_tendsto_algoX_example2Op_paper_params
    {T : EuclideanSpace ℝ (Fin 1000) →L[ℝ] EuclideanSpace ℝ (Fin 1000)}
    (hT_sym : ∀ v w, inner ℝ v (T w) = inner ℝ (T v) w)
    (hT_psd : ∀ v, 0 ≤ inner ℝ v (T v))
    (t : EuclideanSpace ℝ (Fin 1000)) {u Lf : ℝ} (hu : 0 < u)
    (hLf_pos : 0 < Lf) (hTLf : ‖T‖ ≤ Lf) :
    ∃ p ∈ GameTheory.viSolSet (ellipsoidSet T t u) example2Op,
      Tendsto (algoX (ellipsoidFun T t u) Lf example2Op (1 / 100) (1 / 2000) 7 (99 / 100) t)
        atTop (𝓝 p) :=
  exists_mem_viSolSet_and_tendsto_algoX_example2Op hT_sym hT_psd t hu hLf_pos hTLf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem exists_mem_viSolSet_and_tendsto_algoX_example2Op_unitBall (m : ℕ) :
    ∃ p ∈ GameTheory.viSolSet
        (ellipsoidSet (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) 0 1) example2Op,
      Tendsto (algoX (ellipsoidFun (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) 0 1)
        1 example2Op (1 / 100) (1 / 2000) 7 (99 / 100) 0) atTop (𝓝 p) :=
  exists_mem_viSolSet_and_tendsto_algoX_example2Op
    (fun _ _ ↦ rfl)
    (fun v ↦ by rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]; exact sq_nonneg _)
    0 zero_lt_one zero_lt_one ContinuousLinearMap.norm_id_le
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Hypothesis-free concrete specialization on `EuclideanSpace ℝ (Fin 1000)` (`T = 1`, `t = 0`,
`u = 1`, `Lf = 1`, `μ = 1 / 100`, `δ = 1 / 2000`, `σ = 7`, `γ = 99 / 100`), witnessing joint
satisfiability of all convergence hypotheses on a high-dimensional nonlinear instance. -/
theorem exists_mem_viSolSet_and_tendsto_algoX_example2Op_concrete :
    ∃ p ∈ GameTheory.viSolSet
        (ellipsoidSet (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1000))) 0 1) example2Op,
      Tendsto (algoX (ellipsoidFun (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1000))) 0 1)
        1 example2Op (1 / 100) (1 / 2000) 7 (99 / 100) 0) atTop (𝓝 p) :=
  exists_mem_viSolSet_and_tendsto_algoX_example2Op_unitBall 1000

end Example2

end Papers.arxiv_2509_05589
