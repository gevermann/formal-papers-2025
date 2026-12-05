/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shima Shabani, Michael Breuß,
   "Semi-Monotone Goldstein Line Search Strategy with Application in Sparse Recovery",
   arXiv:2503.13099, https://arxiv.org/abs/2503.13099. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13099.Defs
public import Papers.arxiv_2503_13099.ProximalProperties
public import Papers.arxiv_2503_13099.GlobalConvergence
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Sparse Recovery, Soft Thresholding, Adaptive Parameters, and Errata Counterexamples

Formalization of the Basis Pursuit Denoising application and Section 5
constructions of Shabani and Breuß (`arXiv:2503.13099`), together with formal counterexamples
documenting the scope of Theorem 1 and Theorem 3.

## Main declarations

* `Papers.arxiv_2503_13099.l1Norm`, `Papers.arxiv_2503_13099.bpdnSmoothObj`,
  `Papers.arxiv_2503_13099.bpdnGrad`, `Papers.arxiv_2503_13099.bpdnObj`,
  `Papers.arxiv_2503_13099.matrixEuclideanCLM`, `Papers.arxiv_2503_13099.matrixBpdnObj`:
  Basis Pursuit Denoising composite objective `F(x) = (1 / 2) ‖A x - b‖² + μ ‖x‖₁` and its
  matrix-induced continuous linear operator realization.
* `Papers.arxiv_2503_13099.convexOn_l1Norm`, `Papers.arxiv_2503_13099.continuous_l1Norm`,
  `Papers.arxiv_2503_13099.convexOn_bpdnSmoothObj`,
  `Papers.arxiv_2503_13099.hasFDerivAt_bpdnSmoothObj`,
  `Papers.arxiv_2503_13099.lipschitz_bpdnGrad`,
  `Papers.arxiv_2503_13099.hasStrongConvexGrad_bpdnGrad`: convexity, continuity, Fréchet
  differentiability, `‖A‖²`-Lipschitz gradient, and strong convexity under lower isometry bounds.
* `Papers.arxiv_2503_13099.proxOp_l1Norm_eq_softThreshold`,
  `Papers.arxiv_2503_13099.smisgaDir_eq_softThreshold_sub`,
  `Papers.arxiv_2503_13099.smisga_bounded_gain`,
  `Papers.arxiv_2503_13099.smisga_global_convergence`,
  `Papers.arxiv_2503_13099.exists_smisga_2d_witness`: equivalence of `proxOp l1Norm` with
  coordinatewise soft thresholding, instantiation of Theorem 1 and Theorem 3 to `smISGA`, and a
  concrete 2-dimensional witness verifying joint satisfiability.
* `Papers.arxiv_2503_13099.adaptiveEtaStep`, `Papers.arxiv_2503_13099.adaptiveEtaSeq`,
  `Papers.arxiv_2503_13099.adaptiveEtaSeq_mem_Icc`: adaptive nonmonotone parameter update rule
  `η_k` and proof that `η_k ∈ [3 / 100, 1 / 2] ⊆ [0, 1]` for all `k`.
* `Papers.arxiv_2503_13099.perfRatio`, `Papers.arxiv_2503_13099.perfProfile`,
  `Papers.arxiv_2503_13099.one_le_perfRatio`, `Papers.arxiv_2503_13099.perfProfile_nonneg`,
  `Papers.arxiv_2503_13099.perfProfile_le_one`, `Papers.arxiv_2503_13099.monotone_perfProfile`,
  `Papers.arxiv_2503_13099.perfProfile_eq_zero_of_lt_one`: Dolan–Moré performance ratios and
  profiles.
* `Papers.arxiv_2503_13099.counterexample_thm1_step_gt_one`,
  `Papers.arxiv_2503_13099.counterexample_thm3_oscillating_dir`: formal counterexamples showing
  necessity of `α ≤ 1` in Theorem 1 and of the uniform ratio bound `\label{e:sup}` in Theorem 3.

## Source correspondence

Read against `SSVM2025-Submitted.tex` (`arXiv:2503.13099`):

* `\label{e:defprob1}` (lines 161–166): `l1Norm`, `bpdnSmoothObj`, `bpdnGrad`, `bpdnObj`,
  `matrixEuclideanCLM`, `matrixBpdnObj`, `convexOn_l1Norm`, `continuous_l1Norm`,
  `convexOn_bpdnSmoothObj`, `hasFDerivAt_bpdnSmoothObj`, `lipschitz_bpdnGrad`,
  `hasStrongConvexGrad_bpdnGrad`.
* Section 5, `\label{e:dks}` (lines 580–585): `proxOp_l1Norm_eq_softThreshold`,
  `smisgaDir_eq_softThreshold_sub`, `smisga_bounded_gain`, `smisga_global_convergence`,
  `exists_smisga_2d_witness`.
* Section 5.2 (lines 645–648): `adaptiveEtaStep`, `adaptiveEtaSeq`, `adaptiveEtaSeq_mem_Icc`,
  `adaptiveEtaSeq_mem_unitIcc`.
* Section 5.3, `\label{e:perfo}` (lines 668–674): `perfRatio`, `perfProfile`, `one_le_perfRatio`,
  `perfProfile_nonneg`, `perfProfile_le_one`, `monotone_perfProfile`,
  `perfProfile_eq_zero_of_lt_one`.

## Formalization Notes

* Section 4, Theorem 1 (`\label{thm:1}`, lines 361–391): `counterexample_thm1_step_gt_one`
  constructs a 1-dimensional convex quadratic-plus-`ℓ₁` instance with `α = 3 / 2 > 1` satisfying
  both `IsSemiMonotoneSufficientDescent` and `IsSemiMonotoneCurvatureBound` while violating the
  gain bound `2 * θ / L ≤ (F(x) - F(x + α • d)) * (‖d‖ ^ 2 / Δ ^ 2)`.
* Section 4, Theorem 3 (`\label{thm:3}`, lines 435–451):
  `counterexample_thm3_oscillating_dir` constructs explicit sequences satisfying the Warth–Werner
  growth inequality `\label{e:th32}` and positive gain `c₀ = 1` with `F_seq k ≥ 0` for all `k`
  and `d_norm (2 * m) = 1` for all `m`, showing that `\label{e:th32}` alone does not imply
  `‖d_k‖ → 0` without the uniform bound `\label{e:sup}`.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2503_13099

section BasisPursuitDenoising

/-- Coordinatewise `ℓ₁`-norm `‖x‖₁ = ∑ j : Fin n, |x j|` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def l1Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin n, |x j|

/-- Defining formula for `l1Norm`. -/
theorem l1Norm_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l1Norm x = ∑ j : Fin n, |x j| := rfl

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun j _ ↦ abs_nonneg (x j)

/-- Smooth quadratic data-fidelity term `f(x) = (1 / 2) * ‖A x - b‖ ^ 2` for basis pursuit
denoising. -/
@[expose] def bpdnSmoothObj {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖A x - b‖ ^ 2

/-- Defining formula for `bpdnSmoothObj`. -/
theorem bpdnSmoothObj_def {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    bpdnSmoothObj A b x = (1 / 2 : ℝ) * ‖A x - b‖ ^ 2 := rfl

/-- Nonnegativity of `bpdnSmoothObj`. -/
theorem bpdnSmoothObj_nonneg {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ bpdnSmoothObj A b x := by
  rw [bpdnSmoothObj_def]
  positivity

/-- Gradient `∇f(x) = A^* (A x - b)` of the basis pursuit denoising quadratic fidelity term. -/
@[expose] def bpdnGrad {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  A.adjoint (A x - b)

/-- Defining formula for `bpdnGrad`. -/
theorem bpdnGrad_def {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    bpdnGrad A b x = A.adjoint (A x - b) := rfl

/-- Basis pursuit denoising composite objective `F(x) = (1 / 2) * ‖A x - b‖ ^ 2 + μ * ‖x‖₁`. -/
@[expose] def bpdnObj {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  compositeObj (bpdnSmoothObj A b) l1Norm μ x

/-- Defining formula for `bpdnObj`. -/
theorem bpdnObj_def {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    bpdnObj A b μ x = compositeObj (bpdnSmoothObj A b) l1Norm μ x := rfl

/-- Nonnegativity of `bpdnObj` when `0 ≤ μ`. -/
theorem bpdnObj_nonneg {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {μ : ℝ} (hμ : 0 ≤ μ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ bpdnObj A b μ x := by
  rw [bpdnObj_def, compositeObj_def]
  exact add_nonneg (bpdnSmoothObj_nonneg A b x) (mul_nonneg hμ (l1Norm_nonneg x))

/-- Continuous linear map on Euclidean spaces induced by a real `m × n` measurement matrix `M`. -/
@[expose] def matrixEuclideanCLM {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

/-- Defining formula for `matrixEuclideanCLM`. -/
theorem matrixEuclideanCLM_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    matrixEuclideanCLM M = (Matrix.toEuclideanLin M).toContinuousLinearMap := rfl

/-- Evaluation of `matrixEuclideanCLM M` agrees with `Matrix.toEuclideanLin M`. -/
@[simp, grind =]
theorem matrixEuclideanCLM_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matrixEuclideanCLM M x = Matrix.toEuclideanLin M x := rfl

/-- Matrix-form basis pursuit denoising objective `F(x) = (1 / 2) * ‖M x - b‖ ^ 2 + μ * ‖x‖₁`. -/
@[expose] def matrixBpdnObj {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  bpdnObj (matrixEuclideanCLM M) b μ x

/-- Defining formula for `matrixBpdnObj`. -/
theorem matrixBpdnObj_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matrixBpdnObj M b μ x = bpdnObj (matrixEuclideanCLM M) b μ x := rfl

/-- Convexity of `l1Norm` on `Set.univ`. -/
theorem convexOn_l1Norm {n : ℕ} : ConvexOn ℝ univ (l1Norm (n := n)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [l1Norm_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcoord : (a • x + b • y) j = a * x j + b * y j := rfl
  rw [hcoord]
  calc |a * x j + b * y j|
      ≤ |a * x j| + |b * y j| := abs_add_le _ _
    _ = |a| * |x j| + |b| * |y j| := by rw [abs_mul, abs_mul]
    _ = a * |x j| + b * |y j| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]

/-- Continuity of `l1Norm` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_l1Norm {n : ℕ} : Continuous (l1Norm (n := n)) := by
  have hsum : ∀ s : Finset (Fin n),
      Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j ∈ s, |x j|) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_abs.comp
        ((continuous_apply a).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)))).add ih
  simpa only [funext l1Norm_def] using hsum Finset.univ

/-- Convexity of the smooth quadratic fidelity term `bpdnSmoothObj A b` on `Set.univ`. -/
theorem convexOn_bpdnSmoothObj {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ univ (bpdnSmoothObj A b) := by
  refine ⟨convex_univ, fun x _ y _ a b₀ ha hb₀ hab ↦ ?_⟩
  simp only [bpdnSmoothObj_def, smul_eq_mul]
  have hlin : A (a • x + b₀ • y) - b = a • (A x - b) + b₀ • (A y - b) := by
    calc A (a • x + b₀ • y) - b
        = a • A x + b₀ • A y - (a + b₀) • b := by
          rw [map_add, map_smul, map_smul, hab, one_smul]
      _ = a • (A x - b) + b₀ • (A y - b) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
  have hnorm : ‖A (a • x + b₀ • y) - b‖ ≤ a * ‖A x - b‖ + b₀ * ‖A y - b‖ := by
    rw [hlin]
    calc ‖a • (A x - b) + b₀ • (A y - b)‖
        ≤ ‖a • (A x - b)‖ + ‖b₀ • (A y - b)‖ := norm_add_le _ _
      _ = a * ‖A x - b‖ + b₀ * ‖A y - b‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb₀]
  have hsq1 : ‖A (a • x + b₀ • y) - b‖ ^ 2 ≤ (a * ‖A x - b‖ + b₀ * ‖A y - b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hsq2 : (a * ‖A x - b‖ + b₀ * ‖A y - b‖) ^ 2 ≤
      a * ‖A x - b‖ ^ 2 + b₀ * ‖A y - b‖ ^ 2 := by
    have hdiff :
        a * ‖A x - b‖ ^ 2 + b₀ * ‖A y - b‖ ^ 2 - (a * ‖A x - b‖ + b₀ * ‖A y - b‖) ^ 2 =
          a * b₀ * (‖A x - b‖ - ‖A y - b‖) ^ 2 := by
      calc a * ‖A x - b‖ ^ 2 + b₀ * ‖A y - b‖ ^ 2 - (a * ‖A x - b‖ + b₀ * ‖A y - b‖) ^ 2
          = (a + b₀) * (a * ‖A x - b‖ ^ 2 + b₀ * ‖A y - b‖ ^ 2) -
              (a * ‖A x - b‖ + b₀ * ‖A y - b‖) ^ 2 := by rw [hab, one_mul]
        _ = a * b₀ * (‖A x - b‖ - ‖A y - b‖) ^ 2 := by ring
    have hnonneg : 0 ≤ a * b₀ * (‖A x - b‖ - ‖A y - b‖) ^ 2 := by positivity
    linarith
  nlinarith

/-- Fréchet differentiability of `bpdnSmoothObj A b` with gradient
`bpdnGrad A b x = A^* (A x - b)`. -/
theorem hasFDerivAt_bpdnSmoothObj {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (bpdnSmoothObj A b) (innerSL ℝ (bpdnGrad A b x)) x := by
  have h1 := ((TauCeti.hasFDerivAt_norm_sq_sub b (A x)).comp x A.hasFDerivAt).const_mul (1 / 2 : ℝ)
  refine h1.congr_fderiv ?_
  ext v
  simp only [bpdnGrad_def, innerSL_apply_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    ContinuousLinearMap.adjoint_inner_left]
  ring

/-- `‖A‖ ^ 2`-Lipschitz continuity of the gradient `bpdnGrad A b`. -/
theorem lipschitz_bpdnGrad {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖bpdnGrad A b x - bpdnGrad A b y‖ ≤ ‖A‖ ^ 2 * ‖x - y‖ := by
  have hdiff : bpdnGrad A b x - bpdnGrad A b y = A.adjoint (A (x - y)) := by
    rw [bpdnGrad_def, bpdnGrad_def, ← map_sub, sub_sub_sub_cancel_right, ← map_sub]
  rw [hdiff]
  calc ‖A.adjoint (A (x - y))‖
      ≤ ‖A.adjoint‖ * ‖A (x - y)‖ := A.adjoint.le_opNorm _
    _ ≤ ‖A.adjoint‖ * (‖A‖ * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
    _ = ‖A‖ ^ 2 * ‖x - y‖ := by
        rw [LinearIsometryEquiv.norm_map]
        ring

/-- Strong convexity of `bpdnGrad A b` with modulus `σ ^ 2` when `A` satisfies the lower isometry
bound `∀ x, σ * ‖x‖ ≤ ‖A x‖` (`σ > 0`). -/
theorem hasStrongConvexGrad_bpdnGrad {m n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (b : EuclideanSpace ℝ (Fin m)) {σ : ℝ} (hσ : 0 < σ)
    (hA : ∀ x : EuclideanSpace ℝ (Fin n), σ * ‖x‖ ≤ ‖A x‖) :
    HasStrongConvexGrad (bpdnGrad A b) (σ ^ 2) := by
  rw [hasStrongConvexGrad_iff]
  refine ⟨sq_pos_of_pos hσ, fun x y ↦ ?_⟩
  have hdiff : bpdnGrad A b x - bpdnGrad A b y = A.adjoint (A (x - y)) := by
    rw [bpdnGrad_def, bpdnGrad_def, ← map_sub, sub_sub_sub_cancel_right, ← map_sub]
  rw [hdiff, ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  calc σ ^ 2 * ‖x - y‖ ^ 2 = (σ * ‖x - y‖) ^ 2 := by ring
    _ ≤ ‖A (x - y)‖ ^ 2 := pow_le_pow_left₀ (by positivity) (hA (x - y)) 2

end BasisPursuitDenoising

section SmISGA

/-- Equivalence between `proxOp l1Norm ϑ x` and coordinatewise Euclidean soft thresholding
`EuclideanSpace.softThreshold ϑ x` for `0 < ϑ`. -/
theorem proxOp_l1Norm_eq_softThreshold {n : ℕ} {ϑ : ℝ} (hϑ : 0 < ϑ)
    (x : EuclideanSpace ℝ (Fin n)) :
    proxOp l1Norm ϑ x = EuclideanSpace.softThreshold ϑ x := by
  symm
  rw [proxOp_eq_iff_isMinOn convexOn_l1Norm continuous_l1Norm hϑ]
  simpa only [l1Norm_def, add_comm] using EuclideanSpace.isMinOn_proximal_softThreshold hϑ.le x

/-- Closed-form `smISGA` proximal gradient search direction:
`d_k = S_{μ τ}(x_k - τ ∇f(x_k)) - x_k` for `0 < μ` and `0 < τ`. -/
theorem smisgaDir_eq_softThreshold_sub {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Fin n)) :
    proxDir l1Norm (bpdnGrad A b) μ τ x =
      EuclideanSpace.softThreshold (μ * τ) (x - τ • bpdnGrad A b x) - x := by
  rw [proxDir_def, proxStep_def, proxOp_l1Norm_eq_softThreshold (mul_pos hμ hτ)]

/-- Bounded gain (`Theorem 1`) instantiated on the basis pursuit denoising objective `bpdnObj A b μ`
along the `smISGA` shrinkage search direction. -/
theorem smisga_bounded_gain {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {L μ τ θ R α : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hL : 0 < L) (hAL : ‖A‖ ^ 2 ≤ L) (hμ : 0 < μ) (hτ : 0 < τ) (hθ : 0 < θ)
    (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hd_ne : proxDir l1Norm (bpdnGrad A b) μ τ x ≠ 0)
    (hR : bpdnObj A b μ x ≤ R)
    (hsuf : IsSemiMonotoneSufficientDescent (bpdnObj A b μ) R x
      (proxDir l1Norm (bpdnGrad A b) μ τ x)
      (descentMeasure (bpdnGrad A b) l1Norm μ x (proxDir l1Norm (bpdnGrad A b) μ τ x)) θ α)
    (hcurv : IsSemiMonotoneCurvatureBound (bpdnObj A b μ) R x
      (proxDir l1Norm (bpdnGrad A b) μ τ x)
      (descentMeasure (bpdnGrad A b) l1Norm μ x (proxDir l1Norm (bpdnGrad A b) μ τ x)) L α) :
    2 * θ / L ≤
      (bpdnObj A b μ x -
        bpdnObj A b μ (x + α • proxDir l1Norm (bpdnGrad A b) μ τ x)) *
        (‖proxDir l1Norm (bpdnGrad A b) μ τ x‖ ^ 2 /
          (descentMeasure (bpdnGrad A b) l1Norm μ x
            (proxDir l1Norm (bpdnGrad A b) μ τ x)) ^ 2) := by
  have hg_lip : ∀ u v : EuclideanSpace ℝ (Fin n),
      ‖bpdnGrad A b u - bpdnGrad A b v‖ ≤ L * ‖u - v‖ := fun u v ↦
    (lipschitz_bpdnGrad A b u v).trans (mul_le_mul_of_nonneg_right hAL (norm_nonneg _))
  have hΔ : descentMeasure (bpdnGrad A b) l1Norm μ x
      (proxDir l1Norm (bpdnGrad A b) μ τ x) < 0 :=
    descentMeasure_proxDir_neg_of_ne_zero (bpdnGrad A b) convexOn_l1Norm continuous_l1Norm
      hμ hτ x hd_ne
  exact bounded_gain_self hL (hasFDerivAt_bpdnSmoothObj A b) hg_lip convexOn_l1Norm hμ.le hθ
    hΔ hα_pos hα_le hR hsuf hcurv

/-- Global convergence (`Theorem 3`) for `smISGA` on Basis Pursuit Denoising: because `bpdnObj`
is bounded below by `0` and safeguarded step sizes `τ k ∈ [τMin, τMax]` give a uniform ratio
bound, the shrinkage search direction norms `‖d_k‖` converge to `0`. -/
theorem smisga_global_convergence {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {L μ τMin τMax θ : ℝ}
    (hL : 0 < L) (hAL : ‖A‖ ^ 2 ≤ L) (hμ : 0 < μ) (hτMin : 0 < τMin) (hτMax : τMin ≤ τMax)
    (hθ : 0 < θ)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {τ R α : ℕ → ℝ}
    (hτ_mem : ∀ k : ℕ, τ k ∈ Set.Icc τMin τMax)
    (hstep : ∀ k : ℕ, x (k + 1) = x k + α k • proxDir l1Norm (bpdnGrad A b) μ (τ k) (x k))
    (hd_ne : ∀ k : ℕ, proxDir l1Norm (bpdnGrad A b) μ (τ k) (x k) ≠ 0)
    (hα_pos : ∀ k : ℕ, 0 < α k) (hα_le : ∀ k : ℕ, α k ≤ 1)
    (hR : ∀ k : ℕ, bpdnObj A b μ (x k) ≤ R k)
    (hsuf : ∀ k : ℕ, IsSemiMonotoneSufficientDescent (bpdnObj A b μ) (R k) (x k)
      (proxDir l1Norm (bpdnGrad A b) μ (τ k) (x k))
      (descentMeasure (bpdnGrad A b) l1Norm μ (x k)
        (proxDir l1Norm (bpdnGrad A b) μ (τ k) (x k))) θ (α k))
    (hcurv : ∀ k : ℕ, IsSemiMonotoneCurvatureBound (bpdnObj A b μ) (R k) (x k)
      (proxDir l1Norm (bpdnGrad A b) μ (τ k) (x k))
      (descentMeasure (bpdnGrad A b) l1Norm μ (x k)
        (proxDir l1Norm (bpdnGrad A b) μ (τ k) (x k))) L (α k)) :
    Filter.Tendsto (fun k : ℕ ↦ ‖proxDir l1Norm (bpdnGrad A b) μ (τ k) (x k)‖)
      Filter.atTop (nhds 0) := by
  have hg_lip : ∀ u v : EuclideanSpace ℝ (Fin n),
      ‖bpdnGrad A b u - bpdnGrad A b v‖ ≤ L * ‖u - v‖ := fun u v ↦
    (lipschitz_bpdnGrad A b u v).trans (mul_le_mul_of_nonneg_right hAL (norm_nonneg _))
  have hτMax_pos : 0 < τMax := lt_of_lt_of_le hτMin hτMax
  have hM : 0 < 4 * τMax ^ 2 := by positivity
  have hΔ : ∀ k : ℕ, descentMeasure (bpdnGrad A b) l1Norm μ (x k)
      (proxDir l1Norm (bpdnGrad A b) μ (τ k) (x k)) < 0 := fun k ↦
    descentMeasure_proxDir_neg_of_ne_zero (bpdnGrad A b) convexOn_l1Norm continuous_l1Norm
      hμ (lt_of_lt_of_le hτMin (hτ_mem k).1) (x k) (hd_ne k)
  have hsup : ∀ k : ℕ,
      ‖proxDir l1Norm (bpdnGrad A b) μ (τ k) (x k)‖ ^ 4 /
        |descentMeasure (bpdnGrad A b) l1Norm μ (x k)
          (proxDir l1Norm (bpdnGrad A b) μ (τ k) (x k))| ^ 2 ≤ 4 * τMax ^ 2 := fun k ↦
    norm_proxDir_pow_four_div_sq_le_of_ne_zero (bpdnGrad A b) convexOn_l1Norm continuous_l1Norm
      hμ (lt_of_lt_of_le hτMin (hτ_mem k).1) (hτ_mem k).2 (x k) (hd_ne k)
  rcases global_convergence_semiMonotoneGoldstein hL (hasFDerivAt_bpdnSmoothObj A b) hg_lip
      convexOn_l1Norm hμ.le hθ hM hstep hΔ hα_pos hα_le hR hsuf hcurv hsup with hdir | hbot
  · exact hdir
  · exfalso
    obtain ⟨k, hk⟩ := Filter.tendsto_atTop_atBot.1 hbot (-1)
    have hnonneg : 0 ≤ bpdnObj A b μ (x k) := bpdnObj_nonneg A b hμ.le (x k)
    rw [bpdnObj_def] at hnonneg
    linarith [hk k le_rfl, hnonneg]

/-- Non-degenerate 2-dimensional witness verifying joint satisfiability of all `smISGA` bounded-gain
hypotheses on `EuclideanSpace ℝ (Fin 2)` with `A = id`, `b = (1, 1) ≠ 0`, `μ = 1 / 4`, `x₀ = 0`,
`τ = 1`, `α = 1`, `θ = 1 / 4`, `L = 1`. -/
theorem exists_smisga_2d_witness :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (b x₀ : EuclideanSpace ℝ (Fin 2)) (μ τ θ L R α : ℝ),
      b ≠ 0 ∧ 0 < μ ∧ 0 < τ ∧ 0 < θ ∧ 0 < L ∧ ‖A‖ ^ 2 ≤ L ∧
      0 < α ∧ α ≤ 1 ∧
      proxDir l1Norm (bpdnGrad A b) μ τ x₀ ≠ 0 ∧
      bpdnObj A b μ x₀ ≤ R ∧
      IsSemiMonotoneSufficientDescent (bpdnObj A b μ) R x₀
        (proxDir l1Norm (bpdnGrad A b) μ τ x₀)
        (descentMeasure (bpdnGrad A b) l1Norm μ x₀
          (proxDir l1Norm (bpdnGrad A b) μ τ x₀)) θ α ∧
      IsSemiMonotoneCurvatureBound (bpdnObj A b μ) R x₀
        (proxDir l1Norm (bpdnGrad A b) μ τ x₀)
        (descentMeasure (bpdnGrad A b) l1Norm μ x₀
          (proxDir l1Norm (bpdnGrad A b) μ τ x₀)) L α ∧
      2 * θ / L ≤
        (bpdnObj A b μ x₀ -
          bpdnObj A b μ (x₀ + α • proxDir l1Norm (bpdnGrad A b) μ τ x₀)) *
          (‖proxDir l1Norm (bpdnGrad A b) μ τ x₀‖ ^ 2 /
            (descentMeasure (bpdnGrad A b) l1Norm μ x₀
              (proxDir l1Norm (bpdnGrad A b) μ τ x₀)) ^ 2) := by
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let μ : ℝ := 1 / 4
  let τ : ℝ := 1
  let θ : ℝ := 1 / 4
  let L : ℝ := 1
  let R : ℝ := 1
  let α : ℝ := 1
  have hb_ne : b ≠ 0 := by
    intro h
    have h0 : b 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [b] at h0
  have hAL : ‖A‖ ^ 2 ≤ L := by
    have h1 : ‖A‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg A]
  have hadj : A.adjoint = A := ContinuousLinearMap.adjoint_id
  have hgrad0 : bpdnGrad A b x₀ = -b := by
    rw [bpdnGrad_def, hadj]
    ext i
    simp [A, x₀, b]
  have hd_eq : proxDir l1Norm (bpdnGrad A b) μ τ x₀ = WithLp.toLp 2 ![3 / 4, 3 / 4] := by
    rw [smisgaDir_eq_softThreshold_sub A b (by norm_num) (by norm_num) x₀, hgrad0]
    ext i
    fin_cases i <;>
      simp [x₀, b, μ, τ, EuclideanSpace.softThreshold_apply, Real.softThreshold_def] <;>
      norm_num
  have hd_ne : proxDir l1Norm (bpdnGrad A b) μ τ x₀ ≠ 0 := by
    rw [hd_eq]
    intro h
    have h0 : (WithLp.toLp 2 ![3 / 4, 3 / 4] : EuclideanSpace ℝ (Fin 2)) 0 =
        (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num at h0
  have hd_norm_sq : ‖proxDir l1Norm (bpdnGrad A b) μ τ x₀‖ ^ 2 = 9 / 8 := by
    rw [hd_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hΔ_eq : descentMeasure (bpdnGrad A b) l1Norm μ x₀
      (proxDir l1Norm (bpdnGrad A b) μ τ x₀) = -9 / 8 := by
    rw [descentMeasure_def, hgrad0, hd_eq, PiLp.inner_apply, Fin.sum_univ_two,
      l1Norm_def, l1Norm_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [x₀, b, μ]
    norm_num
  have hF0 : bpdnObj A b μ x₀ = 1 := by
    rw [bpdnObj_def, compositeObj_def, bpdnSmoothObj_def, l1Norm_def,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [A, x₀, b, μ]
    norm_num
  have hF1 : bpdnObj A b μ (x₀ + α • proxDir l1Norm (bpdnGrad A b) μ τ x₀) = 7 / 16 := by
    rw [bpdnObj_def, compositeObj_def, bpdnSmoothObj_def, l1Norm_def,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, hd_eq]
    simp [A, x₀, b, μ, α]
    norm_num
  have hsuf : IsSemiMonotoneSufficientDescent (bpdnObj A b μ) R x₀
      (proxDir l1Norm (bpdnGrad A b) μ τ x₀)
      (descentMeasure (bpdnGrad A b) l1Norm μ x₀
        (proxDir l1Norm (bpdnGrad A b) μ τ x₀)) θ α := by
    rw [isSemiMonotoneSufficientDescent_iff, goldsteinQuot_def, relaxedGoldsteinQuot_def,
      hF0, hF1, hΔ_eq]
    norm_num [R, θ, α]
  have hcurv : IsSemiMonotoneCurvatureBound (bpdnObj A b μ) R x₀
      (proxDir l1Norm (bpdnGrad A b) μ τ x₀)
      (descentMeasure (bpdnGrad A b) l1Norm μ x₀
        (proxDir l1Norm (bpdnGrad A b) μ τ x₀)) L α := by
    rw [isSemiMonotoneCurvatureBound_iff, hF1, hd_norm_sq, hΔ_eq]
    norm_num [R, L, α]
  have hgain := smisga_bounded_gain A b (by norm_num) hAL (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl hd_ne (by linarith [hF0]) hsuf hcurv
  exact ⟨A, b, x₀, μ, τ, θ, L, R, α, hb_ne, by norm_num, by norm_num, by norm_num, by norm_num,
    hAL, by norm_num, le_rfl, hd_ne, by linarith [hF0], hsuf, hcurv, hgain⟩

end SmISGA

section AdaptiveEta

/-- Single update step for the adaptive nonmonotone parameter `η_k` (Section 5.2, lines 645–648):
if `‖∇f_k‖ ≤ 10⁻²`, `η_k = (2 / 3) * η_{k-1} + 1 / 100`; otherwise
`η_k = max ((99 / 100) * η_{k-1}) (1 / 2)`. -/
@[expose] def adaptiveEtaStep (gradNorm η : ℝ) : ℝ :=
  if gradNorm ≤ (1 / 100 : ℝ) then (2 / 3 : ℝ) * η + (1 / 100 : ℝ)
  else max ((99 / 100 : ℝ) * η) (1 / 2 : ℝ)

/-- Defining formula for `adaptiveEtaStep`. -/
theorem adaptiveEtaStep_def (gradNorm η : ℝ) :
    adaptiveEtaStep gradNorm η =
      if gradNorm ≤ (1 / 100 : ℝ) then (2 / 3 : ℝ) * η + (1 / 100 : ℝ)
      else max ((99 / 100 : ℝ) * η) (1 / 2 : ℝ) := rfl

/-- Adaptive nonmonotone parameter sequence `η_k` initialized at `η_0 = 1 / 2` and updated via
`adaptiveEtaStep (gradNorms (k + 1)) (η_k)`. -/
@[expose] def adaptiveEtaSeq (gradNorms : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 / 2
  | k + 1 => adaptiveEtaStep (gradNorms (k + 1)) (adaptiveEtaSeq gradNorms k)

/-- Initial value `adaptiveEtaSeq gradNorms 0 = 1 / 2`. -/
@[simp, grind =]
theorem adaptiveEtaSeq_zero (gradNorms : ℕ → ℝ) : adaptiveEtaSeq gradNorms 0 = 1 / 2 := rfl

/-- Recursive step equation for `adaptiveEtaSeq`. -/
@[simp, grind =]
theorem adaptiveEtaSeq_succ (gradNorms : ℕ → ℝ) (k : ℕ) :
    adaptiveEtaSeq gradNorms (k + 1) =
      adaptiveEtaStep (gradNorms (k + 1)) (adaptiveEtaSeq gradNorms k) := rfl

/-- Invariance of `[3 / 100, 1 / 2]` under `adaptiveEtaStep`. -/
theorem adaptiveEtaStep_mem_Icc (gradNorm : ℝ) {η : ℝ}
    (hη : η ∈ Set.Icc (3 / 100 : ℝ) (1 / 2 : ℝ)) :
    adaptiveEtaStep gradNorm η ∈ Set.Icc (3 / 100 : ℝ) (1 / 2 : ℝ) := by
  rw [adaptiveEtaStep_def]
  split_ifs
  · constructor <;> linarith [hη.1, hη.2]
  · constructor
    · exact le_trans (by norm_num) (le_max_right _ _)
    · exact max_le (by linarith [hη.2]) le_rfl

/-- For every `k : ℕ`, `adaptiveEtaSeq gradNorms k ∈ Set.Icc (3 / 100 : ℝ) (1 / 2 : ℝ)`. -/
theorem adaptiveEtaSeq_mem_Icc (gradNorms : ℕ → ℝ) (k : ℕ) :
    adaptiveEtaSeq gradNorms k ∈ Set.Icc (3 / 100 : ℝ) (1 / 2 : ℝ) := by
  induction k with
  | zero =>
    rw [adaptiveEtaSeq_zero]
    constructor <;> norm_num
  | succ k ih =>
    rw [adaptiveEtaSeq_succ]
    exact adaptiveEtaStep_mem_Icc (gradNorms (k + 1)) ih

/-- For every `k : ℕ`, `adaptiveEtaSeq gradNorms k ∈ Set.Icc (0 : ℝ) 1`. -/
theorem adaptiveEtaSeq_mem_unitIcc (gradNorms : ℕ → ℝ) (k : ℕ) :
    adaptiveEtaSeq gradNorms k ∈ Set.Icc (0 : ℝ) 1 := by
  have h := adaptiveEtaSeq_mem_Icc gradNorms k
  constructor <;> linarith [h.1, h.2]

end AdaptiveEta

section PerformanceProfiles

/-- Dolan–Moré performance ratio `r_{p, s} = t_{p, s} / min_{s' ∈ S} t_{p, s'}`. -/
@[expose] def perfRatio {P S : Type*} [Fintype S] [Nonempty S]
    (cost : P → S → ℝ) (p : P) (s : S) : ℝ :=
  cost p s /
    ((Finset.univ.image (cost p)).min' (Finset.image_nonempty.2 Finset.univ_nonempty))

/-- Defining formula for `perfRatio`. -/
theorem perfRatio_def {P S : Type*} [Fintype S] [Nonempty S]
    (cost : P → S → ℝ) (p : P) (s : S) :
    perfRatio cost p s =
      cost p s /
        ((Finset.univ.image (cost p)).min' (Finset.image_nonempty.2 Finset.univ_nonempty)) := rfl

/-- Dolan–Moré performance profile `P_s(ς) = |{p ∈ P : r_{p, s} ≤ ς}| / |P|`. -/
@[expose] def perfProfile {P S : Type*} [Fintype P] [Fintype S] [Nonempty S]
    (cost : P → S → ℝ) (s : S) (ς : ℝ) : ℝ :=
  ((Finset.univ.filter (fun p : P ↦ perfRatio cost p s ≤ ς)).card : ℝ) / (Fintype.card P : ℝ)

/-- Defining formula for `perfProfile`. -/
theorem perfProfile_def {P S : Type*} [Fintype P] [Fintype S] [Nonempty S]
    (cost : P → S → ℝ) (s : S) (ς : ℝ) :
    perfProfile cost s ς =
      ((Finset.univ.filter (fun p : P ↦ perfRatio cost p s ≤ ς)).card : ℝ) /
        (Fintype.card P : ℝ) := rfl

/-- When all solver costs are strictly positive, every performance ratio satisfies
`1 ≤ r_{p, s}`. -/
theorem one_le_perfRatio {P S : Type*} [Fintype S] [Nonempty S]
    {cost : P → S → ℝ} (hpos : ∀ p s, 0 < cost p s) (p : P) (s : S) :
    1 ≤ perfRatio cost p s := by
  rw [perfRatio_def]
  set m := (Finset.univ.image (cost p)).min' (Finset.image_nonempty.2 Finset.univ_nonempty)
  have hm_mem : m ∈ Finset.univ.image (cost p) := Finset.min'_mem _ _
  rcases Finset.mem_image.1 hm_mem with ⟨s', _, hs'⟩
  have hm_pos : 0 < m := hs' ▸ hpos p s'
  have hm_le : m ≤ cost p s :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))
  exact (one_le_div hm_pos).2 hm_le

/-- Nonnegativity of Dolan–Moré performance profiles `0 ≤ P_s(ς)`. -/
theorem perfProfile_nonneg {P S : Type*} [Fintype P] [Fintype S] [Nonempty S]
    (cost : P → S → ℝ) (s : S) (ς : ℝ) :
    0 ≤ perfProfile cost s ς := by
  rw [perfProfile_def]
  positivity

/-- Upper bound `P_s(ς) ≤ 1` for Dolan–Moré performance profiles. -/
theorem perfProfile_le_one {P S : Type*} [Fintype P] [Fintype S] [Nonempty S]
    (cost : P → S → ℝ) (s : S) (ς : ℝ) :
    perfProfile cost s ς ≤ 1 := by
  rw [perfProfile_def]
  have hcard :
      ((Finset.univ.filter (fun p : P ↦ perfRatio cost p s ≤ ς)).card : ℝ) ≤
        (Fintype.card P : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)
  exact div_le_one_of_le₀ hcard (Nat.cast_nonneg _)

/-- Monotonicity of `ς ↦ P_s(ς)` on `ℝ`. -/
theorem monotone_perfProfile {P S : Type*} [Fintype P] [Fintype S] [Nonempty S]
    (cost : P → S → ℝ) (s : S) :
    Monotone (perfProfile cost s) := by
  intro ς₁ ς₂ hς
  rw [perfProfile_def, perfProfile_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub :
      Finset.univ.filter (fun p : P ↦ perfRatio cost p s ≤ ς₁) ⊆
        Finset.univ.filter (fun p : P ↦ perfRatio cost p s ≤ ς₂) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.trans hς⟩
  exact Nat.cast_le.2 (Finset.card_le_card hsub)

/-- When all solver costs are strictly positive and `ς < 1`, `P_s(ς) = 0`. -/
theorem perfProfile_eq_zero_of_lt_one {P S : Type*} [Fintype P] [Fintype S] [Nonempty S]
    {cost : P → S → ℝ} (hpos : ∀ p s, 0 < cost p s) (s : S) {ς : ℝ} (hς : ς < 1) :
    perfProfile cost s ς = 0 := by
  rw [perfProfile_def]
  have hemp : Finset.univ.filter (fun p : P ↦ perfRatio cost p s ≤ ς) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _ hle
    linarith [one_le_perfRatio hpos p s]
  rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]

end PerformanceProfiles

section ErrataCounterexamples

/-- Counterexample showing that the step-size bound `α ≤ 1` in Theorem 1 cannot
be omitted: on `EuclideanSpace ℝ (Fin 1)` with `f(x) = -2 x_0`, `c(x) = x_0 ^ 2`, `μ = 1`,
`L = 1 / 2`, `x = 0`, `d = 1`, `R = 0`, `θ = 1 / 4`, and `α = 3 / 2 > 1`, both
`IsSemiMonotoneSufficientDescent` and `IsSemiMonotoneCurvatureBound` hold, yet
`(F(x) - F(x + α • d)) * (‖d‖ ^ 2 / Δ ^ 2) = 3 / 4 < 1 = 2 * θ / L`. -/
theorem counterexample_thm1_step_gt_one :
    ∃ (f c : EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (L μ θ R α : ℝ) (x d : EuclideanSpace ℝ (Fin 1)),
      0 < L ∧
      (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) ∧
      (∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) ∧
      ConvexOn ℝ univ c ∧
      0 ≤ μ ∧
      0 < θ ∧
      descentMeasure g c μ x d < 0 ∧
      1 < α ∧
      compositeObj f c μ x ≤ R ∧
      IsSemiMonotoneSufficientDescent (compositeObj f c μ) R x d
        (descentMeasure g c μ x d) θ α ∧
      IsSemiMonotoneCurvatureBound (compositeObj f c μ) R x d
        (descentMeasure g c μ x d) L α ∧
      ¬ (2 * θ / L ≤
          (compositeObj f c μ x - compositeObj f c μ (x + α • d)) *
            (‖d‖ ^ 2 / (descentMeasure g c μ x d) ^ 2)) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ -2 * z 0
  let c : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (z 0) ^ 2
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![-2]
  let L : ℝ := 1 / 2
  let μ : ℝ := 1
  let θ : ℝ := 1 / 4
  let R : ℝ := 0
  let α : ℝ := 3 / 2
  let x : EuclideanSpace ℝ (Fin 1) := 0
  let d : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hf_deriv : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z := by
    intro z
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hzero : (fun h : EuclideanSpace ℝ (Fin 1) ↦ f (z + h) - f z - innerSL ℝ (g z) h) = 0 := by
      ext h
      simp only [Pi.zero_apply, innerSL_apply_apply, PiLp.inner_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, RCLike.inner_apply, conj_trivial]
      change -2 * (z.ofLp 0 + h.ofLp 0) - -2 * z.ofLp 0 - h.ofLp 0 * (-2) = 0
      ring
    rw [hzero]
    exact Asymptotics.isLittleO_zero _ _
  have hg_lip : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖ := by
    intro u v
    simp only [g, sub_self, norm_zero]
    positivity
  have hc_conv : ConvexOn ℝ univ c := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [c, smul_eq_mul]
    have hcoord : (a • u + b • v) 0 = a * u 0 + b * v 0 := rfl
    rw [hcoord]
    have hdiff :
        a * (u 0) ^ 2 + b * (v 0) ^ 2 - (a * u 0 + b * v 0) ^ 2 =
          a * b * (u 0 - v 0) ^ 2 := by
      calc a * (u 0) ^ 2 + b * (v 0) ^ 2 - (a * u 0 + b * v 0) ^ 2
          = (a + b) * (a * (u 0) ^ 2 + b * (v 0) ^ 2) - (a * u 0 + b * v 0) ^ 2 := by
            rw [hab, one_mul]
        _ = a * b * (u 0 - v 0) ^ 2 := by ring
    have hnonneg : 0 ≤ a * b * (u 0 - v 0) ^ 2 := by positivity
    linarith
  have hd_norm_sq : ‖d‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [d]
  have hΔ_eq : descentMeasure g c μ x d = -1 := by
    rw [descentMeasure_def, PiLp.inner_apply]
    simp [g, c, μ, x, d]
    norm_num
  have hFx : compositeObj f c μ x = 0 := by
    simp [compositeObj_def, f, c, μ, x]
  have hFxd : compositeObj f c μ (x + α • d) = -3 / 4 := by
    simp [compositeObj_def, f, c, μ, x, d, α]
    norm_num
  have hsuf : IsSemiMonotoneSufficientDescent (compositeObj f c μ) R x d
      (descentMeasure g c μ x d) θ α := by
    rw [isSemiMonotoneSufficientDescent_iff, goldsteinQuot_def, relaxedGoldsteinQuot_def,
      hFx, hFxd, hΔ_eq]
    norm_num [R, θ, α]
  have hcurv : IsSemiMonotoneCurvatureBound (compositeObj f c μ) R x d
      (descentMeasure g c μ x d) L α := by
    rw [isSemiMonotoneCurvatureBound_iff, hFxd, hd_norm_sq, hΔ_eq]
    norm_num [R, L, α]
  have hnot : ¬ (2 * θ / L ≤
      (compositeObj f c μ x - compositeObj f c μ (x + α • d)) *
        (‖d‖ ^ 2 / (descentMeasure g c μ x d) ^ 2)) := by
    rw [hFx, hFxd, hd_norm_sq, hΔ_eq]
    norm_num [θ, L]
  exact ⟨f, c, g, L, μ, θ, R, α, x, d, by norm_num, hf_deriv, hg_lip, hc_conv, by norm_num,
    by norm_num, by linarith [hΔ_eq], by norm_num [α], by linarith [hFx], hsuf, hcurv, hnot⟩

/-- Counterexample showing that the Warth–Werner growth inequality `\label{e:th32}` alone in
Theorem 3, without the uniform upper bound `\label{e:sup}`, does not force
`‖d_k‖ → 0` when `F_k` is bounded below: `d_norm` can oscillate between `1` at even indices and
`2 ^ (-(m + 1))` at odd indices while `F_seq k ≥ 0` for all `k`. -/
theorem counterexample_thm3_oscillating_dir :
    ∃ (F_seq d_norm Δ : ℕ → ℝ),
      (∀ k : ℕ, 0 ≤ d_norm k) ∧
      (∀ k : ℕ, Δ k ≠ 0) ∧
      (∀ k : ℕ, 1 ≤ (F_seq k - F_seq (k + 1)) * (d_norm k ^ 2 / (Δ k) ^ 2)) ∧
      (∀ k : ℕ, d_norm (k + 1) ^ 2 *
        (d_norm (k + 1) ^ 2 / |Δ (k + 1)| ^ 2 - d_norm k ^ 2 / |Δ k| ^ 2) ≤ 1) ∧
      (∀ k : ℕ, 0 ≤ F_seq k) ∧
      (¬ Filter.Tendsto F_seq Filter.atTop Filter.atBot) ∧
      (∀ m : ℕ, d_norm (2 * m) = 1) ∧
      (¬ Filter.Tendsto d_norm Filter.atTop (nhds 0)) := by
  let F_seq : ℕ → ℝ := fun k ↦
    if Even k then 4 * (1 / 4 : ℝ) ^ (k / 2) else 3 * (1 / 4 : ℝ) ^ (k / 2)
  let d_norm : ℕ → ℝ := fun k ↦
    if Even k then 1 else (1 / 2 : ℝ) ^ (k / 2 + 1)
  let Δ : ℕ → ℝ := fun k ↦
    if Even k then -((1 / 2 : ℝ) ^ (k / 2)) else -((1 / 2 : ℝ) ^ (2 * (k / 2 + 1)))
  have hratio_even (m : ℕ) : d_norm (2 * m) ^ 2 / (Δ (2 * m)) ^ 2 = (4 : ℝ) ^ m := by
    have hev : Even (2 * m) := even_two_mul m
    simp only [d_norm, Δ, ite_eq_left_iff.mpr (fun h ↦ (h hev).elim),
      Nat.mul_div_cancel_left m two_pos]
    have hpow : (((1 / 2 : ℝ) ^ m) ^ 2)⁻¹ = (4 : ℝ) ^ m := by
      rw [← pow_mul, one_div, inv_pow, inv_inv, mul_comm, pow_mul]
      norm_num
    calc (1 : ℝ) ^ 2 / (-((1 / 2 : ℝ) ^ m)) ^ 2
        = (((1 / 2 : ℝ) ^ m) ^ 2)⁻¹ := by ring
      _ = (4 : ℝ) ^ m := hpow
  have hratio_odd (m : ℕ) : d_norm (2 * m + 1) ^ 2 / (Δ (2 * m + 1)) ^ 2 = (4 : ℝ) ^ (m + 1) := by
    have hodd : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
    have hdiv : (2 * m + 1) / 2 = m := by omega
    simp only [d_norm, Δ, ite_eq_right_iff.mpr (fun h ↦ (hodd h).elim), hdiv]
    rw [neg_sq, ← pow_mul, mul_comm (m + 1) 2, pow_mul]
    have hq : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
    rw [hq, sq, div_mul_eq_div_div, div_self (by positivity), one_div, ← inv_pow, one_div, inv_inv]
  have hgain : ∀ k : ℕ, 1 ≤ (F_seq k - F_seq (k + 1)) * (d_norm k ^ 2 / (Δ k) ^ 2) := by
    intro k
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : m + m = 2 * m := by ring
      rw [hm]
      have hev : Even (2 * m) := even_two_mul m
      have hodd : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
      have hdiv0 : (2 * m) / 2 = m := Nat.mul_div_cancel_left m two_pos
      have hdiv1 : (2 * m + 1) / 2 = m := by omega
      have hsub : F_seq (2 * m) - F_seq (2 * m + 1) = (1 / 4 : ℝ) ^ m := by
        simp only [F_seq, ite_eq_left_iff.mpr (fun h ↦ (h hev).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hodd h).elim), hdiv0, hdiv1]
        ring
      rw [hsub, hratio_even m, ← mul_pow]
      norm_num
    · have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by ring⟩
      have hodd : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
      have hdiv1 : (2 * m + 1) / 2 = m := by omega
      have hdiv2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have hsub : F_seq (2 * m + 1) - F_seq (2 * m + 1 + 1) = 2 * (1 / 4 : ℝ) ^ m := by
        simp only [F_seq, ite_eq_right_iff.mpr (fun h ↦ (hodd h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hev).elim), hdiv1, hdiv2, pow_succ]
        ring
      rw [hsub, hratio_odd m, pow_succ,
        show 2 * (1 / 4 : ℝ) ^ m * ((4 : ℝ) ^ m * 4) = 8 * ((1 / 4 : ℝ) * 4) ^ m by
          rw [mul_pow]; ring]
      norm_num
  have hww : ∀ k : ℕ, d_norm (k + 1) ^ 2 *
      (d_norm (k + 1) ^ 2 / |Δ (k + 1)| ^ 2 - d_norm k ^ 2 / |Δ k| ^ 2) ≤ 1 := by
    intro k
    simp only [sq_abs]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : m + m = 2 * m := by ring
      rw [hm]
      have hodd : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
      have hdiv1 : (2 * m + 1) / 2 = m := by omega
      have hd1 : d_norm (2 * m + 1) ^ 2 = (1 / 4 : ℝ) ^ (m + 1) := by
        simp only [d_norm, ite_eq_right_iff.mpr (fun h ↦ (hodd h).elim), hdiv1]
        rw [← pow_mul, mul_comm (m + 1) 2, pow_mul]
        norm_num
      rw [hratio_odd m, hratio_even m, hd1, mul_sub, ← mul_pow, pow_succ,
        show (1 / 4 : ℝ) ^ (m + 1) * (4 : ℝ) ^ m =
          (1 / 4 : ℝ) * ((1 / 4 : ℝ) * 4) ^ m by rw [mul_pow]; ring]
      norm_num
    · have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by ring⟩
      have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
      rw [h2] at hev ⊢
      have hd2 : d_norm (2 * (m + 1)) ^ 2 = 1 := by
        simp [d_norm, ite_eq_left_iff.mpr (fun h ↦ (h hev).elim)]
      rw [hratio_even (m + 1), hratio_odd m, hd2]
      norm_num
  have hF_nonneg : ∀ k : ℕ, 0 ≤ F_seq k := by
    intro k
    dsimp only [F_seq]
    split_ifs <;> positivity
  have hnot_bot : ¬ Filter.Tendsto F_seq Filter.atTop Filter.atBot := by
    intro hbot
    obtain ⟨k, hk⟩ := Filter.tendsto_atTop_atBot.1 hbot (-1)
    exact absurd (hF_nonneg k) (not_le.2 (lt_of_le_of_lt (hk k le_rfl) (by norm_num)))
  have hd_even : ∀ m : ℕ, d_norm (2 * m) = 1 := fun m ↦ by
    simp [d_norm, ite_eq_left_iff.mpr (fun h ↦ (h (even_two_mul m)).elim)]
  have hnot_zero : ¬ Filter.Tendsto d_norm Filter.atTop (nhds 0) := by
    intro hlim
    have h2 : Filter.Tendsto (fun m : ℕ ↦ 2 * m) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun m hm ↦ by omega⟩
    have hsub : Filter.Tendsto (fun m : ℕ ↦ d_norm (2 * m)) Filter.atTop (nhds 0) :=
      hlim.comp h2
    simp only [hd_even] at hsub
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hsub
    norm_num at h10
  refine ⟨F_seq, d_norm, Δ, ?_, ?_, hgain, hww, hF_nonneg, hnot_bot, hd_even, hnot_zero⟩
  · intro k
    dsimp only [d_norm]
    split_ifs <;> positivity
  · intro k
    dsimp only [Δ]
    split_ifs
    · exact neg_ne_zero.2 (by positivity)
    · exact neg_ne_zero.2 (by positivity)

end ErrataCounterexamples

end Papers.arxiv_2503_13099
