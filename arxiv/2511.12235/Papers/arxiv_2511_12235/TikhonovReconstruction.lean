module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Josef Simbrunner, Clemens Krenn, Martin Zach,
and Andreas Habring, "Computation of a Consistent System Matrix for Cone-beam Computed Tomography",
arXiv:2511.12235 (v1), https://arxiv.org/abs/2511.12235. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2511_12235/README.md.
-/

public import PaperLib.Optimization.FirstOrder.RestartedFastGradient

/-!
# Tikhonov-Regularized Computed Tomography Reconstruction and Nesterov Acceleration

This module formalizes the variational reconstruction framework and numerical optimization setup of
Section IV of Josef Simbrunner, Clemens Krenn, Martin Zach, and Andreas Habring,
*"Computation of a Consistent System Matrix for Cone-beam Computed Tomography"* (`arXiv:2511.12235`,
v1). Given a finite-dimensional system matrix $W \in \mathbb{R}^{I \times J}$, sinogram projection
data $p \in \mathbb{R}^I$, and regularization parameter $\lambda > 0$, image reconstruction solves
the strictly convex Tikhonov-regularized least-squares problem
$$
  u^\star \in \mathrm{arg\,min}_{u \in \mathbb{R}^J} F(u)
    := \frac{1}{2} \|W u - p\|_2^2 + \frac{\lambda}{2} \|u\|_2^2
$$
via Nesterov's accelerated gradient descent (`NAG`, specialized from `TauCeti.fistaX` with zero
nonsmooth regularizer) after normalizing $W$ by its Euclidean operator (spectral) norm, terminating
once $\|\nabla F(u_k)\|_2^2 < \tau$ (with default threshold $\tau = 10^{-9}$).

## Main declarations

* `Papers.arxiv_2511_12235.tikhonovCTLinearOp`, `Papers.arxiv_2511_12235.tikhonovCTBackprojOp`,
  `Papers.arxiv_2511_12235.inner_tikhonovCTLinearOp_eq_backproj`,
  `Papers.arxiv_2511_12235.adjoint_tikhonovCTLinearOp`,
  `adjointMismatch_tikhonovCTLinearOp_eq_zero`: continuous linear forward projection
  $u \mapsto W u$ and transpose backprojection $p \mapsto W^\top p$ on Euclidean spaces without
  `DecidableEq` assumptions, with exact Hilbert adjointness and identically zero adjoint mismatch
  $|\langle W u, p\rangle - \langle u, W^\top p\rangle| = 0$.
* `Papers.arxiv_2511_12235.tikhonovCTObj`, `Papers.arxiv_2511_12235.tikhonovCTGrad`,
  `hasFDerivAt_tikhonovCTObj`, `tikhonovCTObj_add_eq`,
  `norm_tikhonovCTGrad_sub_le`, `hasLipschitzGrad_tikhonovCTObj`:
  Tikhonov CT objective, explicit gradient $W^\top(W u - p) + \lambda u$, Fréchet derivative,
  exact second-order Taylor identity, and $(\|W\|_2^2 + \lambda)$-Lipschitz gradient smoothness.
* `Papers.arxiv_2511_12235.tikhonovCTObj_add_sub_eq_of_grad_eq_zero`,
  `Papers.arxiv_2511_12235.forall_tikhonovCTObj_le_iff_grad_eq_zero`,
  `existsUnique_isMin_tikhonovCTObj`, `tikhonovCTMinimizer`:
  exact quadratic optimality identity, normal-equation characterization, and existence and
  uniqueness of the global minimizer $u^\star$ for $\lambda > 0$.
* `Papers.arxiv_2511_12235.spectralNormalizeMatrix`,
  `Papers.arxiv_2511_12235.norm_tikhonovCTLinearOp_spectralNormalizeMatrix_le_one`,
  `Papers.arxiv_2511_12235.norm_tikhonovCTLinearOp_spectralNormalizeMatrix_eq_one`,
  `Papers.arxiv_2511_12235.hasLipschitzGrad_tikhonovCTObj_spectralNormalizeMatrix`: spectral-norm
  normalization $\widehat{W} = \|W\|_2^{-1} W$, unit operator norm for $W \neq 0$, and uniform
  $(1 + \lambda)$-smoothness across discretization methods.
* `Papers.arxiv_2511_12235.mul_norm_sub_tikhonovCTMinimizer_le_norm_grad`,
  `Papers.arxiv_2511_12235.tikhonovCTObj_sub_minimizer_le_norm_grad_sq_div`,
  `Papers.arxiv_2511_12235.norm_sub_tikhonovCTMinimizer_sq_lt_of_norm_grad_sq_lt`,
  `tikhonovCTObj_sub_minimizer_lt_of_norm_grad_sq_lt`: a posteriori reconstruction
  distance and objective suboptimality certificates implied by $\|\nabla F(u)\|_2^2 < \tau$.
* `nagIterates`, `tikhonovCTObj_nagIterates_succ_sub_le`,
  `Papers.arxiv_2511_12235.tikhonovCTObj_nagIterates_sub_le`,
  `Papers.arxiv_2511_12235.norm_nagIterates_sub_minimizer_sq_le`,
  `Papers.arxiv_2511_12235.norm_tikhonovCTGrad_nagIterates_sq_le`,
  `exists_norm_tikhonovCTGrad_nagIterates_sq_lt`: Nesterov accelerated gradient
  trajectory, $O(1 / (k + 1)^2)$ objective, iterate, and squared-gradient convergence rates, and
  finite-step termination for every tolerance $\tau > 0$ (including $\tau = 10^{-9}$).

## Source correspondence

Read against `tmi.tex`, Section IV (lines 1197–1205):

* `\label{eq:exp_tikh}` (lines 1200–1203): `Papers.arxiv_2511_12235.tikhonovCTObj`,
  `Papers.arxiv_2511_12235.tikhonovCTGrad`, `Papers.arxiv_2511_12235.hasFDerivAt_tikhonovCTObj`,
  `tikhonovCTObj_add_eq`, `existsUnique_isMin_tikhonovCTObj`,
  `Papers.arxiv_2511_12235.tikhonovCTMinimizer`.
* Section IV optimization protocol, spectral normalization, and stopping criterion
  $\|\nabla F(u_k)\|_2^2 < 10^{-9}$ (line 1204): `spectralNormalizeMatrix`,
  `Papers.arxiv_2511_12235.norm_tikhonovCTLinearOp_spectralNormalizeMatrix_le_one`,
  `Papers.arxiv_2511_12235.norm_tikhonovCTLinearOp_spectralNormalizeMatrix_eq_one`,
  `Papers.arxiv_2511_12235.hasLipschitzGrad_tikhonovCTObj_spectralNormalizeMatrix`,
  `Papers.arxiv_2511_12235.norm_sub_tikhonovCTMinimizer_sq_lt_of_norm_grad_sq_lt`,
  `Papers.arxiv_2511_12235.tikhonovCTObj_sub_minimizer_lt_of_norm_grad_sq_lt`,
  `nagIterates`, `tikhonovCTObj_nagIterates_sub_le`,
  `Papers.arxiv_2511_12235.norm_nagIterates_sub_minimizer_sq_le`,
  `Papers.arxiv_2511_12235.exists_norm_tikhonovCTGrad_nagIterates_sq_lt`,
  `Papers.arxiv_2511_12235.exists_nagIterates_stopping_one_e_neg_nine`.
* Section IV, Footnote 5 exact matrix-transpose adjointness vs numerical mismatch (line 1204):
  `Papers.arxiv_2511_12235.tikhonovCTLinearOp`, `Papers.arxiv_2511_12235.tikhonovCTBackprojOp`,
  `inner_tikhonovCTLinearOp_eq_backproj`, `adjoint_tikhonovCTLinearOp`,
  `Papers.arxiv_2511_12235.adjointMismatch_tikhonovCTLinearOp_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Metric Set
open scoped Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2511_12235

open Optimization

/-! ### Forward projection, transpose backprojection, and exact adjointness -/

section ForwardOp

variable {I J : Type*} [Fintype J]

/-- Continuous linear forward-projection operator `EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ I`
associated with a CT system matrix `W : Matrix I J ℝ`, mapping `u` to
`WithLp.toLp 2 (W.mulVec u.ofLp)` without requiring `DecidableEq` on `I` or `J`. -/
def tikhonovCTLinearOp (W : Matrix I J ℝ) :
    EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ I where
  toLinearMap :=
    { toFun := fun u ↦ WithLp.toLp 2 (W.mulVec u.ofLp)
      map_add' := fun u v ↦ by
        rw [WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add]
      map_smul' := fun c u ↦ by
        rw [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul, RingHom.id_apply] }
  cont := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    dsimp only [Matrix.mulVec, dotProduct]
    fun_prop

/-- Defining formula for `Papers.arxiv_2511_12235.tikhonovCTLinearOp` on vectors. -/
theorem tikhonovCTLinearOp_def (W : Matrix I J ℝ) (u : EuclideanSpace ℝ J) :
    tikhonovCTLinearOp W u = WithLp.toLp 2 (W.mulVec u.ofLp) := rfl

/-- Evaluation of `Papers.arxiv_2511_12235.tikhonovCTLinearOp` on `u : EuclideanSpace ℝ J`. -/
@[simp, grind =] theorem tikhonovCTLinearOp_apply (W : Matrix I J ℝ) (u : EuclideanSpace ℝ J) :
    tikhonovCTLinearOp W u = WithLp.toLp 2 (W.mulVec u.ofLp) := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2511_12235.tikhonovCTLinearOp`. -/
@[simp, grind =] theorem ofLp_tikhonovCTLinearOp (W : Matrix I J ℝ) (u : EuclideanSpace ℝ J)
    (i : I) : (tikhonovCTLinearOp W u).ofLp i = (W.mulVec u.ofLp) i := rfl

/-- The zero system matrix induces the zero continuous linear operator. -/
@[simp, grind =] theorem tikhonovCTLinearOp_zero :
    tikhonovCTLinearOp (0 : Matrix I J ℝ) = 0 := by
  ext u i; simp [Matrix.zero_mulVec]

/-- Pointwise scalar multiplication of system matrices commutes with `tikhonovCTLinearOp`. -/
theorem tikhonovCTLinearOp_smul_apply (c : ℝ) (W : Matrix I J ℝ) (u : EuclideanSpace ℝ J) :
    tikhonovCTLinearOp (c • W) u = c • tikhonovCTLinearOp W u := by
  ext i; simp [Matrix.smul_mulVec]

/-- The continuous linear operator `tikhonovCTLinearOp W` vanishes if and only if `W = 0`. -/
@[simp, grind =] theorem tikhonovCTLinearOp_eq_zero_iff {W : Matrix I J ℝ} :
    tikhonovCTLinearOp W = 0 ↔ W = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, tikhonovCTLinearOp_zero]⟩
  classical
  ext i j
  let ej : EuclideanSpace ℝ J := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have heval : (tikhonovCTLinearOp W ej).ofLp i = 0 := by rw [h]; rfl
  simpa [ej, Matrix.mulVec, dotProduct, Pi.single_apply] using heval

end ForwardOp

section BackprojOp

variable {I J : Type*} [Fintype I]

/-- Continuous linear backprojection operator `EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ J`
defined as `tikhonovCTLinearOp Wᵀ` (`p ↦ Wᵀ p`). -/
def tikhonovCTBackprojOp (W : Matrix I J ℝ) : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ J :=
  tikhonovCTLinearOp Wᵀ

/-- Defining formula for `Papers.arxiv_2511_12235.tikhonovCTBackprojOp`. -/
theorem tikhonovCTBackprojOp_def (W : Matrix I J ℝ) :
    tikhonovCTBackprojOp W = tikhonovCTLinearOp Wᵀ := rfl

/-- Evaluation of `Papers.arxiv_2511_12235.tikhonovCTBackprojOp` on sinogram data `p`. -/
@[simp, grind =] theorem tikhonovCTBackprojOp_apply (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) :
    tikhonovCTBackprojOp W p = WithLp.toLp 2 (Wᵀ.mulVec p.ofLp) := rfl

/-- The zero system matrix induces the zero backprojection operator. -/
@[simp, grind =] theorem tikhonovCTBackprojOp_zero :
    tikhonovCTBackprojOp (0 : Matrix I J ℝ) = 0 := by
  rw [tikhonovCTBackprojOp_def, Matrix.transpose_zero, tikhonovCTLinearOp_zero]

end BackprojOp

section Adjointness

variable {I J : Type*} [Fintype I] [Fintype J]

/-- **Exact Forward/Backprojection Adjoint Identity** (Section IV, Footnote 5): for every image
vector `u : EuclideanSpace ℝ J` and sinogram `p : EuclideanSpace ℝ I`,
`⟪tikhonovCTLinearOp W u, p⟫ = ⟪u, tikhonovCTBackprojOp W p⟫`. -/
theorem inner_tikhonovCTLinearOp_eq_backproj (W : Matrix I J ℝ) (u : EuclideanSpace ℝ J)
    (p : EuclideanSpace ℝ I) :
    ⟪tikhonovCTLinearOp W u, p⟫ = ⟪u, tikhonovCTBackprojOp W p⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [tikhonovCTLinearOp_apply, tikhonovCTBackprojOp_apply, WithLp.ofLp_toLp,
    RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Operator norm homogeneity `‖tikhonovCTLinearOp (c • W)‖ = |c| * ‖tikhonovCTLinearOp W‖`. -/
theorem norm_tikhonovCTLinearOp_smul (c : ℝ) (W : Matrix I J ℝ) :
    ‖tikhonovCTLinearOp (c • W)‖ = |c| * ‖tikhonovCTLinearOp W‖ := by
  have heq : tikhonovCTLinearOp (c • W) = c • tikhonovCTLinearOp W := by
    ext u i
    simp [Matrix.smul_mulVec]
  rw [heq, norm_smul, Real.norm_eq_abs]

/-- The Hilbert-space adjoint of `tikhonovCTLinearOp W` is `tikhonovCTBackprojOp W`. -/
@[simp, grind =]
theorem adjoint_tikhonovCTLinearOp (W : Matrix I J ℝ) :
    ContinuousLinearMap.adjoint (tikhonovCTLinearOp W) = tikhonovCTBackprojOp W := by
  ext p : 1
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_tikhonovCTLinearOp_eq_backproj]

/-- The operator norm of `tikhonovCTBackprojOp W` equals the operator norm of
`tikhonovCTLinearOp W`. -/
@[simp, grind =]
theorem norm_tikhonovCTBackprojOp (W : Matrix I J ℝ) :
    ‖tikhonovCTBackprojOp W‖ = ‖tikhonovCTLinearOp W‖ := by
  rw [← adjoint_tikhonovCTLinearOp, ContinuousLinearMap.adjoint.norm_map]

/-- When forward projection and backprojection are defined consistently from the same system
matrix `W` via `W` and `Wᵀ`, the adjointness discrepancy `|⟪W u, p⟫ - ⟪u, Wᵀ p⟫|` vanishes
identically for all `u` and `p`. -/
@[grind =]
theorem adjointMismatch_tikhonovCTLinearOp_eq_zero (W : Matrix I J ℝ) (u : EuclideanSpace ℝ J)
    (p : EuclideanSpace ℝ I) :
    |⟪tikhonovCTLinearOp W u, p⟫ - ⟪u, tikhonovCTBackprojOp W p⟫| = 0 := by
  rw [inner_tikhonovCTLinearOp_eq_backproj, sub_self, abs_zero]

end Adjointness

/-! ### Tikhonov CT objective, gradient, Taylor expansion, and Lipschitz smoothness -/

section ObjectiveAndGradient

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Tikhonov-regularized CT reconstruction objective:
`F(u) = (1 / 2) * ‖W u - p‖₂² + (lam / 2) * ‖u‖₂²`. -/
def tikhonovCTObj (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) (lam : ℝ)
    (u : EuclideanSpace ℝ J) : ℝ :=
  (1 / 2 : ℝ) * ‖tikhonovCTLinearOp W u - p‖ ^ 2 + (lam / 2) * ‖u‖ ^ 2

/-- Defining formula for `Papers.arxiv_2511_12235.tikhonovCTObj`. -/
theorem tikhonovCTObj_def (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) (lam : ℝ)
    (u : EuclideanSpace ℝ J) :
    tikhonovCTObj W p lam u =
      (1 / 2 : ℝ) * ‖tikhonovCTLinearOp W u - p‖ ^ 2 + (lam / 2) * ‖u‖ ^ 2 := rfl

/-- Decomposition of `tikhonovCTObj` into `Optimization.leastSquaresObj` plus quadratic Tikhonov
regularization. -/
theorem tikhonovCTObj_eq_leastSquaresObj_add (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I)
    (lam : ℝ) (u : EuclideanSpace ℝ J) :
    tikhonovCTObj W p lam u =
      leastSquaresObj (tikhonovCTLinearOp W) p u + (lam / 2) * ‖u‖ ^ 2 := rfl

/-- Value of `tikhonovCTObj` at the zero image `u = 0`. -/
@[simp, grind =] theorem tikhonovCTObj_zero (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) (lam : ℝ) :
    tikhonovCTObj W p lam 0 = (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
  simp [tikhonovCTObj_def]

/-- For `0 ≤ lam`, `tikhonovCTObj W p lam` is everywhere nonnegative. -/
theorem tikhonovCTObj_nonneg (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) {lam : ℝ}
    (hlam : 0 ≤ lam) (u : EuclideanSpace ℝ J) :
    0 ≤ tikhonovCTObj W p lam u := by
  rw [tikhonovCTObj_def]; positivity

/-- Global continuity of `tikhonovCTObj W p lam`. -/
theorem continuous_tikhonovCTObj (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) (lam : ℝ) :
    Continuous (tikhonovCTObj W p lam) := by
  unfold tikhonovCTObj; fun_prop

/-- Euclidean gradient of the Tikhonov CT objective:
`∇F(u) = Wᵀ (W u - p) + lam • u`. -/
def tikhonovCTGrad (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) (lam : ℝ)
    (u : EuclideanSpace ℝ J) : EuclideanSpace ℝ J :=
  tikhonovCTBackprojOp W (tikhonovCTLinearOp W u - p) + lam • u

/-- Defining formula for `Papers.arxiv_2511_12235.tikhonovCTGrad`. -/
theorem tikhonovCTGrad_def (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) (lam : ℝ)
    (u : EuclideanSpace ℝ J) :
    tikhonovCTGrad W p lam u =
      tikhonovCTBackprojOp W (tikhonovCTLinearOp W u - p) + lam • u := rfl

/-- Gradient of `tikhonovCTObj` at `u = 0`: `∇F(0) = -Wᵀ p`. -/
@[simp, grind =] theorem tikhonovCTGrad_zero (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) (lam : ℝ) :
    tikhonovCTGrad W p lam 0 = -tikhonovCTBackprojOp W p := by
  rw [tikhonovCTGrad_def, map_zero, zero_sub, map_neg, smul_zero, add_zero]

/-- Affine difference identity for `tikhonovCTGrad`:
`∇F(u) - ∇F(v) = Wᵀ (W (u - v)) + lam • (u - v)`. -/
theorem tikhonovCTGrad_sub_eq (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) (lam : ℝ)
    (u v : EuclideanSpace ℝ J) :
    tikhonovCTGrad W p lam u - tikhonovCTGrad W p lam v =
      tikhonovCTBackprojOp W (tikhonovCTLinearOp W (u - v)) + lam • (u - v) := by
  rw [tikhonovCTGrad_def, tikhonovCTGrad_def, add_sub_add_comm, ← map_sub,
    sub_sub_sub_cancel_right, ← map_sub, ← smul_sub]

/-- **Exact Fréchet Derivative of the Tikhonov CT Objective**:
at every `u : EuclideanSpace ℝ J`, `tikhonovCTObj W p lam` has Fréchet derivative
`InnerProductSpace.toDual ℝ (EuclideanSpace ℝ J) (tikhonovCTGrad W p lam u)`. -/
theorem hasFDerivAt_tikhonovCTObj (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) (lam : ℝ)
    (u : EuclideanSpace ℝ J) :
    HasFDerivAt (tikhonovCTObj W p lam)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ J) (tikhonovCTGrad W p lam u)) u := by
  have hls := (hasLipschitzGrad_leastSquaresObj (tikhonovCTLinearOp W) p).hasFDerivAt u
  have hreg := ((TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ J)).hasFDerivAt
    u).const_mul lam
  have hsum : HasFDerivAt
      (fun v : EuclideanSpace ℝ J ↦
        leastSquaresObj (tikhonovCTLinearOp W) p v + lam * (‖v‖ ^ 2 / 2))
      (innerSL ℝ ((tikhonovCTLinearOp W).adjoint (tikhonovCTLinearOp W u - p)) +
        lam • innerSL ℝ (id u)) u := hls.add hreg
  have hfun : tikhonovCTObj W p lam =
      fun v : EuclideanSpace ℝ J ↦
        leastSquaresObj (tikhonovCTLinearOp W) p v + lam * (‖v‖ ^ 2 / 2) := by
    ext v
    rw [tikhonovCTObj_eq_leastSquaresObj_add]
    ring
  rw [hfun]
  refine hsum.congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    id_eq, smul_eq_mul, adjoint_tikhonovCTLinearOp, tikhonovCTGrad_def, inner_add_left,
    real_inner_smul_left]

/-- **Exact Second-Order Taylor Identity**: for all
`u h : EuclideanSpace ℝ J`,
`F(u + h) = F(u) + ⟪∇F(u), h⟫ + (1 / 2) * ‖W h‖₂² + (lam / 2) * ‖h‖₂²`. -/
theorem tikhonovCTObj_add_eq (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) (lam : ℝ)
    (u h : EuclideanSpace ℝ J) :
    tikhonovCTObj W p lam (u + h) =
      tikhonovCTObj W p lam u + ⟪tikhonovCTGrad W p lam u, h⟫ +
        (1 / 2 : ℝ) * ‖tikhonovCTLinearOp W h‖ ^ 2 + (lam / 2) * ‖h‖ ^ 2 := by
  rw [tikhonovCTObj_def, tikhonovCTObj_def, tikhonovCTGrad_def]
  have hres : tikhonovCTLinearOp W (u + h) - p =
      (tikhonovCTLinearOp W u - p) + tikhonovCTLinearOp W h := by
    rw [map_add]
    abel
  have hinner : ⟪tikhonovCTLinearOp W u - p, tikhonovCTLinearOp W h⟫ =
      ⟪tikhonovCTBackprojOp W (tikhonovCTLinearOp W u - p), h⟫ := by
    rw [real_inner_comm, inner_tikhonovCTLinearOp_eq_backproj, real_inner_comm]
  rw [hres, norm_add_sq_real, norm_add_sq_real u h, hinner, inner_add_left, real_inner_smul_left]
  ring

/-- Global `(‖tikhonovCTLinearOp W‖ ^ 2 + lam)`-Lipschitz bound on `tikhonovCTGrad W p lam`
for `0 ≤ lam`. -/
theorem norm_tikhonovCTGrad_sub_le (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) {lam : ℝ}
    (hlam : 0 ≤ lam) (u v : EuclideanSpace ℝ J) :
    ‖tikhonovCTGrad W p lam u - tikhonovCTGrad W p lam v‖ ≤
      (‖tikhonovCTLinearOp W‖ ^ 2 + lam) * ‖u - v‖ := by
  rw [tikhonovCTGrad_sub_eq]
  have hW : ‖tikhonovCTBackprojOp W (tikhonovCTLinearOp W (u - v))‖ ≤
      ‖tikhonovCTLinearOp W‖ ^ 2 * ‖u - v‖ := by
    calc ‖tikhonovCTBackprojOp W (tikhonovCTLinearOp W (u - v))‖
        ≤ ‖tikhonovCTBackprojOp W‖ * ‖tikhonovCTLinearOp W (u - v)‖ :=
          (tikhonovCTBackprojOp W).le_opNorm _
      _ ≤ ‖tikhonovCTBackprojOp W‖ * (‖tikhonovCTLinearOp W‖ * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left ((tikhonovCTLinearOp W).le_opNorm _) (norm_nonneg _)
      _ = ‖tikhonovCTLinearOp W‖ ^ 2 * ‖u - v‖ := by
          rw [norm_tikhonovCTBackprojOp, sq, mul_assoc]
  calc ‖tikhonovCTBackprojOp W (tikhonovCTLinearOp W (u - v)) + lam • (u - v)‖
      ≤ ‖tikhonovCTBackprojOp W (tikhonovCTLinearOp W (u - v))‖ + ‖lam • (u - v)‖ :=
        norm_add_le _ _
    _ ≤ ‖tikhonovCTLinearOp W‖ ^ 2 * ‖u - v‖ + lam * ‖u - v‖ := by
        rw [norm_smul, Real.norm_of_nonneg hlam]
        linarith
    _ = (‖tikhonovCTLinearOp W‖ ^ 2 + lam) * ‖u - v‖ := by ring

/-- Bundled `LipschitzWith` continuity of `tikhonovCTGrad W p lam` with constant
`Real.toNNReal (‖tikhonovCTLinearOp W‖ ^ 2 + lam)` for `0 ≤ lam`. -/
theorem lipschitzWith_tikhonovCTGrad (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    LipschitzWith (Real.toNNReal (‖tikhonovCTLinearOp W‖ ^ 2 + lam))
      (tikhonovCTGrad W p lam) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have hL : 0 ≤ ‖tikhonovCTLinearOp W‖ ^ 2 + lam := by positivity
  simpa only [dist_eq_norm, Real.coe_toNNReal _ hL] using
    norm_tikhonovCTGrad_sub_le W p hlam u v

/-- Coordinate-free `(‖tikhonovCTLinearOp W‖ ^ 2 + lam)`-smoothness (`TauCeti.HasLipschitzGrad`)
of `tikhonovCTObj W p lam` for `0 ≤ lam`. -/
theorem hasLipschitzGrad_tikhonovCTObj (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    TauCeti.HasLipschitzGrad (‖tikhonovCTLinearOp W‖ ^ 2 + lam)
      (tikhonovCTObj W p lam) (tikhonovCTGrad W p lam) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by positivity, fun u ↦ ?_, norm_tikhonovCTGrad_sub_le W p hlam⟩
  refine (hasFDerivAt_tikhonovCTObj W p lam u).congr_fderiv ?_
  ext h
  rfl

/-- Global convexity of `tikhonovCTObj W p lam` on `EuclideanSpace ℝ J` for `0 ≤ lam`. -/
theorem convexOn_tikhonovCTObj (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ConvexOn ℝ univ (tikhonovCTObj W p lam) := by
  refine TauCeti.convexOn_univ_of_forall_add_inner_le (g := tikhonovCTGrad W p lam) fun u v ↦ ?_
  have hexp := tikhonovCTObj_add_eq W p lam u (v - u)
  rw [add_sub_cancel] at hexp
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖tikhonovCTLinearOp W (v - u)‖ ^ 2 := by positivity
  have h2 : 0 ≤ (lam / 2) * ‖v - u‖ ^ 2 := by positivity
  linarith

end ObjectiveAndGradient

/-! ### Strong convexity, normal equations, unique minimizer, and spectral normalization -/

section MinimizerAndNormalization

variable {I J : Type*} [Fintype I] [Fintype J]

/-- **Exact Optimality / Strong-Convexity Identity**: if
`tikhonovCTGrad W p lam uStar = 0`, then for every perturbation `h : EuclideanSpace ℝ J`,
`F(uStar + h) - F(uStar) = (1 / 2) * ‖W h‖₂² + (lam / 2) * ‖h‖₂²`. -/
theorem tikhonovCTObj_add_sub_eq_of_grad_eq_zero {W : Matrix I J ℝ} {p : EuclideanSpace ℝ I}
    {lam : ℝ} {uStar : EuclideanSpace ℝ J} (hgrad : tikhonovCTGrad W p lam uStar = 0)
    (h : EuclideanSpace ℝ J) :
    tikhonovCTObj W p lam (uStar + h) - tikhonovCTObj W p lam uStar =
      (1 / 2 : ℝ) * ‖tikhonovCTLinearOp W h‖ ^ 2 + (lam / 2) * ‖h‖ ^ 2 := by
  have hexp := tikhonovCTObj_add_eq W p lam uStar h
  rw [hgrad, inner_zero_left, add_zero] at hexp
  linarith

/-- Point-difference form of the exact optimality identity at a stationary point `uStar`:
`F(u) - F(uStar) = (1 / 2) * ‖W (u - uStar)‖₂² + (lam / 2) * ‖u - uStar‖₂²`. -/
theorem tikhonovCTObj_sub_eq_of_grad_eq_zero {W : Matrix I J ℝ} {p : EuclideanSpace ℝ I}
    {lam : ℝ} {uStar : EuclideanSpace ℝ J} (hgrad : tikhonovCTGrad W p lam uStar = 0)
    (u : EuclideanSpace ℝ J) :
    tikhonovCTObj W p lam u - tikhonovCTObj W p lam uStar =
      (1 / 2 : ℝ) * ‖tikhonovCTLinearOp W (u - uStar)‖ ^ 2 + (lam / 2) * ‖u - uStar‖ ^ 2 := by
  simpa only [add_sub_cancel] using tikhonovCTObj_add_sub_eq_of_grad_eq_zero hgrad (u - uStar)

/-- Normal-equation characterization of stationarity: `∇F(uStar) = 0` holds if and only if
`Wᵀ (W uStar) + lam • uStar = Wᵀ p`. -/
theorem tikhonovCTGrad_eq_zero_iff {W : Matrix I J ℝ} {p : EuclideanSpace ℝ I} {lam : ℝ}
    {uStar : EuclideanSpace ℝ J} :
    tikhonovCTGrad W p lam uStar = 0 ↔
      tikhonovCTBackprojOp W (tikhonovCTLinearOp W uStar) + lam • uStar =
        tikhonovCTBackprojOp W p := by
  rw [tikhonovCTGrad_def, map_sub]
  constructor <;> intro h
  · exact eq_of_sub_eq_zero (by simpa [sub_add_eq_add_sub] using h)
  · rw [sub_add_eq_add_sub, h, sub_self]

/-- For `0 ≤ lam`, `uStar` globally minimizes `tikhonovCTObj W p lam` if and only if
`tikhonovCTGrad W p lam uStar = 0`. -/
theorem forall_tikhonovCTObj_le_iff_grad_eq_zero {W : Matrix I J ℝ} {p : EuclideanSpace ℝ I}
    {lam : ℝ} (hlam : 0 ≤ lam) {uStar : EuclideanSpace ℝ J} :
    (∀ u : EuclideanSpace ℝ J, tikhonovCTObj W p lam uStar ≤ tikhonovCTObj W p lam u) ↔
      tikhonovCTGrad W p lam uStar = 0 := by
  constructor
  · intro hmin
    exact (hasLipschitzGrad_tikhonovCTObj W p hlam).grad_eq_zero_of_isMin (fun u _ ↦ hmin u)
  · intro hgrad u
    have hdiff := tikhonovCTObj_sub_eq_of_grad_eq_zero hgrad u
    have h1 : 0 ≤ (1 / 2 : ℝ) * ‖tikhonovCTLinearOp W (u - uStar)‖ ^ 2 := by positivity
    have h2 : 0 ≤ (lam / 2) * ‖u - uStar‖ ^ 2 := by positivity
    linarith

/-- **Existence and Uniqueness of the Tikhonov CT Minimizer**: for every
`0 < lam`, `tikhonovCTObj W p lam` admits a unique global minimizer on `EuclideanSpace ℝ J`. -/
theorem existsUnique_isMin_tikhonovCTObj (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) {lam : ℝ}
    (hlam : 0 < lam) :
    ∃! uStar : EuclideanSpace ℝ J,
      ∀ u : EuclideanSpace ℝ J, tikhonovCTObj W p lam uStar ≤ tikhonovCTObj W p lam u := by
  let R : ℝ := ‖p‖ / Real.sqrt lam
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hR_nonneg : 0 ≤ R := div_nonneg (norm_nonneg p) hsqrt_pos.le
  have h0_mem : (0 : EuclideanSpace ℝ J) ∈ closedBall 0 R := mem_closedBall_self hR_nonneg
  obtain ⟨uStar, _, hmin_ball⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ J) R).exists_isMinOn
    ⟨0, h0_mem⟩ (continuous_tikhonovCTObj W p lam).continuousOn
  have hmin_global : ∀ u : EuclideanSpace ℝ J,
      tikhonovCTObj W p lam uStar ≤ tikhonovCTObj W p lam u := by
    intro u
    by_cases hu : u ∈ closedBall (0 : EuclideanSpace ℝ J) R
    · exact hmin_ball hu
    · have hu_gt : R < ‖u‖ := by simpa [mem_closedBall_zero_iff] using hu
      have hmul : ‖p‖ < Real.sqrt lam * ‖u‖ := by
        have hlt := (div_lt_iff₀ hsqrt_pos).1 hu_gt
        linarith
      have hsq : ‖p‖ ^ 2 < lam * ‖u‖ ^ 2 := by
        have hp2 := pow_lt_pow_left₀ hmul (norm_nonneg p) two_ne_zero
        rwa [mul_pow, Real.sq_sqrt hlam.le] at hp2
      have h0_le : tikhonovCTObj W p lam uStar ≤ (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
        have h0_raw : tikhonovCTObj W p lam uStar ≤ tikhonovCTObj W p lam 0 := hmin_ball h0_mem
        rwa [tikhonovCTObj_zero] at h0_raw
      have hres_nonneg : 0 ≤ (1 / 2 : ℝ) * ‖tikhonovCTLinearOp W u - p‖ ^ 2 := by positivity
      have hu_def := tikhonovCTObj_def W p lam u
      linarith
  refine ⟨uStar, hmin_global, fun v hv ↦ ?_⟩
  have hgrad := (forall_tikhonovCTObj_le_iff_grad_eq_zero hlam.le).1 hmin_global
  have hdiff := tikhonovCTObj_sub_eq_of_grad_eq_zero hgrad v
  have hv_le : tikhonovCTObj W p lam v ≤ tikhonovCTObj W p lam uStar := hv uStar
  have hres_nonneg : 0 ≤ (1 / 2 : ℝ) * ‖tikhonovCTLinearOp W (v - uStar)‖ ^ 2 := by positivity
  have hnorm_nonpos : (lam / 2) * ‖v - uStar‖ ^ 2 ≤ 0 := by linarith
  have hsq_zero : ‖v - uStar‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hnorm_nonpos (half_pos hlam)) (sq_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq_zero))

/-- Equivalent existence and uniqueness of the stationary point `tikhonovCTGrad W p lam uStar = 0`
for `0 < lam`. -/
theorem existsUnique_tikhonovCTGrad_eq_zero (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) {lam : ℝ}
    (hlam : 0 < lam) :
    ∃! uStar : EuclideanSpace ℝ J, tikhonovCTGrad W p lam uStar = 0 := by
  simpa only [← forall_tikhonovCTObj_le_iff_grad_eq_zero hlam.le] using
    existsUnique_isMin_tikhonovCTObj W p hlam

/-- Unique reconstructed image `u^\star` solving `\label{eq:exp_tikh}` when `0 < lam` (and `0`
otherwise). -/
def tikhonovCTMinimizer (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) (lam : ℝ) :
    EuclideanSpace ℝ J :=
  if h : 0 < lam then (existsUnique_isMin_tikhonovCTObj W p h).choose else 0

/-- Defining formula for `Papers.arxiv_2511_12235.tikhonovCTMinimizer`. -/
theorem tikhonovCTMinimizer_def (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) (lam : ℝ) :
    tikhonovCTMinimizer W p lam =
      if h : 0 < lam then (existsUnique_isMin_tikhonovCTObj W p h).choose else 0 := rfl

/-- Global optimality and first-order stationarity of `tikhonovCTMinimizer W p lam` for `0 < lam`.
-/
theorem tikhonovCTMinimizer_spec (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) {lam : ℝ}
    (hlam : 0 < lam) :
    (∀ u : EuclideanSpace ℝ J,
        tikhonovCTObj W p lam (tikhonovCTMinimizer W p lam) ≤ tikhonovCTObj W p lam u) ∧
      tikhonovCTGrad W p lam (tikhonovCTMinimizer W p lam) = 0 := by
  have hmin : ∀ u : EuclideanSpace ℝ J,
      tikhonovCTObj W p lam (tikhonovCTMinimizer W p lam) ≤ tikhonovCTObj W p lam u := by
    simp only [tikhonovCTMinimizer_def, hlam, ↓reduceDIte]
    exact (existsUnique_isMin_tikhonovCTObj W p hlam).choose_spec.1
  exact ⟨hmin, (forall_tikhonovCTObj_le_iff_grad_eq_zero hlam.le).1 hmin⟩

/-- For `0 < lam`, `tikhonovCTMinimizer W p lam` globally minimizes `tikhonovCTObj W p lam`. -/
theorem tikhonovCTObj_tikhonovCTMinimizer_le (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) {lam : ℝ}
    (hlam : 0 < lam) (u : EuclideanSpace ℝ J) :
    tikhonovCTObj W p lam (tikhonovCTMinimizer W p lam) ≤ tikhonovCTObj W p lam u :=
  (tikhonovCTMinimizer_spec W p hlam).1 u

/-- For `0 < lam`, the gradient `tikhonovCTGrad W p lam` vanishes at
`tikhonovCTMinimizer W p lam`. -/
@[simp, grind =] theorem tikhonovCTGrad_tikhonovCTMinimizer (W : Matrix I J ℝ)
    (p : EuclideanSpace ℝ I) {lam : ℝ} (hlam : 0 < lam) :
    tikhonovCTGrad W p lam (tikhonovCTMinimizer W p lam) = 0 :=
  (tikhonovCTMinimizer_spec W p hlam).2

/-- Uniqueness of `tikhonovCTMinimizer`: any global minimizer of `tikhonovCTObj W p lam` (`0 < lam`)
equals `tikhonovCTMinimizer W p lam`. -/
theorem tikhonovCTMinimizer_eq_of_isMin {W : Matrix I J ℝ} {p : EuclideanSpace ℝ I} {lam : ℝ}
    (hlam : 0 < lam) {uStar : EuclideanSpace ℝ J}
    (hmin : ∀ u : EuclideanSpace ℝ J, tikhonovCTObj W p lam uStar ≤ tikhonovCTObj W p lam u) :
    tikhonovCTMinimizer W p lam = uStar := by
  simp only [tikhonovCTMinimizer_def, hlam, ↓reduceDIte]
  exact ((existsUnique_isMin_tikhonovCTObj W p hlam).choose_spec.2 uStar hmin).symm

/-- Uniqueness of `tikhonovCTMinimizer` via stationarity: any point `uStar` with
`tikhonovCTGrad W p lam uStar = 0` (`0 < lam`) equals `tikhonovCTMinimizer W p lam`. -/
theorem tikhonovCTMinimizer_eq_of_grad_eq_zero {W : Matrix I J ℝ} {p : EuclideanSpace ℝ I}
    {lam : ℝ} (hlam : 0 < lam) {uStar : EuclideanSpace ℝ J}
    (hgrad : tikhonovCTGrad W p lam uStar = 0) :
    tikhonovCTMinimizer W p lam = uStar :=
  tikhonovCTMinimizer_eq_of_isMin hlam
    ((forall_tikhonovCTObj_le_iff_grad_eq_zero hlam.le).2 hgrad)

/-- Equivalence `uStar = tikhonovCTMinimizer W p lam ↔ ∀ u, F(uStar) ≤ F(u)` for `0 < lam`. -/
theorem eq_tikhonovCTMinimizer_iff_forall_le {W : Matrix I J ℝ} {p : EuclideanSpace ℝ I} {lam : ℝ}
    (hlam : 0 < lam) {uStar : EuclideanSpace ℝ J} :
    uStar = tikhonovCTMinimizer W p lam ↔
      ∀ u : EuclideanSpace ℝ J, tikhonovCTObj W p lam uStar ≤ tikhonovCTObj W p lam u :=
  ⟨by rintro rfl; exact tikhonovCTObj_tikhonovCTMinimizer_le W p hlam,
    fun h ↦ (tikhonovCTMinimizer_eq_of_isMin hlam h).symm⟩

/-- Equivalence `uStar = tikhonovCTMinimizer W p lam ↔ ∇F(uStar) = 0` for `0 < lam`. -/
theorem eq_tikhonovCTMinimizer_iff_grad_eq_zero {W : Matrix I J ℝ} {p : EuclideanSpace ℝ I}
    {lam : ℝ} (hlam : 0 < lam) {uStar : EuclideanSpace ℝ J} :
    uStar = tikhonovCTMinimizer W p lam ↔ tikhonovCTGrad W p lam uStar = 0 :=
  (eq_tikhonovCTMinimizer_iff_forall_le hlam).trans
    (forall_tikhonovCTObj_le_iff_grad_eq_zero hlam.le)

/-- For zero sinogram measurements `p = 0`, `tikhonovCTMinimizer W 0 lam = 0`. -/
@[simp, grind =] theorem tikhonovCTMinimizer_zero_data (W : Matrix I J ℝ) (lam : ℝ) :
    tikhonovCTMinimizer W 0 lam = 0 := by
  by_cases hlam : 0 < lam
  · exact tikhonovCTMinimizer_eq_of_grad_eq_zero hlam (by simp)
  · simp [tikhonovCTMinimizer_def, hlam]

/-- **Spectral-Norm System-Matrix Normalization** (Section IV, line 1204): divides `W` by its
Euclidean operator (spectral) norm `‖tikhonovCTLinearOp W‖` when nonzero, returning `0` if
`‖tikhonovCTLinearOp W‖ = 0`. -/
def spectralNormalizeMatrix (W : Matrix I J ℝ) : Matrix I J ℝ :=
  if ‖tikhonovCTLinearOp W‖ = 0 then 0 else (‖tikhonovCTLinearOp W‖)⁻¹ • W

/-- Defining formula for `Papers.arxiv_2511_12235.spectralNormalizeMatrix`. -/
theorem spectralNormalizeMatrix_def (W : Matrix I J ℝ) :
    spectralNormalizeMatrix W =
      if ‖tikhonovCTLinearOp W‖ = 0 then 0 else (‖tikhonovCTLinearOp W‖)⁻¹ • W := rfl

/-- Normalizing the zero matrix returns `0`. -/
@[simp, grind =] theorem spectralNormalizeMatrix_zero :
    spectralNormalizeMatrix (0 : Matrix I J ℝ) = 0 := by
  simp [spectralNormalizeMatrix_def]

/-- For every nonzero system matrix `W ≠ 0`, `spectralNormalizeMatrix W` has exact Euclidean
operator (spectral) norm `1`. -/
theorem norm_tikhonovCTLinearOp_spectralNormalizeMatrix_eq_one {W : Matrix I J ℝ}
    (hW : W ≠ 0) :
    ‖tikhonovCTLinearOp (spectralNormalizeMatrix W)‖ = 1 := by
  have hop_ne : tikhonovCTLinearOp W ≠ 0 :=
    mt tikhonovCTLinearOp_eq_zero_iff.1 hW
  have hnorm_ne : ‖tikhonovCTLinearOp W‖ ≠ 0 := norm_ne_zero_iff.2 hop_ne
  rw [spectralNormalizeMatrix_def, ite_eq_right_iff.2 fun h ↦ absurd h hnorm_ne,
    norm_tikhonovCTLinearOp_smul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
    inv_mul_cancel₀ hnorm_ne]

/-- For every system matrix `W`, `‖tikhonovCTLinearOp (spectralNormalizeMatrix W)‖ ≤ 1`. -/
theorem norm_tikhonovCTLinearOp_spectralNormalizeMatrix_le_one (W : Matrix I J ℝ) :
    ‖tikhonovCTLinearOp (spectralNormalizeMatrix W)‖ ≤ 1 := by
  by_cases hW : W = 0
  · rw [hW, spectralNormalizeMatrix_zero, tikhonovCTLinearOp_zero, norm_zero]
    exact zero_le_one
  · exact (norm_tikhonovCTLinearOp_spectralNormalizeMatrix_eq_one hW).le

/-- After spectral normalization, `tikhonovCTGrad (spectralNormalizeMatrix W) p lam` is uniformly
`(1 + lam)`-Lipschitz for `0 ≤ lam`. -/
theorem norm_tikhonovCTGrad_spectralNormalizeMatrix_sub_le (W : Matrix I J ℝ)
    (p : EuclideanSpace ℝ I) {lam : ℝ} (hlam : 0 ≤ lam) (u v : EuclideanSpace ℝ J) :
    ‖tikhonovCTGrad (spectralNormalizeMatrix W) p lam u -
        tikhonovCTGrad (spectralNormalizeMatrix W) p lam v‖ ≤
      (1 + lam) * ‖u - v‖ := by
  have hsq : ‖tikhonovCTLinearOp (spectralNormalizeMatrix W)‖ ^ 2 ≤ 1 := by
    have hle := norm_tikhonovCTLinearOp_spectralNormalizeMatrix_le_one W
    nlinarith [norm_nonneg (tikhonovCTLinearOp (spectralNormalizeMatrix W))]
  exact (norm_tikhonovCTGrad_sub_le (spectralNormalizeMatrix W) p hlam u v).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- After spectral normalization, `tikhonovCTObj (spectralNormalizeMatrix W) p lam` has
`(1 + lam)`-Lipschitz gradient for every `W` and `0 ≤ lam`. -/
theorem hasLipschitzGrad_tikhonovCTObj_spectralNormalizeMatrix (W : Matrix I J ℝ)
    (p : EuclideanSpace ℝ I) {lam : ℝ} (hlam : 0 ≤ lam) :
    TauCeti.HasLipschitzGrad (1 + lam)
      (tikhonovCTObj (spectralNormalizeMatrix W) p lam)
      (tikhonovCTGrad (spectralNormalizeMatrix W) p lam) := by
  have hsq : ‖tikhonovCTLinearOp (spectralNormalizeMatrix W)‖ ^ 2 ≤ 1 := by
    have hle := norm_tikhonovCTLinearOp_spectralNormalizeMatrix_le_one W
    nlinarith [norm_nonneg (tikhonovCTLinearOp (spectralNormalizeMatrix W))]
  exact (hasLipschitzGrad_tikhonovCTObj (spectralNormalizeMatrix W) p hlam).mono (by linarith)

/-! ### Gradient stopping-criterion error certificates -/

/-- **A Posteriori Iterate Error Bound from Gradient Norm**: for `0 < lam` and
`uStar = tikhonovCTMinimizer W p lam`, every `u` satisfies
`lam * ‖u - uStar‖ ≤ ‖tikhonovCTGrad W p lam u‖`. -/
theorem mul_norm_sub_tikhonovCTMinimizer_le_norm_grad (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I)
    {lam : ℝ} (hlam : 0 < lam) (u : EuclideanSpace ℝ J) :
    lam * ‖u - tikhonovCTMinimizer W p lam‖ ≤ ‖tikhonovCTGrad W p lam u‖ := by
  set uStar := tikhonovCTMinimizer W p lam
  have hg0 : tikhonovCTGrad W p lam uStar = 0 := tikhonovCTGrad_tikhonovCTMinimizer W p hlam
  have hgrad_diff : tikhonovCTGrad W p lam u =
      tikhonovCTBackprojOp W (tikhonovCTLinearOp W (u - uStar)) + lam • (u - uStar) := by
    have hsub := tikhonovCTGrad_sub_eq W p lam u uStar
    rwa [hg0, sub_zero] at hsub
  have hinner_ge : lam * ‖u - uStar‖ ^ 2 ≤ ⟪tikhonovCTGrad W p lam u, u - uStar⟫ := by
    have hW_nonneg : 0 ≤ ‖tikhonovCTLinearOp W (u - uStar)‖ ^ 2 := sq_nonneg _
    have hW_inner : ⟪tikhonovCTBackprojOp W (tikhonovCTLinearOp W (u - uStar)), u - uStar⟫ =
        ‖tikhonovCTLinearOp W (u - uStar)‖ ^ 2 := by
      rw [real_inner_comm, ← inner_tikhonovCTLinearOp_eq_backproj, real_inner_self_eq_norm_sq]
    rw [hgrad_diff, inner_add_left, hW_inner, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  have hcs := hinner_ge.trans (real_inner_le_norm (tikhonovCTGrad W p lam u) (u - uStar))
  by_cases h0 : ‖u - uStar‖ = 0
  · rw [h0, mul_zero]
    exact norm_nonneg _
  · have hpos : 0 < ‖u - uStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact le_of_mul_le_mul_right (by simpa only [sq, mul_assoc] using hcs) hpos

/-- **A Posteriori Suboptimality Bound from Gradient Norm (Polyak–Łojasiewicz Inequality)**: for
`0 < lam` and `uStar = tikhonovCTMinimizer W p lam`, every `u` satisfies
`F(u) - F(uStar) ≤ ‖∇F(u)‖₂² / (2 * lam)`. -/
theorem tikhonovCTObj_sub_minimizer_le_norm_grad_sq_div (W : Matrix I J ℝ)
    (p : EuclideanSpace ℝ I) {lam : ℝ} (hlam : 0 < lam) (u : EuclideanSpace ℝ J) :
    tikhonovCTObj W p lam u - tikhonovCTObj W p lam (tikhonovCTMinimizer W p lam) ≤
      ‖tikhonovCTGrad W p lam u‖ ^ 2 / (2 * lam) := by
  set uStar := tikhonovCTMinimizer W p lam
  have hexp := tikhonovCTObj_add_eq W p lam u (uStar - u)
  rw [add_sub_cancel] at hexp
  have hinner_rev : ⟪tikhonovCTGrad W p lam u, uStar - u⟫ =
      -⟪tikhonovCTGrad W p lam u, u - uStar⟫ := by
    rw [show uStar - u = -(u - uStar) by abel, inner_neg_right]
  rw [hinner_rev, norm_sub_rev uStar u] at hexp
  have hW_nonneg : 0 ≤ (1 / 2 : ℝ) * ‖tikhonovCTLinearOp W (uStar - u)‖ ^ 2 := by positivity
  have hsub_le : tikhonovCTObj W p lam u - tikhonovCTObj W p lam uStar ≤
      ⟪tikhonovCTGrad W p lam u, u - uStar⟫ - (lam / 2) * ‖u - uStar‖ ^ 2 := by linarith
  have hsq_nonneg : 0 ≤ ‖tikhonovCTGrad W p lam u - lam • (u - uStar)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hlam.le,
    mul_pow] at hsq_nonneg
  rw [le_div_iff₀ (by positivity : 0 < 2 * lam)]
  nlinarith

/-- For `0 < lam`, `tikhonovCTObj W p lam` satisfies the global Polyak–Łojasiewicz gradient
dominance condition `TauCeti.IsPolyakLojasiewicz` with modulus `lam`. -/
theorem isPolyakLojasiewicz_tikhonovCTObj (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) {lam : ℝ}
    (hlam : 0 < lam) :
    TauCeti.IsPolyakLojasiewicz lam
      (tikhonovCTObj W p lam (tikhonovCTMinimizer W p lam))
      (tikhonovCTObj W p lam) (tikhonovCTGrad W p lam) := by
  rw [TauCeti.isPolyakLojasiewicz_iff]
  refine ⟨hlam, fun u ↦ ⟨tikhonovCTObj_tikhonovCTMinimizer_le W p hlam u, ?_⟩⟩
  have hdiv := tikhonovCTObj_sub_minimizer_le_norm_grad_sq_div W p hlam u
  exact (le_div_iff₀' (by positivity : 0 < 2 * lam)).1 hdiv

/-- **Stopping-Criterion Iterate Error Certificate** (Section IV, line 1204): whenever `0 < lam` and
`‖tikhonovCTGrad W p lam u‖ ^ 2 < τ` (e.g. `τ = 1e-9`), the squared Euclidean reconstruction error
satisfies `‖u - tikhonovCTMinimizer W p lam‖ ^ 2 < τ / lam ^ 2`. -/
theorem norm_sub_tikhonovCTMinimizer_sq_lt_of_norm_grad_sq_lt (W : Matrix I J ℝ)
    (p : EuclideanSpace ℝ I) {lam τ : ℝ} (hlam : 0 < lam) {u : EuclideanSpace ℝ J}
    (hstop : ‖tikhonovCTGrad W p lam u‖ ^ 2 < τ) :
    ‖u - tikhonovCTMinimizer W p lam‖ ^ 2 < τ / lam ^ 2 := by
  have hle := mul_norm_sub_tikhonovCTMinimizer_le_norm_grad W p hlam u
  have hsq : (lam * ‖u - tikhonovCTMinimizer W p lam‖) ^ 2 ≤ ‖tikhonovCTGrad W p lam u‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle 2
  rw [mul_pow] at hsq
  exact (lt_div_iff₀' (sq_pos_of_pos hlam)).2 (hsq.trans_lt hstop)

/-- **Stopping-Criterion Objective Suboptimality Certificate** (Section IV, line 1204): whenever
`0 < lam` and `‖tikhonovCTGrad W p lam u‖ ^ 2 < τ`, the objective suboptimality satisfies
`tikhonovCTObj W p lam u - tikhonovCTObj W p lam (tikhonovCTMinimizer W p lam) < τ / (2 * lam)`. -/
theorem tikhonovCTObj_sub_minimizer_lt_of_norm_grad_sq_lt (W : Matrix I J ℝ)
    (p : EuclideanSpace ℝ I) {lam τ : ℝ} (hlam : 0 < lam) {u : EuclideanSpace ℝ J}
    (hstop : ‖tikhonovCTGrad W p lam u‖ ^ 2 < τ) :
    tikhonovCTObj W p lam u - tikhonovCTObj W p lam (tikhonovCTMinimizer W p lam) <
      τ / (2 * lam) :=
  (tikhonovCTObj_sub_minimizer_le_norm_grad_sq_div W p hlam u).trans_lt
    (div_lt_div_of_pos_right hstop (by positivity))

end MinimizerAndNormalization

/-! ### Nesterov's accelerated gradient descent (`NAG`) convergence and finite-step termination -/

section NesterovAcceleration

variable {I J : Type*} [Fintype I] [Fintype J]

private lemma isProper_zero_ereal {H : Type*} [Zero H] :
    TauCeti.IsProper (0 : H → EReal) :=
  TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.zero_ne_bot, 0, EReal.zero_ne_top⟩

private lemma lowerSemicontinuous_zero_ereal {H : Type*} [TopologicalSpace H] :
    LowerSemicontinuous (0 : H → EReal) :=
  continuous_const.lowerSemicontinuous

private lemma convex_epigraph_zero_ereal {H : Type*} [AddCommMonoid H] [Module ℝ H] :
    Convex ℝ {q : H × ℝ | (0 : H → EReal) q.1 ≤ q.2} := by
  have heq : {q : H × ℝ | (0 : H → EReal) q.1 ≤ q.2} =
      (LinearMap.snd ℝ H ℝ) ⁻¹' Ici (0 : ℝ) := by
    ext q
    simp [EReal.coe_nonneg]
  rw [heq]
  exact (convex_Ici (0 : ℝ)).linear_preimage (LinearMap.snd ℝ H ℝ)

/-- Primal iterate sequence `u_k` of Nesterov's accelerated gradient descent (`\gls{nag}`,
Section IV, line 1204) for `tikhonovCTObj W p lam` with step size `1 / L` and initial image `u₀`,
defined by specializing `TauCeti.fistaX` to zero nonsmooth regularizer `ψ = 0` and canonical
momentum sequence `TauCeti.nesterovWeight`. -/
def nagIterates (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) (lam L : ℝ)
    (u₀ : EuclideanSpace ℝ J) (k : ℕ) : EuclideanSpace ℝ J :=
  TauCeti.fistaX (tikhonovCTGrad W p lam) 0 (Real.toNNReal (1 / L)) TauCeti.nesterovWeight u₀ k

/-- Defining formula for `Papers.arxiv_2511_12235.nagIterates`. -/
theorem nagIterates_def (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) (lam L : ℝ)
    (u₀ : EuclideanSpace ℝ J) (k : ℕ) :
    nagIterates W p lam L u₀ k =
      TauCeti.fistaX (tikhonovCTGrad W p lam) 0 (Real.toNNReal (1 / L))
        TauCeti.nesterovWeight u₀ k := rfl

/-- Initial NAG iterate `nagIterates W p lam L u₀ 0 = u₀`. -/
@[simp, grind =] theorem nagIterates_zero (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) (lam L : ℝ)
    (u₀ : EuclideanSpace ℝ J) : nagIterates W p lam L u₀ 0 = u₀ := rfl

/-- Explicit gradient-step update of `nagIterates` at step `k + 1` for `0 ≤ L`: with zero nonsmooth
term, the proximal step reduces to an explicit gradient descent step from the extrapolated point
`TauCeti.fistaY`. -/
theorem nagIterates_succ_of_nonneg (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) (lam : ℝ) {L : ℝ}
    (hL : 0 ≤ L) (u₀ : EuclideanSpace ℝ J) (k : ℕ) :
    nagIterates W p lam L u₀ (k + 1) =
      TauCeti.fistaY (tikhonovCTGrad W p lam) 0 (Real.toNNReal (1 / L))
          TauCeti.nesterovWeight u₀ k -
        (1 / L) • tikhonovCTGrad W p lam
          (TauCeti.fistaY (tikhonovCTGrad W p lam) 0 (Real.toNNReal (1 / L))
            TauCeti.nesterovWeight u₀ k) := by
  rw [nagIterates_def, TauCeti.fistaX_succ, TauCeti.proxGradStep_zero_regularizer,
    Real.coe_toNNReal (1 / L) (one_div_nonneg.2 hL)]

/-- **Exact Nesterov-Weight Objective Decay** (`TauCeti.compositeObj_sub_le_div_two_mul_sq_of_isMin`
specialization): for `0 < lam` and `‖tikhonovCTLinearOp W‖ ^ 2 + lam ≤ L`,
`F(u_{k + 1}) - F(u^\star) ≤ L * ‖u₀ - u^\star‖₂² / (2 * t_k²)`. -/
theorem tikhonovCTObj_nagIterates_succ_sub_le (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I)
    {lam L : ℝ} (hlam : 0 < lam) (hL : ‖tikhonovCTLinearOp W‖ ^ 2 + lam ≤ L)
    (u₀ : EuclideanSpace ℝ J) (k : ℕ) :
    tikhonovCTObj W p lam (nagIterates W p lam L u₀ (k + 1)) -
        tikhonovCTObj W p lam (tikhonovCTMinimizer W p lam) ≤
      L * ‖u₀ - tikhonovCTMinimizer W p lam‖ ^ 2 / (2 * TauCeti.nesterovWeight k ^ 2) := by
  have hL_pos : 0 < L := by
    have hW2 : 0 ≤ ‖tikhonovCTLinearOp W‖ ^ 2 := sq_nonneg _
    linarith
  set uStar := tikhonovCTMinimizer W p lam
  set γ : ℝ≥0 := Real.toNNReal (1 / L)
  have hγ_pos : 0 < γ := Real.toNNReal_pos.2 (one_div_pos.2 hL_pos)
  have hγ_coe : (γ : ℝ) = 1 / L := Real.coe_toNNReal (1 / L) (one_div_nonneg.2 hL_pos.le)
  have hγL : (γ : ℝ) * L ≤ 1 := by rw [hγ_coe, one_div_mul_cancel hL_pos.ne']
  have hsmooth := (hasLipschitzGrad_tikhonovCTObj W p hlam.le).mono hL
  have hconv := convexOn_tikhonovCTObj W p hlam.le
  have htraj := TauCeti.isAcceleratedProxGradSeq_fista (tikhonovCTGrad W p lam) 0 γ
    TauCeti.isNesterovWeightSeq_nesterovWeight u₀
  have hrate := TauCeti.compositeObj_sub_le_div_two_mul_sq_of_isMin
    isProper_zero_ereal lowerSemicontinuous_zero_ereal convex_epigraph_zero_ereal hγ_pos
    (fun w y ↦ hsmooth.apply_le_add_inner_add_div_norm_sq y w)
    (fun y z ↦ hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt y) z)
    hγL htraj (xStar := uStar) EReal.zero_ne_top
    (fun w _ ↦ by
      simpa only [TauCeti.compositeObj_zero_right] using
        tikhonovCTObj_tikhonovCTMinimizer_le W p hlam w) k
  rw [TauCeti.compositeObj_zero_right, TauCeti.compositeObj_zero_right, TauCeti.fistaX_zero,
    ← nagIterates_def, hγ_coe] at hrate
  refine hrate.trans_eq ?_
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have ht_ne : TauCeti.nesterovWeight k ≠ 0 := (TauCeti.nesterovWeight_pos k).ne'
  field_simp

/-- **$O(1 / (k + 1)^2)$ Objective Convergence Rate of NAG** (`\label{eq:exp_tikh}`, line 1204):
for `0 < lam`, `‖tikhonovCTLinearOp W‖ ^ 2 + lam ≤ L`, every initial image `u₀`, and every
iteration `k : ℕ`,
`F(u_k) - F(u^\star) ≤ 2 * L * ‖u₀ - u^\star‖₂² / (k + 1)²`. -/
theorem tikhonovCTObj_nagIterates_sub_le (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I) {lam L : ℝ}
    (hlam : 0 < lam) (hL : ‖tikhonovCTLinearOp W‖ ^ 2 + lam ≤ L) (u₀ : EuclideanSpace ℝ J)
    (k : ℕ) :
    tikhonovCTObj W p lam (nagIterates W p lam L u₀ k) -
        tikhonovCTObj W p lam (tikhonovCTMinimizer W p lam) ≤
      2 * L * ‖u₀ - tikhonovCTMinimizer W p lam‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  have hL_pos : 0 < L := by
    have hW2 : 0 ≤ ‖tikhonovCTLinearOp W‖ ^ 2 := sq_nonneg _
    linarith
  cases k with
  | zero =>
    rw [nagIterates_zero, Nat.cast_zero, zero_add, one_pow, div_one]
    have hsmooth := (hasLipschitzGrad_tikhonovCTObj W p hlam.le).mono hL
    have h0 := hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin
      (fun u _ ↦ tikhonovCTObj_tikhonovCTMinimizer_le W p hlam u) u₀
    nlinarith [sq_nonneg ‖u₀ - tikhonovCTMinimizer W p lam‖]
  | succ m =>
    have hsucc := tikhonovCTObj_nagIterates_succ_sub_le W p hlam hL u₀ m
    have hwt := TauCeti.half_add_two_le_nesterovWeight m
    have hwt_sq : (((m : ℝ) + 2) / 2) ^ 2 ≤ TauCeti.nesterovWeight m ^ 2 :=
      pow_le_pow_left₀ (by positivity) hwt 2
    have hden_pos : 0 < 2 * ((((m : ℝ) + 2) / 2) ^ 2) := by positivity
    have hdiv : L * ‖u₀ - tikhonovCTMinimizer W p lam‖ ^ 2 / (2 * TauCeti.nesterovWeight m ^ 2) ≤
        L * ‖u₀ - tikhonovCTMinimizer W p lam‖ ^ 2 / (2 * ((((m : ℝ) + 2) / 2) ^ 2)) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos
        (mul_le_mul_of_nonneg_left hwt_sq zero_le_two)
    refine (hsucc.trans hdiv).trans_eq ?_
    rw [Nat.cast_add, Nat.cast_one, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp

/-- **$O(1 / (k + 1)^2)$ Squared Iterate Distance Bound for NAG**: for `0 < lam`,
`‖tikhonovCTLinearOp W‖ ^ 2 + lam ≤ L`, every initial image `u₀`, and every iteration `k : ℕ`,
`‖u_k - u^\star‖₂² ≤ 4 * L * ‖u₀ - u^\star‖₂² / (lam * (k + 1)²)`. -/
theorem norm_nagIterates_sub_minimizer_sq_le (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I)
    {lam L : ℝ} (hlam : 0 < lam) (hL : ‖tikhonovCTLinearOp W‖ ^ 2 + lam ≤ L)
    (u₀ : EuclideanSpace ℝ J) (k : ℕ) :
    ‖nagIterates W p lam L u₀ k - tikhonovCTMinimizer W p lam‖ ^ 2 ≤
      4 * L * ‖u₀ - tikhonovCTMinimizer W p lam‖ ^ 2 / (lam * ((k : ℝ) + 1) ^ 2) := by
  set uStar := tikhonovCTMinimizer W p lam
  set uk := nagIterates W p lam L u₀ k
  have hdiff := tikhonovCTObj_sub_eq_of_grad_eq_zero (tikhonovCTGrad_tikhonovCTMinimizer W p hlam)
    uk
  have hW_nonneg : 0 ≤ (1 / 2 : ℝ) * ‖tikhonovCTLinearOp W (uk - uStar)‖ ^ 2 := by positivity
  have hqg : (lam / 2) * ‖uk - uStar‖ ^ 2 ≤
      tikhonovCTObj W p lam uk - tikhonovCTObj W p lam uStar := by linarith
  have hobj := tikhonovCTObj_nagIterates_sub_le W p hlam hL u₀ k
  have hmul := mul_le_mul_of_nonneg_left (hqg.trans hobj) (by positivity : 0 ≤ 2 / lam)
  have hlhs : 2 / lam * ((lam / 2) * ‖uk - uStar‖ ^ 2) = ‖uk - uStar‖ ^ 2 := by
    have hlam_ne : lam ≠ 0 := hlam.ne'
    field_simp
  have hrhs : 2 / lam * (2 * L * ‖u₀ - uStar‖ ^ 2 / ((k : ℝ) + 1) ^ 2) =
      4 * L * ‖u₀ - uStar‖ ^ 2 / (lam * ((k : ℝ) + 1) ^ 2) := by
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hk_ne : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rwa [hlhs, hrhs] at hmul

/-- **$O(1 / (k + 1)^2)$ Squared Gradient Norm Decay for NAG**: for `0 < lam` and
`‖tikhonovCTLinearOp W‖ ^ 2 + lam ≤ L`,
`‖∇F(u_k)‖₂² ≤ 4 * L² * ‖u₀ - u^\star‖₂² / (k + 1)²`. -/
theorem norm_tikhonovCTGrad_nagIterates_sq_le (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I)
    {lam L : ℝ} (hlam : 0 < lam) (hL : ‖tikhonovCTLinearOp W‖ ^ 2 + lam ≤ L)
    (u₀ : EuclideanSpace ℝ J) (k : ℕ) :
    ‖tikhonovCTGrad W p lam (nagIterates W p lam L u₀ k)‖ ^ 2 ≤
      4 * L ^ 2 * ‖u₀ - tikhonovCTMinimizer W p lam‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  have hL_pos : 0 < L := by
    have hW2 : 0 ≤ ‖tikhonovCTLinearOp W‖ ^ 2 := sq_nonneg _
    linarith
  have hsmooth := (hasLipschitzGrad_tikhonovCTObj W p hlam.le).mono hL
  have hself := hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin
    (fun u _ ↦ tikhonovCTObj_tikhonovCTMinimizer_le W p hlam u)
    (nagIterates W p lam L u₀ k)
  have hobj := tikhonovCTObj_nagIterates_sub_le W p hlam hL u₀ k
  calc ‖tikhonovCTGrad W p lam (nagIterates W p lam L u₀ k)‖ ^ 2
      ≤ 2 * L * (tikhonovCTObj W p lam (nagIterates W p lam L u₀ k) -
          tikhonovCTObj W p lam (tikhonovCTMinimizer W p lam)) := hself
    _ ≤ 2 * L * (2 * L * ‖u₀ - tikhonovCTMinimizer W p lam‖ ^ 2 / ((k : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hobj (by positivity)
    _ = 4 * L ^ 2 * ‖u₀ - tikhonovCTMinimizer W p lam‖ ^ 2 / ((k : ℝ) + 1) ^ 2 := by ring

/-- **Finite-Step Stopping Guarantee for NAG** (Section IV, line 1204): for `0 < lam`,
`‖tikhonovCTLinearOp W‖ ^ 2 + lam ≤ L`, every initial image `u₀`, and every stopping threshold
`0 < τ` (such as `τ = 1e-9`), there exists an iteration cutoff `K : ℕ` such that for all `k ≥ K`,
`‖tikhonovCTGrad W p lam (nagIterates W p lam L u₀ k)‖ ^ 2 < τ`. -/
theorem exists_norm_tikhonovCTGrad_nagIterates_sq_lt (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I)
    {lam L τ : ℝ} (hlam : 0 < lam) (hL : ‖tikhonovCTLinearOp W‖ ^ 2 + lam ≤ L) (hτ : 0 < τ)
    (u₀ : EuclideanSpace ℝ J) :
    ∃ K : ℕ, ∀ k ≥ K, ‖tikhonovCTGrad W p lam (nagIterates W p lam L u₀ k)‖ ^ 2 < τ := by
  let C : ℝ := 4 * L ^ 2 * ‖u₀ - tikhonovCTMinimizer W p lam‖ ^ 2
  have hC_nonneg : 0 ≤ C := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.sqrt (C / τ))
  refine ⟨K, fun k hk ↦ ?_⟩
  have hk_cast : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
  have hsqrt_lt : Real.sqrt (C / τ) < (k : ℝ) + 1 := by linarith
  have hsq_lt : C / τ < ((k : ℝ) + 1) ^ 2 := by
    have hpow := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (div_nonneg hC_nonneg hτ.le)] at hpow
  have hdiv_lt : C / ((k : ℝ) + 1) ^ 2 < τ := by
    have hk_pos : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
    rw [div_lt_iff₀ hk_pos]
    have hmul := (div_lt_iff₀ hτ).1 hsq_lt
    linarith
  exact (norm_tikhonovCTGrad_nagIterates_sq_le W p hlam hL u₀ k).trans_lt hdiv_lt

/-- **End-to-End Spectrally Normalized NAG Stopping & Error Guarantee at `10⁻⁹`** (Section IV,
lines 1201–1205): for any CT system matrix `W`, sinogram `p`, regularization parameter `0 < lam`,
and starting image `u₀`, running `nagIterates` on `spectralNormalizeMatrix W` with Lipschitz step
parameter `L = 1 + lam` reaches the paper's stopping criterion
`‖∇F(u_k)‖₂² < 10⁻⁹` in finitely many iterations, certifying both
`‖u_k - u^\star‖₂² < 10⁻⁹ / lam²` and `F(u_k) - F(u^\star) < 10⁻⁹ / (2 * lam)`. -/
theorem exists_nagIterates_stopping_one_e_neg_nine (W : Matrix I J ℝ) (p : EuclideanSpace ℝ I)
    {lam : ℝ} (hlam : 0 < lam) (u₀ : EuclideanSpace ℝ J) :
    ∃ K : ℕ, ∀ k ≥ K,
      ‖tikhonovCTGrad (spectralNormalizeMatrix W) p lam
          (nagIterates (spectralNormalizeMatrix W) p lam (1 + lam) u₀ k)‖ ^ 2 < 1e-9 ∧
      ‖nagIterates (spectralNormalizeMatrix W) p lam (1 + lam) u₀ k -
          tikhonovCTMinimizer (spectralNormalizeMatrix W) p lam‖ ^ 2 < 1e-9 / lam ^ 2 ∧
      tikhonovCTObj (spectralNormalizeMatrix W) p lam
          (nagIterates (spectralNormalizeMatrix W) p lam (1 + lam) u₀ k) -
        tikhonovCTObj (spectralNormalizeMatrix W) p lam
          (tikhonovCTMinimizer (spectralNormalizeMatrix W) p lam) < 1e-9 / (2 * lam) := by
  have hsq : ‖tikhonovCTLinearOp (spectralNormalizeMatrix W)‖ ^ 2 + lam ≤ 1 + lam := by
    have hle := norm_tikhonovCTLinearOp_spectralNormalizeMatrix_le_one W
    nlinarith [norm_nonneg (tikhonovCTLinearOp (spectralNormalizeMatrix W))]
  have hτ : (0 : ℝ) < 1e-9 := by norm_num
  obtain ⟨K, hK⟩ := exists_norm_tikhonovCTGrad_nagIterates_sq_lt
    (spectralNormalizeMatrix W) p hlam hsq hτ u₀
  exact ⟨K, fun k hk ↦ ⟨hK k hk,
    norm_sub_tikhonovCTMinimizer_sq_lt_of_norm_grad_sq_lt (spectralNormalizeMatrix W) p hlam
      (hK k hk),
    tikhonovCTObj_sub_minimizer_lt_of_norm_grad_sq_lt (spectralNormalizeMatrix W) p hlam
      (hK k hk)⟩⟩

end NesterovAcceleration

/-! ### Non-vacuity witness on a concrete 2-pixel / 2-detector CT system matrix -/

section Witnesses

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with the experimental regularization
parameter `lam = 1e-4` (Section IV-A1, line 1209) and stopping tolerance `1e-9` (line 1204):
exhibits a nonzero `2 × 2` projection matrix `W` and nonzero sinogram `p` for which exact
adjointness holds, `spectralNormalizeMatrix W` has operator norm `1`, the unique Tikhonov
reconstruction `u^\star` is nonzero, and spectrally normalized NAG from `u₀ = 0` achieves
`‖∇F(u_k)‖₂² < 1e-9` in finitely many iterations. -/
theorem exists_nontrivial_tikhonovCT_nag_witness :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (p : EuclideanSpace ℝ (Fin 2)),
      W ≠ 0 ∧ p ≠ 0 ∧
      (∀ u q : EuclideanSpace ℝ (Fin 2),
        |⟪tikhonovCTLinearOp W u, q⟫ - ⟪u, tikhonovCTBackprojOp W q⟫| = 0) ∧
      ‖tikhonovCTLinearOp (spectralNormalizeMatrix W)‖ = 1 ∧
      tikhonovCTMinimizer (spectralNormalizeMatrix W) p 1e-4 ≠ 0 ∧
      ∃ K : ℕ, ∀ k ≥ K,
        ‖tikhonovCTGrad (spectralNormalizeMatrix W) p 1e-4
          (nagIterates (spectralNormalizeMatrix W) p 1e-4 (1 + 1e-4) 0 k)‖ ^ 2 < 1e-9 := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (2 : ℝ) else 0
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 0 then (1 : ℝ) else 0)
  have hW_ne : W ≠ 0 := by
    intro h0
    have h00 : W 0 0 = 0 := by rw [h0]; rfl
    simp [W] at h00
  have hp_ne : p ≠ 0 := by
    intro h0
    have hp0 : p.ofLp 0 = 0 := by rw [h0]; rfl
    simp [p] at hp0
  have hlam : (0 : ℝ) < 1e-4 := by norm_num
  have hmin_ne : tikhonovCTMinimizer (spectralNormalizeMatrix W) p 1e-4 ≠ 0 := by
    intro hmin0
    have hg0 := tikhonovCTGrad_tikhonovCTMinimizer (spectralNormalizeMatrix W) p hlam
    rw [hmin0, tikhonovCTGrad_zero, neg_eq_zero] at hg0
    have hop_ne : tikhonovCTLinearOp W ≠ 0 := mt tikhonovCTLinearOp_eq_zero_iff.1 hW_ne
    have hnorm_pos : 0 < ‖tikhonovCTLinearOp W‖ := norm_pos_iff.2 hop_ne
    have hnorm_ne : ‖tikhonovCTLinearOp W‖ ≠ 0 := hnorm_pos.ne'
    have hc0 : (tikhonovCTBackprojOp (spectralNormalizeMatrix W) p).ofLp 0 = 0 := by
      rw [hg0]; rfl
    have hval : (Wᵀ.mulVec p.ofLp) 0 = 2 := by
      simp [W, p, Matrix.mulVec, dotProduct]
    rw [tikhonovCTBackprojOp_apply, WithLp.ofLp_toLp, spectralNormalizeMatrix_def,
      ite_eq_right_iff.2 fun h ↦ absurd h hnorm_ne, Matrix.transpose_smul,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hval] at hc0
    linarith [inv_pos.2 hnorm_pos]
  obtain ⟨K, hK⟩ := exists_nagIterates_stopping_one_e_neg_nine W p hlam 0
  exact ⟨W, p, hW_ne, hp_ne, adjointMismatch_tikhonovCTLinearOp_eq_zero W,
    norm_tikhonovCTLinearOp_spectralNormalizeMatrix_eq_one hW_ne, hmin_ne,
    K, fun k hk ↦ (hK k hk).1⟩

end Witnesses

end Papers.arxiv_2511_12235

end
