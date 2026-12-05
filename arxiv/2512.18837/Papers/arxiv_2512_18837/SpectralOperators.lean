module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanchao Xu, Fengyi Li, Masahiro Fujisawa,
   Xiaoyuan Cheng, Youssef Marzouk, Isao Ishikawa, "Generative Modeling through Koopman Spectral
   Analysis: An Operator-Theoretic Perspective", arXiv:2512.18837 (v1),
   https://arxiv.org/abs/2512.18837. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Semigroup.Koopman
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Koopman, Langevin, and Truncated Inverse Spectral Operators for KSWGD

This module formalizes the operator-theoretic building blocks of Koopman Spectral Wasserstein
Gradient Descent (KSWGD) on canonical `Mathlib` and `PaperLib` carriers:
1. **Kolmogorov backward and overdamped Langevin generators**: the Itô differential operator
   `kolmogorovBackwardOp` associated with a drift–diffusion SDE on `EuclideanSpace ℝ (Fin d)`, the
   overdamped Langevin generator `langevinGenerator`, the exact sign-reversal identity
   `kolmogorovBackwardOp_langevin_eq_neg`, and the bridge to
   `Dynamics.Semigroup.HasKoopmanGenerator`.
2. **Spectral subspace, orthogonal projector, and spectral tail error**: the finite-rank spectral
   subspace `spectralSubspace`, the $L^2(\pi)$-orthogonal projector `spectralProjector` ($\Pi_r$)
   built via `Submodule.starProjection`, the spectral tail error `spectralTailError` ($\eta_r$),
   explicit orthonormal expansion, self-adjointness, idempotence, and the Pythagorean identity.
3. **Exact and data-driven truncated inverse operators**: `truncatedInverseOp` ($\mathcal{K}_r$),
   `approxTruncatedInverseOp` ($\widehat{\mathcal{K}}_r$), the operator approximation residual
   `approxErrorOp` ($\delta_r$), and the spectral projection identities $\mathcal{L}\mathcal{K}_r =
   \Pi_r$ and $\mathcal{L}\widehat{\mathcal{K}}_r = \Pi_r + \delta_r$.
4. **Truncated kernel, particle dynamics, KDE score, and polynomial EDMD**: `truncatedKernel`,
   `grad1TruncatedKernel`, `kswgdParticleStep`, empirical-measure velocity equivalence, the
   Gaussian KDE score estimator `kdeScoreEstimate`, and the polynomial EDMD feature map
   `polyFeatureMap` with multi-step prediction `edmdMultiStepPredict`.

## Main declarations

* `Papers.arxiv_2512_18837.kolmogorovBackwardOp`,
  `Papers.arxiv_2512_18837.langevinGenerator`,
  `Papers.arxiv_2512_18837.kolmogorovBackwardOp_langevin_eq_neg`,
  `Papers.arxiv_2512_18837.hasKoopmanGenerator_neg_langevin`.
* `Papers.arxiv_2512_18837.spectralSubspace`,
  `Papers.arxiv_2512_18837.spectralProjector`,
  `Papers.arxiv_2512_18837.spectralTailError`,
  `Papers.arxiv_2512_18837.spectralProjector_apply_of_orthonormal`,
  `Papers.arxiv_2512_18837.norm_sq_eq_spectralProjector_add_tail_sq`.
* `Papers.arxiv_2512_18837.truncatedInverseOp`,
  `Papers.arxiv_2512_18837.approxTruncatedInverseOp`,
  `Papers.arxiv_2512_18837.approxErrorOp`,
  `Papers.arxiv_2512_18837.generator_comp_truncatedInverseOp_eq_projector`,
  `Papers.arxiv_2512_18837.generator_comp_approxTruncatedInverseOp_eq`.
* `Papers.arxiv_2512_18837.truncatedKernel`,
  `Papers.arxiv_2512_18837.grad1TruncatedKernel`,
  `Papers.arxiv_2512_18837.gradient_truncatedKernel_eq_grad1`,
  `Papers.arxiv_2512_18837.kswgdParticleStep`,
  `Papers.arxiv_2512_18837.empiricalMeasure_integral_grad1_eq`,
  `Papers.arxiv_2512_18837.kdeScoreEstimate`,
  `Papers.arxiv_2512_18837.polyFeatureMap`,
  `Papers.arxiv_2512_18837.edmdMultiStepPredict`.

## Source correspondence

* `main.tex`: Section 2.1,
  Section 2.2, Section 3.1, Section 3.2, and Section 4.1.
* `supplementary.tex`: Appendix `\label{app:kde}` and Appendix
  `\label{app:latent_prediction}`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped BigOperators InnerProductSpace ENNReal Matrix

namespace Papers.arxiv_2512_18837

/-! ### 1. Kolmogorov Backward Operator and Overdamped Langevin Generator -/

section Generators

variable {d m : ℕ}

/-- Coordinate Laplacian $\Delta f(x) = \sum_{i=1}^d \partial_{x_i}^2 f(x)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def euclideanLaplacian (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d,
    fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `euclideanLaplacian`. -/
theorem euclideanLaplacian_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian f x =
      ∑ i : Fin d,
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) := rfl

/-- Hessian matrix $(\nabla^2 f(x))_{ij} = \partial_{x_j}(\partial_{x_i} f)(x)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def euclideanHessian (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1)

/-- Definitional unfolding of `euclideanHessian`. -/
theorem euclideanHessian_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanHessian f x = Matrix.of fun i j ↦
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) := rfl

/-- Kolmogorov backward / Itô differential operator
$\mathcal{A}_{b,\sigma} f(x) = \langle b(x), \nabla f(x) \rangle +
\frac{1}{2} \mathrm{Tr}(\sigma(x)\sigma(x)^\top \nabla^2 f(x))$ associated with the
stochastic differential equation $dX_t = b(X_t)\,dt + \sigma(X_t)\,dW_t$. -/
noncomputable def kolmogorovBackwardOp
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪b x, gradient f x⟫_ℝ +
    (1 / 2 : ℝ) * Matrix.trace (σ x * (σ x)ᵀ * euclideanHessian f x)

/-- Definitional unfolding of `kolmogorovBackwardOp`. -/
theorem kolmogorovBackwardOp_def
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    kolmogorovBackwardOp b σ f x =
      ⟪b x, gradient f x⟫_ℝ +
        (1 / 2 : ℝ) * Matrix.trace (σ x * (σ x)ᵀ * euclideanHessian f x) := rfl

/-- Overdamped Langevin generator
$\mathcal{L}_V f(x) = -\Delta f(x) + \langle \nabla V(x), \nabla f(x) \rangle$ associated with
the Gibbs potential $V : \mathbb{R}^d \to \mathbb{R}$. -/
noncomputable def langevinGenerator (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -euclideanLaplacian f x + ⟪gradient V x, gradient f x⟫_ℝ

/-- Definitional unfolding of `langevinGenerator`. -/
theorem langevinGenerator_def (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    langevinGenerator V f x = -euclideanLaplacian f x + ⟪gradient V x, gradient f x⟫_ℝ := rfl

/-- **Generator sign-reversal identity**: for overdamped Langevin dynamics with drift
$b = -\nabla V$ and isotropic diffusion $\sigma \equiv \sqrt{2} I_d$, the Kolmogorov backward
operator coincides with the negative Langevin generator:
$\mathcal{A}_{-\nabla V, \sqrt{2}I_d} f(x) = -\mathcal{L}_V f(x)$. -/
theorem kolmogorovBackwardOp_langevin_eq_neg (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    kolmogorovBackwardOp (fun y ↦ -gradient V y)
      (fun _ ↦ Real.sqrt 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) f x =
      -langevinGenerator V f x := by
  rw [kolmogorovBackwardOp_def, langevinGenerator_def, inner_neg_left]
  have hσ : (Real.sqrt 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) *
      (Real.sqrt 2 • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ =
      (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_assoc, mul_smul_comm, one_mul,
      smul_smul, Real.mul_self_sqrt (by norm_num)]
  rw [hσ, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul,
    show (1 / 2 : ℝ) * ((2 : ℝ) * Matrix.trace (euclideanHessian f x)) =
      Matrix.trace (euclideanHessian f x) by ring]
  have htr : Matrix.trace (euclideanHessian f x) = euclideanLaplacian f x := by
    simp [Matrix.trace, euclideanHessian_def, euclideanLaplacian_def]
  rw [htr]
  ring

/-- **Koopman semigroup bridge**: if a one-parameter semiflow on `EuclideanSpace ℝ (Fin d)` has
Koopman generator `kolmogorovBackwardOp (fun y ↦ -gradient V y) (fun _ ↦ Real.sqrt 2 • 1)` in the
sense of `Dynamics.Semigroup.HasKoopmanGenerator`, then its infinitesimal generator on `f` is
`-langevinGenerator V f`. -/
theorem hasKoopmanGenerator_neg_langevin
    {Φ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hgen : Dynamics.Semigroup.HasKoopmanGenerator Φ f
      (kolmogorovBackwardOp (fun y ↦ -gradient V y)
        (fun _ ↦ Real.sqrt 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) f)) :
    Dynamics.Semigroup.HasKoopmanGenerator Φ f (-langevinGenerator V f) := by
  have hfun : kolmogorovBackwardOp (fun y ↦ -gradient V y)
      (fun _ ↦ Real.sqrt 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) f = -langevinGenerator V f :=
    funext (kolmogorovBackwardOp_langevin_eq_neg V f)
  rwa [hfun] at hgen

end Generators

/-! ### 2. Spectral Subspace, Orthogonal Projector, and Spectral Tail Error -/

section SpectralProjection

variable {X : Type*} [MeasurableSpace X] {π : Measure X}

/-- Finite-rank spectral subspace $\mathrm{span}\{\phi_1, \ldots, \phi_r\} \subseteq
L^2(\pi)$ spanned by the leading $r$ modes. -/
noncomputable def spectralSubspace (ϕ : ℕ → Lp ℝ 2 π) (r : ℕ) : Submodule ℝ (Lp ℝ 2 π) :=
  Submodule.span ℝ (ϕ '' Set.Icc 1 r)

/-- Definitional unfolding of `spectralSubspace`. -/
theorem spectralSubspace_def (ϕ : ℕ → Lp ℝ 2 π) (r : ℕ) :
    spectralSubspace ϕ r = Submodule.span ℝ (ϕ '' Set.Icc 1 r) := rfl

instance instFiniteDimensionalSpectralSubspace (ϕ : ℕ → Lp ℝ 2 π) (r : ℕ) :
    FiniteDimensional ℝ (spectralSubspace ϕ r) := by
  rw [spectralSubspace_def]
  exact FiniteDimensional.span_of_finite ℝ ((Set.finite_Icc 1 r).image ϕ)

/-- Orthogonal spectral projector $\Pi_r : L^2(\pi) \toL[\mathbb{R}] L^2(\pi)$ onto the leading
$r$-mode spectral subspace $\mathrm{span}\{\phi_1, \ldots, \phi_r\}$. -/
noncomputable def spectralProjector (ϕ : ℕ → Lp ℝ 2 π) (r : ℕ) : Lp ℝ 2 π →L[ℝ] Lp ℝ 2 π :=
  (spectralSubspace ϕ r).starProjection

/-- Definitional unfolding of `spectralProjector`. -/
theorem spectralProjector_def (ϕ : ℕ → Lp ℝ 2 π) (r : ℕ) :
    spectralProjector ϕ r = (spectralSubspace ϕ r).starProjection := rfl

/-- Spectral tail error $\eta_r(f) := \|(I - \Pi_r) f\|_{L^2(\pi)}$ measuring the $L^2(\pi)$
norm of unretained modes beyond rank $r$. -/
noncomputable def spectralTailError (ϕ : ℕ → Lp ℝ 2 π) (r : ℕ) (f : Lp ℝ 2 π) : ℝ :=
  ‖f - spectralProjector ϕ r f‖

/-- Definitional unfolding of `spectralTailError`. -/
theorem spectralTailError_def (ϕ : ℕ → Lp ℝ 2 π) (r : ℕ) (f : Lp ℝ 2 π) :
    spectralTailError ϕ r f = ‖f - spectralProjector ϕ r f‖ := rfl

/-- The spectral tail error is always nonnegative. -/
theorem spectralTailError_nonneg (ϕ : ℕ → Lp ℝ 2 π) (r : ℕ) (f : Lp ℝ 2 π) :
    0 ≤ spectralTailError ϕ r f :=
  norm_nonneg _

/-- Any mode $\phi_i$ with $1 \le i \le r$ lies in `spectralSubspace ϕ r`. -/
theorem mem_spectralSubspace_of_mem_Icc (ϕ : ℕ → Lp ℝ 2 π) {r i : ℕ} (hi : i ∈ Finset.Icc 1 r) :
    ϕ i ∈ spectralSubspace ϕ r :=
  Submodule.subset_span ⟨i, Finset.mem_Icc.mp hi, rfl⟩

/-- Explicit modal expansion of the orthogonal projector $\Pi_r$ when $\{\phi_i\}$ is orthonormal
in $L^2(\pi)$: $\Pi_r f = \sum_{i=1}^r \langle f, \phi_i \rangle_{L^2(\pi)} \phi_i$. -/
theorem spectralProjector_apply_of_orthonormal {ϕ : ℕ → Lp ℝ 2 π}
    (horth : Orthonormal ℝ ϕ) (r : ℕ) (f : Lp ℝ 2 π) :
    spectralProjector ϕ r f = ∑ i ∈ Finset.Icc 1 r, ⟪f, ϕ i⟫_ℝ • ϕ i := by
  rw [spectralProjector_def]
  set v : Lp ℝ 2 π := ∑ i ∈ Finset.Icc 1 r, ⟪f, ϕ i⟫_ℝ • ϕ i
  have hv_mem : v ∈ spectralSubspace ϕ r :=
    Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (mem_spectralSubspace_of_mem_Icc ϕ hi)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv_mem fun w hw ↦ ?_
  rw [spectralSubspace_def] at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨j, hj, rfl⟩
      have hj_fin : j ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr hj
      dsimp only [v]
      rw [inner_sub_left, sum_inner]
      have hsum : ∑ i ∈ Finset.Icc 1 r, ⟪⟪f, ϕ i⟫_ℝ • ϕ i, ϕ j⟫_ℝ = ⟪f, ϕ j⟫_ℝ := by
        rw [Finset.sum_eq_single j]
        · rw [real_inner_smul_left, real_inner_self_eq_norm_sq (ϕ j), horth.1 j, one_pow, mul_one]
        · intro i _ hij
          rw [real_inner_smul_left, horth.2 hij, mul_zero]
        · intro hnot
          exact False.elim (hnot hj_fin)
      rw [hsum, sub_self]
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]

/-- Self-adjointness (symmetry) of the spectral projector $\Pi_r$ on $L^2(\pi)$. -/
theorem spectralProjector_inner_left (ϕ : ℕ → Lp ℝ 2 π) (r : ℕ) (f g : Lp ℝ 2 π) :
    ⟪spectralProjector ϕ r f, g⟫_ℝ = ⟪f, spectralProjector ϕ r g⟫_ℝ := by
  rw [spectralProjector_def]
  exact Submodule.inner_starProjection_left_eq_right (spectralSubspace ϕ r) f g

/-- Idempotence of the spectral projector $\Pi_r$: $\Pi_r(\Pi_r f) = \Pi_r f$. -/
@[simp]
theorem spectralProjector_idem (ϕ : ℕ → Lp ℝ 2 π) (r : ℕ) (f : Lp ℝ 2 π) :
    spectralProjector ϕ r (spectralProjector ϕ r f) = spectralProjector ϕ r f := by
  rw [spectralProjector_def]
  set p := (spectralSubspace ϕ r).starProjection f
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero (u := p) (v := p)
    (Submodule.starProjection_apply_mem (spectralSubspace ϕ r) f)
    (fun w _ ↦ by rw [sub_self, inner_zero_left])

/-- Fundamental projection energy identity: $\langle f, \Pi_r f \rangle_{L^2(\pi)} =
\|\Pi_r f\|_{L^2(\pi)}^2$. -/
theorem inner_spectralProjector_self_eq_norm_sq (ϕ : ℕ → Lp ℝ 2 π) (r : ℕ) (f : Lp ℝ 2 π) :
    ⟪f, spectralProjector ϕ r f⟫_ℝ = ‖spectralProjector ϕ r f‖ ^ 2 := by
  calc ⟪f, spectralProjector ϕ r f⟫_ℝ
      = ⟪f, spectralProjector ϕ r (spectralProjector ϕ r f)⟫_ℝ := by
          rw [spectralProjector_idem]
    _ = ⟪spectralProjector ϕ r f, spectralProjector ϕ r f⟫_ℝ :=
          (spectralProjector_inner_left ϕ r f (spectralProjector ϕ r f)).symm
    _ = ‖spectralProjector ϕ r f‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- **Pythagorean spectral decomposition**: for any $f \in L^2(\pi)$,
$\|f\|_{L^2(\pi)}^2 = \|\Pi_r f\|_{L^2(\pi)}^2 + \eta_r(f)^2$. -/
theorem norm_sq_eq_spectralProjector_add_tail_sq (ϕ : ℕ → Lp ℝ 2 π) (r : ℕ) (f : Lp ℝ 2 π) :
    ‖f‖ ^ 2 = ‖spectralProjector ϕ r f‖ ^ 2 + spectralTailError ϕ r f ^ 2 := by
  rw [spectralTailError_def]
  have horth : ⟪spectralProjector ϕ r f, f - spectralProjector ϕ r f⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero f (spectralProjector ϕ r f)
      (Submodule.starProjection_apply_mem (spectralSubspace ϕ r) f)
  have hpyth := norm_add_sq_real (spectralProjector ϕ r f) (f - spectralProjector ϕ r f)
  rw [add_sub_cancel, horth] at hpyth
  linarith

/-- Orthonormal modal expansion of the squared projected norm:
$\|\Pi_r f\|_{L^2(\pi)}^2 = \sum_{i=1}^r \langle f, \phi_i \rangle_{L^2(\pi)}^2$. -/
theorem norm_sq_spectralProjector_eq_sum {ϕ : ℕ → Lp ℝ 2 π}
    (horth : Orthonormal ℝ ϕ) (r : ℕ) (f : Lp ℝ 2 π) :
    ‖spectralProjector ϕ r f‖ ^ 2 = ∑ i ∈ Finset.Icc 1 r, ⟪f, ϕ i⟫_ℝ ^ 2 := by
  rw [← inner_spectralProjector_self_eq_norm_sq,
    spectralProjector_apply_of_orthonormal horth r f, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, sq]

/-- Squared spectral tail error expressed as the residual energy beyond the first $r$ orthonormal
modes: $\eta_r(f)^2 = \|f\|_{L^2(\pi)}^2 - \sum_{i=1}^r \langle f, \phi_i \rangle_{L^2(\pi)}^2$. -/
theorem spectralTailError_sq_eq_sub_sum {ϕ : ℕ → Lp ℝ 2 π}
    (horth : Orthonormal ℝ ϕ) (r : ℕ) (f : Lp ℝ 2 π) :
    spectralTailError ϕ r f ^ 2 = ‖f‖ ^ 2 - ∑ i ∈ Finset.Icc 1 r, ⟪f, ϕ i⟫_ℝ ^ 2 := by
  linarith [norm_sq_eq_spectralProjector_add_tail_sq ϕ r f,
    norm_sq_spectralProjector_eq_sum horth r f]

end SpectralProjection

/-! ### 3. Exact and Data-Driven Truncated Inverse Operators -/

section TruncatedOperators

variable {X : Type*} [MeasurableSpace X] {π : Measure X}

/-- Rank-$r$ exact truncated inverse Langevin operator
$\mathcal{K}_r f := \sum_{i=1}^r \lambda_i^{-1} \langle f, \phi_i \rangle_{L^2(\pi)} \phi_i$. -/
noncomputable def truncatedInverseOp (lam : ℕ → ℝ) (ϕ : ℕ → Lp ℝ 2 π) (r : ℕ)
    (f : Lp ℝ 2 π) : Lp ℝ 2 π :=
  ∑ i ∈ Finset.Icc 1 r, (lam i)⁻¹ • (⟪f, ϕ i⟫_ℝ • ϕ i)

/-- Definitional unfolding of `truncatedInverseOp`. -/
theorem truncatedInverseOp_def (lam : ℕ → ℝ) (ϕ : ℕ → Lp ℝ 2 π) (r : ℕ) (f : Lp ℝ 2 π) :
    truncatedInverseOp lam ϕ r f =
      ∑ i ∈ Finset.Icc 1 r, (lam i)⁻¹ • (⟪f, ϕ i⟫_ℝ • ϕ i) := rfl

/-- Rank-$r$ data-driven approximated inverse operator
$\widehat{\mathcal{K}}_r f := \sum_{i=1}^r \widehat{\lambda}_i^{-1}
\langle f, \widehat{\phi}_i \rangle_{L^2(\pi)} \widehat{\phi}_i$ built from estimated Koopman
eigenpairs $\{(\widehat{\lambda}_i, \widehat{\phi}_i)\}_{i=1}^r$. -/
noncomputable def approxTruncatedInverseOp (lamHat : ℕ → ℝ) (phiHat : ℕ → Lp ℝ 2 π) (r : ℕ)
    (f : Lp ℝ 2 π) : Lp ℝ 2 π :=
  ∑ i ∈ Finset.Icc 1 r, (lamHat i)⁻¹ • (⟪f, phiHat i⟫_ℝ • phiHat i)

/-- Definitional unfolding of `approxTruncatedInverseOp`. -/
theorem approxTruncatedInverseOp_def (lamHat : ℕ → ℝ) (phiHat : ℕ → Lp ℝ 2 π) (r : ℕ)
    (f : Lp ℝ 2 π) :
    approxTruncatedInverseOp lamHat phiHat r f =
      ∑ i ∈ Finset.Icc 1 r, (lamHat i)⁻¹ • (⟪f, phiHat i⟫_ℝ • phiHat i) := rfl

/-- Data-driven operator approximation residual
$\delta_r(f) := \mathcal{L}(\widehat{\mathcal{K}}_r f) - \Pi_r f$. -/
noncomputable def approxErrorOp (L : Lp ℝ 2 π →ₗ[ℝ] Lp ℝ 2 π)
    (ϕ : ℕ → Lp ℝ 2 π) (lamHat : ℕ → ℝ) (phiHat : ℕ → Lp ℝ 2 π) (r : ℕ)
    (f : Lp ℝ 2 π) : Lp ℝ 2 π :=
  L (approxTruncatedInverseOp lamHat phiHat r f) - spectralProjector ϕ r f

/-- Definitional unfolding of `approxErrorOp`. -/
theorem approxErrorOp_def (L : Lp ℝ 2 π →ₗ[ℝ] Lp ℝ 2 π)
    (ϕ : ℕ → Lp ℝ 2 π) (lamHat : ℕ → ℝ) (phiHat : ℕ → Lp ℝ 2 π) (r : ℕ)
    (f : Lp ℝ 2 π) :
    approxErrorOp L ϕ lamHat phiHat r f =
      L (approxTruncatedInverseOp lamHat phiHat r f) - spectralProjector ϕ r f := rfl

/-- **Exact spectral projection identity**: if $\{\phi_i\}_{i \ge 1}$ is orthonormal in $L^2(\pi)$
and $L \phi_i = \lambda_i \phi_i$ with $\lambda_i \ne 0$ for $1 \le i \le r$, then
$L(\mathcal{K}_r f) = \Pi_r f$ for all $f \in L^2(\pi)$. -/
theorem generator_comp_truncatedInverseOp_eq_projector
    (L : Lp ℝ 2 π →ₗ[ℝ] Lp ℝ 2 π) {lam : ℕ → ℝ} {ϕ : ℕ → Lp ℝ 2 π} {r : ℕ}
    (horth : Orthonormal ℝ ϕ)
    (heig : ∀ i ∈ Finset.Icc 1 r, L (ϕ i) = lam i • ϕ i)
    (hlam : ∀ i ∈ Finset.Icc 1 r, lam i ≠ 0)
    (f : Lp ℝ 2 π) :
    L (truncatedInverseOp lam ϕ r f) = spectralProjector ϕ r f := by
  rw [truncatedInverseOp_def, map_sum, spectralProjector_apply_of_orthonormal horth r f]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [map_smul, map_smul, heig i hi, smul_smul, smul_smul]
  congr 1
  field_simp [hlam i hi]

/-- **Perturbed spectral projection relation**: for any linear operator $L$,
$L(\widehat{\mathcal{K}}_r f) = \Pi_r f + \delta_r(f)$. -/
theorem generator_comp_approxTruncatedInverseOp_eq
    (L : Lp ℝ 2 π →ₗ[ℝ] Lp ℝ 2 π)
    (ϕ : ℕ → Lp ℝ 2 π) (lamHat : ℕ → ℝ) (phiHat : ℕ → Lp ℝ 2 π) (r : ℕ)
    (f : Lp ℝ 2 π) :
    L (approxTruncatedInverseOp lamHat phiHat r f) =
      spectralProjector ϕ r f + approxErrorOp L ϕ lamHat phiHat r f := by
  rw [approxErrorOp_def, add_sub_cancel]

end TruncatedOperators

/-! ### 4. Truncated Kernel, Particle Dynamics, KDE Score, and Polynomial EDMD -/

section ParticleAndNumericalComponents

variable {d : ℕ}

private lemma gradient_add_of_differentiableAt {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (f + g) x = gradient f x + gradient g x := by
  simp only [gradient, (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv, map_add]

private lemma gradient_const_mul_of_differentiableAt (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    gradient (fun y ↦ c * f y) x = c • gradient f x := by
  simp only [gradient, (hf.hasFDerivAt.const_mul c).fderiv, map_smul]

/-- Rank-$r$ truncated spectral kernel
$K_{\widehat{\mathcal{K}}_r}(x, y) := \sum_{k=1}^r
\frac{\widehat{\phi}_k(x)\widehat{\phi}_k(y)}{\widehat{\lambda}_k}$. -/
noncomputable def truncatedKernel (lamHat : ℕ → ℝ)
    (phiHat : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (r : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k ∈ Finset.Icc 1 r, (phiHat k x * phiHat k y) / lamHat k

/-- Definitional unfolding of `truncatedKernel`. -/
theorem truncatedKernel_def (lamHat : ℕ → ℝ)
    (phiHat : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (r : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    truncatedKernel lamHat phiHat r x y =
      ∑ k ∈ Finset.Icc 1 r, (phiHat k x * phiHat k y) / lamHat k := rfl

/-- First-argument gradient of the rank-$r$ truncated kernel:
$\nabla_1 K_{\widehat{\mathcal{K}}_r}(x, y) := \sum_{k=1}^r
\frac{\widehat{\phi}_k(y)}{\widehat{\lambda}_k} \nabla \widehat{\phi}_k(x)$. -/
noncomputable def grad1TruncatedKernel (lamHat : ℕ → ℝ)
    (phiHat : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (r : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.Icc 1 r, (phiHat k y / lamHat k) • gradient (phiHat k) x

/-- Definitional unfolding of `grad1TruncatedKernel`. -/
theorem grad1TruncatedKernel_def (lamHat : ℕ → ℝ)
    (phiHat : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (r : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    grad1TruncatedKernel lamHat phiHat r x y =
      ∑ k ∈ Finset.Icc 1 r, (phiHat k y / lamHat k) • gradient (phiHat k) x := rfl

/-- **Exact kernel gradient identity**: when each estimated eigenfunction $\widehat{\phi}_k$
($1 \le k \le r$) is differentiable at $x$, the Euclidean gradient of $x' \mapsto
K_{\widehat{\mathcal{K}}_r}(x', y)$ at $x$ equals `grad1TruncatedKernel lamHat phiHat r x y`. -/
theorem gradient_truncatedKernel_eq_grad1 (lamHat : ℕ → ℝ)
    (phiHat : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (r : ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (y : EuclideanSpace ℝ (Fin d))
    (hdiff : ∀ k ∈ Finset.Icc 1 r, DifferentiableAt ℝ (phiHat k) x) :
    gradient (fun x' ↦ truncatedKernel lamHat phiHat r x' y) x =
      grad1TruncatedKernel lamHat phiHat r x y := by
  have hfun : (fun x' ↦ truncatedKernel lamHat phiHat r x' y) =
      ∑ k ∈ Finset.Icc 1 r, fun x' ↦ (phiHat k y / lamHat k) * phiHat k x' := by
    ext x'
    simp only [truncatedKernel_def, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hfun, grad1TruncatedKernel_def]
  have hgrad_sum : ∀ S : Finset ℕ,
      (∀ k ∈ S, DifferentiableAt ℝ (phiHat k) x) →
      gradient (∑ k ∈ S, fun x' ↦ (phiHat k y / lamHat k) * phiHat k x') x =
        ∑ k ∈ S, gradient (fun x' ↦ (phiHat k y / lamHat k) * phiHat k x') x := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro _
        simp [gradient]
    | @insert a s ha ih =>
        intro hS
        rw [Finset.sum_insert ha, Finset.sum_insert ha, gradient_add_of_differentiableAt,
          ih (fun k hk ↦ hS k (Finset.mem_insert_of_mem hk))]
        · exact (hS a (Finset.mem_insert_self a s)).const_mul _
        · exact DifferentiableAt.sum fun k hk ↦
            (hS k (Finset.mem_insert_of_mem hk)).const_mul _
  rw [hgrad_sum (Finset.Icc 1 r) hdiff]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact gradient_const_mul_of_differentiableAt (phiHat k y / lamHat k) (hdiff k hk)

/-- Single discrete-time KSWGD particle system update with step size $h > 0$ on $M$ particles:
$x_{t+1}^{(i)} = x_t^{(i)} - \frac{h}{M} \sum_{j=1}^M
\nabla_1 K_{\widehat{\mathcal{K}}_r}(x_t^{(i)}, x_t^{(j)})$. -/
noncomputable def kswgdParticleStep {M : ℕ} (lamHat : ℕ → ℝ)
    (phiHat : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (r : ℕ) (h : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin d)) (i : Fin M) : EuclideanSpace ℝ (Fin d) :=
  x i - (h / (M : ℝ)) • ∑ j : Fin M, grad1TruncatedKernel lamHat phiHat r (x i) (x j)

/-- Definitional unfolding of `kswgdParticleStep`. -/
theorem kswgdParticleStep_def {M : ℕ} (lamHat : ℕ → ℝ)
    (phiHat : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (r : ℕ) (h : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    kswgdParticleStep lamHat phiHat r h x i =
      x i - (h / (M : ℝ)) • ∑ j : Fin M, grad1TruncatedKernel lamHat phiHat r (x i) (x j) := rfl

/-- Empirical probability measure $\mu_{\mathrm{emp}} = \frac{1}{M}\sum_{j=1}^M \delta_{x^{(j)}}$
of an $M$-particle configuration on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def empiricalParticleMeasure {M : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (x : Fin M → EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ((M : ℝ≥0∞)⁻¹) • ∑ j : Fin M, Measure.dirac (x j)

/-- **Empirical-measure velocity equivalence**: integrating $\nabla_1 K_{\widehat{\mathcal{K}}_r}
(z, y)$ against the empirical measure $\mu_{\mathrm{emp}} = \frac{1}{M}\sum_{j=1}^M
\delta_{x^{(j)}}$ reproduces the particle interaction sum
$\frac{1}{M} \sum_{j=1}^M \nabla_1 K_{\widehat{\mathcal{K}}_r}(z, x^{(j)})$ whenever $M > 0$. -/
theorem empiricalMeasure_integral_grad1_eq {M : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    [MeasurableSingletonClass (EuclideanSpace ℝ (Fin d))]
    (lamHat : ℕ → ℝ) (phiHat : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (r : ℕ)
    (x : Fin M → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    (∫ y, grad1TruncatedKernel lamHat phiHat r z y ∂empiricalParticleMeasure x) =
      ((M : ℝ)⁻¹) • ∑ j : Fin M, grad1TruncatedKernel lamHat phiHat r z (x j) := by
  have hint : Integrable (fun y ↦ grad1TruncatedKernel lamHat phiHat r z y)
      (Measure.sum fun j : Fin M ↦ Measure.dirac (x j)) :=
    integrable_sum_measure (fun j ↦ integrable_dirac (by simp)) Summable.of_finite
  rw [empiricalParticleMeasure, integral_smul_measure, ← Measure.sum_fintype,
    ← (hasSum_integral_measure hint).tsum_eq, tsum_fintype]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Gaussian kernel density score estimator at sample $x_i$ with bandwidth $h > 0$:
$\nabla \log \hat{\pi}(x_i) = \frac{1}{h^2}\left(\frac{\sum_{j=1}^n W_{ij} x_j}
{\sum_{j=1}^n W_{ij}} - x_i\right)$ where $W_{ij} = \exp(-\|x_i - x_j\|^2 / (2h^2))$. -/
noncomputable def kdeScoreEstimate {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  let W : Fin n → ℝ := fun j ↦ Real.exp (-‖x i - x j‖ ^ 2 / (2 * h ^ 2))
  (h ^ 2)⁻¹ • (((∑ j : Fin n, W j)⁻¹ • ∑ j : Fin n, W j • x j) - x i)

/-- Definitional unfolding of `kdeScoreEstimate`. -/
theorem kdeScoreEstimate_def {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (i : Fin n) :
    kdeScoreEstimate x h i =
      let W : Fin n → ℝ := fun j ↦ Real.exp (-‖x i - x j‖ ^ 2 / (2 * h ^ 2))
      (h ^ 2)⁻¹ • (((∑ j : Fin n, W j)⁻¹ • ∑ j : Fin n, W j • x j) - x i) := rfl

/-- Polynomial EDMD lifting map $\Phi : \mathbb{R}^d \to \mathbb{R}^{1 + d + K_{\mathrm{hi}}}$
whose first coordinate is $1$ and coordinates $1, \ldots, d$ are the latent state coordinates
$z_0, \ldots, z_{d-1}$, followed by higher-order polynomial features `hi`. -/
def polyFeatureMap {K_hi : ℕ} (hi : EuclideanSpace ℝ (Fin d) → Fin K_hi → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : Fin (1 + d + K_hi) → ℝ :=
  fun idx ↦
    if h0 : idx.1 = 0 then 1
    else if hd : idx.1 < 1 + d then z ⟨idx.1 - 1, by omega⟩
    else hi z ⟨idx.1 - (1 + d), by omega⟩

/-- Extracting the original latent coordinates $[z_0, \ldots, z_{d-1}]$ from a lifted feature
vector $\Phi \in \mathbb{R}^{1 + d + K_{\mathrm{hi}}}$ recovers $z$ on `polyFeatureMap`. -/
theorem extractLatent_polyFeatureMap {K_hi : ℕ}
    (hi : EuclideanSpace ℝ (Fin d) → Fin K_hi → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    polyFeatureMap hi z ⟨1 + j.1, by omega⟩ = z j := by
  simp [polyFeatureMap]

/-- Multi-step Koopman prediction in lifted feature space: given lifted initial state $\Phi_0$
and Koopman matrix $K$, iterates $\Phi_{k+1} = \Phi_k K$ for $T$ steps. -/
def edmdMultiStepPredict {N_K : ℕ} (K : Matrix (Fin N_K) (Fin N_K) ℝ)
    (T : ℕ) (Φ₀ : Fin N_K → ℝ) : Fin N_K → ℝ :=
  (fun v ↦ Matrix.vecMul v K)^[T] Φ₀

/-- One-step recursion for `edmdMultiStepPredict`. -/
theorem edmdMultiStepPredict_succ {N_K : ℕ} (K : Matrix (Fin N_K) (Fin N_K) ℝ)
    (T : ℕ) (Φ₀ : Fin N_K → ℝ) :
    edmdMultiStepPredict K (T + 1) Φ₀ =
      Matrix.vecMul (edmdMultiStepPredict K T Φ₀) K :=
  Function.iterate_succ_apply' (fun v ↦ Matrix.vecMul v K) T Φ₀

end ParticleAndNumericalComponents

end Papers.arxiv_2512_18837
