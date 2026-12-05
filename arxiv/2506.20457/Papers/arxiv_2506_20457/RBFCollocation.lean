module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Jalili, "A Novel Homotopy
   Perturbation Sumudu Transform Method for Nonlinear Fractional PDEs: Applications and
   Comparative Analysis", arXiv:2506.20457, https://arxiv.org/abs/2506.20457. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic

import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Meshless Gaussian Radial Basis Function Collocation and Fill-Distance Convergence

This module formalizes the meshless Gaussian radial basis function (RBF) approximation framework
and its scattered-data fill-distance convergence analysis from Sections 2.5–2.6 of Maryam Jalili,
*A Novel Homotopy Perturbation Sumudu Transform Method for Nonlinear Fractional PDEs: Applications
and Comparative Analysis*, `arXiv:2506.20457v2`:

1. **Gaussian RBF profile and meshless expansion**: the radial profile
   $\phi(r) = \exp(-\varepsilon^2 r^2)$ parameterized by the shape parameter $\varepsilon$, its
   positivity and quadratic upper bound $1 - \phi(r) \le \varepsilon^2 r^2$, its exact bridge to
   `RadialBasis.gaussianKernel`, and the finite meshless expansion
   $u_{\mathrm{RBF}}(x) = \sum_{j=1}^N \lambda_j \phi(\|x - x_j\|)$ with linearity in the
   coefficient vector $\lambda$ and global $C^\infty$ smoothness on $\mathbb{R}^d$.
2. **Collocation matrix positive definiteness and nodal interpolation unisolvency**: strict
   positive definiteness of the Gaussian collocation matrix at pairwise distinct nodes for every
   nonzero shape parameter $\varepsilon \ne 0$, unique solvability of the nodal collocation system
   for arbitrary right-hand data, the canonical Gaussian RBF interpolant operator
   `RadialBasis.gaussianRBFInterpolant`, and sharpness witnesses when $\varepsilon = 0$ or when two
   nodes coincide.
3. **Native-space RKHS fill-distance convergence**: realization of the Gaussian native space via
   `Matrix.PosSemidef.rkhs`, the power-function bound
   $P_X(x) \le \sqrt{2}\,|\varepsilon|\,h_{X,\Omega}$ on any bounded domain $\Omega \subseteq
   \mathbb{R}^d$, pointwise and uniform supremum error bounds
   $\sup_{x \in \Omega} |u(x) - u_{\mathrm{RBF}}(x)| \le (\sqrt{2}\,|\varepsilon|\,\|u\|)\,
   h_{X,\Omega}$, and uniform convergence to $0$ as $h_{X,\Omega} \to 0$.
4. **Paper-parameter benchmark witness ($N = 100$, $\varepsilon = 1/10$ on $[0, 1]$)**: the
   100-point uniform collocation grid on $[0, 1] \subset \mathbb{R}^1$ with shape parameter
   $\varepsilon = 1/10$, injectivity, the fill-distance bound $h_{X,[0,1]} \le 1/100$ (sharpened to
   $1/198$), and instantiation of unique solvability and concrete $< 10^{-3}$ uniform error bounds
   on an explicit non-nodal unit-norm Gaussian RKHS target function.

## Main declarations

* `Papers.«arxiv-2506.20457».gaussianShapeProfile`,
  `Papers.«arxiv-2506.20457».gaussianShapeProfile_zero_right`,
  `Papers.«arxiv-2506.20457».gaussianShapeProfile_pos`,
  `Papers.«arxiv-2506.20457».gaussianShapeProfile_le_one`,
  `Papers.«arxiv-2506.20457».one_sub_gaussianShapeProfile_le`,
  `Papers.«arxiv-2506.20457».gaussianShapeProfile_norm_sub_eq_gaussianKernel`.
* `Papers.«arxiv-2506.20457».meshlessGaussianRBF`,
  `Papers.«arxiv-2506.20457».meshlessGaussianRBF_eq_sum_gaussianKernel`,
  `Papers.«arxiv-2506.20457».meshlessGaussianRBFLinearMap`,
  `Papers.«arxiv-2506.20457».contDiff_meshlessGaussianRBF`.
* `Papers.«arxiv-2506.20457».gaussianCollocationMatrix`,
  `Papers.«arxiv-2506.20457».posDef_gaussianCollocationMatrix`,
  `Papers.«arxiv-2506.20457».not_posDef_gaussianCollocationMatrix_of_eq`,
  `Papers.«arxiv-2506.20457».not_posDef_gaussianCollocationMatrix_zero`,
  `Papers.«arxiv-2506.20457».existsUnique_meshlessGaussianRBF_interpolant`,
  `Papers.«arxiv-2506.20457».gaussianRBFCoeffs`,
  `Papers.«arxiv-2506.20457».gaussianRBFInterpolant`,
  `Papers.«arxiv-2506.20457».gaussianRBFInterpolant_spec`,
  `Papers.«arxiv-2506.20457».contDiff_gaussianRBFInterpolant`.
* `Papers.«arxiv-2506.20457».posSemidef_gaussianKernel`,
  `Papers.«arxiv-2506.20457».GaussianNativeSpace`,
  `Papers.«arxiv-2506.20457».gaussianNativeRKHS`,
  `Papers.«arxiv-2506.20457».gaussianRBFNativeInterpolant`,
  `Papers.«arxiv-2506.20457».powerFunction_gaussianNativeRKHS_le_fillDistance`,
  `Papers.«arxiv-2506.20457».abs_sub_gaussianRBFInterpolant_le_fillDistance`,
  `Papers.«arxiv-2506.20457».sSup_abs_sub_gaussianRBFInterpolant_le_fillDistance`,
  `Papers.«arxiv-2506.20457».tendsto_sSup_abs_sub_gaussianRBFInterpolant_zero`,
  `Papers.«arxiv-2506.20457».tendstoUniformlyOn_gaussianRBFInterpolant`.
* `Papers.«arxiv-2506.20457».unitIntervalEuclidean1`,
  `Papers.«arxiv-2506.20457».jaliliShapeParam`,
  `Papers.«arxiv-2506.20457».jaliliCollocationGrid100`,
  `Papers.«arxiv-2506.20457».injective_jaliliCollocationGrid100`,
  `Papers.«arxiv-2506.20457».fillDistance_jaliliCollocationGrid100_le`,
  `Papers.«arxiv-2506.20457».jaliliBenchmarkTarget`,
  `Papers.«arxiv-2506.20457».existsUnique_jaliliBenchmark_interpolant`,
  `Papers.«arxiv-2506.20457».sSup_abs_sub_jaliliBenchmark_interpolant_le`,
  `Papers.«arxiv-2506.20457».sSup_abs_sub_jaliliBenchmark_interpolant_lt_inv_1000`.

## Source correspondence

`Template-HPSTM.tex`, Sections 2.5–2.6 (`\section{Methodology}`):
* Section 2.5 (*Basic Idea of Meshless RBF Method*):
  `gaussianShapeProfile`, `gaussianShapeProfile_norm_sub_eq_gaussianKernel`,
  `meshlessGaussianRBF`, `contDiff_meshlessGaussianRBF`, `gaussianCollocationMatrix`,
  `posDef_gaussianCollocationMatrix`, `existsUnique_meshlessGaussianRBF_interpolant`,
  `gaussianRBFInterpolant`, `gaussianRBFInterpolant_spec`.
* Section 2.6 (*Convergence of Meshless RBF Method*):
  `GaussianNativeSpace`, `gaussianNativeRKHS`,
  `powerFunction_gaussianNativeRKHS_le_fillDistance`,
  `abs_sub_gaussianRBFInterpolant_le_fillDistance`,
  `sSup_abs_sub_gaussianRBFInterpolant_le_fillDistance`,
  `tendsto_sSup_abs_sub_gaussianRBFInterpolant_zero`,
  `tendstoUniformlyOn_gaussianRBFInterpolant`.
* Paper benchmark configuration ($N = 100$ collocation points, $\varepsilon = 0.1$):
  `unitIntervalEuclidean1`, `jaliliShapeParam`, `jaliliCollocationGrid100`,
  `injective_jaliliCollocationGrid100`, `fillDistance_jaliliCollocationGrid100_le`,
  `jaliliBenchmarkTarget`, `existsUnique_jaliliBenchmark_interpolant`,
  `sSup_abs_sub_jaliliBenchmark_interpolant_le`.
-/

public section

open Filter Matrix RadialBasis Set
open scoped ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2506_20457

/-! ### 1. Gaussian RBF Shape Profile and Meshless Expansion -/

section ProfileAndExpansion

/-- The Gaussian radial basis profile $\phi_\varepsilon(r) = \exp(-\varepsilon^2 r^2)$ with shape
parameter $\varepsilon \in \mathbb{R}$ and radial argument $r \in \mathbb{R}$. -/
noncomputable def gaussianShapeProfile (ε r : ℝ) : ℝ :=
  Real.exp (-(ε ^ 2 * r ^ 2))

/-- Definitional formula for `Papers.«arxiv-2506.20457».gaussianShapeProfile`. -/
theorem gaussianShapeProfile_def (ε r : ℝ) :
    gaussianShapeProfile ε r = Real.exp (-(ε ^ 2 * r ^ 2)) := by rfl

/-- At zero radius $r = 0$, the Gaussian shape profile evaluates to $1$. -/
@[simp, grind =]
theorem gaussianShapeProfile_zero_right (ε : ℝ) : gaussianShapeProfile ε 0 = 1 := by
  simp [gaussianShapeProfile_def]

/-- At zero shape parameter $\varepsilon = 0$, the Gaussian shape profile is identically $1$. -/
@[simp, grind =]
theorem gaussianShapeProfile_zero_left (r : ℝ) : gaussianShapeProfile 0 r = 1 := by
  simp [gaussianShapeProfile_def]

/-- Evenness of `gaussianShapeProfile` in the shape parameter $\varepsilon$. -/
@[simp, grind =]
theorem gaussianShapeProfile_neg_left (ε r : ℝ) :
    gaussianShapeProfile (-ε) r = gaussianShapeProfile ε r := by simp [gaussianShapeProfile_def]

/-- Evenness of `gaussianShapeProfile` in the radial variable $r$. -/
@[simp, grind =]
theorem gaussianShapeProfile_neg_right (ε r : ℝ) :
    gaussianShapeProfile ε (-r) = gaussianShapeProfile ε r := by simp [gaussianShapeProfile_def]

/-- Strict positivity of the Gaussian shape profile: $0 < \exp(-\varepsilon^2 r^2)$. -/
theorem gaussianShapeProfile_pos (ε r : ℝ) : 0 < gaussianShapeProfile ε r := by
  rw [gaussianShapeProfile_def]
  exact Real.exp_pos _

/-- Upper bound $\exp(-\varepsilon^2 r^2) \le 1$ for all $\varepsilon, r \in \mathbb{R}$. -/
theorem gaussianShapeProfile_le_one (ε r : ℝ) :
    gaussianShapeProfile ε r ≤ 1 := by
  rw [gaussianShapeProfile_def]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

/-- Quadratic increment bound $1 - \exp(-\varepsilon^2 r^2) \le \varepsilon^2 r^2$ for all
$\varepsilon, r \in \mathbb{R}$. -/
theorem one_sub_gaussianShapeProfile_le (ε r : ℝ) :
    1 - gaussianShapeProfile ε r ≤ ε ^ 2 * r ^ 2 := by
  rw [gaussianShapeProfile_def]
  linarith [Real.add_one_le_exp (-(ε ^ 2 * r ^ 2))]

/-- Bridge between `gaussianShapeProfile` evaluated at $\|x - y\|$ and `RadialBasis.gaussianKernel`
with scale parameter $t = \varepsilon^2$. -/
theorem gaussianShapeProfile_norm_sub_eq_gaussianKernel {E : Type*} [SeminormedAddCommGroup E]
    (ε : ℝ) (x y : E) :
    gaussianShapeProfile ε ‖x - y‖ = gaussianKernel (ε ^ 2) x y := by
  rw [gaussianShapeProfile_def, gaussianKernel_def, neg_mul]

/-- The meshless Gaussian radial basis function expansion
$u_{\mathrm{RBF}}(x) = \sum_{j=0}^{N-1} \lambda_j \exp(-\varepsilon^2 \|x - c_j\|^2)$ on
`EuclideanSpace ℝ (Fin d)` with shape parameter $\varepsilon$, collocation centers `centers`, and
expansion coefficients `lam`. -/
noncomputable def meshlessGaussianRBF {d N : ℕ} (ε : ℝ)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (lam : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin N, lam j * gaussianShapeProfile ε ‖x - centers j‖

/-- Definitional formula for `Papers.«arxiv-2506.20457».meshlessGaussianRBF`. -/
theorem meshlessGaussianRBF_def {d N : ℕ} (ε : ℝ) (centers : Fin N → EuclideanSpace ℝ (Fin d))
    (lam : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    meshlessGaussianRBF ε centers lam x =
      ∑ j : Fin N, lam j * gaussianShapeProfile ε ‖x - centers j‖ := by rfl

/-- Representation of `meshlessGaussianRBF` in terms of `RadialBasis.gaussianKernel (ε ^ 2)`. -/
theorem meshlessGaussianRBF_eq_sum_gaussianKernel {d N : ℕ} (ε : ℝ)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (lam : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    meshlessGaussianRBF ε centers lam x =
      ∑ j : Fin N, lam j * gaussianKernel (ε ^ 2) x (centers j) := by
  rw [meshlessGaussianRBF_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [gaussianShapeProfile_norm_sub_eq_gaussianKernel]

/-- The meshless Gaussian RBF expansion with zero coefficient vector vanishes identically. -/
@[simp, grind =]
theorem meshlessGaussianRBF_zero {d N : ℕ} (ε : ℝ) (centers : Fin N → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : meshlessGaussianRBF ε centers 0 x = 0 := by
  simp [meshlessGaussianRBF_def]

/-- Additivity of `meshlessGaussianRBF` in the coefficient vector `lam`. -/
theorem meshlessGaussianRBF_add {d N : ℕ} (ε : ℝ) (centers : Fin N → EuclideanSpace ℝ (Fin d))
    (lam₁ lam₂ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    meshlessGaussianRBF ε centers (lam₁ + lam₂) x =
      meshlessGaussianRBF ε centers lam₁ x + meshlessGaussianRBF ε centers lam₂ x := by
  simp [meshlessGaussianRBF_def, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `meshlessGaussianRBF` in the coefficient vector `lam`. -/
theorem meshlessGaussianRBF_smul {d N : ℕ} (ε : ℝ) (centers : Fin N → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (lam : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    meshlessGaussianRBF ε centers (c • lam) x = c * meshlessGaussianRBF ε centers lam x := by
  simp [meshlessGaussianRBF_def, mul_assoc, Finset.mul_sum]

/-- Subtraction of coefficient vectors in `meshlessGaussianRBF`. -/
theorem meshlessGaussianRBF_sub {d N : ℕ} (ε : ℝ) (centers : Fin N → EuclideanSpace ℝ (Fin d))
    (lam₁ lam₂ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    meshlessGaussianRBF ε centers (lam₁ - lam₂) x =
      meshlessGaussianRBF ε centers lam₁ x - meshlessGaussianRBF ε centers lam₂ x := by
  simp [meshlessGaussianRBF_def, sub_mul, Finset.sum_sub_distrib]

/-- Linear map bundling `lam ↦ meshlessGaussianRBF ε centers lam`. -/
noncomputable def meshlessGaussianRBFLinearMap {d N : ℕ} (ε : ℝ)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) :
    (Fin N → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) where
  toFun lam := meshlessGaussianRBF ε centers lam
  map_add' lam₁ lam₂ := funext (meshlessGaussianRBF_add ε centers lam₁ lam₂)
  map_smul' c lam := funext (meshlessGaussianRBF_smul ε centers c lam)

/-- Definitional formula for `Papers.«arxiv-2506.20457».meshlessGaussianRBFLinearMap`. -/
theorem meshlessGaussianRBFLinearMap_def {d N : ℕ} (ε : ℝ)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) :
    meshlessGaussianRBFLinearMap ε centers =
      { toFun := fun lam ↦ meshlessGaussianRBF ε centers lam
        map_add' := fun lam₁ lam₂ ↦ funext (meshlessGaussianRBF_add ε centers lam₁ lam₂)
        map_smul' := fun c lam ↦ funext (meshlessGaussianRBF_smul ε centers c lam) } := by rfl

@[simp, grind =]
theorem meshlessGaussianRBFLinearMap_apply {d N : ℕ} (ε : ℝ)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (lam : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    meshlessGaussianRBFLinearMap ε centers lam x = meshlessGaussianRBF ε centers lam x := by rfl

/-- Global $C^n$ smoothness of a single translated Gaussian radial basis function
$x \mapsto \exp(-\varepsilon^2 \|x - c\|^2)$ on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_gaussianShapeProfile_norm_sub {d : ℕ} (ε : ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ gaussianShapeProfile ε ‖x - c‖) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ gaussianShapeProfile ε ‖x - c‖) =
      fun x ↦ Real.exp (-(ε ^ 2 * ⟪x - c, x - c⟫_ℝ)) := by
    ext x; rw [gaussianShapeProfile_def, real_inner_self_eq_norm_sq]
  rw [heq]
  have hsub : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ x - c) :=
    contDiff_id.sub contDiff_const
  exact ((contDiff_const.mul (hsub.inner ℝ hsub)).neg).exp

/-- Global $C^\infty$ smoothness of every meshless Gaussian RBF expansion
`meshlessGaussianRBF ε centers lam` on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_meshlessGaussianRBF {d N : ℕ} (ε : ℝ)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (lam : Fin N → ℝ) :
    ContDiff ℝ ∞ (meshlessGaussianRBF ε centers lam) := by
  unfold meshlessGaussianRBF
  exact ContDiff.sum fun j _ ↦
    contDiff_const.mul (contDiff_gaussianShapeProfile_norm_sub ε (centers j) ∞)

end ProfileAndExpansion

/-! ### 2. Collocation Matrix Positive Definiteness and Nodal Interpolation Unisolvency -/

section CollocationUnisolvency

/-- The $N \times N$ Gaussian RBF collocation (interpolation) matrix with entries
$A_{i,j} = \exp(-\varepsilon^2 \|c_i - c_j\|^2)$. -/
noncomputable def gaussianCollocationMatrix {d N : ℕ} (ε : ℝ)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ gaussianShapeProfile ε ‖centers i - centers j‖

/-- Definitional formula for `Papers.«arxiv-2506.20457».gaussianCollocationMatrix`. -/
theorem gaussianCollocationMatrix_def {d N : ℕ} (ε : ℝ)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) :
    gaussianCollocationMatrix ε centers =
      Matrix.of fun i j ↦ gaussianShapeProfile ε ‖centers i - centers j‖ := by rfl

@[simp, grind =]
theorem gaussianCollocationMatrix_apply {d N : ℕ} (ε : ℝ)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    gaussianCollocationMatrix ε centers i j = gaussianShapeProfile ε ‖centers i - centers j‖ := by
  rfl

/-- Diagonal entries of `gaussianCollocationMatrix` are identically equal to $1$. -/
theorem gaussianCollocationMatrix_diag {d N : ℕ} (ε : ℝ)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    gaussianCollocationMatrix ε centers i i = 1 := by
  simp [gaussianCollocationMatrix_apply]

/-- Symmetry of the Gaussian collocation matrix. -/
theorem isSymm_gaussianCollocationMatrix {d N : ℕ} (ε : ℝ)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) :
    (gaussianCollocationMatrix ε centers).IsSymm := by
  ext i j
  simp [gaussianCollocationMatrix_apply, norm_sub_rev]

/-- Evaluating the matrix-vector product `(gaussianCollocationMatrix ε centers *ᵥ lam) i` produces
the meshless Gaussian RBF expansion at the $i$-th collocation center `centers i`. -/
theorem gaussianCollocationMatrix_mulVec_apply {d N : ℕ} (ε : ℝ)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (lam : Fin N → ℝ) (i : Fin N) :
    (gaussianCollocationMatrix ε centers *ᵥ lam) i =
      meshlessGaussianRBF ε centers lam (centers i) := by
  simp only [Matrix.mulVec, dotProduct, gaussianCollocationMatrix_apply, meshlessGaussianRBF_def]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Strict positive definiteness of the Gaussian collocation matrix**: for every dimension $d$,
every node count $N$, every nonzero shape parameter $\varepsilon \ne 0$, and every injective tuple
of collocation centers `centers : Fin N → EuclideanSpace ℝ (Fin d)`, the collocation matrix
`gaussianCollocationMatrix ε centers` is strictly positive definite. -/
theorem posDef_gaussianCollocationMatrix {d N : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    {centers : Fin N → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective centers) :
    (gaussianCollocationMatrix ε centers).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun i j ↦ by simp [norm_sub_rev], fun v hv ↦ ?_⟩
  cases N with
  | zero => exact (hv (Subsingleton.elim v 0)).elim
  | succ m =>
    have hcpd := (Matrix.isStrictlyCPD_iff.mp
      (isStrictlyCPD_bot_gaussianKernel (V := EuclideanSpace ℝ (Fin d))
        (sq_pos_of_ne_zero hε))).2 m centers hinj v hv (by simp)
    have hquad : star v ⬝ᵥ (gaussianCollocationMatrix ε centers *ᵥ v) =
        ∑ j : Fin (m + 1), ∑ k : Fin (m + 1),
          v j * v k * gaussianKernel (ε ^ 2) (centers j) (centers k) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, gaussianCollocationMatrix_apply,
        gaussianShapeProfile_norm_sub_eq_gaussianKernel, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rwa [hquad]

/-- Hypothesis-sharpness witness (injectivity): if two distinct indices share the same center
(`centers i = centers j` for `i ≠ j`), then `gaussianCollocationMatrix ε centers` is not strictly
positive definite. -/
theorem not_posDef_gaussianCollocationMatrix_of_eq {d N : ℕ} (ε : ℝ)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) {i j : Fin N} (hij : i ≠ j)
    (heq : centers i = centers j) :
    ¬ (gaussianCollocationMatrix ε centers).PosDef := by
  intro hpd
  have hsub_inj : Function.Injective ![i, j] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hsub := hpd.submatrix hsub_inj
  let w : Fin 2 → ℝ := ![1, -1]
  have hw : w ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 0
    norm_num [w] at h1
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hsub).2 hw
  have hzero :
      star w ⬝ᵥ ((gaussianCollocationMatrix ε centers).submatrix ![i, j] ![i, j] *ᵥ w) = 0 := by
    simp [w, dotProduct, Matrix.mulVec, Fin.sum_univ_two, heq]
  linarith

/-- Hypothesis-sharpness witness ($\varepsilon \ne 0$): at $\varepsilon = 0$ with $N \ge 2$, the
all-ones matrix `gaussianCollocationMatrix 0 centers` is singular and hence not positive definite
even when `centers` is injective. -/
theorem not_posDef_gaussianCollocationMatrix_zero {d m : ℕ}
    (centers : Fin (m + 2) → EuclideanSpace ℝ (Fin d)) :
    ¬ (gaussianCollocationMatrix 0 centers).PosDef := by
  have heq : gaussianCollocationMatrix 0 centers =
      gaussianCollocationMatrix 1 (fun _ : Fin (m + 2) ↦ (0 : EuclideanSpace ℝ (Fin d))) := by
    ext i j
    simp
  rw [heq]
  exact not_posDef_gaussianCollocationMatrix_of_eq 1 _ (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (fun h ↦ by simpa using congrArg Fin.val h) rfl

/-- **Meshless Gaussian RBF collocation unisolvency**: for every dimension $d$, every node count
$N$, every nonzero shape parameter $\varepsilon \ne 0$, every injective family of collocation nodes
`centers : Fin N → EuclideanSpace ℝ (Fin d)`, and every target value vector `rhs : Fin N → ℝ`,
there exists a unique coefficient vector `lam : Fin N → ℝ` whose Gaussian RBF expansion takes the
prescribed values `rhs i` at every node `centers i`. -/
theorem existsUnique_meshlessGaussianRBF_interpolant {d N : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    {centers : Fin N → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective centers)
    (rhs : Fin N → ℝ) :
    ∃! lam : Fin N → ℝ, ∀ i : Fin N, meshlessGaussianRBF ε centers lam (centers i) = rhs i := by
  let A := gaussianCollocationMatrix ε centers
  have hpd : A.PosDef := posDef_gaussianCollocationMatrix hε hinj
  let T : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) := Matrix.mulVecLin A
  have hinjT : Function.Injective T := by
    refine (LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_))
    by_contra hv0
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hv0
    have hmul0 : A *ᵥ v = 0 := LinearMap.mem_ker.mp hv
    rw [hmul0, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hbijT : Function.Bijective T := ⟨hinjT, LinearMap.injective_iff_surjective.mp hinjT⟩
  obtain ⟨lam, hlam, huniq⟩ := hbijT.existsUnique rhs
  refine ⟨lam, fun i ↦ ?_, fun lam' hlam' ↦ huniq lam' ?_⟩
  · rw [← gaussianCollocationMatrix_mulVec_apply]
    exact congrFun hlam i
  · ext i
    change (gaussianCollocationMatrix ε centers *ᵥ lam') i = rhs i
    rw [gaussianCollocationMatrix_mulVec_apply, hlam' i]

/-- The unique collocation coefficient vector solving
`∀ i, meshlessGaussianRBF ε centers lam (centers i) = rhs i`. -/
noncomputable def gaussianRBFCoeffs {d N : ℕ} (ε : ℝ) (hε : ε ≠ 0)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective centers)
    (rhs : Fin N → ℝ) : Fin N → ℝ :=
  (existsUnique_meshlessGaussianRBF_interpolant hε hinj rhs).choose

/-- Definitional formula for `Papers.«arxiv-2506.20457».gaussianRBFCoeffs`. -/
theorem gaussianRBFCoeffs_def {d N : ℕ} (ε : ℝ) (hε : ε ≠ 0)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective centers)
    (rhs : Fin N → ℝ) :
    gaussianRBFCoeffs ε hε centers hinj rhs =
      (existsUnique_meshlessGaussianRBF_interpolant hε hinj rhs).choose := by rfl

/-- Nodal specification of `gaussianRBFCoeffs`: the associated `meshlessGaussianRBF` expansion
matches `rhs` at every collocation center. -/
@[simp]
theorem gaussianRBFCoeffs_spec {d N : ℕ} (ε : ℝ) (hε : ε ≠ 0)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective centers)
    (rhs : Fin N → ℝ) (i : Fin N) :
    meshlessGaussianRBF ε centers (gaussianRBFCoeffs ε hε centers hinj rhs) (centers i) =
      rhs i := by
  rw [gaussianRBFCoeffs_def]
  exact (existsUnique_meshlessGaussianRBF_interpolant hε hinj rhs).choose_spec.1 i

/-- Uniqueness of `gaussianRBFCoeffs`: any coefficient vector matching `rhs` at all collocation
centers equals `gaussianRBFCoeffs ε hε centers hinj rhs`. -/
theorem eq_gaussianRBFCoeffs_of_interp {d N : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    {centers : Fin N → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective centers)
    {rhs lam : Fin N → ℝ}
    (hlam : ∀ i : Fin N, meshlessGaussianRBF ε centers lam (centers i) = rhs i) :
    lam = gaussianRBFCoeffs ε hε centers hinj rhs := by
  rw [gaussianRBFCoeffs_def]
  exact (existsUnique_meshlessGaussianRBF_interpolant hε hinj rhs).choose_spec.2 lam hlam

/-- Matrix-vector equation satisfied by `gaussianRBFCoeffs`. -/
@[simp]
theorem gaussianCollocationMatrix_mulVec_gaussianRBFCoeffs {d N : ℕ} (ε : ℝ) (hε : ε ≠ 0)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective centers)
    (rhs : Fin N → ℝ) :
    gaussianCollocationMatrix ε centers *ᵥ gaussianRBFCoeffs ε hε centers hinj rhs = rhs := by
  ext i
  rw [gaussianCollocationMatrix_mulVec_apply, gaussianRBFCoeffs_spec]

/-- The unique meshless Gaussian RBF nodal interpolant to a function
`u : EuclideanSpace ℝ (Fin d) → ℝ` at pairwise distinct collocation nodes `centers` with nonzero
shape parameter $\varepsilon \ne 0$. -/
noncomputable def gaussianRBFInterpolant {d N : ℕ} (ε : ℝ) (hε : ε ≠ 0)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective centers)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  meshlessGaussianRBF ε centers (gaussianRBFCoeffs ε hε centers hinj (fun i ↦ u (centers i)))

/-- Definitional formula for `Papers.«arxiv-2506.20457».gaussianRBFInterpolant`. -/
theorem gaussianRBFInterpolant_def {d N : ℕ} (ε : ℝ) (hε : ε ≠ 0)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective centers)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    gaussianRBFInterpolant ε hε centers hinj u =
      meshlessGaussianRBF ε centers
        (gaussianRBFCoeffs ε hε centers hinj (fun i ↦ u (centers i))) := by rfl

/-- Nodal interpolation specification: `gaussianRBFInterpolant` agrees with `u` at every
collocation center `centers i`. -/
@[simp]
theorem gaussianRBFInterpolant_spec {d N : ℕ} (ε : ℝ) (hε : ε ≠ 0)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective centers)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    gaussianRBFInterpolant ε hε centers hinj u (centers i) = u (centers i) := by
  rw [gaussianRBFInterpolant_def, gaussianRBFCoeffs_spec]

/-- Global $C^\infty$ smoothness of `gaussianRBFInterpolant` on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_gaussianRBFInterpolant {d N : ℕ} (ε : ℝ) (hε : ε ≠ 0)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective centers)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    ContDiff ℝ ∞ (gaussianRBFInterpolant ε hε centers hinj u) := by
  rw [gaussianRBFInterpolant_def]
  exact contDiff_meshlessGaussianRBF ε centers _

/-- Nodal data congruence: two functions agreeing on all collocation centers have the exact same
Gaussian RBF interpolant everywhere. -/
theorem gaussianRBFInterpolant_congr_nodes {d N : ℕ} (ε : ℝ) (hε : ε ≠ 0)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective centers)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (huv : ∀ i : Fin N, u (centers i) = v (centers i)) :
    gaussianRBFInterpolant ε hε centers hinj u = gaussianRBFInterpolant ε hε centers hinj v := by
  rw [gaussianRBFInterpolant_def, gaussianRBFInterpolant_def, funext huv]

/-- Uniqueness characterization of `gaussianRBFInterpolant`: any meshless Gaussian RBF expansion
matching `u` at all collocation centers coincides identically with
`gaussianRBFInterpolant ε hε centers hinj u`. -/
theorem eq_gaussianRBFInterpolant_of_interp {d N : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    {centers : Fin N → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective centers)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {lam : Fin N → ℝ}
    (hlam : ∀ i : Fin N, meshlessGaussianRBF ε centers lam (centers i) = u (centers i)) :
    meshlessGaussianRBF ε centers lam = gaussianRBFInterpolant ε hε centers hinj u := by
  rw [gaussianRBFInterpolant_def, eq_gaussianRBFCoeffs_of_interp hε hinj hlam]

end CollocationUnisolvency

/-! ### 3. Native-Space RKHS Power-Function and Fill-Distance Error Bounds -/

section FillDistanceConvergence

/-- Positive semidefiniteness of `gaussianKernel (ε ^ 2)` on any real inner-product space `V`. -/
theorem posSemidef_gaussianKernel {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ε : ℝ) : Matrix.PosSemidef (gaussianKernel (ε ^ 2) (E := V)) := by
  have heq : gaussianKernel (ε ^ 2) (E := V) =
      fun a b : V ↦ Real.exp (-(ε ^ 2 * ‖a - b‖ ^ 2)) := by
    ext a b
    rw [gaussianKernel_def, neg_mul]
  rw [heq]
  exact Matrix.posSemidef_rexp_neg_mul_sq_norm (V := V) (sq_nonneg ε)

/-- The Gaussian native space (Kolmogorov reproducing kernel Hilbert space) on
`EuclideanSpace ℝ (Fin d)` associated to `gaussianKernel (ε ^ 2)`. -/
noncomputable abbrev GaussianNativeSpace (d : ℕ) (ε : ℝ) :=
  (posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin d)) ε).KolmogorovSpace

/-- Canonical scalar reproducing kernel Hilbert space structure on `GaussianNativeSpace d ε`
induced by `Matrix.PosSemidef.rkhs`. -/
noncomputable abbrev gaussianNativeRKHS (d : ℕ) (ε : ℝ) :
    RKHS ℝ (GaussianNativeSpace d ε) (EuclideanSpace ℝ (Fin d)) ℝ :=
  (posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin d)) ε).rkhs

/-- Definitional formula for `Papers.«arxiv-2506.20457».gaussianNativeRKHS`. -/
theorem gaussianNativeRKHS_def (d : ℕ) (ε : ℝ) :
    gaussianNativeRKHS d ε =
      (posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin d)) ε).rkhs := by rfl

/-- Element of `GaussianNativeSpace d ε` representing the nodal Gaussian RBF interpolant of `u`. -/
noncomputable def gaussianRBFNativeInterpolant {d N : ℕ} (ε : ℝ) (hε : ε ≠ 0)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective centers)
    (u : GaussianNativeSpace d ε) : GaussianNativeSpace d ε :=
  let : RKHS ℝ (GaussianNativeSpace d ε) (EuclideanSpace ℝ (Fin d)) ℝ := gaussianNativeRKHS d ε
  ∑ j : Fin N,
    gaussianRBFCoeffs ε hε centers hinj (fun i ↦ u (centers i)) j •
      RKHS.kerFun (GaussianNativeSpace d ε) (centers j) 1

/-- Definitional formula for `Papers.«arxiv-2506.20457».gaussianRBFNativeInterpolant`. -/
theorem gaussianRBFNativeInterpolant_def {d N : ℕ} (ε : ℝ) (hε : ε ≠ 0)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective centers)
    (u : GaussianNativeSpace d ε) :
    let : RKHS ℝ (GaussianNativeSpace d ε) (EuclideanSpace ℝ (Fin d)) ℝ := gaussianNativeRKHS d ε
    gaussianRBFNativeInterpolant ε hε centers hinj u =
      ∑ j : Fin N,
        gaussianRBFCoeffs ε hε centers hinj (fun i ↦ u (centers i)) j •
          RKHS.kerFun (GaussianNativeSpace d ε) (centers j) 1 := by
  intro
  rfl

/-- `gaussianRBFNativeInterpolant` belongs to the nodal kernel subspace
`RKHS.nodalSubspace (GaussianNativeSpace d ε) centers`. -/
theorem gaussianRBFNativeInterpolant_mem_nodalSubspace {d N : ℕ} (ε : ℝ) (hε : ε ≠ 0)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective centers)
    (u : GaussianNativeSpace d ε) :
    let : RKHS ℝ (GaussianNativeSpace d ε) (EuclideanSpace ℝ (Fin d)) ℝ := gaussianNativeRKHS d ε
    gaussianRBFNativeInterpolant ε hε centers hinj u ∈
      RKHS.nodalSubspace (GaussianNativeSpace d ε) centers := by
  intro
  rw [gaussianRBFNativeInterpolant_def]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (RKHS.kerFun_mem_nodalSubspace centers j)

/-- Pointwise coincidence of `gaussianRBFNativeInterpolant` with `gaussianRBFInterpolant`. -/
theorem gaussianRBFNativeInterpolant_apply {d N : ℕ} (ε : ℝ) (hε : ε ≠ 0)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective centers)
    (u : GaussianNativeSpace d ε) (x : EuclideanSpace ℝ (Fin d)) :
    let : RKHS ℝ (GaussianNativeSpace d ε) (EuclideanSpace ℝ (Fin d)) ℝ := gaussianNativeRKHS d ε
    gaussianRBFNativeInterpolant ε hε centers hinj u x =
      gaussianRBFInterpolant ε hε centers hinj u x := by
  intro
  let hk := posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin d)) ε
  rw [← RKHS.eval_apply (H := GaussianNativeSpace d ε) x, gaussianRBFNativeInterpolant_def,
    map_sum, gaussianRBFInterpolant_def, meshlessGaussianRBF_eq_sum_gaussianKernel]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, RKHS.eval_apply, RKHS.kerFun_apply, hk.rkhs_kernel_one]

/-- Minimal-norm bound in the Gaussian native space: the native interpolant has Hilbert-space norm
at most `‖u‖`. -/
theorem norm_gaussianRBFNativeInterpolant_le {d N : ℕ} (ε : ℝ) (hε : ε ≠ 0)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective centers)
    (u : GaussianNativeSpace d ε) :
    ‖gaussianRBFNativeInterpolant ε hε centers hinj u‖ ≤ ‖u‖ := by
  let : RKHS ℝ (GaussianNativeSpace d ε) (EuclideanSpace ℝ (Fin d)) ℝ := gaussianNativeRKHS d ε
  refine RKHS.norm_le_of_interpolates
    (gaussianRBFNativeInterpolant_mem_nodalSubspace ε hε centers hinj u)
    (fun j ↦ ?_) (fun _ ↦ rfl)
  rw [gaussianRBFNativeInterpolant_apply, gaussianRBFInterpolant_spec]

/-- Lipschitz bound on Kolmogorov feature vectors in `GaussianNativeSpace d ε`:
$\|\Phi_x - \Phi_y\| \le \sqrt{2}\,|\varepsilon|\,\mathrm{dist}(x, y)$. -/
private lemma norm_kolmogorovFeature_gaussian_sub_le {d : ℕ} (ε : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖(posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin d)) ε).kolmogorovFeature x -
        (posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin d)) ε).kolmogorovFeature y‖ ≤
      Real.sqrt 2 * |ε| * dist x y := by
  let hk := posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin d)) ε
  have hsq : ‖hk.kolmogorovFeature x - hk.kolmogorovFeature y‖ ^ 2 ≤
      (Real.sqrt 2 * |ε| * dist x y) ^ 2 := by
    calc
      ‖hk.kolmogorovFeature x - hk.kolmogorovFeature y‖ ^ 2
        = RCLike.re (gaussianKernel (ε ^ 2) x x) -
            2 * RCLike.re (gaussianKernel (ε ^ 2) x y) +
            RCLike.re (gaussianKernel (ε ^ 2) y y) := hk.norm_kolmogorovFeature_sub_sq x y
      _ = 2 * (1 - gaussianShapeProfile ε ‖x - y‖) := by
            simp only [RCLike.re_to_real, gaussianKernel_self,
              ← gaussianShapeProfile_norm_sub_eq_gaussianKernel]; ring
      _ ≤ 2 * (ε ^ 2 * ‖x - y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (one_sub_gaussianShapeProfile_le ε ‖x - y‖) (by norm_num)
      _ = (Real.sqrt 2 * |ε| * dist x y) ^ 2 := by
            rw [dist_eq_norm, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Single-node bound on the Gaussian RKHS power function: for every node index `j : Fin N`,
$P_X(x) \le \sqrt{2}\,|\varepsilon|\,\mathrm{dist}(x, c_j)$. -/
theorem powerFunction_gaussianNativeRKHS_le_dist {d N : ℕ} (ε : ℝ)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    let : RKHS ℝ (GaussianNativeSpace d ε) (EuclideanSpace ℝ (Fin d)) ℝ := gaussianNativeRKHS d ε
    RKHS.powerFunction (GaussianNativeSpace d ε) centers x ≤
      Real.sqrt 2 * |ε| * dist x (centers j) := by
  intro
  classical
  let hk := posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin d)) ε
  rw [RKHS.powerFunction_def]
  have hmem :
      ‖RKHS.kerFun (GaussianNativeSpace d ε) x 1 -
          ∑ k : Fin N, (Pi.single j (1 : ℝ) : Fin N → ℝ) k •
            RKHS.kerFun (GaussianNativeSpace d ε) (centers k) 1‖ ∈
        Set.range (fun u : Fin N → ℝ ↦
          ‖RKHS.kerFun (GaussianNativeSpace d ε) x 1 -
            ∑ k : Fin N, u k • RKHS.kerFun (GaussianNativeSpace d ε) (centers k) 1‖) :=
    ⟨Pi.single j 1, rfl⟩
  have hle_inf :
      sInf (Set.range fun u : Fin N → ℝ ↦
          ‖RKHS.kerFun (GaussianNativeSpace d ε) x 1 -
            ∑ k : Fin N, u k • RKHS.kerFun (GaussianNativeSpace d ε) (centers k) 1‖) ≤
        ‖RKHS.kerFun (GaussianNativeSpace d ε) x 1 -
          RKHS.kerFun (GaussianNativeSpace d ε) (centers j) 1‖ := by
    refine (csInf_le ⟨0, ?_⟩ hmem).trans ?_
    · rintro _ ⟨u, rfl⟩; exact norm_nonneg _
    · simp
  have hker_eq :
      ‖RKHS.kerFun (GaussianNativeSpace d ε) x 1 -
          RKHS.kerFun (GaussianNativeSpace d ε) (centers j) 1‖ =
        ‖hk.kolmogorovFeature x - hk.kolmogorovFeature (centers j)‖ := by
    rw [hk.rkhs_kerFun_one, hk.rkhs_kerFun_one]
  exact hle_inf.trans (hker_eq.trans_le (norm_kolmogorovFeature_gaussian_sub_le ε x (centers j)))

/-- Distance-to-nodes bound on the Gaussian RKHS power function for any nonempty node family
($0 < N$): $P_X(x) \le \sqrt{2}\,|\varepsilon|\,\mathrm{dist}(x, X)$. -/
theorem powerFunction_gaussianNativeRKHS_le_infDist {d N : ℕ} (ε : ℝ) (hN : 0 < N)
    (centers : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    let : RKHS ℝ (GaussianNativeSpace d ε) (EuclideanSpace ℝ (Fin d)) ℝ := gaussianNativeRKHS d ε
    RKHS.powerFunction (GaussianNativeSpace d ε) centers x ≤
      Real.sqrt 2 * |ε| * Metric.infDist x (Set.range centers) := by
  intro
  have hne : (Set.range centers).Nonempty := ⟨centers ⟨0, hN⟩, ⟨0, hN⟩, rfl⟩
  obtain ⟨_, ⟨j, rfl⟩, hdist⟩ := (Set.finite_range centers).isCompact.exists_infDist_eq_dist hne x
  rw [hdist]
  exact powerFunction_gaussianNativeRKHS_le_dist ε centers x j

/-- **Gaussian RKHS power-function fill-distance bound**: for any nonempty finite node family
($0 < N$) and any point $x$ in a bounded domain $\Omega \subseteq \mathbb{R}^d$, the RKHS power
function is bounded by $\sqrt{2}\,|\varepsilon|\,h_{X,\Omega}$. -/
theorem powerFunction_gaussianNativeRKHS_le_fillDistance {d N : ℕ} (ε : ℝ) (hN : 0 < N)
    (centers : Fin N → EuclideanSpace ℝ (Fin d))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    let : RKHS ℝ (GaussianNativeSpace d ε) (EuclideanSpace ℝ (Fin d)) ℝ := gaussianNativeRKHS d ε
    RKHS.powerFunction (GaussianNativeSpace d ε) centers x ≤
      Real.sqrt 2 * |ε| * Metric.fillDistance (Set.range centers) Ω := by
  intro
  refine (powerFunction_gaussianNativeRKHS_le_infDist ε hN centers x).trans ?_
  exact mul_le_mul_of_nonneg_left (Metric.le_fillDistance_of_mem hb hx) (by positivity)

/-- **Pointwise native-space fill-distance error bound**: for every $\varepsilon \ne 0$, every
nonempty injective collocation node family `centers : Fin N → EuclideanSpace ℝ (Fin d)` ($0 < N$),
every bounded domain $\Omega \subseteq \mathbb{R}^d$, every $u$ in the Gaussian native space, and
every $x \in \Omega$,
$$|u(x) - u_{\mathrm{RBF}}(x)| \le \bigl(\sqrt{2}\,|\varepsilon|\,\|u\|\bigr)\,h_{X,\Omega}.$$ -/
theorem abs_sub_gaussianRBFInterpolant_le_fillDistance {d N : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (hN : 0 < N) {centers : Fin N → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective centers)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hb : Bornology.IsBounded Ω)
    (u : GaussianNativeSpace d ε) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    let : RKHS ℝ (GaussianNativeSpace d ε) (EuclideanSpace ℝ (Fin d)) ℝ := gaussianNativeRKHS d ε
    |u x - gaussianRBFInterpolant ε hε centers hinj u x| ≤
      (Real.sqrt 2 * |ε| * ‖u‖) * Metric.fillDistance (Set.range centers) Ω := by
  intro
  have hpt :
      |u x - gaussianRBFNativeInterpolant ε hε centers hinj u x| ≤
        RKHS.powerFunction (GaussianNativeSpace d ε) centers x * ‖u‖ :=
    RKHS.abs_sub_apply_le_powerFunction_mul_norm
      (gaussianRBFNativeInterpolant_mem_nodalSubspace ε hε centers hinj u)
      (fun j ↦ by rw [gaussianRBFNativeInterpolant_apply, gaussianRBFInterpolant_spec]) x
  rw [gaussianRBFNativeInterpolant_apply] at hpt
  calc
    |u x - gaussianRBFInterpolant ε hε centers hinj u x|
      ≤ RKHS.powerFunction (GaussianNativeSpace d ε) centers x * ‖u‖ := hpt
    _ ≤ (Real.sqrt 2 * |ε| * Metric.fillDistance (Set.range centers) Ω) * ‖u‖ :=
        mul_le_mul_of_nonneg_right
          (powerFunction_gaussianNativeRKHS_le_fillDistance ε hN centers hb hx) (norm_nonneg u)
    _ = (Real.sqrt 2 * |ε| * ‖u‖) * Metric.fillDistance (Set.range centers) Ω := by ring

/-- Boundedness above of the pointwise interpolation error over any bounded domain $\Omega$. -/
theorem bddAbove_image_abs_sub_gaussianRBFInterpolant {d N : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (hN : 0 < N) {centers : Fin N → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective centers)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hb : Bornology.IsBounded Ω)
    (u : GaussianNativeSpace d ε) :
    let : RKHS ℝ (GaussianNativeSpace d ε) (EuclideanSpace ℝ (Fin d)) ℝ := gaussianNativeRKHS d ε
    BddAbove ((fun x ↦ |u x - gaussianRBFInterpolant ε hε centers hinj u x|) '' Ω) := by
  intro
  refine ⟨(Real.sqrt 2 * |ε| * ‖u‖) * Metric.fillDistance (Set.range centers) Ω, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact abs_sub_gaussianRBFInterpolant_le_fillDistance hε hN hinj hb u hx

/-- **Uniform supremum fill-distance error bound**: on any nonempty bounded domain $\Omega
\subseteq \mathbb{R}^d$ and any nonempty injective node family ($0 < N$), the uniform error
satisfies
$$\sup_{x \in \Omega} |u(x) - u_{\mathrm{RBF}}(x)| \le
  \bigl(\sqrt{2}\,|\varepsilon|\,\|u\|\bigr)\,h_{X,\Omega}.$$ -/
theorem sSup_abs_sub_gaussianRBFInterpolant_le_fillDistance {d N : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (hN : 0 < N) {centers : Fin N → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective centers)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Ω.Nonempty) (hb : Bornology.IsBounded Ω)
    (u : GaussianNativeSpace d ε) :
    let : RKHS ℝ (GaussianNativeSpace d ε) (EuclideanSpace ℝ (Fin d)) ℝ := gaussianNativeRKHS d ε
    sSup ((fun x ↦ |u x - gaussianRBFInterpolant ε hε centers hinj u x|) '' Ω) ≤
      (Real.sqrt 2 * |ε| * ‖u‖) * Metric.fillDistance (Set.range centers) Ω := by
  intro
  refine csSup_le (hΩ.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact abs_sub_gaussianRBFInterpolant_le_fillDistance hε hN hinj hb u hx

/-- **Convergence of uniform `sSup` error as fill distance tends to zero**: along any filter $l$ of
nonempty injective collocation node families whose fill distance in a nonempty bounded domain
$\Omega$ converges to $0$, the uniform supremum error over $\Omega$ converges to $0$. -/
theorem tendsto_sSup_abs_sub_gaussianRBFInterpolant_zero {ι : Type*} {l : Filter ι} {d : ℕ}
    {ε : ℝ} (hε : ε ≠ 0) {N : ι → ℕ} (hN : ∀ k, 0 < N k)
    {centers : ∀ k, Fin (N k) → EuclideanSpace ℝ (Fin d)}
    (hinj : ∀ k, Function.Injective (centers k))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Ω.Nonempty) (hb : Bornology.IsBounded Ω)
    (hfill : Tendsto (fun k ↦ Metric.fillDistance (Set.range (centers k)) Ω) l (𝓝 0))
    (u : GaussianNativeSpace d ε) :
    let : RKHS ℝ (GaussianNativeSpace d ε) (EuclideanSpace ℝ (Fin d)) ℝ := gaussianNativeRKHS d ε
    Tendsto
      (fun k ↦ sSup
        ((fun x ↦ |u x - gaussianRBFInterpolant ε hε (centers k) (hinj k) u x|) '' Ω))
      l (𝓝 0) := by
  intro
  have hzero : Tendsto
      (fun k ↦ (Real.sqrt 2 * |ε| * ‖u‖) * Metric.fillDistance (Set.range (centers k)) Ω)
      l (𝓝 0) := by
    simpa only [mul_zero] using hfill.const_mul (Real.sqrt 2 * |ε| * ‖u‖)
  refine squeeze_zero (fun k ↦ ?_)
    (fun k ↦ sSup_abs_sub_gaussianRBFInterpolant_le_fillDistance hε (hN k) (hinj k) hΩ hb u) hzero
  exact Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact abs_nonneg _)

/-- **Uniform convergence on bounded domains (`TendstoUniformlyOn`)**: as the fill distance of a
family of nonempty injective collocation node sets in a bounded domain $\Omega$ tends to $0$,
`gaussianRBFInterpolant` converges uniformly on $\Omega$ to $u$. -/
theorem tendstoUniformlyOn_gaussianRBFInterpolant {ι : Type*} {l : Filter ι} {d : ℕ}
    {ε : ℝ} (hε : ε ≠ 0) {N : ι → ℕ} (hN : ∀ k, 0 < N k)
    {centers : ∀ k, Fin (N k) → EuclideanSpace ℝ (Fin d)}
    (hinj : ∀ k, Function.Injective (centers k))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hb : Bornology.IsBounded Ω)
    (hfill : Tendsto (fun k ↦ Metric.fillDistance (Set.range (centers k)) Ω) l (𝓝 0))
    (u : GaussianNativeSpace d ε) :
    let : RKHS ℝ (GaussianNativeSpace d ε) (EuclideanSpace ℝ (Fin d)) ℝ := gaussianNativeRKHS d ε
    TendstoUniformlyOn
      (fun k x ↦ gaussianRBFInterpolant ε hε (centers k) (hinj k) u x)
      (fun x ↦ u x) l Ω := by
  intro
  rw [Metric.tendstoUniformlyOn_iff]
  have hzero : Tendsto
      (fun k ↦ (Real.sqrt 2 * |ε| * ‖u‖) * Metric.fillDistance (Set.range (centers k)) Ω)
      l (𝓝 0) := by
    simpa only [mul_zero] using hfill.const_mul (Real.sqrt 2 * |ε| * ‖u‖)
  intro δ hδ
  filter_upwards [(tendsto_order.mp hzero).2 δ hδ] with k hk x hx
  rw [Real.dist_eq]
  exact (abs_sub_gaussianRBFInterpolant_le_fillDistance hε (hN k) (hinj k) hb u hx).trans_lt hk

end FillDistanceConvergence

/-! ### 4. Paper-Parameter Benchmark Witness ($N = 100$, $\varepsilon = 1/10$ on $[0, 1]$) -/

section BenchmarkWitness

/-- The compact unit interval $[0, 1]$ embedded in `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalEuclidean1 : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional formula for `Papers.«arxiv-2506.20457».unitIntervalEuclidean1`. -/
theorem unitIntervalEuclidean1_def :
    unitIntervalEuclidean1 = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp, grind =]
theorem mem_unitIntervalEuclidean1_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ unitIntervalEuclidean1 ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- `unitIntervalEuclidean1` is nonempty (`0 ∈ unitIntervalEuclidean1`). -/
theorem nonempty_unitIntervalEuclidean1 : unitIntervalEuclidean1.Nonempty := ⟨0, by simp⟩

/-- Coordinate norm identity on `EuclideanSpace ℝ (Fin 1)`: $\|x - y\| = |x_0 - y_0|$. -/
private lemma norm_sub_euclidean1 (x y : EuclideanSpace ℝ (Fin 1)) : ‖x - y‖ = |x 0 - y 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs,
    Real.sqrt_sq_eq_abs, abs_abs]

/-- `unitIntervalEuclidean1` is metrically bounded (`diam ≤ 1`). -/
theorem isBounded_unitIntervalEuclidean1 : Bornology.IsBounded unitIntervalEuclidean1 := by
  rw [Metric.isBounded_iff]
  refine ⟨1, fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_euclidean1]
  exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

/-- The benchmark Gaussian RBF shape parameter $\varepsilon = 1 / 10 = 0.1$. -/
noncomputable def jaliliShapeParam : ℝ := 1 / 10

/-- Definitional formula for `Papers.«arxiv-2506.20457».jaliliShapeParam`. -/
theorem jaliliShapeParam_def : jaliliShapeParam = 1 / 10 := by rfl

/-- Nonvanishing of `jaliliShapeParam`: $1 / 10 \ne 0$. -/
theorem jaliliShapeParam_ne_zero : jaliliShapeParam ≠ 0 := by rw [jaliliShapeParam_def]; norm_num

/-- The 100-point uniform collocation grid $x_j = j / 99$ ($0 \le j \le 99$) spanning
`unitIntervalEuclidean1`. -/
noncomputable def jaliliCollocationGrid100 (j : Fin 100) : EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr ((j : ℝ) / 99)

/-- Definitional formula for `Papers.«arxiv-2506.20457».jaliliCollocationGrid100`. -/
theorem jaliliCollocationGrid100_def (j : Fin 100) :
    jaliliCollocationGrid100 j =
      (OrthonormalBasis.singleton (Fin 1) ℝ).repr ((j : ℝ) / 99) := by rfl

@[simp, grind =]
theorem jaliliCollocationGrid100_apply (j : Fin 100) (i : Fin 1) :
    jaliliCollocationGrid100 j i = (j : ℝ) / 99 := by simp [jaliliCollocationGrid100_def]

/-- Every node of `jaliliCollocationGrid100` lies in `unitIntervalEuclidean1`. -/
theorem jaliliCollocationGrid100_mem_unitInterval (j : Fin 100) :
    jaliliCollocationGrid100 j ∈ unitIntervalEuclidean1 := by
  rw [mem_unitIntervalEuclidean1_iff, jaliliCollocationGrid100_apply]
  have hj : (j : ℝ) ≤ 99 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  exact ⟨by positivity, by linarith⟩

/-- **Injectivity of the 100-point collocation grid** on $[0, 1] \subset \mathbb{R}^1$. -/
theorem injective_jaliliCollocationGrid100 : Function.Injective jaliliCollocationGrid100 := by
  intro i j hij
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij
  simp only [jaliliCollocationGrid100_apply] at hcoord
  exact Fin.ext (Nat.cast_injective (by linarith : (i : ℝ) = (j : ℝ)))

/-- Sharp fill-distance bound $h_{X,[0,1]} \le 1 / 198$ for the 100-point uniform grid on
`unitIntervalEuclidean1`. -/
theorem fillDistance_jaliliCollocationGrid100_le_inv_198 :
    Metric.fillDistance (Set.range jaliliCollocationGrid100) unitIntervalEuclidean1 ≤ 1 / 198 := by
  rw [Metric.fillDistance_le_iff nonempty_unitIntervalEuclidean1 isBounded_unitIntervalEuclidean1]
  intro y hy
  have hy0 : 0 ≤ y 0 := hy.1
  have hy1 : y 0 ≤ 1 := hy.2
  let k : ℕ := ⌊99 * y 0 + 1 / 2⌋₊
  let j : Fin 100 := ⟨k, (Nat.floor_lt (by linarith)).mpr (by norm_num; linarith)⟩
  have hlo : (k : ℝ) ≤ 99 * y 0 + 1 / 2 := Nat.floor_le (by linarith)
  have hhi : 99 * y 0 + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one (99 * y 0 + 1 / 2)
  have hdist : dist y (jaliliCollocationGrid100 j) ≤ 1 / 198 := by
    rw [dist_eq_norm, norm_sub_euclidean1, jaliliCollocationGrid100_apply]
    exact abs_le.mpr ⟨by change _ ≤ y 0 - (k : ℝ) / 99; linarith,
      by change y 0 - (k : ℝ) / 99 ≤ _; linarith⟩
  exact (Metric.infDist_le_dist_of_mem (Set.mem_range_self j)).trans hdist

/-- **Fill-distance bound $h_{X,[0,1]} \le 1 / 100$** for the 100-point collocation grid on
`unitIntervalEuclidean1`. -/
theorem fillDistance_jaliliCollocationGrid100_le :
    Metric.fillDistance (Set.range jaliliCollocationGrid100) unitIntervalEuclidean1 ≤ 1 / 100 :=
  fillDistance_jaliliCollocationGrid100_le_inv_198.trans (by norm_num)

/-- Concrete non-nodal target function in `GaussianNativeSpace 1 jaliliShapeParam`: the canonical
reproducing kernel feature centered at the midpoint $x_* = 1 / 2 \in [0, 1]$. -/
noncomputable def jaliliBenchmarkTarget : GaussianNativeSpace 1 jaliliShapeParam :=
  (posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin 1)) jaliliShapeParam).kolmogorovFeature
    ((OrthonormalBasis.singleton (Fin 1) ℝ).repr (1 / 2))

/-- Definitional formula for `Papers.«arxiv-2506.20457».jaliliBenchmarkTarget`. -/
theorem jaliliBenchmarkTarget_def :
    jaliliBenchmarkTarget =
      (posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin 1))
        jaliliShapeParam).kolmogorovFeature
        ((OrthonormalBasis.singleton (Fin 1) ℝ).repr (1 / 2)) := by rfl

/-- Explicit closed-form evaluation of `jaliliBenchmarkTarget`:
$u_*(x) = \exp\bigl(-(1/100)\,(x_0 - 1/2)^2\bigr)$. -/
theorem jaliliBenchmarkTarget_apply (x : EuclideanSpace ℝ (Fin 1)) :
    let : RKHS ℝ (GaussianNativeSpace 1 jaliliShapeParam) (EuclideanSpace ℝ (Fin 1)) ℝ :=
      gaussianNativeRKHS 1 jaliliShapeParam
    jaliliBenchmarkTarget x = Real.exp (-((1 / 100 : ℝ) * (x 0 - 1 / 2) ^ 2)) := by
  intro
  let hk := posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin 1)) jaliliShapeParam
  rw [hk.rkhs_apply, jaliliBenchmarkTarget_def, hk.inner_kolmogorovFeature, gaussianKernel_def,
    norm_sub_euclidean1, OrthonormalBasis.singleton_repr, sq_abs, jaliliShapeParam_def]
  congr 1; ring

/-- Unit Hilbert-space norm of `jaliliBenchmarkTarget`: $\|u_*\| = 1$. -/
theorem norm_jaliliBenchmarkTarget : ‖jaliliBenchmarkTarget‖ = 1 := by
  let hk := posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin 1)) jaliliShapeParam
  have hsq : ‖jaliliBenchmarkTarget‖ ^ 2 = 1 := by
    rw [jaliliBenchmarkTarget_def, hk.norm_kolmogorovFeature_sq]; simp [gaussianKernel_self]
  nlinarith [norm_nonneg jaliliBenchmarkTarget]

/-- Nonvanishing of `jaliliBenchmarkTarget` in `GaussianNativeSpace 1 jaliliShapeParam`. -/
theorem jaliliBenchmarkTarget_ne_zero : jaliliBenchmarkTarget ≠ 0 := fun h0 ↦ by
  have hn := norm_jaliliBenchmarkTarget; rw [h0, norm_zero] at hn; norm_num at hn

/-- The midpoint center $1 / 2$ of `jaliliBenchmarkTarget` avoids the 100-point grid
`Set.range jaliliCollocationGrid100`. -/
theorem midpoint_notMem_range_jaliliCollocationGrid100 :
    (OrthonormalBasis.singleton (Fin 1) ℝ).repr (1 / 2) ∉ Set.range jaliliCollocationGrid100 := by
  rintro ⟨j, hj⟩
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hj
  simp only [jaliliCollocationGrid100_apply, OrthonormalBasis.singleton_repr] at hcoord
  have hnat : 2 * (j : ℕ) = 99 := by exact_mod_cast (by linarith : 2 * (j : ℝ) = 99)
  omega

/-- **Unique solvability of the 100-node collocation system ($\varepsilon = 1/10$)** for the
benchmark Gaussian target $u_*(x) = \exp(-(1/100)(x_0 - 1/2)^2)$ on $[0, 1]$. -/
theorem existsUnique_jaliliBenchmark_interpolant :
    ∃! lam : Fin 100 → ℝ, ∀ i : Fin 100,
      meshlessGaussianRBF jaliliShapeParam jaliliCollocationGrid100 lam
          (jaliliCollocationGrid100 i) =
        Real.exp (-((1 / 100 : ℝ) * ((i : ℝ) / 99 - 1 / 2) ^ 2)) :=
  existsUnique_meshlessGaussianRBF_interpolant jaliliShapeParam_ne_zero
    injective_jaliliCollocationGrid100 _

/-- **Pointwise benchmark error bound ($N = 100$, $\varepsilon = 1/10$)**: at every $x \in [0, 1]$,
the 100-node Gaussian RBF interpolant approximates `jaliliBenchmarkTarget` within
$\sqrt{2} / 1000$ (and sharply within $\sqrt{2} / 1980$). -/
theorem abs_sub_jaliliBenchmark_interpolant_le {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ unitIntervalEuclidean1) :
    let : RKHS ℝ (GaussianNativeSpace 1 jaliliShapeParam) (EuclideanSpace ℝ (Fin 1)) ℝ :=
      gaussianNativeRKHS 1 jaliliShapeParam
    |jaliliBenchmarkTarget x -
        gaussianRBFInterpolant jaliliShapeParam jaliliShapeParam_ne_zero
          jaliliCollocationGrid100 injective_jaliliCollocationGrid100 jaliliBenchmarkTarget x| ≤
      Real.sqrt 2 / 1980 := by
  intro
  have hbd := abs_sub_gaussianRBFInterpolant_le_fillDistance jaliliShapeParam_ne_zero
    (by norm_num : 0 < 100) injective_jaliliCollocationGrid100 isBounded_unitIntervalEuclidean1
    jaliliBenchmarkTarget hx
  have hval : (Real.sqrt 2 * |jaliliShapeParam| * ‖jaliliBenchmarkTarget‖) * (1 / 198 : ℝ) =
      Real.sqrt 2 / 1980 := by
    rw [norm_jaliliBenchmarkTarget, jaliliShapeParam_def,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    ring
  exact hbd.trans (hval ▸ mul_le_mul_of_nonneg_left fillDistance_jaliliCollocationGrid100_le_inv_198
    (by positivity))

/-- **Uniform supremum benchmark error bound ($N = 100$, $\varepsilon = 1/10$ on $[0, 1]$)**:
$$\sup_{x \in [0, 1]} |u_*(x) - u_{\mathrm{RBF}}(x)| \le \frac{\sqrt{2}}{1000}.$$ -/
theorem sSup_abs_sub_jaliliBenchmark_interpolant_le :
    let : RKHS ℝ (GaussianNativeSpace 1 jaliliShapeParam) (EuclideanSpace ℝ (Fin 1)) ℝ :=
      gaussianNativeRKHS 1 jaliliShapeParam
    sSup ((fun x ↦ |jaliliBenchmarkTarget x -
        gaussianRBFInterpolant jaliliShapeParam jaliliShapeParam_ne_zero
          jaliliCollocationGrid100 injective_jaliliCollocationGrid100 jaliliBenchmarkTarget x|) ''
      unitIntervalEuclidean1) ≤ Real.sqrt 2 / 1000 := by
  intro
  have hbd := sSup_abs_sub_gaussianRBFInterpolant_le_fillDistance jaliliShapeParam_ne_zero
    (by norm_num : 0 < 100) injective_jaliliCollocationGrid100 nonempty_unitIntervalEuclidean1
    isBounded_unitIntervalEuclidean1 jaliliBenchmarkTarget
  have hval : (Real.sqrt 2 * |jaliliShapeParam| * ‖jaliliBenchmarkTarget‖) * (1 / 100 : ℝ) =
      Real.sqrt 2 / 1000 := by
    rw [norm_jaliliBenchmarkTarget, jaliliShapeParam_def,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    ring
  exact hbd.trans (hval ▸ mul_le_mul_of_nonneg_left fillDistance_jaliliCollocationGrid100_le
    (by positivity))

/-- **Strict $< 10^{-3}$ uniform accuracy bound** on $[0, 1]$ for the 100-node benchmark
configuration ($\varepsilon = 1/10$):
$$\sup_{x \in [0, 1]} |u_*(x) - u_{\mathrm{RBF}}(x)| < \frac{1}{1000}.$$ -/
theorem sSup_abs_sub_jaliliBenchmark_interpolant_lt_inv_1000 :
    let : RKHS ℝ (GaussianNativeSpace 1 jaliliShapeParam) (EuclideanSpace ℝ (Fin 1)) ℝ :=
      gaussianNativeRKHS 1 jaliliShapeParam
    sSup ((fun x ↦ |jaliliBenchmarkTarget x -
        gaussianRBFInterpolant jaliliShapeParam jaliliShapeParam_ne_zero
          jaliliCollocationGrid100 injective_jaliliCollocationGrid100 jaliliBenchmarkTarget x|) ''
      unitIntervalEuclidean1) < 1 / 1000 := by
  intro
  have hsup :
      sSup ((fun x ↦ |jaliliBenchmarkTarget x -
          gaussianRBFInterpolant jaliliShapeParam jaliliShapeParam_ne_zero
            jaliliCollocationGrid100 injective_jaliliCollocationGrid100 jaliliBenchmarkTarget x|) ''
        unitIntervalEuclidean1) ≤ Real.sqrt 2 / 1980 := by
    refine csSup_le (nonempty_unitIntervalEuclidean1.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact abs_sub_jaliliBenchmark_interpolant_le hx
  have hsqrt2 : Real.sqrt 2 < 198 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

end BenchmarkWitness

end Papers.arxiv_2506_20457

end
