module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natsuki Akaishi, Koki Yamada, Kohei Yatabe,
   "Sparse Regularization by Smooth Non-separable Non-convex Penalty Function Based on
   Ultra-discretization Formula", arXiv:2509.19886, https://arxiv.org/abs/2509.19886v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Natsuki Akaishi, Koki Yamada, and Kohei Yatabe,
"Sparse Regularization by Smooth Non-separable Non-convex Penalty Function
Based on Ultra-discretization Formula",
arXiv:2509.19886 (v1), https://arxiv.org/abs/2509.19886v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2509_19886/README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2509_19886.Ulpens

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Hessian of ULPENS, Gershgorin Spectral Bound, and $L$-Smoothness

This module formalizes Section IV-B and the asymptotic Lipschitz analysis in Section V-D of
Natsuki Akaishi, Koki Yamada, and Kohei Yatabe, *Sparse Regularization by Smooth Non-separable
Non-convex Penalty Function Based on Ultra-discretization Formula* (`arXiv:2509.19886v1`,
`main_arXiv.tex`, lines 820–915 and 1353–1358):

1. **Spectral norm and Hessian-based $L$-smoothness (`spectralNorm`, `IsHessianSmoothOn`,
   `IsHessianSmooth`)**: Euclidean operator norm $\|\mathbf{H}\|_{\mathrm{sp}}$ of real square
   matrices, second-order $L$-smoothness on a set $\mathcal{B}$, and global $L$-Lipschitz
   continuity of $\nabla f$.
2. **Gershgorin spectral norm bound (`gershgorinRowBound`, `gershgorinMaxBound`,
   `spectralNorm_le_gershgorinMaxBound`)**: Gershgorin circle localization of real
   symmetric matrix eigenvalues and the resulting spectral norm bound via orthonormal
   eigendecomposition.
3. **Closed-form Hessian of ULPENS (`ulpensHessian`, `hasFDerivAt_gradient_ulpens`)**: exact
   diagonal and off-diagonal entries of $\mathbf{H}^{(\mathbf{x})} = D(\nabla\psi)(\mathbf{x})$,
   symmetry, specialization at $N = 1$ and $\mathbf{x} = \mathbf{0}$, and Fréchet derivative proof
   for $\nabla\psi$.
4. **Gershgorin bounds and global smoothness (`gershgorinRadiusBound`,
   `ulpensLocalSmoothBound`, `ulpensGlobalSmoothBound`, `isHessianSmooth_ulpens`,
   `lipschitzWith_gradient_ulpens`)**: row-wise off-diagonal Gershgorin radius bound
   $\vartheta_n^{(\mathbf{x})} = \frac{N}{\mu}|\tanh(x_n/\lambda)|\varphi_n^{(\mathbf{x})} <
   \frac{N}{\mu}$, local spectral norm bound
   $\|\mathbf{H}^{(\mathbf{x})}\|_{\mathrm{sp}} \le \max_n(|H^{(\mathbf{x})}_{n,n}| +
   \vartheta_n^{(\mathbf{x})})$ (strict when all coordinates of $\mathbf{x}$ are nonzero, and
   attained with equality at $\mathbf{x} = \mathbf{0}$), uniform bound
   $N(\frac{1}{\lambda} + \frac{2}{\mu})$, global Lipschitz continuity of $\nabla\psi$, and the
   large-$\mu$ limit $H^{(\mathbf{x})}_{n,n} \to \frac{1}{\lambda}(1 - \tanh^2(x_n/\lambda))$,
   $H^{(\mathbf{x})}_{m,n} \to 0$ ($m \neq n$).

## Main declarations

- `Papers.arxiv_2509_19886.spectralNorm`, `Papers.arxiv_2509_19886.IsHessianSmoothOn`,
  `Papers.arxiv_2509_19886.IsHessianSmooth`,
  `Papers.arxiv_2509_19886.IsHessianSmooth.lipschitzWith_gradient`,
  `Papers.arxiv_2509_19886.IsHessianSmooth.norm_gradient_sub_le`: spectral norm and Hessian
  smoothness.
- `Papers.arxiv_2509_19886.gershgorinRowBound`,
  `Papers.arxiv_2509_19886.gershgorinMaxBound`,
  `Papers.arxiv_2509_19886.abs_eigenvalues_le_gershgorinMaxBound`,
  `Papers.arxiv_2509_19886.spectralNorm_le_gershgorinMaxBound`: Gershgorin spectral
  norm bound for real symmetric matrices.
- `Papers.arxiv_2509_19886.ulpensHessian`,
  `Papers.arxiv_2509_19886.ulpensHessian_apply_diag`,
  `Papers.arxiv_2509_19886.ulpensHessian_apply_offDiag`,
  `Papers.arxiv_2509_19886.isHermitian_ulpensHessian`,
  `Papers.arxiv_2509_19886.ulpensHessian_fin_one`,
  `Papers.arxiv_2509_19886.ulpensHessian_zero`,
  `Papers.arxiv_2509_19886.hasFDerivAt_gradient_ulpens`: Hessian of ULPENS and its Fréchet
  derivative characterization.
- `Papers.arxiv_2509_19886.gershgorinRadiusBound`,
  `Papers.arxiv_2509_19886.ulpensLocalSmoothBound`,
  `Papers.arxiv_2509_19886.ulpensGlobalSmoothBound`,
  `Papers.arxiv_2509_19886.sum_abs_ulpensHessian_offDiag_le_gershgorinRadiusBound`,
  `Papers.arxiv_2509_19886.gershgorinRadiusBound_lt_div`,
  `Papers.arxiv_2509_19886.spectralNorm_ulpensHessian_le_localBound`,
  `Papers.arxiv_2509_19886.spectralNorm_ulpensHessian_lt_localBound_of_forall_ne_zero`,
  `Papers.arxiv_2509_19886.spectralNorm_ulpensHessian_zero`,
  `Papers.arxiv_2509_19886.spectralNorm_ulpensHessian_le_globalBound`,
  `Papers.arxiv_2509_19886.isHessianSmooth_ulpens`,
  `Papers.arxiv_2509_19886.lipschitzWith_gradient_ulpens`,
  `Papers.arxiv_2509_19886.tendsto_ulpensHessian_diag_atTop`,
  `Papers.arxiv_2509_19886.tendsto_ulpensHessian_offDiag_atTop`: Gershgorin radius bounds,
  local and global smoothness bounds, and large-$\mu$ Hessian asymptotics.

## Source correspondence

Read against `main_arXiv.tex` (`arXiv:2509.19886v1`):

- Section IV-B, `\label{eq:defLip}` (lines 820–831):
  `Papers.arxiv_2509_19886.spectralNorm`, `Papers.arxiv_2509_19886.IsHessianSmoothOn`,
  `Papers.arxiv_2509_19886.IsHessianSmooth`,
  `Papers.arxiv_2509_19886.IsHessianSmooth.lipschitzWith_gradient`,
  `Papers.arxiv_2509_19886.IsHessianSmooth.norm_gradient_sub_le`.
- Section IV-B, `\label{eq:Jmn}` (lines 839–854):
  `Papers.arxiv_2509_19886.ulpensHessian`,
  `Papers.arxiv_2509_19886.ulpensHessian_apply_diag`,
  `Papers.arxiv_2509_19886.ulpensHessian_apply_offDiag`,
  `Papers.arxiv_2509_19886.isHermitian_ulpensHessian`,
  `Papers.arxiv_2509_19886.hasFDerivAt_gradient_ulpens`.
- Section IV-B, `\label{eq:R}` (lines 858–883):
  `Papers.arxiv_2509_19886.ulpensHessian_fin_one`,
  `Papers.arxiv_2509_19886.sum_abs_ulpensHessian_offDiag_le_gershgorinRadiusBound`,
  `Papers.arxiv_2509_19886.gershgorinRadiusBound_lt_div`,
  `Papers.arxiv_2509_19886.isHessianSmooth_ulpens`,
  `Papers.arxiv_2509_19886.lipschitzWith_gradient_ulpens`.
- Section IV-B, `\label{eq:bound}` (lines 893–910):
  `Papers.arxiv_2509_19886.gershgorinRadiusBound`,
  `Papers.arxiv_2509_19886.ulpensLocalSmoothBound`,
  `Papers.arxiv_2509_19886.spectralNorm_ulpensHessian_le_localBound`,
  `Papers.arxiv_2509_19886.spectralNorm_ulpensHessian_lt_localBound_of_forall_ne_zero`,
  `Papers.arxiv_2509_19886.spectralNorm_ulpensHessian_zero`.
- Section V-D (`\label{ssec:exptLips}`, lines 1353–1358):
  `Papers.arxiv_2509_19886.tendsto_ulpensHessian_diag_atTop`,
  `Papers.arxiv_2509_19886.tendsto_ulpensHessian_offDiag_atTop`.

## Formalization Notes

- **Section IV-B, `\label{eq:bound}` (`main_arXiv.tex`, line 898)**: The paper
  writes the strict inequality
  $L_{\nabla\psi(\mathbf{x})} < \max(|H^{(\mathbf{x})}_{1,1}| + \vartheta^{(\mathbf{x})}_1,
  \dots, |H^{(\mathbf{x})}_{N,N}| + \vartheta^{(\mathbf{x})}_N)$, which becomes an equality at
  $\mathbf{x} = \mathbf{0}$ (where $\mathbf{H}^{(\mathbf{0})} = \frac{1}{\lambda}\mathbf{I}_N$,
  $\vartheta^{(\mathbf{0})}_n = 0$, and both sides equal $\frac{1}{\lambda}$; see
  `Papers.arxiv_2509_19886.spectralNorm_ulpensHessian_zero`). We prove the sharp non-strict
  bound `spectralNorm_ulpensHessian_le_localBound` for all $\mathbf{x} \in \mathbb{R}^N$, and
  establish strict inequality in `spectralNorm_ulpensHessian_lt_localBound_of_forall_ne_zero`
  whenever all coordinates of $\mathbf{x}$ are nonzero.
-/

@[expose] public section

namespace Papers.arxiv_2509_19886

open Filter Matrix InnerProductSpace
open scoped Gradient RealInnerProductSpace Topology Matrix.Norms.L2Operator

/-! ### 1. Spectral Norm and Hessian-Based $L$-Smoothness -/

section SpectralSmoothness

/-- Spectral norm $\|\mathbf{H}\|_{\mathrm{sp}}$ of a real matrix `H : Matrix (Fin N) (Fin N) ℝ`,
defined as the Euclidean operator norm of `H.toEuclideanLin`. -/
noncomputable def spectralNorm {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin N) (n := Fin N)).trans
    LinearMap.toContinuousLinearMap H‖

/-- Definitional formula for `spectralNorm`. -/
lemma spectralNorm_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) :
    spectralNorm H =
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin N) (n := Fin N)).trans
        LinearMap.toContinuousLinearMap H‖ := rfl

/-- `spectralNorm H` coincides with the $\ell_2$-operator norm `‖H‖` on
`Matrix (Fin N) (Fin N) ℝ`. -/
lemma spectralNorm_eq_l2_opNorm {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) :
    spectralNorm H = ‖H‖ :=
  (Matrix.l2_opNorm_def H).symm

/-- `spectralNorm H` is always nonnegative. -/
lemma spectralNorm_nonneg {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ spectralNorm H :=
  norm_nonneg _

/-- Operator-norm bound `‖H.toEuclideanLin v‖ ≤ spectralNorm H * ‖v‖`. -/
theorem norm_toEuclideanLin_le_spectralNorm {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    ‖H.toEuclideanLin v‖ ≤ spectralNorm H * ‖v‖ :=
  ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin N) (n := Fin N)).trans
    LinearMap.toContinuousLinearMap H).le_opNorm v

/-- A function `f : EuclideanSpace ℝ (Fin N) → ℝ` is $L$-smooth on `B` with Hessian matrix map
`H` if `0 ≤ L`, `H x` is the Fréchet derivative of `∇ f` at every `x ∈ B`, and
`spectralNorm (H x) ≤ L` for all `x ∈ B`. -/
def IsHessianSmoothOn {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (H : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (B : Set (EuclideanSpace ℝ (Fin N))) (L : ℝ) : Prop :=
  0 ≤ L ∧
    (∀ x ∈ B, HasFDerivAt (∇ f) ((H x).toEuclideanLin.toContinuousLinearMap) x) ∧
    (∀ x ∈ B, spectralNorm (H x) ≤ L)

/-- Global $L$-smoothness of `f` with Hessian matrix map `H` on all of
`EuclideanSpace ℝ (Fin N)`. -/
def IsHessianSmooth {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (H : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ) (L : ℝ) : Prop :=
  IsHessianSmoothOn f H Set.univ L

/-- Definitional formula for `IsHessianSmoothOn`. -/
lemma isHessianSmoothOn_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (H : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (B : Set (EuclideanSpace ℝ (Fin N))) (L : ℝ) :
    IsHessianSmoothOn f H B L =
      (0 ≤ L ∧
        (∀ x ∈ B, HasFDerivAt (∇ f) ((H x).toEuclideanLin.toContinuousLinearMap) x) ∧
        (∀ x ∈ B, spectralNorm (H x) ≤ L)) := rfl

/-- Characterization of `IsHessianSmoothOn`. -/
@[simp, grind =]
lemma isHessianSmoothOn_iff {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (H : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (B : Set (EuclideanSpace ℝ (Fin N))) (L : ℝ) :
    IsHessianSmoothOn f H B L ↔
      0 ≤ L ∧
        (∀ x ∈ B, HasFDerivAt (∇ f) ((H x).toEuclideanLin.toContinuousLinearMap) x) ∧
        (∀ x ∈ B, spectralNorm (H x) ≤ L) := Iff.rfl

/-- Definitional formula for `IsHessianSmooth`. -/
lemma isHessianSmooth_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (H : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ) (L : ℝ) :
    IsHessianSmooth f H L = IsHessianSmoothOn f H Set.univ L := rfl

/-- Characterization of `IsHessianSmooth`. -/
@[simp, grind =]
lemma isHessianSmooth_iff {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (H : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ) (L : ℝ) :
    IsHessianSmooth f H L ↔
      0 ≤ L ∧
        (∀ x, HasFDerivAt (∇ f) ((H x).toEuclideanLin.toContinuousLinearMap) x) ∧
        (∀ x, spectralNorm (H x) ≤ L) := by
  simp [isHessianSmooth_def]

/-- If `IsHessianSmooth f H L`, then `∇ f` is globally `L`-Lipschitz on
`EuclideanSpace ℝ (Fin N)`. -/
theorem IsHessianSmooth.lipschitzWith_gradient {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {H : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ} {L : ℝ}
    (hf : IsHessianSmooth f H L) :
    LipschitzWith ⟨L, hf.1⟩ (∇ f) := by
  obtain ⟨_, hfd, hsp⟩ := (isHessianSmooth_iff f H L).mp hf
  refine lipschitzWith_of_nnNorm_fderiv_le (fun x ↦ (hfd x).differentiableAt) fun x ↦ ?_
  refine NNReal.coe_le_coe.mp ?_
  rw [coe_nnNorm, (hfd x).fderiv]
  exact hsp x

/-- Gradient Lipschitz inequality `‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖` for any `IsHessianSmooth f H L`
function. -/
theorem IsHessianSmooth.norm_gradient_sub_le {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {H : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ} {L : ℝ}
    (hf : IsHessianSmooth f H L) (x y : EuclideanSpace ℝ (Fin N)) :
    ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖ := by
  have h := hf.lipschitzWith_gradient.dist_le_mul x y
  rwa [dist_eq_norm, dist_eq_norm] at h

end SpectralSmoothness

/-! ### 2. Gershgorin Spectral Norm Bound for Real Symmetric Matrices -/

section GershgorinSpectralBound

/-- Gershgorin row bound $|H_{n,n}| + \sum_{m \neq n} |H_{n,m}|$ for row `n` of a real square
matrix `H`. -/
def gershgorinRowBound {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (n : Fin N) : ℝ :=
  |H n n| + ∑ m ∈ Finset.univ.erase n, |H n m|

/-- Definitional formula for `gershgorinRowBound`. -/
lemma gershgorinRowBound_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (n : Fin N) :
    gershgorinRowBound H n = |H n n| + ∑ m ∈ Finset.univ.erase n, |H n m| := rfl

/-- `gershgorinRowBound H n` is always nonnegative. -/
lemma gershgorinRowBound_nonneg {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (n : Fin N) :
    0 ≤ gershgorinRowBound H n :=
  add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Maximum Gershgorin disk upper bound $\max_{1 \le n \le N} (|H_{n,n}| + \sum_{m \neq n}
|H_{n,m}|)$ across all rows of `H`. -/
noncomputable def gershgorinMaxBound {N : ℕ} [NeZero N] (H : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n ↦ gershgorinRowBound H n

/-- Definitional formula for `gershgorinMaxBound`. -/
lemma gershgorinMaxBound_def {N : ℕ} [NeZero N] (H : Matrix (Fin N) (Fin N) ℝ) :
    gershgorinMaxBound H =
      Finset.univ.sup' Finset.univ_nonempty fun n ↦ gershgorinRowBound H n := rfl

/-- Every row bound `gershgorinRowBound H n` is at most `gershgorinMaxBound H`. -/
lemma gershgorinRowBound_le_gershgorinMaxBound {N : ℕ} [NeZero N]
    (H : Matrix (Fin N) (Fin N) ℝ) (n : Fin N) :
    gershgorinRowBound H n ≤ gershgorinMaxBound H :=
  Finset.le_sup' (fun k : Fin N ↦ gershgorinRowBound H k) (Finset.mem_univ n)

/-- `gershgorinMaxBound H` is always nonnegative. -/
lemma gershgorinMaxBound_nonneg {N : ℕ} [NeZero N] (H : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ gershgorinMaxBound H :=
  (gershgorinRowBound_nonneg H 0).trans (gershgorinRowBound_le_gershgorinMaxBound H 0)

/-- By Gershgorin's circle theorem, every eigenvalue `hH.eigenvalues i` of a real symmetric matrix
`H` satisfies `|hH.eigenvalues i| ≤ gershgorinMaxBound H`. -/
theorem abs_eigenvalues_le_gershgorinMaxBound {N : ℕ} [NeZero N]
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsHermitian) (i : Fin N) :
    |hH.eigenvalues i| ≤ gershgorinMaxBound H := by
  let v : Fin N → ℝ := ⇑(hH.eigenvectorBasis i)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hnorm : ‖hH.eigenvectorBasis i‖ = 1 := (hH.eigenvectorBasis.orthonormal.1 i)
    have hv_zero : hH.eigenvectorBasis i = 0 := PiLp.ext fun j ↦ congrFun hv0 j
    rw [hv_zero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have heig : Module.End.HasEigenvalue (Matrix.toLin' H) (hH.eigenvalues i) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact hH.mulVec_eigenvectorBasis i
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball heig
  rw [Metric.mem_closedBall, Real.dist_eq] at hk
  have htri : |hH.eigenvalues i| ≤ |H k k| + ∑ j ∈ Finset.univ.erase k, |H k j| := by
    have h1 : |hH.eigenvalues i| - |H k k| ≤ |hH.eigenvalues i - H k k| :=
      abs_sub_abs_le_abs_sub _ _
    simp only [Real.norm_eq_abs] at hk
    linarith
  exact htri.trans (gershgorinRowBound_le_gershgorinMaxBound H k)

/-- The spectral norm of a real symmetric matrix `H` is bounded above by `gershgorinMaxBound H`. -/
theorem spectralNorm_le_gershgorinMaxBound {N : ℕ} [NeZero N]
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsHermitian) :
    spectralNorm H ≤ gershgorinMaxBound H := by
  let T : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    H.toEuclideanLin.toContinuousLinearMap
  have hT_symm : (T : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  let b := hH.eigenvectorBasis
  have hTb (j : Fin N) : T (b j) = (hH.eigenvalues j) • b j := by
    ext k
    change (H *ᵥ ⇑(b j)) k = ((hH.eigenvalues j) • b j) k
    rw [congrFun (hH.mulVec_eigenvectorBasis j) k]
    rfl
  rw [spectralNorm_def]
  refine T.opNorm_le_bound (gershgorinMaxBound_nonneg H) fun x ↦ ?_
  have hbound_nonneg : 0 ≤ gershgorinMaxBound H * ‖x‖ :=
    mul_nonneg (gershgorinMaxBound_nonneg H) (norm_nonneg x)
  refine (sq_le_sq₀ (norm_nonneg _) hbound_nonneg).mp ?_
  have hTx_sq : ‖T x‖ ^ 2 = ∑ j : Fin N, (hH.eigenvalues j * ⟪b j, x⟫_ℝ) ^ 2 := by
    rw [← b.repr.norm_map (T x), EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoord : b.repr (T x) j = hH.eigenvalues j * ⟪b j, x⟫_ℝ := by
      change b.repr ((T : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) x) j = _
      rw [b.repr_apply_apply, ← hT_symm (b j) x]
      change ⟪T (b j), x⟫_ℝ = hH.eigenvalues j * ⟪b j, x⟫_ℝ
      rw [hTb j, real_inner_smul_left]
    rw [hcoord]
  have hx_sq : ‖x‖ ^ 2 = ∑ j : Fin N, ⟪b j, x⟫_ℝ ^ 2 := by
    rw [← b.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [b.repr_apply_apply]
  have hsum_le :
      ∑ j : Fin N, (hH.eigenvalues j * ⟪b j, x⟫_ℝ) ^ 2 ≤
        (gershgorinMaxBound H) ^ 2 * ∑ j : Fin N, ⟪b j, x⟫_ℝ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have heig_sq : (hH.eigenvalues j) ^ 2 ≤ (gershgorinMaxBound H) ^ 2 := by
      have habs := abs_eigenvalues_le_gershgorinMaxBound hH j
      calc (hH.eigenvalues j) ^ 2 = |hH.eigenvalues j| ^ 2 := (sq_abs _).symm
        _ ≤ (gershgorinMaxBound H) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc (hH.eigenvalues j * ⟪b j, x⟫_ℝ) ^ 2
      _ = (hH.eigenvalues j) ^ 2 * ⟪b j, x⟫_ℝ ^ 2 := by ring
      _ ≤ (gershgorinMaxBound H) ^ 2 * ⟪b j, x⟫_ℝ ^ 2 :=
          mul_le_mul_of_nonneg_right heig_sq (sq_nonneg _)
  rw [hTx_sq, mul_pow, hx_sq]
  exact hsum_le

end GershgorinSpectralBound

/-! ### 3. Closed-Form Hessian of ULPENS and Fréchet Derivative of $\nabla\psi$ -/

section UlpensHessian

/-- Hessian matrix $\mathbf{H}^{(\mathbf{x})} \in \mathbb{R}^{N \times N}$ of ULPENS at `x`:
diagonal entries
$H^{(\mathbf{x})}_{n,n} = \frac{N}{\lambda}\varphi_n^{(\mathbf{x})} -
N\left(\frac{1}{\mu} + \frac{1}{\lambda}\right)\tanh^2(x_n/\lambda)\varphi_n^{(\mathbf{x})} +
\frac{N}{\mu}\tanh^2(x_n/\lambda)\left(\varphi_n^{(\mathbf{x})}\right)^2$,
and off-diagonal entries ($m \neq n$)
$H^{(\mathbf{x})}_{m,n} = \frac{N}{\mu}\tanh(x_n/\lambda)\varphi_n^{(\mathbf{x})}
\tanh(x_m/\lambda)\varphi_m^{(\mathbf{x})}$. -/
noncomputable def ulpensHessian {N : ℕ} (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun m n : Fin N ↦
    if m = n then
      ((N : ℝ) / lam) * adaptiveWeight lam mu x n -
        (N : ℝ) * (1 / mu + 1 / lam) * (Real.tanh (x n / lam)) ^ 2 *
          adaptiveWeight lam mu x n +
        ((N : ℝ) / mu) * (Real.tanh (x n / lam)) ^ 2 * (adaptiveWeight lam mu x n) ^ 2
    else
      ((N : ℝ) / mu) * Real.tanh (x n / lam) * adaptiveWeight lam mu x n *
        Real.tanh (x m / lam) * adaptiveWeight lam mu x m

/-- Definitional formula for `ulpensHessian`. -/
lemma ulpensHessian_def {N : ℕ} (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ulpensHessian lam mu x =
      Matrix.of fun m n : Fin N ↦
        if m = n then
          ((N : ℝ) / lam) * adaptiveWeight lam mu x n -
            (N : ℝ) * (1 / mu + 1 / lam) * (Real.tanh (x n / lam)) ^ 2 *
              adaptiveWeight lam mu x n +
            ((N : ℝ) / mu) * (Real.tanh (x n / lam)) ^ 2 * (adaptiveWeight lam mu x n) ^ 2
        else
          ((N : ℝ) / mu) * Real.tanh (x n / lam) * adaptiveWeight lam mu x n *
            Real.tanh (x m / lam) * adaptiveWeight lam mu x m := rfl

/-- Diagonal entries $H^{(\mathbf{x})}_{n,n}$ of `ulpensHessian lam mu x`. -/
theorem ulpensHessian_apply_diag {N : ℕ} (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    ulpensHessian lam mu x n n =
      ((N : ℝ) / lam) * adaptiveWeight lam mu x n -
        (N : ℝ) * (1 / mu + 1 / lam) * (Real.tanh (x n / lam)) ^ 2 *
          adaptiveWeight lam mu x n +
        ((N : ℝ) / mu) * (Real.tanh (x n / lam)) ^ 2 * (adaptiveWeight lam mu x n) ^ 2 := by
  simp [ulpensHessian_def]

/-- Off-diagonal entries $H^{(\mathbf{x})}_{m,n}$ (`m ≠ n`) of `ulpensHessian lam mu x`. -/
theorem ulpensHessian_apply_offDiag {N : ℕ} (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N))
    {m n : Fin N} (hmn : m ≠ n) :
    ulpensHessian lam mu x m n =
      ((N : ℝ) / mu) * Real.tanh (x n / lam) * adaptiveWeight lam mu x n *
        Real.tanh (x m / lam) * adaptiveWeight lam mu x m := by
  simp [ulpensHessian_def, hmn]

/-- `ulpensHessian lam mu x` is real symmetric (`IsHermitian`). -/
theorem isHermitian_ulpensHessian {N : ℕ} (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    (ulpensHessian lam mu x).IsHermitian := by
  ext m n
  simp only [Matrix.conjTranspose_apply, star_trivial, ulpensHessian_def, Matrix.of_apply]
  by_cases hmn : m = n
  · subst hmn; simp
  · have hnm : n ≠ m := Ne.symm hmn
    simp only [hmn, hnm, ↓reduceIte]
    ring

/-- In dimension `N = 1`, `ulpensHessian lam mu x 0 0` simplifies to
$\frac{1}{\lambda}(1 - \tanh^2(x_0/\lambda))$. -/
theorem ulpensHessian_fin_one (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ulpensHessian lam mu x 0 0 =
      (1 / lam) * (1 - (Real.tanh (x 0 / lam)) ^ 2) := by
  rw [ulpensHessian_apply_diag, adaptiveWeight_fin_one]
  push_cast
  ring

/-- At the origin `x = 0`, for `N ≠ 0` and `0 < mu`, `ulpensHessian lam mu 0` equals the scalar
multiple `(1 / lam) • (1 : Matrix (Fin N) (Fin N) ℝ)`. -/
theorem ulpensHessian_zero {N : ℕ} [NeZero N] {lam mu : ℝ} (hmu : 0 < mu) :
    ulpensHessian lam mu (0 : EuclideanSpace ℝ (Fin N)) =
      (1 / lam) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  have _ := hmu
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have hphi (n : Fin N) : adaptiveWeight lam mu (0 : EuclideanSpace ℝ (Fin N)) n = 1 / (N : ℝ) := by
    rw [adaptiveWeight_def]
    simp only [PiLp.zero_apply, zero_div, neg_zero, Real.exp_zero, one_add_one_eq_two,
      div_self h2, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, one_div]
  ext m n
  simp only [ulpensHessian_def, Matrix.of_apply, PiLp.zero_apply, zero_div, Real.tanh_zero,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      hphi m, mul_one]
    calc (N : ℝ) / lam * (1 / (N : ℝ)) - 0 * (1 / (N : ℝ)) + 0 * (1 / (N : ℝ)) ^ 2 =
          ((N : ℝ) * (1 / (N : ℝ))) * (1 / lam) := by ring
      _ = 1 / lam := by rw [mul_one_div_cancel hN, one_mul]
  · simp [hmn]

private lemma hasDerivAt_tanh_div (lam t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.tanh (s / lam))
      ((1 / lam) * (1 - (Real.tanh (t / lam)) ^ 2)) t := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / lam) (1 / lam) t := by
    simpa using (hasDerivAt_id t).div_const lam
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.tanh (s / lam))
      ((1 / Real.cosh (t / lam) ^ 2) * (1 / lam)) t :=
    HasDerivAt.comp (h₂ := Real.tanh) t (Real.hasDerivAt_tanh (t / lam)) hdiv
  refine h1.congr_deriv ?_
  rw [← Real.one_sub_tanh_sq (t / lam)]
  ring

/-- For `0 < lam` and `0 < mu`, the Fréchet derivative of `∇ (ulpens lam mu)` at every `x` is
`(ulpensHessian lam mu x).toEuclideanLin.toContinuousLinearMap`. -/
theorem hasFDerivAt_gradient_ulpens {N : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (x : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (∇ (ulpens lam mu))
      ((ulpensHessian lam mu x).toEuclideanLin.toContinuousLinearMap) x := by
  have hgrad_eq : ∇ (ulpens lam mu) = fun y : EuclideanSpace ℝ (Fin N) ↦
      (EuclideanSpace.equiv (Fin N) ℝ).symm fun n ↦
        (N : ℝ) * adaptiveWeight lam mu y n * Real.tanh (y n / lam) := by
    ext y n
    exact gradient_ulpens_apply hlam hmu y n
  rw [hgrad_eq]
  let Lcoord : Fin N → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := fun n ↦
    ((N : ℝ) * Real.tanh (x n / lam)) •
      (toDual ℝ (EuclideanSpace ℝ (Fin N))
        ((WithLp.equiv 2 (Fin N → ℝ)).symm fun m ↦
          (1 / mu) * Real.tanh (x m / lam) * adaptiveWeight lam mu x n *
            (adaptiveWeight lam mu x m - if m = n then 1 else 0))) +
      ((N : ℝ) * adaptiveWeight lam mu x n *
        ((1 / lam) * (1 - (Real.tanh (x n / lam)) ^ 2))) •
        EuclideanSpace.proj (𝕜 := ℝ) n
  have hcoord (n : Fin N) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦
        (N : ℝ) * adaptiveWeight lam mu y n * Real.tanh (y n / lam)) (Lcoord n) x := by
    have hphi := (hasGradientAt_adaptiveWeight (mu := mu) hlam x n).hasFDerivAt
    have htanh : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ Real.tanh (y n / lam))
        (((1 / lam) * (1 - (Real.tanh (x n / lam)) ^ 2)) •
          EuclideanSpace.proj (𝕜 := ℝ) n) x := by
      refine ((hasDerivAt_tanh_div lam (x n)).comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) n).hasFDerivAt).congr_fderiv ?_
      ext v
      simp only [_root_.smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    have hprod := (hphi.const_mul (N : ℝ)).mul htanh
    refine hprod.congr_fderiv ?_
    ext v
    simp only [Lcoord, add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hpi : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin N) ↦
        (EuclideanSpace.equiv (Fin N) ℝ).symm fun n ↦
          (N : ℝ) * adaptiveWeight lam mu y n * Real.tanh (y n / lam))
      ((EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi Lcoord)) x :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm.hasFDerivAt.comp x (hasFDerivAt_pi.mpr hcoord)
  refine hpi.congr_fderiv ?_
  ext v m
  change Lcoord m v = ((ulpensHessian lam mu x) *ᵥ ⇑v) m
  simp only [Lcoord, add_apply, _root_.smul_apply, toDual_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, WithLp.equiv_symm_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, Matrix.mulVec, dotProduct,
    ulpensHessian_def, Matrix.of_apply]
  have hvm : (N : ℝ) * adaptiveWeight lam mu x m *
      ((1 / lam) * (1 - (Real.tanh (x m / lam)) ^ 2)) * v m =
      ∑ n : Fin N, if n = m then
        (N : ℝ) * adaptiveWeight lam mu x m *
          ((1 / lam) * (1 - (Real.tanh (x m / lam)) ^ 2)) * v n else 0 := by
    rw [Finset.sum_ite_eq' Finset.univ m]
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [Finset.mul_sum, hvm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    ring
  · have hnm : n ≠ m := Ne.symm hmn
    simp only [hmn, hnm, ↓reduceIte]
    ring

end UlpensHessian

/-! ### 4. Gershgorin Bounds, Global $L$-Smoothness, and Large-$\mu$ Asymptotics -/

section GershgorinAndGlobalSmoothness

/-- Gershgorin off-diagonal row-sum bound
$\vartheta^{(\mathbf{x})}_n = \frac{N}{\mu}\left|\tanh\left(\frac{x_n}{\lambda}\right)\right|
\varphi^{(\mathbf{x})}_n$. -/
noncomputable def gershgorinRadiusBound {N : ℕ} (lam mu : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) : ℝ :=
  ((N : ℝ) / mu) * |Real.tanh (x n / lam)| * adaptiveWeight lam mu x n

/-- Definitional formula for `gershgorinRadiusBound`. -/
lemma gershgorinRadiusBound_def {N : ℕ} (lam mu : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    gershgorinRadiusBound lam mu x n =
      ((N : ℝ) / mu) * |Real.tanh (x n / lam)| * adaptiveWeight lam mu x n := rfl

/-- `gershgorinRadiusBound lam mu x n` is nonnegative for `0 ≤ mu`. -/
lemma gershgorinRadiusBound_nonneg {N : ℕ} {mu : ℝ} (hmu : 0 ≤ mu) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    0 ≤ gershgorinRadiusBound lam mu x n := by
  rw [gershgorinRadiusBound_def]
  exact mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg N) hmu) (abs_nonneg _))
    (adaptiveWeight_pos lam mu x n).le

/-- Local Gershgorin spectral bound
$\max_{1 \le n \le N} \left(|H^{(\mathbf{x})}_{n,n}| + \vartheta^{(\mathbf{x})}_n\right)$
from Section IV-B. -/
noncomputable def ulpensLocalSmoothBound {N : ℕ} [NeZero N] (lam mu : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n ↦
    |ulpensHessian lam mu x n n| + gershgorinRadiusBound lam mu x n

/-- Definitional formula for `ulpensLocalSmoothBound`. -/
lemma ulpensLocalSmoothBound_def {N : ℕ} [NeZero N] (lam mu : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ulpensLocalSmoothBound lam mu x =
      Finset.univ.sup' Finset.univ_nonempty fun n ↦
        |ulpensHessian lam mu x n n| + gershgorinRadiusBound lam mu x n := rfl

/-- Uniform global smoothness constant $N\left(\frac{1}{\lambda} + \frac{2}{\mu}\right)$ for
ULPENS. -/
noncomputable def ulpensGlobalSmoothBound (N : ℕ) (lam mu : ℝ) : ℝ :=
  (N : ℝ) * (1 / lam + 2 / mu)

/-- Definitional formula for `ulpensGlobalSmoothBound`. -/
lemma ulpensGlobalSmoothBound_def (N : ℕ) (lam mu : ℝ) :
    ulpensGlobalSmoothBound N lam mu = (N : ℝ) * (1 / lam + 2 / mu) := rfl

/-- `ulpensGlobalSmoothBound N lam mu` is nonnegative for `0 ≤ lam` and `0 ≤ mu`. -/
lemma ulpensGlobalSmoothBound_nonneg (N : ℕ) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    0 ≤ ulpensGlobalSmoothBound N lam mu := by
  rw [ulpensGlobalSmoothBound_def]
  positivity

private lemma abs_tanh_lt_one (t : ℝ) : |Real.tanh t| < 1 :=
  abs_lt.mpr ⟨Real.neg_one_lt_tanh t, Real.tanh_lt_one t⟩

private lemma abs_tanh_le_one (t : ℝ) : |Real.tanh t| ≤ 1 :=
  (abs_tanh_lt_one t).le

/-- Off-diagonal Gershgorin row sum bound: for `0 < mu`,
$\sum_{m \neq n} |H^{(\mathbf{x})}_{n,m}| \le \vartheta^{(\mathbf{x})}_n$. -/
theorem sum_abs_ulpensHessian_offDiag_le_gershgorinRadiusBound {N : ℕ} (lam : ℝ) {mu : ℝ}
    (hmu : 0 < mu) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    ∑ m ∈ Finset.univ.erase n, |ulpensHessian lam mu x n m| ≤
      gershgorinRadiusBound lam mu x n := by
  have hc_nonneg : 0 ≤ gershgorinRadiusBound lam mu x n :=
    gershgorinRadiusBound_nonneg hmu.le lam x n
  have hterm (m : Fin N) (hm : m ∈ Finset.univ.erase n) :
      |ulpensHessian lam mu x n m| =
        gershgorinRadiusBound lam mu x n *
          (|Real.tanh (x m / lam)| * adaptiveWeight lam mu x m) := by
    have hnm : n ≠ m := (Finset.ne_of_mem_erase hm).symm
    rw [ulpensHessian_apply_offDiag lam mu x hnm, gershgorinRadiusBound_def,
      abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg N) hmu.le),
      abs_of_pos (adaptiveWeight_pos lam mu x n),
      abs_of_pos (adaptiveWeight_pos lam mu x m)]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum_le_one :
      ∑ m ∈ Finset.univ.erase n, |Real.tanh (x m / lam)| * adaptiveWeight lam mu x m ≤ 1 := by
    calc ∑ m ∈ Finset.univ.erase n, |Real.tanh (x m / lam)| * adaptiveWeight lam mu x m
      _ ≤ ∑ m ∈ Finset.univ.erase n, adaptiveWeight lam mu x m :=
          Finset.sum_le_sum fun m _ ↦
            mul_le_of_le_one_left (adaptiveWeight_pos lam mu x m).le (abs_tanh_le_one _)
      _ ≤ ∑ m : Fin N, adaptiveWeight lam mu x m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun m _ _ ↦ (adaptiveWeight_pos lam mu x m).le
      _ = 1 :=
          @sum_adaptiveWeight N ⟨Nat.pos_iff_ne_zero.mp n.pos⟩ lam mu x
  calc gershgorinRadiusBound lam mu x n *
        ∑ m ∈ Finset.univ.erase n, |Real.tanh (x m / lam)| * adaptiveWeight lam mu x m
    _ ≤ gershgorinRadiusBound lam mu x n * 1 :=
        mul_le_mul_of_nonneg_left hsum_le_one hc_nonneg
    _ = gershgorinRadiusBound lam mu x n := mul_one _

/-- Strict off-diagonal Gershgorin row sum bound when `x n ≠ 0` and `0 < mu`:
$\sum_{m \neq n} |H^{(\mathbf{x})}_{n,m}| < \vartheta^{(\mathbf{x})}_n$. -/
theorem sum_abs_ulpensHessian_offDiag_lt_gershgorinRadiusBound {N : ℕ} {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) (hxn : x n ≠ 0) :
    ∑ m ∈ Finset.univ.erase n, |ulpensHessian lam mu x n m| <
      gershgorinRadiusBound lam mu x n := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr n.pos
  have htanh_ne : Real.tanh (x n / lam) ≠ 0 := by
    intro h0
    have hdiv0 : x n / lam = 0 := Real.tanh_injective (h0.trans Real.tanh_zero.symm)
    exact div_ne_zero hxn hlam.ne' hdiv0
  have hc_pos : 0 < gershgorinRadiusBound lam mu x n := by
    rw [gershgorinRadiusBound_def]
    exact mul_pos (mul_pos (div_pos hN_pos hmu) (abs_pos.mpr htanh_ne))
      (adaptiveWeight_pos lam mu x n)
  have hterm (m : Fin N) (hm : m ∈ Finset.univ.erase n) :
      |ulpensHessian lam mu x n m| =
        gershgorinRadiusBound lam mu x n *
          (|Real.tanh (x m / lam)| * adaptiveWeight lam mu x m) := by
    have hnm : n ≠ m := (Finset.ne_of_mem_erase hm).symm
    rw [ulpensHessian_apply_offDiag lam mu x hnm, gershgorinRadiusBound_def,
      abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg N) hmu.le),
      abs_of_pos (adaptiveWeight_pos lam mu x n),
      abs_of_pos (adaptiveWeight_pos lam mu x m)]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum_lt_one :
      ∑ m ∈ Finset.univ.erase n, |Real.tanh (x m / lam)| * adaptiveWeight lam mu x m < 1 := by
    have h1 :
        ∑ m ∈ Finset.univ.erase n, |Real.tanh (x m / lam)| * adaptiveWeight lam mu x m ≤
          ∑ m ∈ Finset.univ.erase n, adaptiveWeight lam mu x m :=
      Finset.sum_le_sum fun m _ ↦
        mul_le_of_le_one_left (adaptiveWeight_pos lam mu x m).le (abs_tanh_le_one _)
    have h2 :
        ∑ m ∈ Finset.univ.erase n, adaptiveWeight lam mu x m <
          ∑ m : Fin N, adaptiveWeight lam mu x m := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
      linarith [adaptiveWeight_pos lam mu x n]
    have hsum1 : ∑ m : Fin N, adaptiveWeight lam mu x m = 1 :=
      @sum_adaptiveWeight N ⟨Nat.pos_iff_ne_zero.mp n.pos⟩ lam mu x
    linarith
  calc gershgorinRadiusBound lam mu x n *
        ∑ m ∈ Finset.univ.erase n, |Real.tanh (x m / lam)| * adaptiveWeight lam mu x m
    _ < gershgorinRadiusBound lam mu x n * 1 :=
        mul_lt_mul_of_pos_left hsum_lt_one hc_pos
    _ = gershgorinRadiusBound lam mu x n := mul_one _

/-- Uniform strict bound $\vartheta^{(\mathbf{x})}_n < \frac{N}{\mu}$ for `N ≠ 0` and `0 < mu`. -/
theorem gershgorinRadiusBound_lt_div {N : ℕ} [NeZero N] (lam : ℝ) {mu : ℝ} (hmu : 0 < mu)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    gershgorinRadiusBound lam mu x n < (N : ℝ) / mu := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hdiv_pos : 0 < (N : ℝ) / mu := div_pos hN_pos hmu
  have hprod_lt : |Real.tanh (x n / lam)| * adaptiveWeight lam mu x n < 1 := by
    calc |Real.tanh (x n / lam)| * adaptiveWeight lam mu x n
      _ < 1 * adaptiveWeight lam mu x n :=
          mul_lt_mul_of_pos_right (abs_tanh_lt_one _) (adaptiveWeight_pos lam mu x n)
      _ = adaptiveWeight lam mu x n := one_mul _
      _ ≤ 1 := adaptiveWeight_le_one lam mu x n
  rw [gershgorinRadiusBound_def, mul_assoc]
  calc ((N : ℝ) / mu) * (|Real.tanh (x n / lam)| * adaptiveWeight lam mu x n)
    _ < ((N : ℝ) / mu) * 1 := mul_lt_mul_of_pos_left hprod_lt hdiv_pos
    _ = (N : ℝ) / mu := mul_one _

/-- Row-wise comparison `gershgorinRowBound (ulpensHessian lam mu x) n ≤
|ulpensHessian lam mu x n n| + gershgorinRadiusBound lam mu x n`. -/
theorem gershgorinRowBound_ulpensHessian_le {N : ℕ} (lam : ℝ) {mu : ℝ} (hmu : 0 < mu)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    gershgorinRowBound (ulpensHessian lam mu x) n ≤
      |ulpensHessian lam mu x n n| + gershgorinRadiusBound lam mu x n := by
  rw [gershgorinRowBound_def]
  exact add_le_add le_rfl (sum_abs_ulpensHessian_offDiag_le_gershgorinRadiusBound lam hmu x n)

/-- Local Gershgorin bound on the spectral norm of the ULPENS Hessian: for `N ≠ 0`, `0 < lam`, and
`0 < mu`, $\|\mathbf{H}^{(\mathbf{x})}\|_{\mathrm{sp}} \le
\max_{1 \le n \le N} (|H^{(\mathbf{x})}_{n,n}| + \vartheta^{(\mathbf{x})}_n)$. -/
theorem spectralNorm_ulpensHessian_le_localBound {N : ℕ} [NeZero N] (lam : ℝ) {mu : ℝ}
    (hmu : 0 < mu) (x : EuclideanSpace ℝ (Fin N)) :
    spectralNorm (ulpensHessian lam mu x) ≤ ulpensLocalSmoothBound lam mu x := by
  refine (spectralNorm_le_gershgorinMaxBound (isHermitian_ulpensHessian lam mu x)).trans ?_
  exact Finset.sup'_le Finset.univ_nonempty _ fun n _ ↦
    (gershgorinRowBound_ulpensHessian_le lam hmu x n).trans
      (Finset.le_sup' (fun k : Fin N ↦
        |ulpensHessian lam mu x k k| + gershgorinRadiusBound lam mu x k) (Finset.mem_univ n))

/-- When every coordinate of `x` is nonzero, the local Gershgorin spectral bound is strict:
$\|\mathbf{H}^{(\mathbf{x})}\|_{\mathrm{sp}} <
\max_{1 \le n \le N} (|H^{(\mathbf{x})}_{n,n}| + \vartheta^{(\mathbf{x})}_n)$. -/
theorem spectralNorm_ulpensHessian_lt_localBound_of_forall_ne_zero {N : ℕ} [NeZero N]
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (x : EuclideanSpace ℝ (Fin N))
    (hx : ∀ n : Fin N, x n ≠ 0) :
    spectralNorm (ulpensHessian lam mu x) < ulpensLocalSmoothBound lam mu x := by
  refine lt_of_le_of_lt
    (spectralNorm_le_gershgorinMaxBound (isHermitian_ulpensHessian lam mu x)) ?_
  rw [gershgorinMaxBound_def, Finset.sup'_lt_iff]
  intro n _
  have hlt :
      gershgorinRowBound (ulpensHessian lam mu x) n <
        |ulpensHessian lam mu x n n| + gershgorinRadiusBound lam mu x n := by
    rw [gershgorinRowBound_def]
    exact add_lt_add_of_le_of_lt le_rfl
      (sum_abs_ulpensHessian_offDiag_lt_gershgorinRadiusBound hlam hmu x n (hx n))
  exact hlt.trans_le
    (Finset.le_sup' (fun k : Fin N ↦
      |ulpensHessian lam mu x k k| + gershgorinRadiusBound lam mu x k) (Finset.mem_univ n))

/-- Exact equality at the origin `x = 0`: for `N ≠ 0`, `0 < lam`, and `0 < mu`, both
`spectralNorm (ulpensHessian lam mu 0)` and `ulpensLocalSmoothBound lam mu 0` equal `1 / lam`. -/
theorem spectralNorm_ulpensHessian_zero {N : ℕ} [NeZero N] {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) :
    spectralNorm (ulpensHessian lam mu (0 : EuclideanSpace ℝ (Fin N))) = 1 / lam ∧
      ulpensLocalSmoothBound lam mu (0 : EuclideanSpace ℝ (Fin N)) = 1 / lam := by
  have hH0 : ulpensHessian lam mu (0 : EuclideanSpace ℝ (Fin N)) =
      (1 / lam) • (1 : Matrix (Fin N) (Fin N) ℝ) := ulpensHessian_zero hmu
  have hlocal : ulpensLocalSmoothBound lam mu (0 : EuclideanSpace ℝ (Fin N)) = 1 / lam := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun n _ ↦ ?_
      rw [hH0, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        gershgorinRadiusBound_def, PiLp.zero_apply, zero_div, Real.tanh_zero, abs_zero,
        mul_zero, zero_mul, add_zero, abs_of_pos (one_div_pos.mpr hlam)]
    · have h0 := Finset.le_sup' (fun k : Fin N ↦
          |ulpensHessian lam mu (0 : EuclideanSpace ℝ (Fin N)) k k| +
            gershgorinRadiusBound lam mu (0 : EuclideanSpace ℝ (Fin N)) k)
          (Finset.mem_univ (0 : Fin N))
      rw [hH0, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        gershgorinRadiusBound_def, PiLp.zero_apply, zero_div, Real.tanh_zero, abs_zero,
        mul_zero, zero_mul, add_zero, abs_of_pos (one_div_pos.mpr hlam)] at h0
      rw [ulpensLocalSmoothBound_def, hH0]
      exact h0
  have hsp : spectralNorm (ulpensHessian lam mu (0 : EuclideanSpace ℝ (Fin N))) = 1 / lam := by
    refine le_antisymm ?_ ?_
    · rw [← hlocal]
      exact spectralNorm_ulpensHessian_le_localBound lam hmu 0
    · let e₀ : EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm (Pi.single 0 1)
      have he₀_norm : ‖e₀‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [e₀]
      have hHe₀ : (ulpensHessian lam mu (0 : EuclideanSpace ℝ (Fin N))).toEuclideanLin e₀ =
          (1 / lam) • e₀ := by
        ext n
        change ((ulpensHessian lam mu (0 : EuclideanSpace ℝ (Fin N))) *ᵥ ⇑e₀) n = ((1 / lam) • e₀) n
        rw [hH0, Matrix.smul_mulVec, Matrix.one_mulVec]
        rfl
      have hle := norm_toEuclideanLin_le_spectralNorm
        (ulpensHessian lam mu (0 : EuclideanSpace ℝ (Fin N))) e₀
      rw [hHe₀, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr hlam)] at hle
      rwa [mul_one] at hle
  exact ⟨hsp, hlocal⟩

/-- Uniform bound $|H^{(\mathbf{x})}_{n,n}| \le N\left(\frac{1}{\lambda} + \frac{1}{\mu}\right)$
on the diagonal entries of the ULPENS Hessian for `0 < lam` and `0 < mu`. -/
theorem abs_ulpensHessian_diag_le {N : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    |ulpensHessian lam mu x n n| ≤ (N : ℝ) * (1 / lam + 1 / mu) := by
  set φ := adaptiveWeight lam mu x n
  set t := Real.tanh (x n / lam)
  have hφ_nonneg : 0 ≤ φ := (adaptiveWeight_pos lam mu x n).le
  have hφ_le_one : φ ≤ 1 := adaptiveWeight_le_one lam mu x n
  have ht_sq_nonneg : 0 ≤ t ^ 2 := sq_nonneg t
  have ht_sq_le_one : t ^ 2 ≤ 1 := by
    have habs : |t| ≤ 1 := abs_tanh_le_one _
    calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg t) habs 2
      _ = 1 := one_pow 2
  have hlam_nonneg : 0 ≤ 1 / lam := div_nonneg zero_le_one hlam.le
  have hmu_nonneg : 0 ≤ 1 / mu := div_nonneg zero_le_one hmu.le
  have hN_nonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have h1 : 0 ≤ ((N : ℝ) / lam) * φ + ((N : ℝ) / mu) * t ^ 2 * φ ^ 2 := by positivity
  have h2 : 0 ≤ (N : ℝ) * (1 / mu + 1 / lam) * t ^ 2 * φ := by positivity
  have hrewrite :
      ulpensHessian lam mu x n n =
        (((N : ℝ) / lam) * φ + ((N : ℝ) / mu) * t ^ 2 * φ ^ 2) -
          ((N : ℝ) * (1 / mu + 1 / lam) * t ^ 2 * φ) := by
    rw [ulpensHessian_apply_diag]
    dsimp only [φ, t]
    ring
  have hpos_le :
      ((N : ℝ) / lam) * φ + ((N : ℝ) / mu) * t ^ 2 * φ ^ 2 ≤ (N : ℝ) * (1 / lam + 1 / mu) := by
    have ha : ((N : ℝ) / lam) * φ ≤ ((N : ℝ) / lam) * 1 :=
      mul_le_mul_of_nonneg_left hφ_le_one (div_nonneg hN_nonneg hlam.le)
    have hb : ((N : ℝ) / mu) * t ^ 2 * φ ^ 2 ≤ ((N : ℝ) / mu) * 1 * 1 ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht_sq_le_one (div_nonneg hN_nonneg hmu.le))
        (pow_le_pow_left₀ hφ_nonneg hφ_le_one 2) (sq_nonneg φ)
        (mul_nonneg (div_nonneg hN_nonneg hmu.le) zero_le_one)
    calc ((N : ℝ) / lam) * φ + ((N : ℝ) / mu) * t ^ 2 * φ ^ 2
      _ ≤ ((N : ℝ) / lam) * 1 + ((N : ℝ) / mu) * 1 * 1 ^ 2 := add_le_add ha hb
      _ = (N : ℝ) * (1 / lam + 1 / mu) := by ring
  have hneg_le :
      (N : ℝ) * (1 / mu + 1 / lam) * t ^ 2 * φ ≤ (N : ℝ) * (1 / lam + 1 / mu) := by
    have htp : t ^ 2 * φ ≤ 1 * 1 :=
      mul_le_mul ht_sq_le_one hφ_le_one hφ_nonneg zero_le_one
    calc (N : ℝ) * (1 / mu + 1 / lam) * t ^ 2 * φ
      _ = ((N : ℝ) * (1 / lam + 1 / mu)) * (t ^ 2 * φ) := by ring
      _ ≤ ((N : ℝ) * (1 / lam + 1 / mu)) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (N : ℝ) * (1 / lam + 1 / mu) := mul_one _
  rw [hrewrite, abs_le]
  constructor <;> linarith

/-- The local Gershgorin bound is uniformly dominated by `ulpensGlobalSmoothBound N lam mu`. -/
theorem ulpensLocalSmoothBound_le_globalBound {N : ℕ} [NeZero N] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (x : EuclideanSpace ℝ (Fin N)) :
    ulpensLocalSmoothBound lam mu x ≤ ulpensGlobalSmoothBound N lam mu := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun n _ ↦ ?_
  have hd := abs_ulpensHessian_diag_le hlam hmu x n
  have hr := (gershgorinRadiusBound_lt_div lam hmu x n).le
  rw [ulpensGlobalSmoothBound_def]
  calc |ulpensHessian lam mu x n n| + gershgorinRadiusBound lam mu x n
    _ ≤ (N : ℝ) * (1 / lam + 1 / mu) + (N : ℝ) / mu := add_le_add hd hr
    _ = (N : ℝ) * (1 / lam + 2 / mu) := by ring

/-- Uniform spectral norm bound $\|\mathbf{H}^{(\mathbf{x})}\|_{\mathrm{sp}} \le
N\left(\frac{1}{\lambda} + \frac{2}{\mu}\right)$ across all $\mathbf{x} \in \mathbb{R}^N$. -/
theorem spectralNorm_ulpensHessian_le_globalBound {N : ℕ} [NeZero N] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (x : EuclideanSpace ℝ (Fin N)) :
    spectralNorm (ulpensHessian lam mu x) ≤ ulpensGlobalSmoothBound N lam mu :=
  (spectralNorm_ulpensHessian_le_localBound lam hmu x).trans
    (ulpensLocalSmoothBound_le_globalBound hlam hmu x)

/-- ULPENS is globally $L$-smooth on `EuclideanSpace ℝ (Fin N)` with smoothness constant
$L = N\left(\frac{1}{\lambda} + \frac{2}{\mu}\right)$ whenever `N ≠ 0`, `0 < lam`, and
`0 < mu`. -/
theorem isHessianSmooth_ulpens {N : ℕ} [NeZero N] {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    IsHessianSmooth (ulpens (N := N) lam mu) (ulpensHessian (N := N) lam mu)
      (ulpensGlobalSmoothBound N lam mu) :=
  ⟨ulpensGlobalSmoothBound_nonneg N hlam.le hmu.le,
    fun x _ ↦ hasFDerivAt_gradient_ulpens hlam hmu x,
    fun x _ ↦ spectralNorm_ulpensHessian_le_globalBound hlam hmu x⟩

/-- Global Lipschitz continuity of `∇ (ulpens lam mu)` with Lipschitz constant
$N\left(\frac{1}{\lambda} + \frac{2}{\mu}\right)$ for `N ≠ 0`, `0 < lam`, and `0 < mu`. -/
theorem lipschitzWith_gradient_ulpens {N : ℕ} [NeZero N] {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) :
    LipschitzWith ⟨ulpensGlobalSmoothBound N lam mu,
      ulpensGlobalSmoothBound_nonneg N hlam.le hmu.le⟩ (∇ (ulpens (N := N) lam mu)) :=
  (isHessianSmooth_ulpens hlam hmu).lipschitzWith_gradient

/-- Large-$\mu$ diagonal Hessian asymptotics (Section V-D): for fixed `lam` and `x`, as
`mu → +∞` (`atTop`), $H^{(\mathbf{x})}_{n,n}$ converges to
$\frac{1}{\lambda}(1 - \tanh^2(x_n/\lambda))$. -/
theorem tendsto_ulpensHessian_diag_atTop {N : ℕ} (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    Tendsto (fun mu ↦ ulpensHessian lam mu x n n) atTop
      (𝓝 ((1 / lam) * (1 - (Real.tanh (x n / lam)) ^ 2))) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp n.pos)
  have hphi := tendsto_adaptiveWeight_atTop lam x n
  have hinv_mu : Tendsto (fun mu : ℝ ↦ (1 : ℝ) / mu) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h1 : Tendsto (fun mu : ℝ ↦ ((N : ℝ) / lam) * adaptiveWeight lam mu x n) atTop
      (𝓝 (((N : ℝ) / lam) * (1 / (N : ℝ)))) :=
    tendsto_const_nhds.mul hphi
  have h2 : Tendsto
      (fun mu : ℝ ↦ (N : ℝ) * (1 / mu + 1 / lam) * (Real.tanh (x n / lam)) ^ 2 *
        adaptiveWeight lam mu x n) atTop
      (𝓝 ((N : ℝ) * (0 + 1 / lam) * (Real.tanh (x n / lam)) ^ 2 * (1 / (N : ℝ)))) :=
    (((tendsto_const_nhds.mul (hinv_mu.add tendsto_const_nhds)).mul tendsto_const_nhds).mul hphi)
  have h3 : Tendsto
      (fun mu : ℝ ↦ ((N : ℝ) / mu) * (Real.tanh (x n / lam)) ^ 2 *
        (adaptiveWeight lam mu x n) ^ 2) atTop
      (𝓝 (0 * (Real.tanh (x n / lam)) ^ 2 * (1 / (N : ℝ)) ^ 2)) :=
    (((tendsto_const_nhds.div_atTop tendsto_id).mul tendsto_const_nhds).mul (hphi.pow 2))
  have hlim :
      ((N : ℝ) / lam) * (1 / (N : ℝ)) -
          (N : ℝ) * (0 + 1 / lam) * (Real.tanh (x n / lam)) ^ 2 * (1 / (N : ℝ)) +
          0 * (Real.tanh (x n / lam)) ^ 2 * (1 / (N : ℝ)) ^ 2 =
        (1 / lam) * (1 - (Real.tanh (x n / lam)) ^ 2) := by
    calc ((N : ℝ) / lam) * (1 / (N : ℝ)) -
          (N : ℝ) * (0 + 1 / lam) * (Real.tanh (x n / lam)) ^ 2 * (1 / (N : ℝ)) +
          0 * (Real.tanh (x n / lam)) ^ 2 * (1 / (N : ℝ)) ^ 2
      _ = ((N : ℝ) * (1 / (N : ℝ))) * ((1 / lam) * (1 - (Real.tanh (x n / lam)) ^ 2)) := by ring
      _ = (1 / lam) * (1 - (Real.tanh (x n / lam)) ^ 2) := by
          rw [mul_one_div_cancel hN, one_mul]
  rw [← hlim]
  simp_rw [ulpensHessian_apply_diag]
  exact (h1.sub h2).add h3

/-- Large-$\mu$ off-diagonal Hessian asymptotics (Section V-D): for fixed `lam` and `x`, as
`mu → +∞` (`atTop`), every off-diagonal entry $H^{(\mathbf{x})}_{m,n}$ (`m ≠ n`) converges to
`0`. -/
theorem tendsto_ulpensHessian_offDiag_atTop {N : ℕ} (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) {m n : Fin N} (hmn : m ≠ n) :
    Tendsto (fun mu ↦ ulpensHessian lam mu x m n) atTop (𝓝 0) := by
  have hphi_n := tendsto_adaptiveWeight_atTop lam x n
  have hphi_m := tendsto_adaptiveWeight_atTop lam x m
  have hdiv : Tendsto (fun mu : ℝ ↦ (N : ℝ) / mu) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simp_rw [ulpensHessian_apply_offDiag lam _ x hmn]
  simpa using ((((hdiv.mul tendsto_const_nhds).mul hphi_n).mul tendsto_const_nhds).mul hphi_m)

end GershgorinAndGlobalSmoothness

end Papers.arxiv_2509_19886
