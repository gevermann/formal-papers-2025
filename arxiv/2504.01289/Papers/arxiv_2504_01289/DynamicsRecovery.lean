module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailong Guo, Haibo Li, "Derivative
   estimation by RKHS regularization for learning dynamics from time-series data",
   arXiv:2504.01289, https://arxiv.org/abs/2504.01289v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hailong Guo and Haibo Li,
"Derivative estimation by RKHS regularization for learning dynamics from time-series data",
arXiv:2504.01289 (v1), https://arxiv.org/abs/2504.01289v1. Original paper copyright (c) 2025
Hailong Guo and Haibo Li, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2504_01289/README.md.
-/

public import Papers.arxiv_2504_01289.IntegralRepresenter
public import Papers.arxiv_2504_01289.Kernels
public import Papers.arxiv_2504_01289.Preliminaries

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Vector-Valued RKHS Dynamics Recovery and Trajectory Prediction

Formalization of Section 5 (`\label{sec5}`, lines 588–639) and trajectory prediction for Gaussian
recovered dynamics (lines 589 and 883) of Hailong Guo and Haibo Li, *Derivative estimation by RKHS
regularization for learning dynamics from time-series data*
(`rkhs4dd.tex`, `arXiv:2504.01289v1`):

1. **State-space vRKHS dynamics recovery objective and representer expansion**:
   given estimated state samples `φ_pts : Fin n → EuclideanSpace ℝ (Fin d)` and derivative targets
   `dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)`, `RKHS.dynamicsRegObjective` (Eq. (5.1)) coincides
   with `RKHS.vrkhsRegObjective`, admitting for `0 < lam` the unique global minimizer
   `RKHS.dynamicsRegMinimizer`, normal equation, and kernel representer expansion
   `∑ i, kerFun H (φ_pts i) (v i)` (`\label{recons_f}`, Eq. (5.2)).
2. **Finite-dimensional state block Gram reduction**:
   block Gram matrix `RKHS.stateBlockGram` (`\widetilde{\mathbf{G}}`), stacked derivative target
   vector `RKHS.derivTargetVec` (`\widetilde{\boldsymbol{b}}`), target matrix
   `RKHS.derivTargetMatrix` (`\widetilde{\mathbf{B}}`), evaluation and squared-norm identities,
   positive semidefiniteness of `RKHS.stateBlockGram`, reduction to `RKHS.finiteDimRegLoss`
   (`\label{regu_f}`, Eqs. (5.3)–(5.4)), and rank-deficient uniqueness up to the Gram nullspace.
3. **Separable scalar-times-identity specialization**:
   scalar state Gram matrix `RKHS.scalarStateGram` (`\widetilde{G}_1`), Kronecker factorization
   `stateBlockGram H φ_pts = scalarStateGram k φ_pts ⊗ₖ 1`, positive definiteness under
   `Matrix.IsStrictlyPosDef k` and `Function.Injective φ_pts`, closed-form coefficient matrix
   `RKHS.dynamicsCoeffMatrix` (`\widetilde{\mathbf{B}}(\widetilde{G}_1 + \lambda I_n)^{-1}`),
   vectorized Kronecker formula, optimality, strict uniqueness (`\label{vec_fv}`, Eq. (5.5)), and
   pointwise evaluation formulas for `RKHS.dynamicsRegMinimizer`.
4. **Gaussian recovered vector fields and global ODE existence and uniqueness**:
   Gaussian RBF vector field `RKHS.gaussianRecoveredField`, agreement with
   `RKHS.dynamicsRegMinimizer` when `IsScalarIdKernel H (rbfGaussianKernel l)`, global norm bound
   `∑ i, ‖v i‖`, global Lipschitz continuity with constant `l⁻¹ * ∑ i, ‖v i‖`, global existence and
   uniqueness of `HasDerivAt` trajectories on `ℝ` for arbitrary `(t₀, x₀)`, and existence and
   `Set.EqOn` uniqueness of `RKHS.IsAutonomousTrajectory` solutions on `[0, T]`.

## Main declarations

* **State-space vRKHS regularization**: `RKHS.dynamicsRegObjective`,
  `RKHS.dynamicsRegObjective_def`, `RKHS.dynamicsRegObjective_apply`,
  `RKHS.dynamicsRegObjective_eq_vrkhsRegObjective`, `RKHS.dynamicsRegMinimizer`,
  `RKHS.dynamicsRegMinimizer_def`, `RKHS.isLeast_dynamicsRegObjective`,
  `RKHS.dynamicsRegObjective_lt_of_ne_dynamicsRegMinimizer`,
  `RKHS.eq_dynamicsRegMinimizer_of_isMinOn`, `RKHS.existsUnique_isMinOn_dynamicsRegObjective`,
  `RKHS.dynamicsRegMinimizer_normal_eq`, `RKHS.eq_sum_kerFun_dynamicsRegMinimizer`,
  `RKHS.exists_and_representer_dynamicsRegObjective`.
* **Finite-dimensional block Gram reduction**: `RKHS.stateBlockGram`, `RKHS.stateBlockGram_def`,
  `RKHS.stateBlockGram_apply`, `RKHS.derivTargetVec`, `RKHS.derivTargetVec_def`,
  `RKHS.derivTargetVec_apply`, `RKHS.derivTargetMatrix`, `RKHS.derivTargetMatrix_def`,
  `RKHS.derivTargetMatrix_apply`, `RKHS.vecCols_derivTargetMatrix`,
  `RKHS.sum_kerFun_blockSlice_ofLp`, `RKHS.norm_sq_sum_kerFun_blockSlice`,
  `RKHS.posSemidef_stateBlockGram`, `RKHS.dynamicsRegObjective_sum_kerFun_blockSlice`,
  `RKHS.existsUnique_dynamicsRegObjective_and_eq_of_finiteDimRegLoss`,
  `RKHS.mulVec_sub_eq_zero_of_isMinOn_stateBlockGram`.
* **Separable scalar-times-identity specialization**: `RKHS.scalarStateGram`,
  `RKHS.scalarStateGram_def`, `RKHS.scalarStateGram_apply`, `RKHS.stateBlockGram_eq_kronecker_one`,
  `RKHS.posSemidef_scalarStateGram_of_isScalarIdKernel`,
  `RKHS.posSemidef_scalarStateGram_of_posSemidef`, `RKHS.posDef_scalarStateGram`,
  `RKHS.posDef_stateBlockGram`, `RKHS.dynamicsCoeffMatrix`, `RKHS.dynamicsCoeffMatrix_def`,
  `RKHS.vecCols_dynamicsCoeffMatrix_eq_kronecker_mulVec`,
  `RKHS.isMinOn_finiteDimRegLoss_vecCols_dynamicsCoeffMatrix`,
  `RKHS.dynamicsRegMinimizer_eq_sum_kerFun_of_posSemidef`,
  `RKHS.dynamicsRegMinimizer_eq_sum_kerFun_of_isScalarIdKernel`,
  `RKHS.isMinOn_finiteDimRegLoss_stateBlockGram_iff`,
  `RKHS.existsUnique_isMinOn_finiteDimRegLoss_stateBlockGram`,
  `RKHS.dynamicsRegMinimizer_apply_of_isScalarIdKernel`,
  `RKHS.dynamicsRegMinimizer_apply_symm_of_isScalarIdKernel`.
* **Gaussian recovered dynamics and ODE well-posedness**: `RKHS.gaussianRecoveredField`,
  `RKHS.gaussianRecoveredField_def`, `RKHS.gaussianRecoveredField_apply`,
  `RKHS.dynamicsRegMinimizer_eq_gaussianRecoveredField`,
  `RKHS.exists_scalarDirectSum_rbfGaussianKernel`, `RKHS.norm_gaussianRecoveredField_le`,
  `RKHS.lipschitzWith_rbfGaussianKernel_left`, `RKHS.lipschitzWith_rbfGaussianKernel_right`,
  `RKHS.lipschitzWith_gaussianRecoveredField`,
  `RKHS.existsUnique_isAutonomousTrajectory_gaussianRecoveredField`,
  `RKHS.existsUnique_isAutonomousTrajectory_gaussianRecoveredField_zero`,
  `RKHS.exists_isAutonomousTrajectory_and_eqOn_gaussianRecoveredField`.

## Source correspondence

Anchored to `rkhs4dd.tex` (`arXiv:2504.01289v1`):

* Section 5, Eq. (5.1) & Eq. (5.2) (`\label{recons_f}`, lines 591–599):
  `RKHS.dynamicsRegObjective`, `RKHS.dynamicsRegObjective_eq_vrkhsRegObjective`,
  `RKHS.dynamicsRegMinimizer`, `RKHS.isLeast_dynamicsRegObjective`,
  `RKHS.eq_dynamicsRegMinimizer_of_isMinOn`, `RKHS.existsUnique_isMinOn_dynamicsRegObjective`,
  `RKHS.dynamicsRegMinimizer_normal_eq`, `RKHS.exists_and_representer_dynamicsRegObjective`.
* Section 5, Eqs. (5.3)–(5.4) (`\label{regu_f}`, lines 600–616):
  `RKHS.stateBlockGram`, `RKHS.derivTargetVec`, `RKHS.derivTargetMatrix`,
  `RKHS.vecCols_derivTargetMatrix`, `RKHS.sum_kerFun_blockSlice_ofLp`,
  `RKHS.norm_sq_sum_kerFun_blockSlice`, `RKHS.posSemidef_stateBlockGram`,
  `RKHS.dynamicsRegObjective_sum_kerFun_blockSlice`,
  `RKHS.existsUnique_dynamicsRegObjective_and_eq_of_finiteDimRegLoss`,
  `RKHS.mulVec_sub_eq_zero_of_isMinOn_stateBlockGram`.
* Section 5, Eq. (5.5) (`\label{vec_fv}`, lines 617–623) & Algorithm 2 (`\label{alg2:dynamics}`,
  lines 626–638): `RKHS.scalarStateGram`, `RKHS.stateBlockGram_eq_kronecker_one`,
  `RKHS.posDef_scalarStateGram`, `RKHS.posDef_stateBlockGram`, `RKHS.dynamicsCoeffMatrix`,
  `RKHS.vecCols_dynamicsCoeffMatrix_eq_kronecker_mulVec`,
  `RKHS.isMinOn_finiteDimRegLoss_vecCols_dynamicsCoeffMatrix`,
  `RKHS.dynamicsRegMinimizer_eq_sum_kerFun_of_isScalarIdKernel`,
  `RKHS.isMinOn_finiteDimRegLoss_stateBlockGram_iff`,
  `RKHS.existsUnique_isMinOn_finiteDimRegLoss_stateBlockGram`,
  `RKHS.dynamicsRegMinimizer_apply_of_isScalarIdKernel`,
  `RKHS.dynamicsRegMinimizer_apply_symm_of_isScalarIdKernel`.
* Section 5 (line 589) & Section 6.2 (line 883, ODE existence, uniqueness, and trajectory
  prediction): `RKHS.gaussianRecoveredField`,
  `RKHS.dynamicsRegMinimizer_eq_gaussianRecoveredField`, `RKHS.norm_gaussianRecoveredField_le`,
  `RKHS.lipschitzWith_rbfGaussianKernel_left`, `RKHS.lipschitzWith_gaussianRecoveredField`,
  `RKHS.existsUnique_isAutonomousTrajectory_gaussianRecoveredField`,
  `RKHS.existsUnique_isAutonomousTrajectory_gaussianRecoveredField_zero`,
  `RKHS.exists_isAutonomousTrajectory_and_eqOn_gaussianRecoveredField`.

## Formalization Notes

* In Eq. (5.2) (`\label{recons_f}`, line 597), the kernel expansion is written as
  `\widehat{\boldsymbol{f}} = \sum_{i=1}^n K(\boldsymbol{\phi}(t_i), \cdot) v_i` rather than
  `\sum_{i=1}^n K(\cdot, \boldsymbol{\phi}(t_i)) v_i` (`∑ i, kerFun H (φ_pts i) (v i)`). For
  symmetric separable kernels `K(x, x') = k(x, x') I_d` both coincide (`k x (φ_pts i) =
  k (φ_pts i) x`); for general matrix-valued kernels `K(x, x') = K(x', x)ᵀ`, `kerFun H (φ_pts i)`
  evaluates as `x ↦ K(x, φ_pts i) v_i`.
* In line 617, `K(t, t') = k(t, t') I_d` writes `t, t'` for the state arguments `\boldsymbol{x},
  \boldsymbol{x}' \in \mathbb{R}^d` (cf. Algorithm 2 line 628, which writes `k(\boldsymbol{x},
  \boldsymbol{x}')`), and Eq. (5.5) assumes invertibility of
  `\widetilde{G}_1 + \lambda I_n`; note `\widetilde{G}_1 + \lambda I_n` is positive definite and
  invertible for all `\lambda > 0` even when state nodes repeat, whereas strict uniqueness of the
  finite-dimensional coefficient vector `\boldsymbol{v}` uses pairwise distinct state nodes
  `Function.Injective φ_pts` together with `Matrix.IsStrictlyPosDef k` and `0 < d`.
-/

public section

noncomputable section

open Set Filter _root_.RKHS
open scoped BigOperators InnerProductSpace Kronecker _root_.Matrix NNReal Topology

namespace Papers.arxiv_2504_01289

namespace RKHS

/-! ### 1. State-Space vRKHS Dynamics Recovery Objective and Representer Formula -/

section DynamicsObjective

variable {d n : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))]

/-- Regularized least-squares objective
`(∑ i : Fin n, ‖dφ_pts i - f (φ_pts i)‖ ^ 2) + lam * ‖f‖ ^ 2` for learning an autonomous vector
field `f : H` in an `ℝ^d`-valued RKHS on `EuclideanSpace ℝ (Fin d)` from estimated state samples
`φ_pts` and derivative targets `dφ_pts`. -/
def dynamicsRegObjective (φ_pts dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (f : H) : ℝ :=
  (∑ i : Fin n, ‖dφ_pts i - f (φ_pts i)‖ ^ 2) + lam * ‖f‖ ^ 2

/-- Unfolding formula for `RKHS.dynamicsRegObjective`. -/
theorem dynamicsRegObjective_def (φ_pts dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (f : H) :
    dynamicsRegObjective H φ_pts dφ_pts lam f =
      (∑ i : Fin n, ‖dφ_pts i - f (φ_pts i)‖ ^ 2) + lam * ‖f‖ ^ 2 := by rfl

@[simp, grind =]
theorem dynamicsRegObjective_apply (φ_pts dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (f : H) :
    dynamicsRegObjective H φ_pts dφ_pts lam f =
      (∑ i : Fin n, ‖dφ_pts i - f (φ_pts i)‖ ^ 2) + lam * ‖f‖ ^ 2 := by rfl

/-- Symmetry of the residual norm identifies `RKHS.dynamicsRegObjective` with
`RKHS.vrkhsRegObjective`. -/
theorem dynamicsRegObjective_eq_vrkhsRegObjective
    (φ_pts dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (f : H) :
    dynamicsRegObjective H φ_pts dφ_pts lam f = vrkhsRegObjective H φ_pts dφ_pts lam f := by
  rw [dynamicsRegObjective_def, vrkhsRegObjective_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]

private lemma dynamicsRegObjective_funext (φ_pts dφ_pts : Fin n → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) :
    dynamicsRegObjective H φ_pts dφ_pts lam = vrkhsRegObjective H φ_pts dφ_pts lam :=
  funext (dynamicsRegObjective_eq_vrkhsRegObjective H φ_pts dφ_pts lam)

end DynamicsObjective

section DynamicsMinimizer

variable {d n : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))]

/-- Unique global minimizer of `RKHS.dynamicsRegObjective H φ_pts dφ_pts lam` for `0 < lam`. -/
def dynamicsRegMinimizer (φ_pts dφ_pts : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) : H :=
  vrkhsRegMinimizer H φ_pts dφ_pts hlam

/-- Unfolding formula for `RKHS.dynamicsRegMinimizer`. -/
theorem dynamicsRegMinimizer_def (φ_pts dφ_pts : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    dynamicsRegMinimizer H φ_pts dφ_pts hlam = vrkhsRegMinimizer H φ_pts dφ_pts hlam := by rfl

/-- Global `IsLeast` optimality of `RKHS.dynamicsRegMinimizer H φ_pts dφ_pts hlam` for
`RKHS.dynamicsRegObjective H φ_pts dφ_pts lam`. -/
theorem isLeast_dynamicsRegObjective (φ_pts dφ_pts : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (Set.range (dynamicsRegObjective H φ_pts dφ_pts lam))
      (dynamicsRegObjective H φ_pts dφ_pts lam (dynamicsRegMinimizer H φ_pts dφ_pts hlam)) := by
  rw [dynamicsRegObjective_funext, dynamicsRegMinimizer_def]
  exact isLeast_vrkhsRegObjective H φ_pts dφ_pts hlam

/-- Strict global optimality of `RKHS.dynamicsRegMinimizer`: every `f` distinct from the minimizer
strictly increases `RKHS.dynamicsRegObjective`. -/
theorem dynamicsRegObjective_lt_of_ne_dynamicsRegMinimizer
    (φ_pts dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    {f : H} (hf : f ≠ dynamicsRegMinimizer H φ_pts dφ_pts hlam) :
    dynamicsRegObjective H φ_pts dφ_pts lam (dynamicsRegMinimizer H φ_pts dφ_pts hlam) <
      dynamicsRegObjective H φ_pts dφ_pts lam f := by
  rw [dynamicsRegObjective_eq_vrkhsRegObjective, dynamicsRegObjective_eq_vrkhsRegObjective,
    dynamicsRegMinimizer_def]
  exact vrkhsRegObjective_lt_of_ne_vrkhsRegMinimizer H φ_pts dφ_pts hlam hf

/-- Any global minimizer of `RKHS.dynamicsRegObjective H φ_pts dφ_pts lam` on `Set.univ` equals
`RKHS.dynamicsRegMinimizer H φ_pts dφ_pts hlam`. -/
theorem eq_dynamicsRegMinimizer_of_isMinOn
    (φ_pts dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    {f : H} (hmin : IsMinOn (dynamicsRegObjective H φ_pts dφ_pts lam) Set.univ f) :
    f = dynamicsRegMinimizer H φ_pts dφ_pts hlam := by
  rw [dynamicsRegObjective_funext] at hmin
  rw [dynamicsRegMinimizer_def]
  exact eq_vrkhsRegMinimizer_of_isMinOn H φ_pts dφ_pts hlam hmin

/-- Existence and uniqueness of the global minimizer of `RKHS.dynamicsRegObjective` on `Set.univ`
for `0 < lam`. -/
theorem existsUnique_isMinOn_dynamicsRegObjective
    (φ_pts dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    ∃! fStar : H, IsMinOn (dynamicsRegObjective H φ_pts dφ_pts lam) Set.univ fStar :=
  ⟨dynamicsRegMinimizer H φ_pts dφ_pts hlam,
    fun f _ ↦ (isLeast_dynamicsRegObjective H φ_pts dφ_pts hlam).2 ⟨f, rfl⟩,
    fun _ hmin ↦ eq_dynamicsRegMinimizer_of_isMinOn H φ_pts dφ_pts hlam hmin⟩

/-- Hilbert-space normal equation for `fStar = dynamicsRegMinimizer H φ_pts dφ_pts hlam`:
`(∑ i, kerFun H (φ_pts i) (fStar (φ_pts i))) + lam • fStar = ∑ i, kerFun H (φ_pts i) (dφ_pts i)`.
-/
theorem dynamicsRegMinimizer_normal_eq (φ_pts dφ_pts : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    (∑ i : Fin n, kerFun H (φ_pts i) (dynamicsRegMinimizer H φ_pts dφ_pts hlam (φ_pts i))) +
        lam • dynamicsRegMinimizer H φ_pts dφ_pts hlam =
      ∑ i : Fin n, kerFun H (φ_pts i) (dφ_pts i) := by
  simp_rw [dynamicsRegMinimizer_def]
  exact vrkhsRegMinimizer_normal_eq H φ_pts dφ_pts hlam

/-- Explicit residual kernel expansion of `RKHS.dynamicsRegMinimizer`:
`fStar = ∑ i : Fin n, kerFun H (φ_pts i) (lam⁻¹ • (dφ_pts i - fStar (φ_pts i)))`. -/
theorem eq_sum_kerFun_dynamicsRegMinimizer (φ_pts dφ_pts : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    dynamicsRegMinimizer H φ_pts dφ_pts hlam =
      ∑ i : Fin n, kerFun H (φ_pts i)
        (lam⁻¹ • (dφ_pts i - dynamicsRegMinimizer H φ_pts dφ_pts hlam (φ_pts i))) := by
  set fStar := dynamicsRegMinimizer H φ_pts dφ_pts hlam
  have hnorm := dynamicsRegMinimizer_normal_eq H φ_pts dφ_pts hlam
  have hsmul : lam • fStar = ∑ i : Fin n, kerFun H (φ_pts i) (dφ_pts i - fStar (φ_pts i)) := by
    rw [eq_sub_of_add_eq' hnorm, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (map_sub (kerFun H (φ_pts i)) _ _).symm
  calc
    fStar = lam⁻¹ • (lam • fStar) := (inv_smul_smul₀ hlam.ne' _).symm
    _ = lam⁻¹ • ∑ i : Fin n, kerFun H (φ_pts i) (dφ_pts i - fStar (φ_pts i)) := by rw [hsmul]
    _ = ∑ i : Fin n, kerFun H (φ_pts i) (lam⁻¹ • (dφ_pts i - fStar (φ_pts i))) := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (map_smul (kerFun H (φ_pts i)) lam⁻¹ _).symm

/-- **Representer theorem for state-space dynamics recovery**: for `0 < lam`,
`RKHS.dynamicsRegObjective H φ_pts dφ_pts lam` attains a global minimum on `H`, and every global
minimizer `fStar` admits a finite kernel expansion
`fStar = ∑ i : Fin n, kerFun H (φ_pts i) (v i)` for some `v : Fin n → EuclideanSpace ℝ (Fin d)`. -/
theorem exists_and_representer_dynamicsRegObjective
    (φ_pts dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    (∃ fStar : H, IsMinOn (dynamicsRegObjective H φ_pts dφ_pts lam) Set.univ fStar) ∧
      ∀ fStar : H, IsMinOn (dynamicsRegObjective H φ_pts dφ_pts lam) Set.univ fStar →
        ∃ v : Fin n → EuclideanSpace ℝ (Fin d), fStar = ∑ i : Fin n, kerFun H (φ_pts i) (v i) := by
  rw [dynamicsRegObjective_funext]
  exact exists_and_representer_vrkhsRegObjective H φ_pts dφ_pts hlam

end DynamicsMinimizer

/-! ### 2. Finite-Dimensional State Block Gram Reduction -/

section DerivTargetDefs

variable {d n : ℕ}

/-- Stacked derivative target vector `b̃ : Fin n × Fin d → ℝ` with entry `(dφ_pts p.1).ofLp p.2`. -/
def derivTargetVec (dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) : Fin n × Fin d → ℝ :=
  fun p ↦ (dφ_pts p.1).ofLp p.2

/-- Unfolding formula for `RKHS.derivTargetVec`. -/
theorem derivTargetVec_def (dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) :
    derivTargetVec dφ_pts = fun p ↦ (dφ_pts p.1).ofLp p.2 := by rfl

@[simp, grind =]
theorem derivTargetVec_apply (dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) (p : Fin n × Fin d) :
    derivTargetVec dφ_pts p = (dφ_pts p.1).ofLp p.2 := by rfl

/-- Derivative target matrix `B̃ : Matrix (Fin d) (Fin n) ℝ` whose `i`-th column is `dφ_pts i`. -/
def derivTargetMatrix (dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun r i ↦ (dφ_pts i).ofLp r

/-- Unfolding formula for `RKHS.derivTargetMatrix`. -/
theorem derivTargetMatrix_def (dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) :
    derivTargetMatrix dφ_pts = Matrix.of fun r i ↦ (dφ_pts i).ofLp r := by rfl

@[simp, grind =]
theorem derivTargetMatrix_apply (dφ_pts : Fin n → EuclideanSpace ℝ (Fin d))
    (r : Fin d) (i : Fin n) :
    derivTargetMatrix dφ_pts r i = (dφ_pts i).ofLp r := by rfl

/-- Column-stacking vectorization of `RKHS.derivTargetMatrix` yields `RKHS.derivTargetVec`. -/
@[simp]
theorem vecCols_derivTargetMatrix (dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix.vecCols (derivTargetMatrix dφ_pts) = derivTargetVec dφ_pts := by
  ext ⟨i, r⟩; simp

private lemma blockSlice_eq_sum_single (v : Fin n × Fin d → ℝ) (j : Fin n) :
    blockSlice v j = ∑ s : Fin d, v (j, s) • EuclideanSpace.single s (1 : ℝ) := by
  ext r
  change (EuclideanSpace.proj (ι := Fin d) (𝕜 := ℝ) r) (blockSlice v j) =
    (EuclideanSpace.proj (ι := Fin d) (𝕜 := ℝ) r)
      (∑ s : Fin d, v (j, s) • EuclideanSpace.single s (1 : ℝ))
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, EuclideanSpace.coe_proj, blockSlice_apply, PiLp.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end DerivTargetDefs

section StateBlockGramPolymorphic

variable {X : Type*} {d n : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin d))]

/-- State-space block Gram matrix `G̃ : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ` with `(p, q)`
entry `(kernel H (φ_pts p.1) (φ_pts q.1) (EuclideanSpace.single q.2 1)).ofLp p.2`. -/
def stateBlockGram (φ_pts : Fin n → X) : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  Matrix.of fun p q ↦
    (kernel H (φ_pts p.1) (φ_pts q.1) (EuclideanSpace.single q.2 1)).ofLp p.2

/-- Unfolding formula for `RKHS.stateBlockGram`. -/
theorem stateBlockGram_def (φ_pts : Fin n → X) :
    stateBlockGram H φ_pts =
      Matrix.of fun p q ↦
        (kernel H (φ_pts p.1) (φ_pts q.1) (EuclideanSpace.single q.2 1)).ofLp p.2 := by rfl

@[simp, grind =]
theorem stateBlockGram_apply (φ_pts : Fin n → X) (p q : Fin n × Fin d) :
    stateBlockGram H φ_pts p q =
      (kernel H (φ_pts p.1) (φ_pts q.1) (EuclideanSpace.single q.2 1)).ofLp p.2 := by rfl

variable {H}

private lemma stateBlockGram_apply_eq_inner (φ_pts : Fin n → X) (p q : Fin n × Fin d) :
    stateBlockGram H φ_pts p q =
      ⟪kerFun H (φ_pts q.1) (EuclideanSpace.single q.2 1),
        kerFun H (φ_pts p.1) (EuclideanSpace.single p.2 1)⟫_ℝ := by
  rw [stateBlockGram_apply, ← kernel_inner, EuclideanSpace.inner_single_right]
  simp only [one_mul, RCLike.conj_to_real]

/-- Evaluating a synthesized RKHS vector `∑ j, kerFun H (φ_pts j) (blockSlice v j)` at `φ_pts i`
and coordinate `r` yields `(stateBlockGram H φ_pts *ᵥ v) (i, r)`. -/
theorem sum_kerFun_blockSlice_ofLp (φ_pts : Fin n → X) (v : Fin n × Fin d → ℝ)
    (i : Fin n) (r : Fin d) :
    ((∑ j : Fin n, kerFun H (φ_pts j) (blockSlice v j)) (φ_pts i)).ofLp r =
      (stateBlockGram H φ_pts *ᵥ v) (i, r) := by
  have heval :
      (∑ j : Fin n, kerFun H (φ_pts j) (blockSlice v j)) (φ_pts i) =
        ∑ j : Fin n, ∑ s : Fin d,
          v (j, s) • kernel H (φ_pts i) (φ_pts j) (EuclideanSpace.single s 1) := by
    rw [← eval_apply (H := H) (φ_pts i), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eval_apply, kerFun_apply, blockSlice_eq_sum_single v j, map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ map_smul _ _ _
  rw [heval]
  change (EuclideanSpace.proj (ι := Fin d) (𝕜 := ℝ) r)
      (∑ j : Fin n, ∑ s : Fin d,
        v (j, s) • kernel H (φ_pts i) (φ_pts j) (EuclideanSpace.single s 1)) =
    (stateBlockGram H φ_pts *ᵥ v) (i, r)
  simp only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.coe_proj]
  change ∑ j : Fin n, ∑ s : Fin d, v (j, s) *
      (kernel H (φ_pts i) (φ_pts j) (EuclideanSpace.single s 1)).ofLp r =
    (stateBlockGram H φ_pts *ᵥ v) (i, r)
  simp_rw [← stateBlockGram_apply H φ_pts (i, r) (_, _), mul_comm (v _)]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Squared Hilbert norm of a synthesized RKHS vector `∑ j, kerFun H (φ_pts j) (blockSlice v j)` as
the block Gram quadratic form `v ⬝ᵥ (stateBlockGram H φ_pts *ᵥ v)`. -/
theorem norm_sq_sum_kerFun_blockSlice (φ_pts : Fin n → X) (v : Fin n × Fin d → ℝ) :
    ‖∑ j : Fin n, kerFun H (φ_pts j) (blockSlice v j)‖ ^ 2 =
      v ⬝ᵥ (stateBlockGram H φ_pts *ᵥ v) := by
  set f : H := ∑ j : Fin n, kerFun H (φ_pts j) (blockSlice v j)
  rw [← real_inner_self_eq_norm_sq f]
  change ⟪∑ j : Fin n, kerFun H (φ_pts j) (blockSlice v j), f⟫_ℝ =
    v ⬝ᵥ (stateBlockGram H φ_pts *ᵥ v)
  rw [sum_inner]
  have hterm : ∀ j : Fin n,
      ⟪kerFun H (φ_pts j) (blockSlice v j), f⟫_ℝ =
        ∑ r : Fin d, v (j, r) * (stateBlockGram H φ_pts *ᵥ v) (j, r) := fun j ↦ by
    rw [kerFun_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm, blockSlice_apply]
    exact congrArg (v (j, r) * ·) (sum_kerFun_blockSlice_ofLp φ_pts v j r)
  simp_rw [hterm]
  rw [dotProduct, Fintype.sum_prod_type]

variable (H) in
/-- The state block Gram matrix `RKHS.stateBlockGram H φ_pts` is symmetric positive semidefinite. -/
theorem posSemidef_stateBlockGram (φ_pts : Fin n → X) : (stateBlockGram H φ_pts).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext p q
    simp only [Matrix.conjTranspose_apply, star_trivial, stateBlockGram_apply_eq_inner φ_pts]
    exact real_inner_comm _ _
  · simp only [star_trivial, ← norm_sq_sum_kerFun_blockSlice φ_pts v]
    exact sq_nonneg _

end StateBlockGramPolymorphic

section StateBlockGramReduction

variable {d n : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))]

variable {H} in
/-- Evaluating `RKHS.dynamicsRegObjective` on a synthesized element
`∑ j, kerFun H (φ_pts j) (blockSlice v j)` yields the finite-dimensional regularized objective
`RKHS.finiteDimRegLoss (stateBlockGram H φ_pts) (derivTargetVec dφ_pts) lam v`. -/
theorem dynamicsRegObjective_sum_kerFun_blockSlice
    (φ_pts dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (v : Fin n × Fin d → ℝ) :
    dynamicsRegObjective H φ_pts dφ_pts lam
        (∑ j : Fin n, kerFun H (φ_pts j) (blockSlice v j)) =
      finiteDimRegLoss (stateBlockGram H φ_pts) (derivTargetVec dφ_pts) lam v := by
  rw [dynamicsRegObjective_eq_vrkhsRegObjective, vrkhsRegObjective_def, finiteDimRegLoss_def,
    norm_sq_sum_kerFun_blockSlice φ_pts v, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change (((∑ j : Fin n, kerFun H (φ_pts j) (blockSlice v j)) (φ_pts i)).ofLp r -
      (dφ_pts i).ofLp r) ^ 2 =
    ((stateBlockGram H φ_pts *ᵥ v) (i, r) - derivTargetVec dφ_pts (i, r)) ^ 2
  rw [sum_kerFun_blockSlice_ofLp φ_pts v i r, derivTargetVec_apply]

/-- **Finite-dimensional reduction and rank-deficient uniqueness for dynamics recovery**: for
`0 < lam`:
1. `RKHS.dynamicsRegObjective` admits a unique global minimizer (`RKHS.dynamicsRegMinimizer`);
2. `RKHS.finiteDimRegLoss (stateBlockGram H φ_pts) (derivTargetVec dφ_pts) lam` attains a global
   minimum on `Set.univ`;
3. Every global minimizer `v` of `RKHS.finiteDimRegLoss` synthesizes the identical unique RKHS
   minimizer `dynamicsRegMinimizer H φ_pts dφ_pts hlam`. -/
theorem existsUnique_dynamicsRegObjective_and_eq_of_finiteDimRegLoss
    (φ_pts dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    (∃! fStar : H, IsMinOn (dynamicsRegObjective H φ_pts dφ_pts lam) Set.univ fStar) ∧
    (∃ v : Fin n × Fin d → ℝ,
      IsMinOn (finiteDimRegLoss (stateBlockGram H φ_pts) (derivTargetVec dφ_pts) lam)
        Set.univ v) ∧
    (∀ v : Fin n × Fin d → ℝ,
      IsMinOn (finiteDimRegLoss (stateBlockGram H φ_pts) (derivTargetVec dφ_pts) lam)
        Set.univ v →
      ∑ j : Fin n, kerFun H (φ_pts j) (blockSlice v j) =
        dynamicsRegMinimizer H φ_pts dφ_pts hlam) := by
  set fStar := dynamicsRegMinimizer H φ_pts dφ_pts hlam
  let u : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ lam⁻¹ • (dφ_pts i - fStar (φ_pts i))
  let v₀ : Fin n × Fin d → ℝ := fun p ↦ (u p.1).ofLp p.2
  have hv₀_slice : ∀ j : Fin n, blockSlice v₀ j = u j := fun j ↦ by ext r; simp [v₀]
  have hv₀_synth : ∑ j : Fin n, kerFun H (φ_pts j) (blockSlice v₀ j) = fStar := by
    simp_rw [hv₀_slice]
    exact (eq_sum_kerFun_dynamicsRegMinimizer H φ_pts dφ_pts hlam).symm
  have hf_least : ∀ g : H, dynamicsRegObjective H φ_pts dφ_pts lam fStar ≤
      dynamicsRegObjective H φ_pts dφ_pts lam g := fun g ↦
    (isLeast_dynamicsRegObjective H φ_pts dφ_pts hlam).2 ⟨g, rfl⟩
  have hv₀_min : IsMinOn (finiteDimRegLoss (stateBlockGram H φ_pts) (derivTargetVec dφ_pts) lam)
      Set.univ v₀ := by
    rw [isMinOn_univ_iff]
    intro v
    rw [← dynamicsRegObjective_sum_kerFun_blockSlice φ_pts dφ_pts lam v₀,
      ← dynamicsRegObjective_sum_kerFun_blockSlice φ_pts dφ_pts lam v, hv₀_synth]
    exact hf_least _
  refine ⟨existsUnique_isMinOn_dynamicsRegObjective H φ_pts dφ_pts hlam, ⟨v₀, hv₀_min⟩,
    fun v hv ↦ eq_dynamicsRegMinimizer_of_isMinOn H φ_pts dφ_pts hlam fun g _ ↦ ?_⟩
  calc
    dynamicsRegObjective H φ_pts dφ_pts lam (∑ j : Fin n, kerFun H (φ_pts j) (blockSlice v j))
      = finiteDimRegLoss (stateBlockGram H φ_pts) (derivTargetVec dφ_pts) lam v :=
          dynamicsRegObjective_sum_kerFun_blockSlice φ_pts dφ_pts lam v
    _ ≤ finiteDimRegLoss (stateBlockGram H φ_pts) (derivTargetVec dφ_pts) lam v₀ :=
          hv (Set.mem_univ v₀)
    _ = dynamicsRegObjective H φ_pts dφ_pts lam fStar := by
          rw [← dynamicsRegObjective_sum_kerFun_blockSlice φ_pts dφ_pts lam v₀, hv₀_synth]
    _ ≤ dynamicsRegObjective H φ_pts dφ_pts lam g := hf_least g

variable {H} in
/-- Any two global minimizers `v, v'` of `finiteDimRegLoss (stateBlockGram H φ_pts) ...` satisfy
`stateBlockGram H φ_pts *ᵥ (v - v') = 0` and synthesize the same RKHS vector field. -/
theorem mulVec_sub_eq_zero_of_isMinOn_stateBlockGram
    (φ_pts dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    {v v' : Fin n × Fin d → ℝ}
    (hv : IsMinOn (finiteDimRegLoss (stateBlockGram H φ_pts) (derivTargetVec dφ_pts) lam)
      Set.univ v)
    (hv' : IsMinOn (finiteDimRegLoss (stateBlockGram H φ_pts) (derivTargetVec dφ_pts) lam)
      Set.univ v') :
    stateBlockGram H φ_pts *ᵥ (v - v') = 0 ∧
      ∑ j : Fin n, kerFun H (φ_pts j) (blockSlice v j) =
        ∑ j : Fin n, kerFun H (φ_pts j) (blockSlice v' j) := by
  have hmain :=
    (existsUnique_dynamicsRegObjective_and_eq_of_finiteDimRegLoss H φ_pts dφ_pts hlam).2.2
  have heq : ∑ j : Fin n, kerFun H (φ_pts j) (blockSlice v j) =
      ∑ j : Fin n, kerFun H (φ_pts j) (blockSlice v' j) :=
    (hmain v hv).trans (hmain v' hv').symm
  refine ⟨?_, heq⟩
  have hslice_sub : ∀ j : Fin n, blockSlice (v - v') j = blockSlice v j - blockSlice v' j :=
    fun j ↦ by ext r; simp
  have hzero_synth : ∑ j : Fin n, kerFun H (φ_pts j) (blockSlice (v - v') j) = 0 := by
    simp_rw [hslice_sub, map_sub, Finset.sum_sub_distrib, heq, sub_self]
  ext ⟨i, r⟩
  rw [← sum_kerFun_blockSlice_ofLp φ_pts (v - v') i r, hzero_synth]
  simp

end StateBlockGramReduction

/-! ### 3. Separable Scalar-Times-Identity Specialization -/

section ScalarStateGramDefs

/-- Scalar state Gram matrix `G̃₁ : Matrix (Fin n) (Fin n) ℝ` with `(i, j)` entry
`k (φ_pts i) (φ_pts j)`. -/
def scalarStateGram {X : Type*} (k : X → X → ℝ) {n : ℕ} (φ_pts : Fin n → X) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ k (φ_pts i) (φ_pts j)

/-- Unfolding formula for `RKHS.scalarStateGram`. -/
theorem scalarStateGram_def {X : Type*} (k : X → X → ℝ) {n : ℕ} (φ_pts : Fin n → X) :
    scalarStateGram k φ_pts = Matrix.of fun i j ↦ k (φ_pts i) (φ_pts j) := by rfl

@[simp, grind =]
theorem scalarStateGram_apply {X : Type*} (k : X → X → ℝ) {n : ℕ} (φ_pts : Fin n → X)
    (i j : Fin n) :
    scalarStateGram k φ_pts i j = k (φ_pts i) (φ_pts j) := by rfl

/-- For any positive-semidefinite scalar kernel `k`, `scalarStateGram k φ_pts` is positive
semidefinite. -/
theorem posSemidef_scalarStateGram_of_posSemidef {X : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) {n : ℕ} (φ_pts : Fin n → X) :
    (scalarStateGram k φ_pts).PosSemidef :=
  hk.submatrix φ_pts

/-- For a strictly positive-definite scalar kernel `k` and pairwise distinct state nodes
`Function.Injective φ_pts`, `scalarStateGram k φ_pts` is positive definite. -/
theorem posDef_scalarStateGram {X : Type*} {k : X → X → ℝ}
    (hk_spd : Matrix.IsStrictlyPosDef k) {n : ℕ} {φ_pts : Fin n → X}
    (hφ_inj : Function.Injective φ_pts) :
    (scalarStateGram k φ_pts).PosDef :=
  hk_spd.posDef_submatrix hφ_inj

/-- Closed-form `d × n` dynamics recovery coefficient matrix
`B̃ (G̃₁ + lam • 1)⁻¹ = derivTargetMatrix dφ_pts * (scalarStateGram k φ_pts + lam • 1)⁻¹`. -/
def dynamicsCoeffMatrix {X : Type*} {d n : ℕ} (k : X → X → ℝ) (φ_pts : Fin n → X)
    (dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  derivTargetMatrix dφ_pts * (scalarStateGram k φ_pts + lam • 1)⁻¹

/-- Unfolding formula for `RKHS.dynamicsCoeffMatrix`. -/
theorem dynamicsCoeffMatrix_def {X : Type*} {d n : ℕ} (k : X → X → ℝ) (φ_pts : Fin n → X)
    (dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    dynamicsCoeffMatrix k φ_pts dφ_pts lam =
      derivTargetMatrix dφ_pts * (scalarStateGram k φ_pts + lam • 1)⁻¹ := by rfl

private lemma posDef_add_smul_one {n : ℕ} {G₁ : Matrix (Fin n) (Fin n) ℝ}
    (hG₁ : G₁.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (G₁ + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add hG₁ (Matrix.PosDef.one.smul hlam)

private lemma isSymm_inv_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    A⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hA.eq]

/-- Vectorized Kronecker representation of `RKHS.dynamicsCoeffMatrix`: whenever
`scalarStateGram k φ_pts` is symmetric,
`vecCols (dynamicsCoeffMatrix k φ_pts dφ_pts lam) =
  ((scalarStateGram k φ_pts + lam • 1)⁻¹ ⊗ₖ 1) *ᵥ derivTargetVec dφ_pts`. -/
theorem vecCols_dynamicsCoeffMatrix_eq_kronecker_mulVec {X : Type*} {d n : ℕ}
    {k : X → X → ℝ} {φ_pts : Fin n → X} (hSymm : (scalarStateGram k φ_pts).IsSymm)
    (dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    Matrix.vecCols (dynamicsCoeffMatrix k φ_pts dφ_pts lam) =
      ((scalarStateGram k φ_pts + lam • 1)⁻¹ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
        derivTargetVec dφ_pts := by
  have hA : (scalarStateGram k φ_pts + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.IsSymm :=
    isSymm_inv_of_isSymm (hSymm.add (Matrix.isSymm_one.smul lam))
  rw [← vecCols_derivTargetMatrix dφ_pts, Matrix.kronecker_one_mulVec_vecCols hA,
    dynamicsCoeffMatrix_def]

private lemma finiteDimRegLoss_eq_add_of_normal_eq {m : Type*} [Fintype m]
    {G : Matrix m m ℝ} (hSymm : G.IsSymm) {b : m → ℝ} {lam : ℝ} {v₀ : m → ℝ}
    (hnorm : G *ᵥ v₀ + lam • v₀ = b) (v : m → ℝ) :
    finiteDimRegLoss G b lam v =
      finiteDimRegLoss G b lam v₀ + ‖WithLp.toLp 2 (G *ᵥ (v - v₀))‖ ^ 2 +
        lam * ((v - v₀) ⬝ᵥ (G *ᵥ (v - v₀))) := by
  set w : m → ℝ := v - v₀
  have hv : v = v₀ + w := (add_sub_cancel v₀ v).symm
  have hres₀ : G *ᵥ v₀ - b = -(lam • v₀) := by
    ext i
    have hi := congrFun hnorm i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply] at hi ⊢
    linarith
  have hres : G *ᵥ v - b = (G *ᵥ v₀ - b) + G *ᵥ w := by rw [hv, Matrix.mulVec_add]; abel
  have hsym_dot : w ⬝ᵥ (G *ᵥ v₀) = v₀ ⬝ᵥ (G *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq, dotProduct_comm]
  have hnorm_sq : ∀ x : m → ℝ, ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := fun x ↦ by
    rw [PiLp.norm_sq_eq_of_L2, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]
  have hcross : (G *ᵥ v₀ - b) ⬝ᵥ (G *ᵥ w) = -(lam * (v₀ ⬝ᵥ (G *ᵥ w))) := by
    rw [hres₀, neg_dotProduct, smul_dotProduct, smul_eq_mul]
  have hquad : (v₀ + w) ⬝ᵥ (G *ᵥ v₀ + G *ᵥ w) =
      v₀ ⬝ᵥ (G *ᵥ v₀) + 2 * (v₀ ⬝ᵥ (G *ᵥ w)) + w ⬝ᵥ (G *ᵥ w) := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hsym_dot]; ring
  rw [finiteDimRegLoss_def, finiteDimRegLoss_def, hnorm_sq, hnorm_sq, hnorm_sq, hres, hv,
    Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm (G *ᵥ w) (G *ᵥ v₀ - b), hcross, hquad]
  ring

end ScalarStateGramDefs

section SeparablePolymorphic

variable {X : Type*} {d n : ℕ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin d))]

/-- When `H` has separable kernel `K(x, y) = k(x, y) • id`, `stateBlockGram H φ_pts` factors as the
Kronecker product `scalarStateGram k φ_pts ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)`. -/
theorem stateBlockGram_eq_kronecker_one {k : X → X → ℝ} (hk : IsScalarIdKernel H k)
    (φ_pts : Fin n → X) :
    stateBlockGram H φ_pts = scalarStateGram k φ_pts ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  rw [stateBlockGram_apply, (isScalarIdKernel_iff H k).mp hk (φ_pts i) (φ_pts j)]
  simp [Matrix.kroneckerMap_apply, PiLp.single_apply, Matrix.one_apply]

/-- For a separable `ℝ^d`-valued RKHS with `0 < d`, `scalarStateGram k φ_pts` is positive
semidefinite. -/
theorem posSemidef_scalarStateGram_of_isScalarIdKernel {k : X → X → ℝ}
    (hk : IsScalarIdKernel H k) (hd : 0 < d) (φ_pts : Fin n → X) :
    (scalarStateGram k φ_pts).PosSemidef := by
  rw [← posSemidef_kronecker_one_iff hd, ← stateBlockGram_eq_kronecker_one hk]
  exact posSemidef_stateBlockGram H φ_pts

/-- For a separable `ℝ^d`-valued RKHS with `0 < d`, a strictly positive-definite scalar kernel `k`,
and pairwise distinct state nodes `Function.Injective φ_pts`, `stateBlockGram H φ_pts` is positive
definite. -/
theorem posDef_stateBlockGram {k : X → X → ℝ} (hk : IsScalarIdKernel H k)
    (hk_spd : Matrix.IsStrictlyPosDef k) {φ_pts : Fin n → X} (hφ_inj : Function.Injective φ_pts)
    (hd : 0 < d) :
    (stateBlockGram H φ_pts).PosDef := by
  rw [stateBlockGram_eq_kronecker_one hk, posDef_kronecker_one_iff hd]
  exact posDef_scalarStateGram hk_spd hφ_inj

private lemma stateBlockGram_normal_eq_vecCols {k : X → X → ℝ} (hk : IsScalarIdKernel H k)
    {φ_pts : Fin n → X} (hG₁ : (scalarStateGram k φ_pts).PosSemidef)
    (dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    stateBlockGram H φ_pts *ᵥ Matrix.vecCols (dynamicsCoeffMatrix k φ_pts dφ_pts lam) +
        lam • Matrix.vecCols (dynamicsCoeffMatrix k φ_pts dφ_pts lam) =
      derivTargetVec dφ_pts := by
  set G₁ := scalarStateGram k φ_pts
  set A := G₁ + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hInv : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp (posDef_add_smul_one hG₁ hlam).isUnit)
  rw [stateBlockGram_eq_kronecker_one hk,
    Matrix.kronecker_one_mulVec_vecCols hG₁.isHermitian.isSymm, dynamicsCoeffMatrix_def,
    ← vecCols_derivTargetMatrix dφ_pts, ← Matrix.vecColsLinearEquiv_apply,
    ← Matrix.vecColsLinearEquiv_apply, ← Matrix.vecColsLinearEquiv_apply, ← map_smul, ← map_add]
  congr 1
  calc
    derivTargetMatrix dφ_pts * A⁻¹ * G₁ + lam • (derivTargetMatrix dφ_pts * A⁻¹)
      = derivTargetMatrix dφ_pts * A⁻¹ * (G₁ + lam • 1) := by
          rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    _ = derivTargetMatrix dφ_pts * (A⁻¹ * A) := Matrix.mul_assoc _ _ _
    _ = derivTargetMatrix dφ_pts := by rw [hInv, Matrix.mul_one]

/-- When `IsScalarIdKernel H k`, `(scalarStateGram k φ_pts).PosSemidef`, and `0 < lam`, the
vectorized closed-form coefficient vector `vecCols (dynamicsCoeffMatrix k φ_pts dφ_pts lam)`
minimizes `finiteDimRegLoss (stateBlockGram H φ_pts) (derivTargetVec dφ_pts) lam` on `Set.univ`. -/
theorem isMinOn_finiteDimRegLoss_vecCols_dynamicsCoeffMatrix {k : X → X → ℝ}
    (hk : IsScalarIdKernel H k) {φ_pts : Fin n → X} (hG₁ : (scalarStateGram k φ_pts).PosSemidef)
    (dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    IsMinOn (finiteDimRegLoss (stateBlockGram H φ_pts) (derivTargetVec dφ_pts) lam) Set.univ
      (Matrix.vecCols (dynamicsCoeffMatrix k φ_pts dφ_pts lam)) := by
  set G := stateBlockGram H φ_pts
  set v₀ := Matrix.vecCols (dynamicsCoeffMatrix k φ_pts dφ_pts lam)
  have hG_psd : G.PosSemidef := posSemidef_stateBlockGram H φ_pts
  have hnorm := stateBlockGram_normal_eq_vecCols hk hG₁ dφ_pts hlam
  rw [isMinOn_univ_iff]
  intro v
  rw [finiteDimRegLoss_eq_add_of_normal_eq hG_psd.isHermitian.isSymm hnorm v]
  have h1 : 0 ≤ ‖WithLp.toLp 2 (G *ᵥ (v - v₀))‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ lam * ((v - v₀) ⬝ᵥ (G *ᵥ (v - v₀))) :=
    mul_nonneg hlam.le (by simpa using hG_psd.dotProduct_mulVec_nonneg (v - v₀))
  linarith

/-- Uniqueness characterization of the finite-dimensional minimizer: when `IsScalarIdKernel H k`,
`Matrix.IsStrictlyPosDef k`, `Function.Injective φ_pts`, `0 < d`, and `0 < lam`, a vector `v`
minimizes `finiteDimRegLoss (stateBlockGram H φ_pts) (derivTargetVec dφ_pts) lam` on `Set.univ`
if and only if `v = Matrix.vecCols (dynamicsCoeffMatrix k φ_pts dφ_pts lam)`. -/
theorem isMinOn_finiteDimRegLoss_stateBlockGram_iff {k : X → X → ℝ}
    (hk : IsScalarIdKernel H k) (hk_spd : Matrix.IsStrictlyPosDef k)
    {φ_pts : Fin n → X} (hφ_inj : Function.Injective φ_pts) (hd : 0 < d)
    (dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    (v : Fin n × Fin d → ℝ) :
    IsMinOn (finiteDimRegLoss (stateBlockGram H φ_pts) (derivTargetVec dφ_pts) lam) Set.univ v ↔
      v = Matrix.vecCols (dynamicsCoeffMatrix k φ_pts dφ_pts lam) := by
  set G := stateBlockGram H φ_pts
  set v₀ := Matrix.vecCols (dynamicsCoeffMatrix k φ_pts dφ_pts lam)
  have hG₁ : (scalarStateGram k φ_pts).PosSemidef :=
    (posDef_scalarStateGram hk_spd hφ_inj).posSemidef
  have hG_pd : G.PosDef := posDef_stateBlockGram hk hk_spd hφ_inj hd
  have hnorm := stateBlockGram_normal_eq_vecCols hk hG₁ dφ_pts hlam
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸
    isMinOn_finiteDimRegLoss_vecCols_dynamicsCoeffMatrix hk hG₁ dφ_pts hlam⟩
  by_contra hne
  have hpos : 0 < (v - v₀) ⬝ᵥ (G *ᵥ (v - v₀)) := by
    simpa using hG_pd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  have hsq : 0 ≤ ‖WithLp.toLp 2 (G *ᵥ (v - v₀))‖ ^ 2 := sq_nonneg _
  have hle : finiteDimRegLoss G (derivTargetVec dφ_pts) lam v ≤
      finiteDimRegLoss G (derivTargetVec dφ_pts) lam v₀ := hv (Set.mem_univ v₀)
  rw [finiteDimRegLoss_eq_add_of_normal_eq hG_pd.isHermitian.isSymm hnorm v] at hle
  nlinarith [mul_pos hlam hpos]

/-- In the strictly positive-definite injective regime (`Matrix.IsStrictlyPosDef k`,
`Function.Injective φ_pts`, `0 < d`, `0 < lam`),
`finiteDimRegLoss (stateBlockGram H φ_pts) (derivTargetVec dφ_pts) lam` admits a **unique** global
minimizer on `Set.univ`, namely `vecCols (dynamicsCoeffMatrix k φ_pts dφ_pts lam)`. -/
theorem existsUnique_isMinOn_finiteDimRegLoss_stateBlockGram {k : X → X → ℝ}
    (hk : IsScalarIdKernel H k) (hk_spd : Matrix.IsStrictlyPosDef k)
    {φ_pts : Fin n → X} (hφ_inj : Function.Injective φ_pts) (hd : 0 < d)
    (dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    ∃! v : Fin n × Fin d → ℝ,
      IsMinOn (finiteDimRegLoss (stateBlockGram H φ_pts) (derivTargetVec dφ_pts) lam) Set.univ v :=
  ⟨Matrix.vecCols (dynamicsCoeffMatrix k φ_pts dφ_pts lam),
    (isMinOn_finiteDimRegLoss_stateBlockGram_iff hk hk_spd hφ_inj hd dφ_pts hlam _).mpr rfl,
    fun v hv ↦
      (isMinOn_finiteDimRegLoss_stateBlockGram_iff hk hk_spd hφ_inj hd dφ_pts hlam v).mp hv⟩

end SeparablePolymorphic

section SeparableStateSpace

variable {d n : ℕ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))]

/-- Closed-form kernel synthesis of `RKHS.dynamicsRegMinimizer` under `IsScalarIdKernel H k` and
`(scalarStateGram k φ_pts).PosSemidef` for `0 < lam`. -/
theorem dynamicsRegMinimizer_eq_sum_kerFun_of_posSemidef
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hk : IsScalarIdKernel H k)
    {φ_pts : Fin n → EuclideanSpace ℝ (Fin d)} (hG₁ : (scalarStateGram k φ_pts).PosSemidef)
    (dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    dynamicsRegMinimizer H φ_pts dφ_pts hlam =
      ∑ i : Fin n, kerFun H (φ_pts i)
        (blockSlice (Matrix.vecCols (dynamicsCoeffMatrix k φ_pts dφ_pts lam)) i) :=
  ((existsUnique_dynamicsRegObjective_and_eq_of_finiteDimRegLoss H φ_pts dφ_pts hlam).2.2 _
    (isMinOn_finiteDimRegLoss_vecCols_dynamicsCoeffMatrix hk hG₁ dφ_pts hlam)).symm

/-- **Separable closed-form solution for dynamics recovery**: for `IsScalarIdKernel H k`, `0 < d`,
and `0 < lam`, `v_fv = Matrix.vecCols (dynamicsCoeffMatrix k φ_pts dφ_pts lam)` satisfies the
Kronecker formula `((scalarStateGram k φ_pts + lam • 1)⁻¹ ⊗ₖ 1) *ᵥ derivTargetVec dφ_pts`,
globally minimizes `finiteDimRegLoss (stateBlockGram H φ_pts) (derivTargetVec dφ_pts) lam`, and
synthesizes `dynamicsRegMinimizer H φ_pts dφ_pts hlam`. -/
theorem dynamicsRegMinimizer_eq_sum_kerFun_of_isScalarIdKernel
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : IsScalarIdKernel H k) (hd : 0 < d)
    (φ_pts dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    let v_fv := Matrix.vecCols (dynamicsCoeffMatrix k φ_pts dφ_pts lam)
    v_fv =
        ((scalarStateGram k φ_pts + lam • 1)⁻¹ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
          derivTargetVec dφ_pts ∧
      IsMinOn (finiteDimRegLoss (stateBlockGram H φ_pts) (derivTargetVec dφ_pts) lam)
        Set.univ v_fv ∧
      dynamicsRegMinimizer H φ_pts dφ_pts hlam =
        ∑ i : Fin n, kerFun H (φ_pts i) (blockSlice v_fv i) := by
  have hG₁ := posSemidef_scalarStateGram_of_isScalarIdKernel hk hd φ_pts
  exact ⟨vecCols_dynamicsCoeffMatrix_eq_kronecker_mulVec hG₁.isHermitian.isSymm dφ_pts lam,
    isMinOn_finiteDimRegLoss_vecCols_dynamicsCoeffMatrix hk hG₁ dφ_pts hlam,
    dynamicsRegMinimizer_eq_sum_kerFun_of_posSemidef hk hG₁ dφ_pts hlam⟩

/-- Pointwise evaluation formula for `RKHS.dynamicsRegMinimizer` when `IsScalarIdKernel H k`,
`0 < d`, and `0 < lam`:
`fStar x = ∑ i : Fin n, k x (φ_pts i) • blockSlice (vecCols (dynamicsCoeffMatrix ...)) i`. -/
theorem dynamicsRegMinimizer_apply_of_isScalarIdKernel
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : IsScalarIdKernel H k) (hd : 0 < d)
    (φ_pts dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) :
    dynamicsRegMinimizer H φ_pts dφ_pts hlam x =
      ∑ i : Fin n, k x (φ_pts i) •
        blockSlice (Matrix.vecCols (dynamicsCoeffMatrix k φ_pts dφ_pts lam)) i := by
  have hrep := (dynamicsRegMinimizer_eq_sum_kerFun_of_isScalarIdKernel hk hd φ_pts dφ_pts hlam).2.2
  rw [hrep, ← eval_apply (H := H) x, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_apply, kerFun_apply, (isScalarIdKernel_iff H k).mp hk x (φ_pts i),
    smul_apply, ContinuousLinearMap.id_apply]

/-- Symmetric pointwise evaluation formula for `RKHS.dynamicsRegMinimizer` when
`IsScalarIdKernel H k`, `0 < d`, and `0 < lam`:
`fStar x = ∑ i : Fin n, k (φ_pts i) x • blockSlice (vecCols (dynamicsCoeffMatrix ...)) i`. -/
theorem dynamicsRegMinimizer_apply_symm_of_isScalarIdKernel
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : IsScalarIdKernel H k) (hd : 0 < d)
    (φ_pts dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) :
    dynamicsRegMinimizer H φ_pts dφ_pts hlam x =
      ∑ i : Fin n, k (φ_pts i) x •
        blockSlice (Matrix.vecCols (dynamicsCoeffMatrix k φ_pts dφ_pts lam)) i := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h0 ↦ by
      have := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp ⟨0, hd⟩) h0
      simp at this⟩
  rw [dynamicsRegMinimizer_apply_of_isScalarIdKernel hk hd φ_pts dφ_pts hlam x]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hk.symm x (φ_pts i)]

end SeparableStateSpace

/-! ### 4. Gaussian Recovered Dynamics: Global Lipschitz Continuity & ODE Existence / Uniqueness -/

section GaussianDynamics

/-- Autonomous vector field `x ↦ ∑ i : Fin n, rbfGaussianKernel l x (φ_pts i) • v i` recovered on
`EuclideanSpace ℝ (Fin d)` using the Gaussian RBF kernel with lengthscale `l`. -/
def gaussianRecoveredField {d n : ℕ} (l : ℝ)
    (φ_pts v : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin n, rbfGaussianKernel l x (φ_pts i) • v i

/-- Unfolding formula for `RKHS.gaussianRecoveredField`. -/
theorem gaussianRecoveredField_def {d n : ℕ} (l : ℝ)
    (φ_pts v : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianRecoveredField l φ_pts v x = ∑ i : Fin n, rbfGaussianKernel l x (φ_pts i) • v i := by
  rfl

@[simp, grind =]
theorem gaussianRecoveredField_apply {d n : ℕ} (l : ℝ)
    (φ_pts v : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianRecoveredField l φ_pts v x = ∑ i : Fin n, rbfGaussianKernel l x (φ_pts i) • v i := by
  rfl

/-- When `H` has the separable Gaussian kernel `rbfGaussianKernel l`, `0 < d`, and `0 < lam`, the
minimizer `RKHS.dynamicsRegMinimizer` evaluates pointwise as `RKHS.gaussianRecoveredField`. -/
theorem dynamicsRegMinimizer_eq_gaussianRecoveredField {d n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))]
    {l : ℝ} (hk : IsScalarIdKernel H (rbfGaussianKernel l)) (hd : 0 < d)
    (φ_pts dφ_pts : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) :
    dynamicsRegMinimizer H φ_pts dφ_pts hlam x =
      gaussianRecoveredField l φ_pts
        (fun i ↦ blockSlice
          (Matrix.vecCols (dynamicsCoeffMatrix (rbfGaussianKernel l) φ_pts dφ_pts lam)) i) x := by
  rw [dynamicsRegMinimizer_apply_of_isScalarIdKernel hk hd φ_pts dφ_pts hlam x,
    gaussianRecoveredField_def]

/-- Concrete instantiation of `RKHS.ScalarDirectSum` realizing `IsScalarIdKernel` for
`RKHS.rbfGaussianKernel l` (`0 < l`) on `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_scalarDirectSum_rbfGaussianKernel (d : ℕ) {l : ℝ} (hl : 0 < l) :
    ∃ (Hk : Type) (_ : NormedAddCommGroup Hk) (_ : InnerProductSpace ℝ Hk) (_ : CompleteSpace Hk)
      (_ : RKHS ℝ Hk (EuclideanSpace ℝ (Fin d)) ℝ),
      IsScalarIdKernel (ScalarDirectSum d Hk)
        (rbfGaussianKernel (E := EuclideanSpace ℝ (Fin d)) l) := by
  have hk := (isStrictlyPosDef_rbfGaussianKernel (E := EuclideanSpace ℝ (Fin d)) hl).posSemidef
  let K_op := TauCeti.positiveDefiniteKernelOperator
    (rbfGaussianKernel (E := EuclideanSpace ℝ (Fin d)) l)
  let : Fact K_op.PosSemidef := ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hk⟩
  refine ⟨OfKernel K_op, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  exact (isScalarIdKernel_iff _ _).mpr fun x y ↦ by
    rw [kernel_scalarDirectSum, OfKernel.kernel_ofKernel]; simp [K_op]

private lemma rbfGaussianKernel_nonneg {E : Type*} [SeminormedAddCommGroup E] (l : ℝ) (x y : E) :
    0 ≤ rbfGaussianKernel l x y := by
  rw [rbfGaussianKernel_def]; exact (Real.exp_pos _).le

private lemma rbfGaussianKernel_le_one {E : Type*} [SeminormedAddCommGroup E] (l : ℝ) (x y : E) :
    rbfGaussianKernel l x y ≤ 1 := by
  rw [rbfGaussianKernel_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Uniform global norm bound on `RKHS.gaussianRecoveredField`: for all `x`,
`‖gaussianRecoveredField l φ_pts v x‖ ≤ ∑ i : Fin n, ‖v i‖`. -/
theorem norm_gaussianRecoveredField_le {d n : ℕ} (l : ℝ)
    (φ_pts v : Fin n → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gaussianRecoveredField l φ_pts v x‖ ≤ ∑ i : Fin n, ‖v i‖ := by
  calc
    ‖gaussianRecoveredField l φ_pts v x‖
      = ‖∑ i : Fin n, rbfGaussianKernel l x (φ_pts i) • v i‖ := by rw [gaussianRecoveredField_def]
    _ ≤ ∑ i : Fin n, ‖rbfGaussianKernel l x (φ_pts i) • v i‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, rbfGaussianKernel l x (φ_pts i) * ‖v i‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (rbfGaussianKernel_nonneg l x (φ_pts i))]
    _ ≤ ∑ i : Fin n, 1 * ‖v i‖ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (rbfGaussianKernel_le_one l x (φ_pts i)) (norm_nonneg _)
    _ = ∑ i : Fin n, ‖v i‖ := by simp

private lemma lipschitzWith_exp_neg_sq_div {l : ℝ} (hl : 0 < l) :
    LipschitzWith (Real.toNNReal l⁻¹) (fun r : ℝ ↦ Real.exp (-r ^ 2 / (2 * l ^ 2))) := by
  let g : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2 / (2 * l ^ 2))
  have hg_deriv : ∀ r : ℝ, HasDerivAt g ((-r / l ^ 2) * Real.exp (-r ^ 2 / (2 * l ^ 2))) r := by
    intro r
    have hinner : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (2 * l ^ 2)) (-r / l ^ 2) r := by
      refine (((hasDerivAt_pow 2 r).neg).div_const (2 * l ^ 2)).congr_deriv ?_
      field_simp [hl.ne']; ring
    exact (Real.hasDerivAt_exp _).comp r hinner |>.congr_deriv (mul_comm _ _)
  refine lipschitzWith_of_nnNorm_deriv_le (fun r ↦ (hg_deriv r).differentiableAt) fun r ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal l⁻¹ (inv_nonneg.mpr hl.le),
    Real.norm_eq_abs, (hg_deriv r).deriv]
  let t : ℝ := |r| / l
  have ht_le_exp : t ≤ Real.exp (t ^ 2 / 2) :=
    (by nlinarith [sq_nonneg (t - 1)] : t ≤ t ^ 2 / 2 + 1).trans (Real.add_one_le_exp (t ^ 2 / 2))
  have hprod_le_one : t * Real.exp (-(t ^ 2 / 2)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr ht_le_exp
  have hexp_eq : -r ^ 2 / (2 * l ^ 2) = -(t ^ 2 / 2) := by
    dsimp [t]; rw [div_pow, sq_abs]; field_simp [hl.ne']
  have habs : |(-r / l ^ 2) * Real.exp (-r ^ 2 / (2 * l ^ 2))| =
      l⁻¹ * (t * Real.exp (-(t ^ 2 / 2))) := by
    rw [abs_mul, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hl), abs_of_pos (Real.exp_pos _),
      hexp_eq]
    dsimp [t]; field_simp [hl.ne']
  rw [habs]
  exact (mul_le_mul_of_nonneg_left hprod_le_one (inv_nonneg.mpr hl.le)).trans_eq (mul_one _)

/-- Global Lipschitz continuity of `x ↦ rbfGaussianKernel l x c` with Lipschitz constant `l⁻¹`
for `0 < l`. -/
theorem lipschitzWith_rbfGaussianKernel_left {E : Type*} [SeminormedAddCommGroup E]
    {l : ℝ} (hl : 0 < l) (c : E) :
    LipschitzWith (Real.toNNReal l⁻¹) (fun x : E ↦ rbfGaussianKernel l x c) := by
  have hnorm_lip : LipschitzWith 1 (fun x : E ↦ ‖x - c‖) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    exact (abs_norm_sub_norm_le (x - c) (y - c)).trans_eq (by rw [sub_sub_sub_cancel_right])
  simpa only [mul_one, Function.comp_def, ← rbfGaussianKernel_def] using
    (lipschitzWith_exp_neg_sq_div hl).comp hnorm_lip

/-- Global Lipschitz continuity of `y ↦ rbfGaussianKernel l c y` with Lipschitz constant `l⁻¹`
for `0 < l`. -/
theorem lipschitzWith_rbfGaussianKernel_right {E : Type*} [SeminormedAddCommGroup E]
    {l : ℝ} (hl : 0 < l) (c : E) :
    LipschitzWith (Real.toNNReal l⁻¹) (fun y : E ↦ rbfGaussianKernel l c y) := by
  have hsym : (fun y : E ↦ rbfGaussianKernel l c y) = fun y : E ↦ rbfGaussianKernel l y c := by
    ext y; simp [norm_sub_rev]
  rw [hsym]
  exact lipschitzWith_rbfGaussianKernel_left hl c

/-- Global Lipschitz continuity of `RKHS.gaussianRecoveredField l φ_pts v` on
`EuclideanSpace ℝ (Fin d)` for `0 < l`, with explicit Lipschitz constant `l⁻¹ * ∑ i, ‖v i‖`. -/
theorem lipschitzWith_gaussianRecoveredField {d n : ℕ} {l : ℝ} (hl : 0 < l)
    (φ_pts v : Fin n → EuclideanSpace ℝ (Fin d)) :
    LipschitzWith (Real.toNNReal l⁻¹ * ∑ i : Fin n, ‖v i‖₊)
      (gaussianRecoveredField l φ_pts v) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, gaussianRecoveredField_def, gaussianRecoveredField_def,
    ← Finset.sum_sub_distrib]
  calc
    ‖∑ i : Fin n, (rbfGaussianKernel l x (φ_pts i) • v i -
        rbfGaussianKernel l y (φ_pts i) • v i)‖
      ≤ ∑ i : Fin n, ‖rbfGaussianKernel l x (φ_pts i) • v i -
          rbfGaussianKernel l y (φ_pts i) • v i‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, |rbfGaussianKernel l x (φ_pts i) - rbfGaussianKernel l y (φ_pts i)| *
          ‖v i‖ := Finset.sum_congr rfl fun i _ ↦ by rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin n, (l⁻¹ * ‖x - y‖) * ‖v i‖ := Finset.sum_le_sum fun i _ ↦ by
          have hlip := (lipschitzWith_rbfGaussianKernel_left hl (φ_pts i)).dist_le_mul x y
          rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal l⁻¹ (inv_nonneg.mpr hl.le)] at hlip
          exact mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
    _ = ↑(Real.toNNReal l⁻¹ * ∑ i : Fin n, ‖v i‖₊) * ‖x - y‖ := by
          rw [NNReal.coe_mul, Real.coe_toNNReal l⁻¹ (inv_nonneg.mpr hl.le), NNReal.coe_sum]
          simp_rw [coe_nnNorm]
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma existsUnique_global_ode_of_bounded_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {M K : ℝ≥0} (hBound : ∀ x : E, ‖F x‖ ≤ M) (hLip : LipschitzWith K F)
    (t₀ : ℝ) (x₀ : E) :
    ∃! α : ℝ → E, α t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt α (F (α t)) t := by
  let R : ℕ → ℝ≥0 := fun N ↦ (N : ℝ≥0) + 1
  let tmin : ℕ → ℝ := fun N ↦ t₀ - (R N : ℝ)
  let tmax : ℕ → ℝ := fun N ↦ t₀ + (R N : ℝ)
  have hR_pos : ∀ N : ℕ, (0 : ℝ) < (R N : ℝ) := fun N ↦ by dsimp [R]; push_cast; linarith
  have ht₀_Icc : ∀ N : ℕ, t₀ ∈ Set.Icc (tmin N) (tmax N) := fun N ↦ by
    dsimp [tmin, tmax]; exact ⟨by linarith [hR_pos N], by linarith [hR_pos N]⟩
  have ht₀_Ioo : ∀ N : ℕ, t₀ ∈ Set.Ioo (tmin N) (tmax N) := fun N ↦ by
    dsimp [tmin, tmax]; exact ⟨by linarith [hR_pos N], by linarith [hR_pos N]⟩
  have hloc : ∀ N : ℕ, ∃ αN : ℝ → E, αN t₀ = x₀ ∧
      ∀ t ∈ Set.Icc (tmin N) (tmax N),
        HasDerivWithinAt αN (F (αN t)) (Set.Icc (tmin N) (tmax N)) t := fun N ↦
    (IsPicardLindelof.mk (f := fun _ : ℝ ↦ F) (t₀ := ⟨t₀, ht₀_Icc N⟩) (x₀ := x₀)
      (a := M * R N) (r := 0) (L := M) (K := K)
      (fun _ _ ↦ hLip.lipschitzOnWith) (fun _ _ ↦ continuousOn_const) (fun _ _ x _ ↦ hBound x)
      (by dsimp [tmin, tmax]
          rw [show t₀ + (R N : ℝ) - t₀ = (R N : ℝ) by ring,
            show t₀ - (t₀ - (R N : ℝ)) = (R N : ℝ) by ring, max_self]
          linarith)).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose α_seq hα_seq using hloc
  have hα_Ioo : ∀ (N : ℕ) {t : ℝ}, t ∈ Set.Ioo (tmin N) (tmax N) →
      HasDerivAt (α_seq N) (F (α_seq N t)) t := fun N {t} ht ↦
    ((hα_seq N).2 t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hcompat_le : ∀ {N M' : ℕ}, N ≤ M' →
      Set.EqOn (α_seq N) (α_seq M') (Set.Ioo (tmin N) (tmax N)) := by
    intro N M' hNM
    have hR_le : (R N : ℝ) ≤ (R M' : ℝ) := by
      dsimp [R]; push_cast; exact add_le_add_left (Nat.cast_le.mpr hNM) 1
    have hsub_Ioo : Set.Ioo (tmin N) (tmax N) ⊆ Set.Ioo (tmin M') (tmax M') := fun s hs ↦
      ⟨by dsimp [tmin] at hs ⊢; linarith [hs.1], by dsimp [tmax] at hs ⊢; linarith [hs.2]⟩
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ ↦ F) (s := fun _ ↦ Set.univ) (K := K)
      (fun _ _ ↦ hLip.lipschitzOnWith) (ht₀_Ioo N)
      (fun s hs ↦ ⟨hα_Ioo N hs, trivial⟩) (fun s hs ↦ ⟨hα_Ioo M' (hsub_Ioo hs), trivial⟩)
      ((hα_seq N).1.trans (hα_seq M').1.symm)
  have hcompat : ∀ (N M' : ℕ) {s : ℝ},
      s ∈ Set.Ioo (tmin N) (tmax N) → s ∈ Set.Ioo (tmin M') (tmax M') →
      α_seq N s = α_seq M' s := fun N M' {_} hsN hsM ↦ by
    rcases le_total N M' with hNM | hMN
    · exact hcompat_le hNM hsN
    · exact (hcompat_le hMN hsM).symm
  have hmem_ceil : ∀ s : ℝ, s ∈ Set.Ioo (tmin ⌈|s - t₀|⌉₊) (tmax ⌈|s - t₀|⌉₊) := fun s ↦ by
    have hceil : |s - t₀| < (R ⌈|s - t₀|⌉₊ : ℝ) := by
      dsimp [R]; push_cast; linarith [Nat.le_ceil |s - t₀|]
    have habs := abs_lt.mp hceil
    exact ⟨by dsimp [tmin]; linarith [habs.1], by dsimp [tmax]; linarith [habs.2]⟩
  let α : ℝ → E := fun t ↦ α_seq ⌈|t - t₀|⌉₊ t
  have hα_sol : α t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt α (F (α t)) t := by
    refine ⟨(hα_seq ⌈|t₀ - t₀|⌉₊).1, fun t ↦ ?_⟩
    let N₀ : ℕ := ⌈|t - t₀|⌉₊
    have ht_mem : t ∈ Set.Ioo (tmin N₀) (tmax N₀) := hmem_ceil t
    have hev : α =ᶠ[𝓝 t] α_seq N₀ := by
      filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs
      exact hcompat ⌈|s - t₀|⌉₊ N₀ (hmem_ceil s) hs
    exact (hα_Ioo N₀ ht_mem).congr_of_eventuallyEq hev
  refine ⟨α, hα_sol, fun β hβ ↦ ?_⟩
  exact ODE_solution_unique_univ (v := fun _ ↦ F) (s := fun _ ↦ Set.univ) (K := K) (t₀ := t₀)
    (fun _ ↦ hLip.lipschitzOnWith) (fun t ↦ ⟨hβ.2 t, trivial⟩) (fun t ↦ ⟨hα_sol.2 t, trivial⟩)
    (hβ.1.trans hα_sol.1.symm)

/-- **Global ODE existence and uniqueness for Gaussian recovered dynamics**: for `0 < l`, any state
centers `φ_pts : Fin n → EuclideanSpace ℝ (Fin d)`, coefficient vectors
`v : Fin n → EuclideanSpace ℝ (Fin d)`, initial time `t₀ : ℝ`, and initial state
`x₀ : EuclideanSpace ℝ (Fin d)`, there exists a unique global trajectory
`α : ℝ → EuclideanSpace ℝ (Fin d)` satisfying `α t₀ = x₀` and
`∀ t : ℝ, HasDerivAt α (gaussianRecoveredField l φ_pts v (α t)) t`. -/
theorem existsUnique_isAutonomousTrajectory_gaussianRecoveredField {d n : ℕ} {l : ℝ} (hl : 0 < l)
    (φ_pts v : Fin n → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃! α : ℝ → EuclideanSpace ℝ (Fin d),
      α t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt α (gaussianRecoveredField l φ_pts v (α t)) t := by
  let M : ℝ≥0 := ∑ i : Fin n, ‖v i‖₊
  have hBound : ∀ x : EuclideanSpace ℝ (Fin d), ‖gaussianRecoveredField l φ_pts v x‖ ≤ M :=
    fun x ↦ by
      simpa only [M, NNReal.coe_sum, coe_nnNorm] using norm_gaussianRecoveredField_le l φ_pts v x
  exact existsUnique_global_ode_of_bounded_lipschitz hBound
    (lipschitzWith_gaussianRecoveredField hl φ_pts v) t₀ x₀

/-- Specialization of `RKHS.existsUnique_isAutonomousTrajectory_gaussianRecoveredField` to initial
time `t₀ = 0`. -/
theorem existsUnique_isAutonomousTrajectory_gaussianRecoveredField_zero {d n : ℕ} {l : ℝ}
    (hl : 0 < l) (φ_pts v : Fin n → EuclideanSpace ℝ (Fin d)) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃! α : ℝ → EuclideanSpace ℝ (Fin d),
      α 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt α (gaussianRecoveredField l φ_pts v (α t)) t :=
  existsUnique_isAutonomousTrajectory_gaussianRecoveredField hl φ_pts v 0 x₀

/-- Existence and `Set.EqOn` uniqueness on `[0, T]` for `RKHS.IsAutonomousTrajectory` of
`RKHS.gaussianRecoveredField l φ_pts v` (`0 < l`). -/
theorem exists_isAutonomousTrajectory_and_eqOn_gaussianRecoveredField {d n : ℕ} {l : ℝ}
    (hl : 0 < l) (φ_pts v : Fin n → EuclideanSpace ℝ (Fin d)) (x₀ : EuclideanSpace ℝ (Fin d))
    (T : ℝ) :
    (∃ α : ℝ → EuclideanSpace ℝ (Fin d),
      IsAutonomousTrajectory (gaussianRecoveredField l φ_pts v) x₀ T α) ∧
    ∀ α β : ℝ → EuclideanSpace ℝ (Fin d),
      IsAutonomousTrajectory (gaussianRecoveredField l φ_pts v) x₀ T α →
      IsAutonomousTrajectory (gaussianRecoveredField l φ_pts v) x₀ T β →
      Set.EqOn α β (Set.Icc (0 : ℝ) T) := by
  refine ⟨?_, fun α β hα hβ ↦ ?_⟩
  · obtain ⟨α, ⟨hα₀, hα_deriv⟩, _⟩ :=
      existsUnique_isAutonomousTrajectory_gaussianRecoveredField_zero hl φ_pts v x₀
    exact ⟨α, (isAutonomousTrajectory_iff _ _ _ _).mpr
      ⟨hα₀, fun t _ ↦ (hα_deriv t).hasDerivWithinAt⟩⟩
  · rw [isAutonomousTrajectory_iff] at hα hβ
    have hLip := lipschitzWith_gaussianRecoveredField hl φ_pts v
    exact ODE_solution_unique (v := fun _ ↦ gaussianRecoveredField l φ_pts v)
      (fun _ ↦ hLip)
      (fun t ht ↦ (hα.2 t ht).continuousWithinAt)
      (fun t ht ↦ (hα.2 t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht ↦ (hβ.2 t ht).continuousWithinAt)
      (fun t ht ↦ (hβ.2 t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (hα.1.trans hβ.1.symm)

end GaussianDynamics

end RKHS

end Papers.arxiv_2504_01289
