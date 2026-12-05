module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Opper, Sebastian Reich,
   "Digital Twins: McKean--Pontryagin Control for Partially Observed Physical Twins",
   arXiv:2510.00937 (v3), https://arxiv.org/abs/2510.00937v3.
   Original paper copyright (c) 2026 by the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.Probability.Filtering.EnsembleFilter
public import PaperLib.Probability.Filtering.LinearPredictor
public import Papers.arxiv_2510_00937.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Linear Approximations, Gaspari--Cohn Localization, and Multiplicative Inflation

Formalization of the linear Gaussian/regression approximations of Section 4 and the covariance
localization and multiplicative inflation techniques of Section
5.3 in Opper and Reich, *Digital Twins: McKean--Pontryagin Control for Partially Observed Physical
Twins* (`arXiv:2510.00937v3`):

1. **Gaussian score identity and $L^2$ linear co-state regression**: affine score approximation
   `linearApproxScore` ($-(C^{xx})^{-1}(x - m^x)$), multivariate Gaussian state density
   `gaussianStateDensity` with exact logarithmic gradient and `scoreDrift` identity
   `scoreDrift S (gaussianStateDensity μ S) x = -(1 / 2) • (x - μ)` for `S.PosDef`, empirical
   state-costate cross-covariances `empStateCostateCrossCov` ($C^{xp}$) and
   `empCostateStateCrossCov` ($C^{px} = (C^{xp})^\top$), literal and variational co-state maps
   `linearApproxCostatePaper` and `linearApproxCostate` with directional Jacobian actions
   `linearApproxCostateDψ` and `linearApproxCostateDψPaper`, unique global minimization of
   `empLinearRegMSE` at `(C^{px} (C^{xx})^{-1}, m^p)` via exact quadratic completion, a
   non-degenerate 2D counterexample `linearApproxCostatePaper_not_opt_counterexample`, and a
   direct bridge to `ProbabilityTheory.IsBestLinearPredictor`.
2. **Gaspari--Cohn localization kernel and Schur/Hadamard product**: fifth-order piecewise rational
   kernel `gaspariCohnKernel` matching Gaspari--Cohn (1999) Eq. (4.10) with boundary evaluations at
   `0`, `1`, `2`, continuity, `[0, 1]` bounds, antitonicity on `[0, ∞)`, periodic circle-grid
   distance `periodicGridDist` and localization matrix `gaspariCohnLocMat`, and PSD/PD preservation
   under the Hadamard product (`posSemidef_hadamard` via `TauCeti.posSemidef_schur_finset_prod`
   and `posDef_hadamard_of_diag_pos`).
3. **Multiplicative covariance inflation**: `multInflateEnsemble` bridged directly to
   `ProbabilityTheory.inflateEnsemble`, mean preservation, quadratic variance and linear-observation
   cross-covariance scaling, linear costate-state cross-covariance scaling, and strict directional
   variance growth for `1 < γInf`.

## Main declarations

* `linearApproxScore`, `gaussianStateDensity`, `gaussianStateDensity_pos`,
  `gradient_log_gaussianStateDensity`, `scoreDrift_gaussianStateDensity`,
  `empStateCostateCrossCov`, `empCostateStateCrossCov`, `linearApproxCostatePaper`,
  `linearApproxCostate`, `linearApproxCostateDψ`, `fderiv_linearApproxCostate_eq_Dψ`,
  `linearApproxCostateDψPaper`, `linearApproxCostateDψ_one_eq_paper`,
  `empLinearRegMSE`, `empLinearRegMSE_sub_opt`, `empLinearRegMSE_eq_opt_iff`,
  `linearApproxCostatePaper_not_opt_counterexample`, `isBestLinearPredictor_centered_emp`.
* `gaspariCohnKernel`, `gaspariCohnKernel_zero`, `gaspariCohnKernel_one`, `gaspariCohnKernel_two`,
  `gaspariCohnKernel_nonneg`, `gaspariCohnKernel_le_one`, `gaspariCohnKernel_pos_of_lt_two`,
  `continuous_gaspariCohnKernel`, `antitoneOn_gaspariCohnKernel_Ici`, `periodicGridDist`,
  `gaspariCohnLocMat`, `posSemidef_hadamard`, `posDef_hadamard_of_diag_pos`.
* `multInflateEnsemble`, `multInflateEnsemble_eq_inflateEnsemble`,
  `empMeanVec_multInflateEnsemble`, `empStateCovMat_multInflateEnsemble`,
  `empCrossCovMat_linear_multInflateEnsemble`, `empCostateStateCrossCov_multInflateEnsemble`,
  `lt_dotProduct_empStateCovMat_multInflateEnsemble`.

## Source correspondence

From `main_JCP_DT.tex` (`arXiv:2510.00937v3`):
* Section `\label{sec:implementation}`: `linearApproxScore`,
  `gaussianStateDensity`, `scoreDrift_gaussianStateDensity`, `empStateCostateCrossCov`,
  `empCostateStateCrossCov`, `linearApproxCostatePaper`, `linearApproxCostate`,
  `linearApproxCostateDψ`, `fderiv_linearApproxCostate_eq_Dψ`, `empLinearRegMSE`,
  `linearApproxCostatePaper_not_opt_counterexample`, `isBestLinearPredictor_centered_emp`.
* Section `\label{sec:num_L96}`: `linearApproxCostateDψPaper`,
  `linearApproxCostateDψ_one_eq_paper`, `gaspariCohnKernel`, `periodicGridDist`,
  `gaspariCohnLocMat`, `posSemidef_hadamard`, `posDef_hadamard_of_diag_pos`,
  `multInflateEnsemble`.

## Formalization notes

* In Section 4, the linear
  co-state approximation is written $\Psi_t(x) \approx C_t^{xp}(x - m_t^x) + m_t^p$ (using
  $C_t^{xp}$ rather than $C_t^{px} = (C_t^{xp})^{\mathrm{T}}$ and omitting $(C_t^{xx})^{-1}$),
  and in Section 5.3 the directional co-state derivative is written
  $D_x \psi_t(X_t) \dot{X}_t \approx C_t^{px} \dot{X}_t$. Both the literal displays
  (`linearApproxCostatePaper`, `linearApproxCostateDψPaper`) and the variational $L^2$ minimizer
  and its directional Fréchet derivative (`linearApproxCostate`, `linearApproxCostateDψ`) are
  formalized here. `linearApproxCostateDψ_one_eq_paper` records coincidence at $C_t^{xx} = I$, and
  `linearApproxCostatePaper_not_opt_counterexample` constructs a non-degenerate 2D ensemble
  (`M = 4 > dx = 2`, injective states, `(empStateCovMat X).PosDef`; note `M ≤ dx` forces
  singularity) where both `C^{xp}` and `C^{px}` have strictly larger `empLinearRegMSE` than
  `C^{px} (C^{xx})⁻¹`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_00937

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient Matrix NNReal RealInnerProductSpace

/-! ### 1. Gaussian Score Identity and Linear Co-State Regression -/

section LinearApproximation

variable {M dx : ℕ}

private abbrev linProj {k : ℕ} (i : Fin k) : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin k ↦ ℝ) i

private lemma toEuclideanLin_coord {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (Matrix.toEuclideanLin A v) i = ∑ j : Fin n, A i j * v j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma inner_toEuclideanLin_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) :
    ⟪p, Matrix.toEuclideanLin A u⟫_ℝ = ⟪Matrix.toEuclideanLin Aᵀ p, u⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_coord,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Affine Gaussian score approximation `-(C^{xx})⁻¹ (x - m^x)` of `∇_x log π(x)` in
`\label{eq:linear approximation}`. -/
def linearApproxScore (Cxx : Matrix (Fin dx) (Fin dx) ℝ) (mx x : EuclideanSpace ℝ (Fin dx)) :
    EuclideanSpace ℝ (Fin dx) :=
  -Matrix.toEuclideanLin Cxx⁻¹ (x - mx)

/-- Definitional unfolding of `linearApproxScore`. -/
theorem linearApproxScore_def (Cxx : Matrix (Fin dx) (Fin dx) ℝ)
    (mx : EuclideanSpace ℝ (Fin dx)) :
    linearApproxScore Cxx mx = fun x ↦ -Matrix.toEuclideanLin Cxx⁻¹ (x - mx) := by
  ext x; rw [linearApproxScore]

@[simp, grind =]
theorem linearApproxScore_apply (Cxx : Matrix (Fin dx) (Fin dx) ℝ)
    (mx x : EuclideanSpace ℝ (Fin dx)) :
    linearApproxScore Cxx mx x = -Matrix.toEuclideanLin Cxx⁻¹ (x - mx) := by
  rw [linearApproxScore]

/-- Canonical multivariate Gaussian density `N(μ, S)` on `EuclideanSpace ℝ (Fin dx)`, defined via
`TauCeti.Probability.multivariateGaussianPDFReal`. -/
def gaussianStateDensity (μ : EuclideanSpace ℝ (Fin dx)) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal μ S x

/-- Definitional unfolding of `gaussianStateDensity`. -/
theorem gaussianStateDensity_def (μ : EuclideanSpace ℝ (Fin dx))
    (S : Matrix (Fin dx) (Fin dx) ℝ) :
    gaussianStateDensity μ S =
      fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal μ S x := by
  ext x; rw [gaussianStateDensity]

@[simp, grind =]
theorem gaussianStateDensity_apply (μ : EuclideanSpace ℝ (Fin dx))
    (S : Matrix (Fin dx) (Fin dx) ℝ) (x : EuclideanSpace ℝ (Fin dx)) :
    gaussianStateDensity μ S x = TauCeti.Probability.multivariateGaussianPDFReal μ S x := by
  rw [gaussianStateDensity]

/-- Equivalence between `gaussianStateDensity μ S x` and the explicit square-root normalization
`(Real.sqrt ((2 * Real.pi) ^ dx * S.det))⁻¹ * exp (-(1 / 2) * ⟪x - μ, S⁻¹ (x - μ)⟫)` when
`0 < S.det`. -/
theorem gaussianStateDensity_eq_sqrt_inv {μ : EuclideanSpace ℝ (Fin dx)}
    {S : Matrix (Fin dx) (Fin dx) ℝ} (hdet : 0 < S.det) (x : EuclideanSpace ℝ (Fin dx)) :
    gaussianStateDensity μ S x = (Real.sqrt ((2 * Real.pi) ^ dx * S.det))⁻¹ *
      Real.exp (-(1 / 2 : ℝ) * ⟪x - μ, Matrix.toEuclideanLin S⁻¹ (x - μ)⟫_ℝ) := by
  rw [gaussianStateDensity_apply,
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def μ S) x]
  simp only [Fintype.card_fin]
  have hnorm : (2 * Real.pi) ^ (-(dx : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) =
      (Real.sqrt ((2 * Real.pi) ^ dx * S.det))⁻¹ := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
      Real.mul_rpow (pow_nonneg h2pi.le dx) hdet.le, ← Real.rpow_natCast,
      ← Real.rpow_mul h2pi.le]
    ring_nf
  have hexp : -⟪x - μ, Matrix.toEuclideanLin S⁻¹ (x - μ)⟫_ℝ / 2 =
      -(1 / 2 : ℝ) * ⟪x - μ, Matrix.toEuclideanLin S⁻¹ (x - μ)⟫_ℝ := by ring
  rw [hnorm, hexp]

/-- Strict positivity of `gaussianStateDensity μ S x` whenever `0 < S.det`. -/
theorem gaussianStateDensity_pos {μ : EuclideanSpace ℝ (Fin dx)} {S : Matrix (Fin dx) (Fin dx) ℝ}
    (hdet : 0 < S.det) (x : EuclideanSpace ℝ (Fin dx)) :
    0 < gaussianStateDensity μ S x := by
  rw [gaussianStateDensity_apply]
  exact TauCeti.Probability.multivariateGaussianPDFReal_pos hdet μ x

/-- Exact logarithmic score gradient `∇_x log N(μ, S)(x) = -S⁻¹ (x - μ)` for `S.PosDef`. -/
theorem gradient_log_gaussianStateDensity {μ : EuclideanSpace ℝ (Fin dx)}
    {S : Matrix (Fin dx) (Fin dx) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin dx)) :
    gradient (fun z ↦ Real.log (gaussianStateDensity μ S z)) x = linearApproxScore S μ x := by
  let c : ℝ := (2 * Real.pi) ^ (-(dx : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hc : 0 < c :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hS.det_pos _)
  have hlog : (fun z ↦ Real.log (gaussianStateDensity μ S z)) = fun z ↦
      Real.log c + -(1 / 2 : ℝ) * ⟪z - μ, Matrix.toEuclideanLin S⁻¹ (z - μ)⟫_ℝ := by
    ext z
    rw [gaussianStateDensity_apply,
      congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def μ S) z]
    simp only [Fintype.card_fin]
    have hexp : -⟪z - μ, Matrix.toEuclideanLin S⁻¹ (z - μ)⟫_ℝ / 2 =
        -(1 / 2 : ℝ) * ⟪z - μ, Matrix.toEuclideanLin S⁻¹ (z - μ)⟫_ℝ := by ring
    rw [hexp, Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp]
  rw [hlog]
  let L : EuclideanSpace ℝ (Fin dx) →L[ℝ] EuclideanSpace ℝ (Fin dx) :=
    (Matrix.toEuclideanLin S⁻¹).toContinuousLinearMap
  have hS_symm : Sᵀ = S := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hSinv_symm : S⁻¹ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS_symm]
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin dx) ↦ z - μ)
      (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const μ
  have hLsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin dx) ↦ L (z - μ)) L x :=
    (L.hasFDerivAt.comp x hsub).congr_fderiv (by ext w; simp)
  have hquad : HasFDerivAt (fun z ↦ ⟪z - μ, L (z - μ)⟫_ℝ)
      (innerSL ℝ ((2 : ℝ) • L (x - μ))) x := by
    refine (HasFDerivAt.inner ℝ hsub hLsub).congr_fderiv ?_
    ext w
    have hsym : ⟪x - μ, L w⟫_ℝ = ⟪L (x - μ), w⟫_ℝ := by
      change ⟪x - μ, Matrix.toEuclideanLin S⁻¹ w⟫_ℝ = ⟪Matrix.toEuclideanLin S⁻¹ (x - μ), w⟫_ℝ
      rw [inner_toEuclideanLin_transpose, hSinv_symm]
    change (fderivInnerCLM ℝ (x - μ, L (x - μ))) (w, L w) = ⟪(2 : ℝ) • L (x - μ), w⟫_ℝ
    rw [fderivInnerCLM_apply]
    dsimp only
    rw [hsym, real_inner_smul_left]
    linarith [real_inner_comm w (L (x - μ))]
  have hgrad : HasGradientAt (fun z ↦ Real.log c +
      -(1 / 2 : ℝ) * ⟪z - μ, L (z - μ)⟫_ℝ) (-L (x - μ)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hquad.const_mul (-(1 / 2 : ℝ))).const_add _).congr_fderiv ?_
    ext w
    simp only [smul_apply, toDual_apply_apply, innerSL_apply_apply,
      inner_neg_left, smul_eq_mul, real_inner_smul_left]
    ring
  simpa [L, linearApproxScore_apply] using hgrad.gradient

/-- Gaussian score-drift identity: for `S.PosDef`, `scoreDrift S (gaussianStateDensity μ S) x =
-(1 / 2) • (x - μ)`. -/
theorem scoreDrift_gaussianStateDensity {μ : EuclideanSpace ℝ (Fin dx)}
    {S : Matrix (Fin dx) (Fin dx) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin dx)) :
    scoreDrift S (gaussianStateDensity μ S) x = -(1 / 2 : ℝ) • (x - μ) := by
  rw [scoreDrift_apply, gradient_log_gaussianStateDensity hS x, linearApproxScore_apply,
    map_neg, smul_neg, ← neg_smul]
  congr 1
  have hmul : Matrix.toEuclideanLin S (Matrix.toEuclideanLin S⁻¹ (x - μ)) = x - μ := by
    change (Matrix.toLpLin 2 2 S).comp (Matrix.toLpLin 2 2 S⁻¹) (x - μ) = x - μ
    rw [← Matrix.toLpLin_mul, Matrix.mul_nonsing_inv S hS.det_pos.ne'.isUnit,
      Matrix.toLpLin_one]
    rfl
  rw [hmul]

/-- Empirical state-costate cross-covariance matrix
`(C^{xp})ᵢⱼ = M⁻¹ ∑ k, (X_k,i - m^x_i) (P_k,j - m^p_j)`. -/
def empStateCostateCrossCov (X P : Fin M → EuclideanSpace ℝ (Fin dx)) :
    Matrix (Fin dx) (Fin dx) ℝ :=
  Matrix.of fun i j ↦
    (M : ℝ)⁻¹ * ∑ k : Fin M, ((X k) i - (empMeanVec X) i) * ((P k) j - (empMeanVec P) j)

/-- Definitional unfolding of `empStateCostateCrossCov`. -/
theorem empStateCostateCrossCov_def (X P : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empStateCostateCrossCov X P = Matrix.of fun i j ↦
      (M : ℝ)⁻¹ * ∑ k : Fin M, ((X k) i - (empMeanVec X) i) * ((P k) j - (empMeanVec P) j) := by
  rw [empStateCostateCrossCov]

@[simp, grind =]
theorem empStateCostateCrossCov_apply (X P : Fin M → EuclideanSpace ℝ (Fin dx))
    (i j : Fin dx) :
    empStateCostateCrossCov X P i j =
      (M : ℝ)⁻¹ * ∑ k : Fin M, ((X k) i - (empMeanVec X) i) * ((P k) j - (empMeanVec P) j) := by
  rw [empStateCostateCrossCov, Matrix.of_apply]

/-- When `P k = ψ (X k)`, `empStateCostateCrossCov` coincides with `empCrossCovMat ψ X`. -/
theorem empStateCostateCrossCov_comp (ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empStateCostateCrossCov X (fun k ↦ ψ (X k)) = empCrossCovMat ψ X := by
  ext i j
  rw [empStateCostateCrossCov_apply, empCrossCovMat_apply, empObsMeanVec_def]

/-- Under `P = X`, `empStateCostateCrossCov X X` recovers `empStateCovMat X`. -/
theorem empStateCostateCrossCov_self (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empStateCostateCrossCov X X = empStateCovMat X := by
  rw [empStateCostateCrossCov_comp (fun x ↦ x) X, empStateCovMat_def]; rfl

/-- Empirical costate-state cross-covariance matrix
`(C^{px})ᵢⱼ = M⁻¹ ∑ k, (P_k,i - m^p_i) (X_k,j - m^x_j)`. -/
def empCostateStateCrossCov (X P : Fin M → EuclideanSpace ℝ (Fin dx)) :
    Matrix (Fin dx) (Fin dx) ℝ :=
  Matrix.of fun i j ↦
    (M : ℝ)⁻¹ * ∑ k : Fin M, ((P k) i - (empMeanVec P) i) * ((X k) j - (empMeanVec X) j)

/-- Definitional unfolding of `empCostateStateCrossCov`. -/
theorem empCostateStateCrossCov_def (X P : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empCostateStateCrossCov X P = Matrix.of fun i j ↦
      (M : ℝ)⁻¹ * ∑ k : Fin M, ((P k) i - (empMeanVec P) i) * ((X k) j - (empMeanVec X) j) := by
  rw [empCostateStateCrossCov]

@[simp, grind =]
theorem empCostateStateCrossCov_apply (X P : Fin M → EuclideanSpace ℝ (Fin dx))
    (i j : Fin dx) :
    empCostateStateCrossCov X P i j =
      (M : ℝ)⁻¹ * ∑ k : Fin M, ((P k) i - (empMeanVec P) i) * ((X k) j - (empMeanVec X) j) := by
  rw [empCostateStateCrossCov, Matrix.of_apply]

/-- `C^{px}` is the exact transpose of `C^{xp}`. -/
theorem empCostateStateCrossCov_eq_transpose (X P : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empCostateStateCrossCov X P = (empStateCostateCrossCov X P)ᵀ := by
  ext i j
  simp only [empCostateStateCrossCov_apply, Matrix.transpose_apply, empStateCostateCrossCov_apply,
    mul_comm]

/-- Swapping `(X, P)` turns `empCostateStateCrossCov X P` into `empStateCostateCrossCov P X`. -/
theorem empCostateStateCrossCov_eq_swap (X P : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empCostateStateCrossCov X P = empStateCostateCrossCov P X := by
  ext i j; simp only [empCostateStateCrossCov_apply, empStateCostateCrossCov_apply]

/-- Literal affine co-state approximation `C^{xp}(x - m^x) + m^p` displayed in
`\label{eq:linear approximation}`. -/
def linearApproxCostatePaper (Cxp : Matrix (Fin dx) (Fin dx) ℝ)
    (mx mp x : EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin dx) :=
  Matrix.toEuclideanLin Cxp (x - mx) + mp

/-- Definitional unfolding of `linearApproxCostatePaper`. -/
theorem linearApproxCostatePaper_def (Cxp : Matrix (Fin dx) (Fin dx) ℝ)
    (mx mp : EuclideanSpace ℝ (Fin dx)) :
    linearApproxCostatePaper Cxp mx mp = fun x ↦ Matrix.toEuclideanLin Cxp (x - mx) + mp := by
  ext x; rw [linearApproxCostatePaper]

@[simp, grind =]
theorem linearApproxCostatePaper_apply (Cxp : Matrix (Fin dx) (Fin dx) ℝ)
    (mx mp x : EuclideanSpace ℝ (Fin dx)) :
    linearApproxCostatePaper Cxp mx mp x = Matrix.toEuclideanLin Cxp (x - mx) + mp := by
  rw [linearApproxCostatePaper]

/-- Exact Fréchet derivative of `linearApproxCostatePaper Cxp mx mp` at every `x`. -/
theorem fderiv_linearApproxCostatePaper_apply (Cxp : Matrix (Fin dx) (Fin dx) ℝ)
    (mx mp x : EuclideanSpace ℝ (Fin dx)) :
    fderiv ℝ (linearApproxCostatePaper Cxp mx mp) x =
      (Matrix.toEuclideanLin Cxp).toContinuousLinearMap := by
  let L := (Matrix.toEuclideanLin Cxp).toContinuousLinearMap
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin dx) ↦ z - mx)
      (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const mx
  have hL : HasFDerivAt (linearApproxCostatePaper Cxp mx mp) L x := by
    refine ((L.hasFDerivAt.comp x hsub).add_const mp).congr_fderiv ?_
    ext w; simp [L]
  exact hL.fderiv

/-- Exact variational $L^2$ affine co-state approximation `C^{px} (C^{xx})⁻¹ (x - m^x) + m^p`. -/
def linearApproxCostate (Cxx Cpx : Matrix (Fin dx) (Fin dx) ℝ)
    (mx mp x : EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin dx) :=
  Matrix.toEuclideanLin (Cpx * Cxx⁻¹) (x - mx) + mp

/-- Definitional unfolding of `linearApproxCostate`. -/
theorem linearApproxCostate_def (Cxx Cpx : Matrix (Fin dx) (Fin dx) ℝ)
    (mx mp : EuclideanSpace ℝ (Fin dx)) :
    linearApproxCostate Cxx Cpx mx mp =
      fun x ↦ Matrix.toEuclideanLin (Cpx * Cxx⁻¹) (x - mx) + mp := by
  ext x; rw [linearApproxCostate]

@[simp, grind =]
theorem linearApproxCostate_apply (Cxx Cpx : Matrix (Fin dx) (Fin dx) ℝ)
    (mx mp x : EuclideanSpace ℝ (Fin dx)) :
    linearApproxCostate Cxx Cpx mx mp x = Matrix.toEuclideanLin (Cpx * Cxx⁻¹) (x - mx) + mp := by
  rw [linearApproxCostate]

/-- Exact Fréchet derivative of `linearApproxCostate Cxx Cpx mx mp` at every `x`. -/
theorem fderiv_linearApproxCostate_apply (Cxx Cpx : Matrix (Fin dx) (Fin dx) ℝ)
    (mx mp x : EuclideanSpace ℝ (Fin dx)) :
    fderiv ℝ (linearApproxCostate Cxx Cpx mx mp) x =
      (Matrix.toEuclideanLin (Cpx * Cxx⁻¹)).toContinuousLinearMap :=
  fderiv_linearApproxCostatePaper_apply (Cpx * Cxx⁻¹) mx mp x

/-- Coordinate Jacobian of `linearApproxCostate` equals `Cpx * Cxx⁻¹`. -/
theorem euclideanJacobianMat_linearApproxCostate (Cxx Cpx : Matrix (Fin dx) (Fin dx) ℝ)
    (mx mp x : EuclideanSpace ℝ (Fin dx)) :
    euclideanJacobianMat (linearApproxCostate Cxx Cpx mx mp) x = Cpx * Cxx⁻¹ := by
  ext i j
  rw [euclideanJacobianMat_apply, fderiv_linearApproxCostate_apply]
  change (Matrix.toEuclideanLin (Cpx * Cxx⁻¹) (EuclideanSpace.single j 1)) i = (Cpx * Cxx⁻¹) i j
  rw [toEuclideanLin_coord]
  simp [PiLp.single_apply]

/-- Directional Jacobian action `D_x ψ(x) d = C^{px} (C^{xx})⁻¹ d` of `linearApproxCostate`,
matching the `Dψ` interface of the interacting-particle co-state ODE. -/
def linearApproxCostateDψ (Cxx Cpx : Matrix (Fin dx) (Fin dx) ℝ)
    (_x d : EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin dx) :=
  Matrix.toEuclideanLin (Cpx * Cxx⁻¹) d

/-- Definitional unfolding of `linearApproxCostateDψ`. -/
theorem linearApproxCostateDψ_def (Cxx Cpx : Matrix (Fin dx) (Fin dx) ℝ) :
    linearApproxCostateDψ Cxx Cpx = fun _ d ↦ Matrix.toEuclideanLin (Cpx * Cxx⁻¹) d := by
  funext x d; rw [linearApproxCostateDψ]

@[simp, grind =]
theorem linearApproxCostateDψ_apply (Cxx Cpx : Matrix (Fin dx) (Fin dx) ℝ)
    (x d : EuclideanSpace ℝ (Fin dx)) :
    linearApproxCostateDψ Cxx Cpx x d = Matrix.toEuclideanLin (Cpx * Cxx⁻¹) d := by
  rw [linearApproxCostateDψ]

/-- Exact directional Fréchet derivative `fderiv ℝ (linearApproxCostate Cxx Cpx mx mp) x d =
linearApproxCostateDψ Cxx Cpx x d`. -/
theorem fderiv_linearApproxCostate_eq_Dψ (Cxx Cpx : Matrix (Fin dx) (Fin dx) ℝ)
    (mx mp x d : EuclideanSpace ℝ (Fin dx)) :
    fderiv ℝ (linearApproxCostate Cxx Cpx mx mp) x d = linearApproxCostateDψ Cxx Cpx x d := by
  rw [fderiv_linearApproxCostate_apply, linearApproxCostateDψ_apply]
  rfl

/-- Literal Section 5.3 directional Jacobian shorthand `D_x ψ(x) d ≈ C^{px} d` (omitting
`(C^{xx})⁻¹`). -/
def linearApproxCostateDψPaper (Cpx : Matrix (Fin dx) (Fin dx) ℝ)
    (_x d : EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin dx) :=
  Matrix.toEuclideanLin Cpx d

/-- Definitional unfolding of `linearApproxCostateDψPaper`. -/
theorem linearApproxCostateDψPaper_def (Cpx : Matrix (Fin dx) (Fin dx) ℝ) :
    linearApproxCostateDψPaper Cpx = fun _ d ↦ Matrix.toEuclideanLin Cpx d := by
  funext x d; rw [linearApproxCostateDψPaper]

@[simp, grind =]
theorem linearApproxCostateDψPaper_apply (Cpx : Matrix (Fin dx) (Fin dx) ℝ)
    (x d : EuclideanSpace ℝ (Fin dx)) :
    linearApproxCostateDψPaper Cpx x d = Matrix.toEuclideanLin Cpx d := by
  rw [linearApproxCostateDψPaper]

/-- When `C^{xx} = 1`, `linearApproxCostateDψ` reduces to `linearApproxCostateDψPaper`. -/
theorem linearApproxCostateDψ_one_eq_paper (Cpx : Matrix (Fin dx) (Fin dx) ℝ)
    (x d : EuclideanSpace ℝ (Fin dx)) :
    linearApproxCostateDψ 1 Cpx x d = linearApproxCostateDψPaper Cpx x d := by
  have hinv : (1 : Matrix (Fin dx) (Fin dx) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  rw [linearApproxCostateDψ_apply, linearApproxCostateDψPaper_apply, hinv, Matrix.mul_one]

/-- Empirical mean-squared regression error `M⁻¹ ∑ k, ‖P k - (A (X k - m^x) + b)‖²`. -/
def empLinearRegMSE (X P : Fin M → EuclideanSpace ℝ (Fin dx))
    (A : Matrix (Fin dx) (Fin dx) ℝ) (b : EuclideanSpace ℝ (Fin dx)) : ℝ :=
  (M : ℝ)⁻¹ * ∑ k : Fin M, ‖P k - (Matrix.toEuclideanLin A (X k - empMeanVec X) + b)‖ ^ 2

/-- Definitional unfolding of `empLinearRegMSE`. -/
theorem empLinearRegMSE_def (X P : Fin M → EuclideanSpace ℝ (Fin dx))
    (A : Matrix (Fin dx) (Fin dx) ℝ) (b : EuclideanSpace ℝ (Fin dx)) :
    empLinearRegMSE X P A b =
      (M : ℝ)⁻¹ * ∑ k : Fin M, ‖P k - (Matrix.toEuclideanLin A (X k - empMeanVec X) + b)‖ ^ 2 := by
  rw [empLinearRegMSE]

@[simp, grind =]
theorem empLinearRegMSE_apply (X P : Fin M → EuclideanSpace ℝ (Fin dx))
    (A : Matrix (Fin dx) (Fin dx) ℝ) (b : EuclideanSpace ℝ (Fin dx)) :
    empLinearRegMSE X P A b =
      (M : ℝ)⁻¹ * ∑ k : Fin M, ‖P k - (Matrix.toEuclideanLin A (X k - empMeanVec X) + b)‖ ^ 2 := by
  rw [empLinearRegMSE]

private lemma sum_sub_empMeanVec (hM : 0 < M) (Z : Fin M → EuclideanSpace ℝ (Fin dx)) :
    ∑ k : Fin M, (Z k - empMeanVec Z) = 0 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, empMeanVec_def, smul_smul, mul_inv_cancel₀ hM0, one_smul, sub_self]

/-- Bias-variance separation of `empLinearRegMSE`: for `0 < M`, centering `b` at `empMeanVec P`
splits off `‖b - empMeanVec P‖²`. -/
theorem empLinearRegMSE_eq_centered_add (hM : 0 < M) (X P : Fin M → EuclideanSpace ℝ (Fin dx))
    (A : Matrix (Fin dx) (Fin dx) ℝ) (b : EuclideanSpace ℝ (Fin dx)) :
    empLinearRegMSE X P A b = empLinearRegMSE X P A (empMeanVec P) + ‖b - empMeanVec P‖ ^ 2 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hsumX : ∑ k : Fin M, Matrix.toEuclideanLin A (X k - empMeanVec X) = 0 := by
    rw [← map_sum, sum_sub_empMeanVec hM X, map_zero]
  have hsumR : ∑ k : Fin M, (P k - (Matrix.toEuclideanLin A (X k - empMeanVec X) + empMeanVec P)) =
      0 := by
    have hr : (fun k : Fin M ↦
          P k - (Matrix.toEuclideanLin A (X k - empMeanVec X) + empMeanVec P)) =
        fun k ↦ (P k - empMeanVec P) - Matrix.toEuclideanLin A (X k - empMeanVec X) := by
      ext k; abel
    rw [hr, Finset.sum_sub_distrib, sum_sub_empMeanVec hM P, hsumX, sub_zero]
  have hcross : ∑ k : Fin M,
      ⟪P k - (Matrix.toEuclideanLin A (X k - empMeanVec X) + empMeanVec P),
        empMeanVec P - b⟫_ℝ = 0 := by
    rw [← sum_inner, hsumR, inner_zero_left]
  rw [empLinearRegMSE_apply, empLinearRegMSE_apply]
  have hpt : ∀ k : Fin M,
      ‖P k - (Matrix.toEuclideanLin A (X k - empMeanVec X) + b)‖ ^ 2 =
        ‖P k - (Matrix.toEuclideanLin A (X k - empMeanVec X) + empMeanVec P)‖ ^ 2 +
          2 * ⟪P k - (Matrix.toEuclideanLin A (X k - empMeanVec X) + empMeanVec P),
            empMeanVec P - b⟫_ℝ +
          ‖b - empMeanVec P‖ ^ 2 := by
    intro k
    have hid : P k - (Matrix.toEuclideanLin A (X k - empMeanVec X) + b) =
        (P k - (Matrix.toEuclideanLin A (X k - empMeanVec X) + empMeanVec P)) +
          (empMeanVec P - b) := by abel
    rw [hid, norm_add_sq_real, norm_sub_rev (empMeanVec P) b]
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  congr 1
  rw [← mul_assoc, inv_mul_cancel₀ hM0, one_mul]

private lemma inv_mul_sum_norm_sq_toEuclideanLin (B : Matrix (Fin dx) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    (M : ℝ)⁻¹ * ∑ k : Fin M, ‖Matrix.toEuclideanLin B (X k - empMeanVec X)‖ ^ 2 =
      Matrix.trace (B * empStateCovMat X * Bᵀ) := by
  have hnorm : ∀ k : Fin M, ‖Matrix.toEuclideanLin B (X k - empMeanVec X)‖ ^ 2 =
      ∑ i : Fin dx, (∑ l : Fin dx, B i l * ((X k) l - (empMeanVec X) l)) *
        (∑ r : Fin dx, B i r * ((X k) r - (empMeanVec X) r)) := by
    intro k
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, toEuclideanLin_coord, sq]
    simp only [PiLp.sub_apply]
  simp_rw [hnorm]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, empStateCovMat_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc (M : ℝ)⁻¹ * ∑ k : Fin M, (∑ l : Fin dx, B i l * ((X k) l - (empMeanVec X) l)) *
        (∑ r : Fin dx, B i r * ((X k) r - (empMeanVec X) r))
      = ∑ l : Fin dx, ∑ r : Fin dx, B i l * ((M : ℝ)⁻¹ * ∑ k : Fin M,
          ((X k) l - (empMeanVec X) l) * ((X k) r - (empMeanVec X) r)) * B i r := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          conv_rhs => rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ r : Fin dx, (∑ l : Fin dx, B i l * ((M : ℝ)⁻¹ * ∑ k : Fin M,
          ((X k) l - (empMeanVec X) l) * ((X k) r - (empMeanVec X) r))) * B i r := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_mul]

/-- **Exact quadratic completion for empirical $L^2$ co-state regression**: for `0 < M` and
`(empStateCovMat X).PosDef`, the excess MSE of any `(A, b)` over `A_* = C^{px} (C^{xx})⁻¹` and
`b_* = m^p` equals `tr((A - A_*) C^{xx} (A - A_*)ᵀ) + ‖b - m^p‖²`. -/
theorem empLinearRegMSE_sub_opt (hM : 0 < M) {X : Fin M → EuclideanSpace ℝ (Fin dx)}
    (P : Fin M → EuclideanSpace ℝ (Fin dx)) (hC : (empStateCovMat X).PosDef)
    (A : Matrix (Fin dx) (Fin dx) ℝ) (b : EuclideanSpace ℝ (Fin dx)) :
    let Astar := empCostateStateCrossCov X P * (empStateCovMat X)⁻¹
    empLinearRegMSE X P A b - empLinearRegMSE X P Astar (empMeanVec P) =
      Matrix.trace ((A - Astar) * empStateCovMat X * (A - Astar)ᵀ) + ‖b - empMeanVec P‖ ^ 2 := by
  intro Astar
  rw [empLinearRegMSE_eq_centered_add hM X P A b]
  have hnorm_eq : Astar * empStateCovMat X = empCostateStateCrossCov X P := by
    dsimp [Astar]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hC.det_pos.ne'.isUnit, Matrix.mul_one]
  let B : Matrix (Fin dx) (Fin dx) ℝ := A - Astar
  have hcross : ∑ k : Fin M,
      ⟪P k - (Matrix.toEuclideanLin Astar (X k - empMeanVec X) + empMeanVec P),
        Matrix.toEuclideanLin B (X k - empMeanVec X)⟫_ℝ = 0 := by
    have hexpand : ∀ k : Fin M,
        ⟪P k - (Matrix.toEuclideanLin Astar (X k - empMeanVec X) + empMeanVec P),
          Matrix.toEuclideanLin B (X k - empMeanVec X)⟫_ℝ =
          ∑ i : Fin dx, ∑ j : Fin dx, B i j *
            (((P k) i - (empMeanVec P) i -
              ∑ l : Fin dx, Astar i l * ((X k) l - (empMeanVec X) l)) *
              ((X k) j - (empMeanVec X) j)) := by
      intro k
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
        PiLp.add_apply, toEuclideanLin_coord]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hnormal : (M : ℝ)⁻¹ * ∑ k : Fin M,
        (((P k) i - (empMeanVec P) i -
          ∑ l : Fin dx, Astar i l * ((X k) l - (empMeanVec X) l)) *
          ((X k) j - (empMeanVec X) j)) = 0 := by
      have hsplit : ∑ k : Fin M,
          (((P k) i - (empMeanVec P) i -
            ∑ l : Fin dx, Astar i l * ((X k) l - (empMeanVec X) l)) *
            ((X k) j - (empMeanVec X) j)) =
          (∑ k : Fin M, ((P k) i - (empMeanVec P) i) * ((X k) j - (empMeanVec X) j)) -
            ∑ l : Fin dx, Astar i l * ∑ k : Fin M,
              ((X k) l - (empMeanVec X) l) * ((X k) j - (empMeanVec X) j) := by
        conv_lhs => arg 2; ext k; rw [sub_mul]
        rw [Finset.sum_sub_distrib]
        congr 1
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hA_entry : ∑ l : Fin dx, Astar i l * ((M : ℝ)⁻¹ * ∑ k : Fin M,
          ((X k) l - (empMeanVec X) l) * ((X k) j - (empMeanVec X) j)) =
          empCostateStateCrossCov X P i j := by
        have h := congrArg (fun M : Matrix (Fin dx) (Fin dx) ℝ ↦ M i j) hnorm_eq
        simpa [Matrix.mul_apply, empStateCovMat_apply] using h
      calc (M : ℝ)⁻¹ * ∑ k : Fin M,
              (((P k) i - (empMeanVec P) i -
                ∑ l : Fin dx, Astar i l * ((X k) l - (empMeanVec X) l)) *
                ((X k) j - (empMeanVec X) j))
          = (M : ℝ)⁻¹ * ∑ k : Fin M, ((P k) i - (empMeanVec P) i) * ((X k) j - (empMeanVec X) j) -
              ∑ l : Fin dx, Astar i l * ((M : ℝ)⁻¹ * ∑ k : Fin M,
                ((X k) l - (empMeanVec X) l) * ((X k) j - (empMeanVec X) j)) := by
            rw [hsplit, mul_sub, Finset.mul_sum, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun l _ ↦ mul_left_comm (M : ℝ)⁻¹ (Astar i l) _
        _ = 0 := by rw [hA_entry, ← empCostateStateCrossCov_apply, sub_self]
    have hsum0 : ∑ k : Fin M,
        (((P k) i - (empMeanVec P) i -
          ∑ l : Fin dx, Astar i l * ((X k) l - (empMeanVec X) l)) *
          ((X k) j - (empMeanVec X) j)) = 0 := by
      calc ∑ k : Fin M, _ = (M : ℝ) * ((M : ℝ)⁻¹ * ∑ k : Fin M, _) := by
            rw [← mul_assoc, mul_inv_cancel₀ hM0, one_mul]
        _ = 0 := by rw [hnormal, mul_zero]
    rw [hsum0, mul_zero]
  have hdiff : empLinearRegMSE X P A (empMeanVec P) - empLinearRegMSE X P Astar (empMeanVec P) =
      Matrix.trace (B * empStateCovMat X * Bᵀ) := by
    rw [empLinearRegMSE_apply, empLinearRegMSE_apply, ← mul_sub, ← Finset.sum_sub_distrib]
    have hpt : ∀ k : Fin M,
        ‖P k - (Matrix.toEuclideanLin A (X k - empMeanVec X) + empMeanVec P)‖ ^ 2 -
          ‖P k - (Matrix.toEuclideanLin Astar (X k - empMeanVec X) + empMeanVec P)‖ ^ 2 =
          -2 * ⟪P k - (Matrix.toEuclideanLin Astar (X k - empMeanVec X) + empMeanVec P),
            Matrix.toEuclideanLin B (X k - empMeanVec X)⟫_ℝ +
          ‖Matrix.toEuclideanLin B (X k - empMeanVec X)‖ ^ 2 := by
      intro k
      have hid : P k - (Matrix.toEuclideanLin A (X k - empMeanVec X) + empMeanVec P) =
          (P k - (Matrix.toEuclideanLin Astar (X k - empMeanVec X) + empMeanVec P)) -
            Matrix.toEuclideanLin B (X k - empMeanVec X) := by
        have hB : Matrix.toEuclideanLin A (X k - empMeanVec X) =
            Matrix.toEuclideanLin Astar (X k - empMeanVec X) +
              Matrix.toEuclideanLin B (X k - empMeanVec X) := by
          dsimp [B]
          have hsub : Matrix.toEuclideanLin (A - Astar) =
              Matrix.toEuclideanLin A - Matrix.toEuclideanLin Astar :=
            map_sub Matrix.toEuclideanLin A Astar
          rw [hsub, LinearMap.sub_apply]
          abel
        rw [hB]; abel
      rw [hid, norm_sub_sq_real]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, zero_add]
    exact inv_mul_sum_norm_sq_toEuclideanLin B X
  rw [← hdiff]
  ring

private lemma trace_mul_posSemidef_mul_transpose_nonneg {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) :
    0 ≤ Matrix.trace (B * C * Bᵀ) := by
  have htr : Matrix.trace (B * C * Bᵀ) = ∑ i : Fin m, dotProduct (B i) (C.mulVec (B i)) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
      Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  rw [htr]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using hC.dotProduct_mulVec_nonneg (B i)

private lemma trace_mul_posDef_mul_transpose_eq_zero_iff {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    Matrix.trace (B * C * Bᵀ) = 0 ↔ B = 0 := by
  have htr : Matrix.trace (B * C * Bᵀ) = ∑ i : Fin m, dotProduct (B i) (C.mulVec (B i)) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
      Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  rw [htr, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
    simpa using hC.posSemidef.dotProduct_mulVec_nonneg (B i)]
  constructor
  · intro h; ext i j
    have hi : B i = 0 := by
      by_contra hne
      exact (hC.dotProduct_mulVec_pos hne).ne' (by simpa using h i (Finset.mem_univ i))
    rw [hi, Pi.zero_apply, Matrix.zero_apply]
  · rintro rfl i _; simp [dotProduct, Matrix.zero_apply]

/-- Global optimality of `(C^{px} (C^{xx})⁻¹, m^p)` for `empLinearRegMSE` when `0 < M` and
`C^{xx}.PosDef`. -/
theorem empLinearRegMSE_opt_le (hM : 0 < M) {X : Fin M → EuclideanSpace ℝ (Fin dx)}
    (P : Fin M → EuclideanSpace ℝ (Fin dx)) (hC : (empStateCovMat X).PosDef)
    (A : Matrix (Fin dx) (Fin dx) ℝ) (b : EuclideanSpace ℝ (Fin dx)) :
    empLinearRegMSE X P (empCostateStateCrossCov X P * (empStateCovMat X)⁻¹) (empMeanVec P) ≤
      empLinearRegMSE X P A b := by
  have hsub := empLinearRegMSE_sub_opt hM P hC A b
  have htr := trace_mul_posSemidef_mul_transpose_nonneg
    (A - empCostateStateCrossCov X P * (empStateCovMat X)⁻¹) hC.posSemidef
  have hsq : 0 ≤ ‖b - empMeanVec P‖ ^ 2 := sq_nonneg _
  linarith

/-- Strict uniqueness of the variational $L^2$ minimizer `(C^{px} (C^{xx})⁻¹, m^p)` when
`0 < M` and `C^{xx}.PosDef`. -/
theorem empLinearRegMSE_eq_opt_iff (hM : 0 < M) {X : Fin M → EuclideanSpace ℝ (Fin dx)}
    (P : Fin M → EuclideanSpace ℝ (Fin dx)) (hC : (empStateCovMat X).PosDef)
    (A : Matrix (Fin dx) (Fin dx) ℝ) (b : EuclideanSpace ℝ (Fin dx)) :
    empLinearRegMSE X P A b =
        empLinearRegMSE X P (empCostateStateCrossCov X P * (empStateCovMat X)⁻¹)
          (empMeanVec P) ↔
      A = empCostateStateCrossCov X P * (empStateCovMat X)⁻¹ ∧ b = empMeanVec P := by
  have hsub := empLinearRegMSE_sub_opt hM P hC A b
  have htr := trace_mul_posSemidef_mul_transpose_nonneg
    (A - empCostateStateCrossCov X P * (empStateCovMat X)⁻¹) hC.posSemidef
  have hsq : 0 ≤ ‖b - empMeanVec P‖ ^ 2 := sq_nonneg _
  constructor
  · intro heq
    have hsum0 : Matrix.trace ((A - empCostateStateCrossCov X P * (empStateCovMat X)⁻¹) *
        empStateCovMat X * (A - empCostateStateCrossCov X P * (empStateCovMat X)⁻¹)ᵀ) +
        ‖b - empMeanVec P‖ ^ 2 = 0 := by linarith
    have htr0 : Matrix.trace ((A - empCostateStateCrossCov X P * (empStateCovMat X)⁻¹) *
        empStateCovMat X * (A - empCostateStateCrossCov X P * (empStateCovMat X)⁻¹)ᵀ) = 0 := by
      linarith
    have hsq0 : ‖b - empMeanVec P‖ ^ 2 = 0 := by linarith
    refine ⟨sub_eq_zero.mp ((trace_mul_posDef_mul_transpose_eq_zero_iff _ hC).mp htr0), ?_⟩
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  · rintro ⟨rfl, rfl⟩; rfl

/-- **Best-linear-predictor bridge**: under the uniform empirical measure on `Fin M`, the transpose
`(C^{px} (C^{xx})⁻¹)ᵀ` satisfies `ProbabilityTheory.IsBestLinearPredictor` for the centered
costate vector given the centered state vector whenever `0 < M` and `C^{xx}.PosDef`. -/
theorem isBestLinearPredictor_centered_emp (hM : 0 < M) {X : Fin M → EuclideanSpace ℝ (Fin dx)}
    (P : Fin M → EuclideanSpace ℝ (Fin dx)) (hC : (empStateCovMat X).PosDef) :
    IsBestLinearPredictor
      (fun k i ↦ (X k) i - (empMeanVec X) i)
      (fun k i ↦ (P k) i - (empMeanVec P) i)
      ((M : ℝ≥0∞)⁻¹ • ∑ k : Fin M, Measure.dirac k)
      (empCostateStateCrossCov X P * (empStateCovMat X)⁻¹)ᵀ := by
  let μ : Measure (Fin M) := (M : ℝ≥0∞)⁻¹ • ∑ k : Fin M, Measure.dirac k
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    have hsum : (∑ k : Fin M, Measure.dirac k) Set.univ = (M : ℝ≥0∞) := by
      rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
      simp
    simp only [μ, smul_apply, hsum, smul_eq_mul]
    have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hMtop : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
    rw [ENNReal.inv_mul_cancel hM0 hMtop]
    exact ENNReal.one_lt_top
  have hrisk : ∀ Θ : Matrix (Fin dx) (Fin dx) ℝ,
      populationPredictionRisk (fun k i ↦ (X k) i - (empMeanVec X) i)
        (fun k i ↦ (P k) i - (empMeanVec P) i) μ Θ =
      ENNReal.ofReal (empLinearRegMSE X P Θᵀ (empMeanVec P)) := by
    intro Θ
    rw [populationPredictionRisk_apply]
    have hnorm : ∀ k : Fin M,
        ‖WithLp.toLp 2 ((fun i ↦ (P k) i - (empMeanVec P) i) -
            Θᵀ *ᵥ (fun i ↦ (X k) i - (empMeanVec X) i))‖ ^ 2 =
          ‖P k - (Matrix.toEuclideanLin Θᵀ (X k - empMeanVec X) + empMeanVec P)‖ ^ 2 := by
      intro k
      congr 2
      ext i
      simp only [Pi.sub_apply, PiLp.sub_apply, PiLp.add_apply,
        toEuclideanLin_coord, Matrix.mulVec, dotProduct]
      ring
    simp_rw [hnorm]
    rw [lintegral_smul_measure, ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype,
      smul_eq_mul]
    simp_rw [lintegral_dirac]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hM.ne') :
        (M : ℝ≥0∞)⁻¹ ≠ ⊤),
      ← ENNReal.ofReal_mul (ENNReal.toReal_nonneg), empLinearRegMSE_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  refine ⟨fun j ↦ MemLp.of_discrete, fun Θ ↦ ?_⟩
  rw [hrisk, hrisk, Matrix.transpose_transpose]
  exact ENNReal.ofReal_le_ofReal (empLinearRegMSE_opt_le hM P hC Θᵀ (empMeanVec P))

/-- Non-degenerate 2D counterexample (`M = 4 > dx = 2`, injective ensemble states, and strictly
positive definite `empStateCovMat X`; note `M ≤ dx` always forces `(empStateCovMat X).det = 0`):
neither the literal Section 4 map `linearApproxCostatePaper (empStateCostateCrossCov X P) ...` nor
the uninverted Section 5.3 matrix `empCostateStateCrossCov X P` achieves the optimal
`empLinearRegMSE` attained by `linearApproxCostate`. -/
theorem linearApproxCostatePaper_not_opt_counterexample :
    ∃ (M : ℕ) (X P : Fin M → EuclideanSpace ℝ (Fin 2)),
      0 < M ∧ Function.Injective X ∧ (empStateCovMat X).PosDef ∧
      linearApproxCostatePaper (empStateCostateCrossCov X P) (empMeanVec X) (empMeanVec P) ≠
        linearApproxCostate (empStateCovMat X) (empCostateStateCrossCov X P)
          (empMeanVec X) (empMeanVec P) ∧
      empLinearRegMSE X P (empCostateStateCrossCov X P * (empStateCovMat X)⁻¹) (empMeanVec P) <
        empLinearRegMSE X P (empStateCostateCrossCov X P) (empMeanVec P) ∧
      empLinearRegMSE X P (empCostateStateCrossCov X P * (empStateCovMat X)⁻¹) (empMeanVec P) <
        empLinearRegMSE X P (empCostateStateCrossCov X P) (empMeanVec P) := by
  let X : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![-2, 0],
      WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![0, -2]]
  let P : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![-2, 0],
      WithLp.toLp 2 ![4, 2], WithLp.toLp 2 ![-4, -2]]
  have hX_inj : Function.Injective X := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | (have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
         have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
         first | (simp [X] at h0 h1; done) | (simp [X] at h0 h1; linarith))
  have hmx : empMeanVec X = 0 := by
    ext i
    rw [empMeanVec_apply, Fin.sum_univ_four]
    fin_cases i <;> simp [X]
  have hmp : empMeanVec P = 0 := by
    ext i
    rw [empMeanVec_apply, Fin.sum_univ_four]
    fin_cases i <;> simp [P]
  have hCxx : empStateCovMat X = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [empStateCovMat_apply]
    simp_rw [hmx, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [X] <;> norm_num
  have hCxx_pd : (empStateCovMat X).PosDef := by
    rw [hCxx]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hCxx_inv : (empStateCovMat X)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hCxx]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul]
  let AstarMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 1]]
  let CpxMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 4], ![0, 2]]
  let CxpMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![4, 2]]
  have hCpx : empCostateStateCrossCov X P = CpxMat := by
    ext i j
    rw [empCostateStateCrossCov_apply]
    simp_rw [hmx, hmp, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [X, P, CpxMat] <;> norm_num
  have hCxp : empStateCostateCrossCov X P = CxpMat := by
    ext i j
    rw [empStateCostateCrossCov_apply]
    simp_rw [hmx, hmp, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [X, P, CxpMat] <;> norm_num
  have hAstar : empCostateStateCrossCov X P * (empStateCovMat X)⁻¹ = AstarMat := by
    rw [hCpx, hCxx_inv, Matrix.mul_smul, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [CpxMat, AstarMat]; norm_num
  have hne :
      linearApproxCostatePaper (empStateCostateCrossCov X P) (empMeanVec X) (empMeanVec P) ≠
        linearApproxCostate (empStateCovMat X) (empCostateStateCrossCov X P)
          (empMeanVec X) (empMeanVec P) := by
    intro heq
    have hval := congrArg (fun f ↦ (f (X 0)) 0) heq
    rw [linearApproxCostatePaper_apply, linearApproxCostate_apply, hmx, hmp] at hval
    simp_rw [sub_zero, add_zero, hCxp, hAstar, toEuclideanLin_coord, Fin.sum_univ_two] at hval
    simp [X, CxpMat, AstarMat] at hval
  have hlt_xp :
      empLinearRegMSE X P (empCostateStateCrossCov X P * (empStateCovMat X)⁻¹) (empMeanVec P) <
        empLinearRegMSE X P (empStateCostateCrossCov X P) (empMeanVec P) := by
    have hsub := empLinearRegMSE_sub_opt (by decide : 0 < 4) P hCxx_pd
      (empStateCostateCrossCov X P) (empMeanVec P)
    dsimp only at hsub
    simp_rw [sub_self, norm_zero, zero_pow two_ne_zero, add_zero, hAstar, hCxp, hCxx] at hsub
    have htr : 0 < Matrix.trace ((CxpMat - AstarMat) *
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (CxpMat - AstarMat)ᵀ) := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace, Fin.sum_univ_two]
      simp_rw [Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Fin.sum_univ_two]
      simp [CxpMat, AstarMat]; norm_num
    rw [hAstar, hCxp]
    linarith
  have hlt_px :
      empLinearRegMSE X P (empCostateStateCrossCov X P * (empStateCovMat X)⁻¹) (empMeanVec P) <
        empLinearRegMSE X P (empCostateStateCrossCov X P) (empMeanVec P) := by
    have hsub := empLinearRegMSE_sub_opt (by decide : 0 < 4) P hCxx_pd
      (empCostateStateCrossCov X P) (empMeanVec P)
    dsimp only at hsub
    simp_rw [sub_self, norm_zero, zero_pow two_ne_zero, add_zero, hAstar, hCpx, hCxx] at hsub
    have htr : 0 < Matrix.trace ((CpxMat - AstarMat) *
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * (CpxMat - AstarMat)ᵀ) := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace, Fin.sum_univ_two]
      simp_rw [Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Fin.sum_univ_two]
      simp [CpxMat, AstarMat]; norm_num
    rw [hAstar, hCpx]
    linarith
  exact ⟨4, X, P, by decide, hX_inj, hCxx_pd, hne, hlt_xp, hlt_px⟩

end LinearApproximation

/-! ### 2. Gaspari--Cohn Localization Kernel and Schur/Hadamard Product -/

section GaspariCohnAndHadamard

/-- Fifth-order piecewise rational Gaspari--Cohn (1999) compactly supported correlation kernel
`C₀(|r|)`: `1` at `0`, `5 / 24` at `1`, and `0` for `2 ≤ |r|`. -/
def gaspariCohnKernel (r : ℝ) : ℝ :=
  let s := |r|
  if s ≤ 1 then
    -(1 / 4 : ℝ) * s ^ 5 + (1 / 2 : ℝ) * s ^ 4 + (5 / 8 : ℝ) * s ^ 3 - (5 / 3 : ℝ) * s ^ 2 + 1
  else if s ≤ 2 then
    (1 / 12 : ℝ) * s ^ 5 - (1 / 2 : ℝ) * s ^ 4 + (5 / 8 : ℝ) * s ^ 3 +
      (5 / 3 : ℝ) * s ^ 2 - 5 * s + 4 - (2 / 3 : ℝ) * s⁻¹
  else 0

/-- Definitional unfolding of `gaspariCohnKernel`. -/
theorem gaspariCohnKernel_def : gaspariCohnKernel = fun r : ℝ ↦
    let s := |r|
    if s ≤ 1 then
      -(1 / 4 : ℝ) * s ^ 5 + (1 / 2 : ℝ) * s ^ 4 + (5 / 8 : ℝ) * s ^ 3 - (5 / 3 : ℝ) * s ^ 2 + 1
    else if s ≤ 2 then
      (1 / 12 : ℝ) * s ^ 5 - (1 / 2 : ℝ) * s ^ 4 + (5 / 8 : ℝ) * s ^ 3 +
        (5 / 3 : ℝ) * s ^ 2 - 5 * s + 4 - (2 / 3 : ℝ) * s⁻¹
    else 0 := by
  ext r; rw [gaspariCohnKernel]

@[simp, grind =]
theorem gaspariCohnKernel_apply (r : ℝ) : gaspariCohnKernel r =
    let s := |r|
    if s ≤ 1 then
      -(1 / 4 : ℝ) * s ^ 5 + (1 / 2 : ℝ) * s ^ 4 + (5 / 8 : ℝ) * s ^ 3 - (5 / 3 : ℝ) * s ^ 2 + 1
    else if s ≤ 2 then
      (1 / 12 : ℝ) * s ^ 5 - (1 / 2 : ℝ) * s ^ 4 + (5 / 8 : ℝ) * s ^ 3 +
        (5 / 3 : ℝ) * s ^ 2 - 5 * s + 4 - (2 / 3 : ℝ) * s⁻¹
    else 0 := by
  rw [gaspariCohnKernel]

/-- Symmetry `gaspariCohnKernel (-r) = gaspariCohnKernel r`. -/
theorem gaspariCohnKernel_neg (r : ℝ) : gaspariCohnKernel (-r) = gaspariCohnKernel r := by
  simp only [gaspariCohnKernel_apply, abs_neg]

/-- Evaluation at `|r|` equals evaluation at `r`. -/
theorem gaspariCohnKernel_abs (r : ℝ) : gaspariCohnKernel |r| = gaspariCohnKernel r := by
  simp only [gaspariCohnKernel_apply, abs_abs]

/-- Normalization `gaspariCohnKernel 0 = 1`. -/
theorem gaspariCohnKernel_zero : gaspariCohnKernel 0 = 1 := by
  simp [gaspariCohnKernel_apply]

/-- Continuity matching value `gaspariCohnKernel 1 = 5 / 24`. -/
theorem gaspariCohnKernel_one : gaspariCohnKernel 1 = 5 / 24 := by
  simp [gaspariCohnKernel_apply]; norm_num

/-- Support boundary `gaspariCohnKernel 2 = 0`. -/
theorem gaspariCohnKernel_two : gaspariCohnKernel 2 = 0 := by
  simp [gaspariCohnKernel_apply]; norm_num

/-- Compact support: `gaspariCohnKernel r = 0` whenever `2 ≤ |r|`. -/
theorem gaspariCohnKernel_eq_zero_of_two_le {r : ℝ} (hr : 2 ≤ |r|) :
    gaspariCohnKernel r = 0 := by
  rw [gaspariCohnKernel_apply]
  rcases eq_or_lt_of_le hr with h2 | hgt
  · have h1 : ¬ (|r| ≤ 1) := by linarith
    have h2' : |r| ≤ 2 := by linarith
    rw [ite_eq_right h1, ite_eq_left h2', ← h2]; norm_num
  · have h1 : ¬ (|r| ≤ 1) := by linarith
    have h2' : ¬ (|r| ≤ 2) := by linarith
    rw [ite_eq_right h1, ite_eq_right h2']

private noncomputable def gcPoly1 (s : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * s ^ 5 + (1 / 2 : ℝ) * s ^ 4 + (5 / 8 : ℝ) * s ^ 3 - (5 / 3 : ℝ) * s ^ 2 + 1

private noncomputable def gcPoly2 (s : ℝ) : ℝ :=
  (1 / 12 : ℝ) * s ^ 5 - (1 / 2 : ℝ) * s ^ 4 + (5 / 8 : ℝ) * s ^ 3 +
    (5 / 3 : ℝ) * s ^ 2 - 5 * s + 4 - (2 / 3 : ℝ) * s⁻¹

private lemma gcPoly2_eq_factored {s : ℝ} (hs : s ≠ 0) :
    gcPoly2 s = (2 - s) ^ 4 * (s ^ 2 + 2 * s - 1 / 2) / (12 * s) := by
  rw [gcPoly2]; field_simp [hs]; ring

/-- Factored algebraic form on `[1, 2]`: `12 * s * C₀(s) = (2 - s)^4 * (s^2 + 2 * s - 1 / 2)`. -/
theorem gaspariCohnKernel_mul_eq_factored {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    12 * s * gaspariCohnKernel s = (2 - s) ^ 4 * (s ^ 2 + 2 * s - 1 / 2) := by
  have hs0 : 0 ≤ s := by linarith
  have hsne : s ≠ 0 := by linarith
  rw [gaspariCohnKernel_apply, abs_of_nonneg hs0]
  rcases eq_or_lt_of_le hs1 with rfl | hgt
  · norm_num
  · rw [ite_eq_right (not_le.mpr hgt), ite_eq_left hs2]
    change 12 * s * gcPoly2 s = _
    rw [gcPoly2_eq_factored hsne]
    field_simp [hsne]

/-- Continuity of `gaspariCohnKernel` on `ℝ`. -/
theorem continuous_gaspariCohnKernel : Continuous gaspariCohnKernel := by
  have h1 : Continuous gcPoly1 := by unfold gcPoly1; fun_prop
  have h2 : Continuous (fun s : ℝ ↦ gcPoly2 (max 1 s)) := by
    unfold gcPoly2
    refine (((((((continuous_const.mul ((continuous_const.max continuous_id).pow 5)).sub
      (continuous_const.mul ((continuous_const.max continuous_id).pow 4))).add
      (continuous_const.mul ((continuous_const.max continuous_id).pow 3))).add
      (continuous_const.mul ((continuous_const.max continuous_id).pow 2))).sub
      (continuous_const.mul (continuous_const.max continuous_id))).add continuous_const).sub
      (continuous_const.mul ((continuous_const.max continuous_id).inv₀ fun s ↦ by
        exact ne_of_gt (lt_of_lt_of_le one_pos (le_max_left 1 s)))))
  have hinner : Continuous (fun s : ℝ ↦
      if s ≤ 1 then gcPoly1 s else if s ≤ 2 then gcPoly2 (max 1 s) else 0) := by
    refine Continuous.if_le h1 (Continuous.if_le h2 continuous_const continuous_id continuous_const
      fun s hs ↦ ?_) continuous_id continuous_const fun s hs ↦ ?_
    · rw [hs, max_eq_right (by norm_num : (1 : ℝ) ≤ 2), gcPoly2]; norm_num
    · rw [hs, max_eq_left le_rfl, gcPoly1, gcPoly2]; norm_num
  have heq : gaspariCohnKernel = fun r ↦
      (fun s : ℝ ↦ if s ≤ 1 then gcPoly1 s else if s ≤ 2 then gcPoly2 (max 1 s) else 0) |r| := by
    ext r
    rw [gaspariCohnKernel_apply]
    dsimp only
    split_ifs with hle1 hle2
    · rfl
    · rw [max_eq_right (le_of_lt (not_le.mp hle1))]; rfl
    · rfl
  rw [heq]
  exact hinner.comp continuous_abs

private lemma antitoneOn_gcPoly1_Icc : AntitoneOn gcPoly1 (Icc 0 1) := by
  have hcont : Continuous gcPoly1 := by unfold gcPoly1; fun_prop
  have hdiff : Differentiable ℝ gcPoly1 := by unfold gcPoly1; fun_prop
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont.continuousOn
    hdiff.differentiableOn fun s hs ↦ ?_
  have hs0 : 0 ≤ s := (interior_subset hs).1
  have hs1 : s ≤ 1 := (interior_subset hs).2
  have hderiv : HasDerivAt gcPoly1
      (s * (-(5 / 4 : ℝ) * s ^ 3 + 2 * s ^ 2 + (15 / 8 : ℝ) * s - 10 / 3)) s := by
    unfold gcPoly1
    have h := ((((((hasDerivAt_pow 5 s).const_mul (-(1 / 4 : ℝ))).add
      ((hasDerivAt_pow 4 s).const_mul (1 / 2 : ℝ))).add
      ((hasDerivAt_pow 3 s).const_mul (5 / 8 : ℝ))).sub
      ((hasDerivAt_pow 2 s).const_mul (5 / 3 : ℝ))).add_const 1)
    exact h.congr_deriv (by ring)
  rw [hderiv.deriv]
  have hpoly : -(5 / 4 : ℝ) * s ^ 3 + 2 * s ^ 2 + (15 / 8 : ℝ) * s - 10 / 3 =
      -(17 / 24 : ℝ) - (15 / 8 : ℝ) * (1 - s) -
        (1 / 4 : ℝ) * (1 - s) * (3 * (1 - s ^ 2) + s * (3 - 2 * s)) := by ring
  have hnonneg : 0 ≤ (17 / 24 : ℝ) + (15 / 8 : ℝ) * (1 - s) +
      (1 / 4 : ℝ) * (1 - s) * (3 * (1 - s ^ 2) + s * (3 - 2 * s)) := by
    have h1 : 0 ≤ 1 - s := sub_nonneg.mpr hs1
    have h2 : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one s).mpr (by
      rw [abs_of_nonneg hs0]; exact hs1))
    have h3 : 0 ≤ 3 - 2 * s := by linarith
    positivity
  exact mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith)

private lemma antitoneOn_gcPoly2_Icc : AntitoneOn gcPoly2 (Icc 1 2) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 1 2) ?_ ?_ fun s hs ↦ ?_
  · unfold gcPoly2
    intro s hs
    have hsne : s ≠ 0 := by linarith [hs.1]
    exact (((((((continuousAt_const.mul (continuousAt_id.pow 5)).sub
      (continuousAt_const.mul (continuousAt_id.pow 4))).add
      (continuousAt_const.mul (continuousAt_id.pow 3))).add
      (continuousAt_const.mul (continuousAt_id.pow 2))).sub
      (continuousAt_const.mul continuousAt_id)).add continuousAt_const).sub
      (continuousAt_const.mul (continuousAt_inv₀ hsne))).continuousWithinAt
  · intro s hs
    have hsne : s ≠ 0 := by linarith [(interior_subset hs).1]
    suffices h : DifferentiableAt ℝ gcPoly2 s from h.differentiableWithinAt
    unfold gcPoly2
    exact (((((((differentiableAt_const _).mul (differentiableAt_id.pow 5)).sub
      ((differentiableAt_const _).mul (differentiableAt_id.pow 4))).add
      ((differentiableAt_const _).mul (differentiableAt_id.pow 3))).add
      ((differentiableAt_const _).mul (differentiableAt_id.pow 2))).sub
      ((differentiableAt_const _).mul differentiableAt_id)).add (differentiableAt_const _)).sub
      ((differentiableAt_const _).mul (differentiableAt_inv hsne))
  · have hs1 : 1 ≤ s := (interior_subset hs).1
    have hs2 : s ≤ 2 := (interior_subset hs).2
    have hsne : s ≠ 0 := by linarith
    have hderiv : HasDerivAt gcPoly2
        (((s - 2) ^ 3 * (5 * s ^ 3 + 6 * s ^ 2 - (3 / 2 : ℝ) * s - 1)) / (12 * s ^ 2)) s := by
      unfold gcPoly2
      have h := (((((((hasDerivAt_pow 5 s).const_mul (1 / 12 : ℝ)).sub
        ((hasDerivAt_pow 4 s).const_mul (1 / 2 : ℝ))).add
        ((hasDerivAt_pow 3 s).const_mul (5 / 8 : ℝ))).add
        ((hasDerivAt_pow 2 s).const_mul (5 / 3 : ℝ))).sub
        ((hasDerivAt_id s).const_mul (5 : ℝ))).add_const 4).sub
        ((hasDerivAt_inv hsne).const_mul (2 / 3 : ℝ))
      refine h.congr_deriv ?_
      field_simp [hsne]
      ring
    rw [hderiv.deriv]
    have hc1 : (s - 2) ^ 3 ≤ 0 := (by decide : Odd 3).pow_nonpos (sub_nonpos.mpr hs2)
    have hc2 : 0 ≤ 5 * s ^ 3 + 6 * s ^ 2 - (3 / 2 : ℝ) * s - 1 := by
      have hp1 : 1 ≤ s ^ 3 := one_le_pow₀ hs1
      have hp2 : 0 ≤ s * (4 * s - 1) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hc3 : 0 ≤ 12 * s ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc1 hc2) hc3

/-- Antitonicity of `gaspariCohnKernel` on `[0, ∞)`. -/
theorem antitoneOn_gaspariCohnKernel_Ici : AntitoneOn gaspariCohnKernel (Ici 0) := by
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, gaspariCohnKernel s = gcPoly1 s := fun s hs ↦ by
    rw [gaspariCohnKernel_apply, abs_of_nonneg hs.1, ite_eq_left hs.2]; rfl
  have h2 : ∀ s ∈ Icc (1 : ℝ) 2, gaspariCohnKernel s = gcPoly2 s := fun s hs ↦ by
    have hs0 : 0 ≤ s := by linarith [hs.1]
    rw [gaspariCohnKernel_apply, abs_of_nonneg hs0]
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · rw [ite_eq_left le_rfl]; unfold gcPoly2; norm_num
    · rw [ite_eq_right (not_le.mpr hgt), ite_eq_left hs.2]; rfl
  have h01 : AntitoneOn gaspariCohnKernel (Icc 0 1) :=
    fun x hx y hy hxy ↦ by rw [h1 x hx, h1 y hy]; exact antitoneOn_gcPoly1_Icc hx hy hxy
  have h12 : AntitoneOn gaspariCohnKernel (Icc 1 2) :=
    fun x hx y hy hxy ↦ by rw [h2 x hx, h2 y hy]; exact antitoneOn_gcPoly2_Icc hx hy hxy
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  by_cases hx1 : x ≤ 1
  · by_cases hy1 : y ≤ 1
    · exact h01 ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ hxy
    · have h1y : 1 ≤ y := le_of_lt (not_le.mp hy1)
      by_cases hy2 : y ≤ 2
      · exact (h12 ⟨le_rfl, one_le_two⟩ ⟨h1y, hy2⟩ h1y).trans
          (h01 ⟨hx0, hx1⟩ ⟨zero_le_one, le_rfl⟩ hx1)
      · have h2y : 2 ≤ |y| := by rw [abs_of_nonneg hy0]; exact le_of_lt (not_le.mp hy2)
        rw [gaspariCohnKernel_eq_zero_of_two_le h2y, ← gaspariCohnKernel_two]
        exact (h12 ⟨le_rfl, one_le_two⟩ ⟨one_le_two, le_rfl⟩ one_le_two).trans
          (h01 ⟨hx0, hx1⟩ ⟨zero_le_one, le_rfl⟩ hx1)
  · have h1x : 1 ≤ x := le_of_lt (not_le.mp hx1)
    have h1y : 1 ≤ y := h1x.trans hxy
    by_cases hx2 : x ≤ 2
    · by_cases hy2 : y ≤ 2
      · exact h12 ⟨h1x, hx2⟩ ⟨h1y, hy2⟩ hxy
      · have h2y : 2 ≤ |y| := by rw [abs_of_nonneg hy0]; exact le_of_lt (not_le.mp hy2)
        rw [gaspariCohnKernel_eq_zero_of_two_le h2y, ← gaspariCohnKernel_two]
        exact h12 ⟨h1x, hx2⟩ ⟨one_le_two, le_rfl⟩ hx2
    · have h2x : 2 ≤ |x| := by rw [abs_of_nonneg hx0]; exact le_of_lt (not_le.mp hx2)
      have h2y : 2 ≤ |y| := by rw [abs_of_nonneg hy0]; linarith
      rw [gaspariCohnKernel_eq_zero_of_two_le h2x, gaspariCohnKernel_eq_zero_of_two_le h2y]

/-- Nonnegativity `0 ≤ gaspariCohnKernel r` for all `r : ℝ`. -/
theorem gaspariCohnKernel_nonneg (r : ℝ) : 0 ≤ gaspariCohnKernel r := by
  by_cases hr : |r| ≤ 2
  · rw [← gaspariCohnKernel_abs, ← gaspariCohnKernel_two]
    exact antitoneOn_gaspariCohnKernel_Ici (abs_nonneg r) (by norm_num) hr
  · rw [gaspariCohnKernel_eq_zero_of_two_le (le_of_lt (not_le.mp hr))]

/-- Upper bound `gaspariCohnKernel r ≤ 1` for all `r : ℝ`. -/
theorem gaspariCohnKernel_le_one (r : ℝ) : gaspariCohnKernel r ≤ 1 := by
  rw [← gaspariCohnKernel_abs, ← gaspariCohnKernel_zero]
  exact antitoneOn_gaspariCohnKernel_Ici (le_refl 0) (abs_nonneg r) (abs_nonneg r)

/-- Strict positivity `0 < gaspariCohnKernel r` inside the open support `|r| < 2`. -/
theorem gaspariCohnKernel_pos_of_lt_two {r : ℝ} (hr : |r| < 2) : 0 < gaspariCohnKernel r := by
  rw [← gaspariCohnKernel_abs]
  by_cases h1 : |r| ≤ 1
  · have h524 : (0 : ℝ) < 5 / 24 := by norm_num
    rw [← gaspariCohnKernel_one] at h524
    exact h524.trans_le (antitoneOn_gaspariCohnKernel_Ici (abs_nonneg r) zero_le_one h1)
  · have h1lt : 1 < |r| := not_le.mp h1
    have hmul := gaspariCohnKernel_mul_eq_factored h1lt.le hr.le
    have hlhs : 0 < 12 * |r| * gaspariCohnKernel |r| := by
      rw [hmul]
      have ha : 0 < 2 - |r| := sub_pos.mpr hr
      have hb : 0 < |r| ^ 2 + 2 * |r| - 1 / 2 := by nlinarith
      exact mul_pos (pow_pos ha 4) hb
    exact pos_of_mul_pos_right hlhs (by positivity)

/-- Geodesic circular grid distance `min ((i - j) mod n) ((j - i) mod n)` on `Fin n`. -/
def periodicGridDist (n : ℕ) (i j : Fin n) : ℕ :=
  min ((i.val + n - j.val) % n) ((j.val + n - i.val) % n)

/-- Definitional unfolding of `periodicGridDist`. -/
theorem periodicGridDist_def (n : ℕ) (i j : Fin n) :
    periodicGridDist n i j = min ((i.val + n - j.val) % n) ((j.val + n - i.val) % n) := by
  rw [periodicGridDist]

@[simp, grind =]
theorem periodicGridDist_apply (n : ℕ) (i j : Fin n) :
    periodicGridDist n i j = min ((i.val + n - j.val) % n) ((j.val + n - i.val) % n) := by
  rw [periodicGridDist]

/-- Symmetry `periodicGridDist n i j = periodicGridDist n j i`. -/
theorem periodicGridDist_comm (n : ℕ) (i j : Fin n) :
    periodicGridDist n i j = periodicGridDist n j i := by
  rw [periodicGridDist_apply, periodicGridDist_apply, min_comm]

/-- Vanishing on the diagonal `periodicGridDist n i i = 0`. -/
theorem periodicGridDist_self (n : ℕ) (i : Fin n) : periodicGridDist n i i = 0 := by
  rw [periodicGridDist_apply, Nat.add_sub_cancel_left, Nat.mod_self, min_self]

/-- Periodic Gaspari--Cohn localization matrix on a `n`-point ring with localization radius `c`. -/
def gaspariCohnLocMat (n : ℕ) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if 0 < c then gaspariCohnKernel ((periodicGridDist n i j : ℝ) / c) else 1

/-- Definitional unfolding of `gaspariCohnLocMat`. -/
theorem gaspariCohnLocMat_def (n : ℕ) (c : ℝ) :
    gaspariCohnLocMat n c = Matrix.of fun i j ↦
      if 0 < c then gaspariCohnKernel ((periodicGridDist n i j : ℝ) / c) else 1 := by
  rw [gaspariCohnLocMat]

@[simp, grind =]
theorem gaspariCohnLocMat_apply (n : ℕ) (c : ℝ) (i j : Fin n) :
    gaspariCohnLocMat n c i j =
      if 0 < c then gaspariCohnKernel ((periodicGridDist n i j : ℝ) / c) else 1 := by
  rw [gaspariCohnLocMat, Matrix.of_apply]

/-- Symmetry of `gaspariCohnLocMat n c`. -/
theorem isSymm_gaspariCohnLocMat (n : ℕ) (c : ℝ) : (gaspariCohnLocMat n c).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, gaspariCohnLocMat_apply, periodicGridDist_comm]

/-- Unit diagonal of `gaspariCohnLocMat n c`. -/
theorem gaspariCohnLocMat_diag (n : ℕ) (c : ℝ) (i : Fin n) :
    gaspariCohnLocMat n c i i = 1 := by
  rw [gaspariCohnLocMat_apply, periodicGridDist_self]
  split_ifs <;> simp

/-- Nonnegativity of entries of `gaspariCohnLocMat n c`. -/
theorem gaspariCohnLocMat_nonneg (n : ℕ) (c : ℝ) (i j : Fin n) :
    0 ≤ gaspariCohnLocMat n c i j := by
  rw [gaspariCohnLocMat_apply]
  split_ifs
  · exact gaspariCohnKernel_nonneg _
  · exact zero_le_one

/-- Unit upper bound on entries of `gaspariCohnLocMat n c`. -/
theorem gaspariCohnLocMat_le_one (n : ℕ) (c : ℝ) (i j : Fin n) :
    gaspariCohnLocMat n c i j ≤ 1 := by
  rw [gaspariCohnLocMat_apply]
  split_ifs
  · exact gaspariCohnKernel_le_one _
  · exact le_rfl

/-- Compact support of `gaspariCohnLocMat n c`: entries vanish once `2 * c ≤ periodicGridDist`. -/
theorem gaspariCohnLocMat_eq_zero_of_le (n : ℕ) {c : ℝ} (hc : 0 < c) {i j : Fin n}
    (hdist : 2 * c ≤ (periodicGridDist n i j : ℝ)) : gaspariCohnLocMat n c i j = 0 := by
  rw [gaspariCohnLocMat_apply, ite_eq_left hc]
  apply gaspariCohnKernel_eq_zero_of_two_le
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hc.le)]
  exact (le_div_iff₀ hc).mpr hdist

/-- **Schur product theorem (PSD preservation)**: the Hadamard product `A ⊙ B` of two real
positive semidefinite matrices is positive semidefinite, via `TauCeti.posSemidef_schur_finset_prod`.
-/
theorem posSemidef_hadamard {n : Type*} {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊙ B).PosSemidef := by
  have heq : (A ⊙ B) = fun i j ↦ ∏ b ∈ (Finset.univ : Finset Bool), (if b then A else B) i j := by
    ext i j; simp [Matrix.hadamard_apply]
  rw [heq]
  exact TauCeti.posSemidef_schur_finset_prod fun b _ ↦ by cases b <;> assumption

/-- **Strict positive-definiteness preservation under Hadamard localization**: if `A` is positive
definite, `B` is positive semidefinite, and `0 < B i i` for every `i`, then `A ⊙ B` is positive
definite. -/
theorem posDef_hadamard_of_diag_pos {n : Type*} {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) (hdiag : ∀ i : n, 0 < B i i) : (A ⊙ B).PosDef := by
  classical
  have hPSD : (A ⊙ B).PosSemidef := posSemidef_hadamard hA.posSemidef hB
  refine ⟨hPSD.isHermitian, fun x hx ↦ ?_⟩
  let s : Finset n := x.support
  let As : Matrix s s ℝ := A.submatrix Subtype.val Subtype.val
  let Bs : Matrix s s ℝ := B.submatrix Subtype.val Subtype.val
  have hAs : As.PosDef := hA.submatrix Subtype.val_injective
  have hBs : Bs.PosSemidef := hB.submatrix Subtype.val
  have hPSDs : (As ⊙ Bs).PosSemidef := posSemidef_hadamard hAs.posSemidef hBs
  have hdet : 0 < (As ⊙ Bs).det :=
    lt_of_lt_of_le (mul_pos hAs.det_pos (Finset.prod_pos fun i _ ↦ hdiag i.1))
      (hAs.posSemidef.det_mul_prod_diag_le_det_hadamard hBs)
  have hPDs : (As ⊙ Bs).PosDef := hPSDs.posDef_iff_det_ne_zero.mpr hdet.ne'
  let y : s →₀ ℝ := x.subtypeDomain (· ∈ s)
  have hy : y ≠ 0 := by
    intro hy0
    apply hx
    exact (Finsupp.subtypeDomain_eq_zero_iff (p := (· ∈ s)) (fun _ hi ↦ hi)).mp hy0
  have hpos := hPDs.2 hy
  have hsum_eq :
      (y.sum fun i yi ↦ y.sum fun j yj ↦ star yi * (As ⊙ Bs) i j * yj) =
        x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (A ⊙ B) i j * xj := by
    have hinner : ∀ i' : n, ∀ yi' : ℝ,
        (y.sum fun j yj ↦ star yi' * (A ⊙ B) i' j.1 * yj) =
          x.sum fun j xj ↦ star yi' * (A ⊙ B) i' j * xj := fun i' yi' ↦
      Finsupp.sum_subtypeDomain_index (p := (· ∈ s))
        (h := fun j xj ↦ star yi' * (A ⊙ B) i' j * xj) (fun _ hi ↦ hi)
    change (y.sum fun i yi ↦ y.sum fun j yj ↦ star yi * (A ⊙ B) i.1 j.1 * yj) = _
    simp_rw [hinner]
    exact Finsupp.sum_subtypeDomain_index (p := (· ∈ s))
      (h := fun i xi ↦ x.sum fun j xj ↦ star xi * (A ⊙ B) i j * xj) (fun _ hi ↦ hi)
  rw [← hsum_eq]
  exact hpos

/-- Hadamard localization preserves positive definiteness of `inflatedStateCovMat σ X` whenever
`0 < σ`, `ρ.PosSemidef`, and `∀ i, 0 < ρ i i`. -/
theorem posDef_hadamard_inflatedStateCovMat {M dx : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {ρ : Matrix (Fin dx) (Fin dx) ℝ} (hρ : ρ.PosSemidef) (hdiag : ∀ i : Fin dx, 0 < ρ i i)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) : (inflatedStateCovMat σ X ⊙ ρ).PosDef :=
  posDef_hadamard_of_diag_pos (posDef_inflatedStateCovMat hσ X) hρ hdiag

end GaspariCohnAndHadamard

/-! ### 3. Multiplicative Covariance Inflation -/

section MultiplicativeInflation

variable {M dx dy : ℕ}

/-- Multiplicative ensemble inflation `X i ↦ m^x + γInf • (X i - m^x)`. -/
def multInflateEnsemble (γInf : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    Fin M → EuclideanSpace ℝ (Fin dx) :=
  fun i ↦ empMeanVec X + γInf • (X i - empMeanVec X)

/-- Definitional unfolding of `multInflateEnsemble`. -/
theorem multInflateEnsemble_def (γInf : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    multInflateEnsemble γInf X = fun i ↦ empMeanVec X + γInf • (X i - empMeanVec X) := by
  ext i j; rw [multInflateEnsemble]

@[simp, grind =]
theorem multInflateEnsemble_apply (γInf : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx)) (i : Fin M) :
    multInflateEnsemble γInf X i = empMeanVec X + γInf • (X i - empMeanVec X) := by
  rw [multInflateEnsemble]

/-- Coordinatewise bridge between `multInflateEnsemble` and `ProbabilityTheory.inflateEnsemble`. -/
theorem multInflateEnsemble_eq_inflateEnsemble (γInf : ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (i : Fin M) (j : Fin dx) :
    (multInflateEnsemble γInf X i) j = inflateEnsemble γInf (fun k l ↦ (X k) l) i j := by
  rw [multInflateEnsemble_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
    inflateEnsemble_apply, empMeanVec_eq_ensembleMean]

/-- Ensemble mean invariance under multiplicative inflation for `0 < M`. -/
theorem empMeanVec_multInflateEnsemble (hM : 0 < M) (γInf : ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empMeanVec (multInflateEnsemble γInf X) = empMeanVec X := by
  ext j
  rw [empMeanVec_eq_ensembleMean, empMeanVec_eq_ensembleMean]
  simp_rw [multInflateEnsemble_eq_inflateEnsemble]
  exact congrFun (ensembleMean_inflateEnsemble hM γInf fun k l ↦ (X k) l) j

/-- Quadratic empirical state covariance scaling `C^{xx}(Infl_γ X) = γ² C^{xx}(X)` for
`0 < M`. -/
theorem empStateCovMat_multInflateEnsemble (hM : 0 < M) (γInf : ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empStateCovMat (multInflateEnsemble γInf X) = (γInf ^ 2) • empStateCovMat X := by
  ext i j
  simp only [empStateCovMat_apply, empMeanVec_multInflateEnsemble hM, Matrix.smul_apply,
    smul_eq_mul, multInflateEnsemble_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    add_sub_cancel_left]
  rw [← mul_assoc, mul_comm (γInf ^ 2), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Linear-observation cross-covariance scaling under multiplicative inflation for `0 < M`. -/
theorem empCrossCovMat_linear_multInflateEnsemble (hM : 0 < M) (γInf : ℝ)
    (H : Matrix (Fin dy) (Fin dx) ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empCrossCovMat (fun x ↦ Matrix.toEuclideanLin H x) (multInflateEnsemble γInf X) =
      (γInf ^ 2) • empCrossCovMat (fun x ↦ Matrix.toEuclideanLin H x) X := by
  rw [empCrossCovMat_toEuclideanLin, empStateCovMat_multInflateEnsemble hM, Matrix.smul_mul,
    ← empCrossCovMat_toEuclideanLin]

/-- Linear costate-state cross-covariance scaling `C^{px}(Infl_γ X, P) = γ C^{px}(X, P)` for
`0 < M`. -/
theorem empCostateStateCrossCov_multInflateEnsemble (hM : 0 < M) (γInf : ℝ)
    (X P : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empCostateStateCrossCov (multInflateEnsemble γInf X) P =
      γInf • empCostateStateCrossCov X P := by
  ext i j
  simp only [empCostateStateCrossCov_apply, empMeanVec_multInflateEnsemble hM, Matrix.smul_apply,
    smul_eq_mul, multInflateEnsemble_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    add_sub_cancel_left]
  rw [← mul_assoc, mul_comm γInf, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Linear state-costate cross-covariance scaling `C^{xp}(Infl_γ X, P) = γ C^{xp}(X, P)` for
`0 < M`. -/
theorem empStateCostateCrossCov_multInflateEnsemble (hM : 0 < M) (γInf : ℝ)
    (X P : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empStateCostateCrossCov (multInflateEnsemble γInf X) P =
      γInf • empStateCostateCrossCov X P := by
  ext i j
  have h := congrFun (congrFun (empCostateStateCrossCov_multInflateEnsemble hM γInf X P) j) i
  simpa only [empCostateStateCrossCov_eq_transpose, Matrix.transpose_apply,
    Matrix.transpose_smul, Matrix.smul_apply] using h

/-- Strict directional variance growth under multiplicative inflation with `1 < γInf` (`0 < M`). -/
theorem lt_dotProduct_empStateCovMat_multInflateEnsemble (hM : 0 < M) {γInf : ℝ}
    (hγ : 1 < γInf) (X : Fin M → EuclideanSpace ℝ (Fin dx)) {v : Fin dx → ℝ}
    (hv : 0 < dotProduct v ((empStateCovMat X).mulVec v)) :
    dotProduct v ((empStateCovMat X).mulVec v) <
      dotProduct v ((empStateCovMat (multInflateEnsemble γInf X)).mulVec v) := by
  rw [empStateCovMat_multInflateEnsemble hM, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact lt_mul_of_one_lt_left hv (one_lt_pow₀ hγ two_ne_zero)

/-- Multiplicative inflation preserves strict positive definiteness of `empStateCovMat` whenever
`0 < M` and `γInf ≠ 0`. -/
theorem posDef_empStateCovMat_multInflateEnsemble (hM : 0 < M) {γInf : ℝ} (hγ : γInf ≠ 0)
    {X : Fin M → EuclideanSpace ℝ (Fin dx)} (hX : (empStateCovMat X).PosDef) :
    (empStateCovMat (multInflateEnsemble γInf X)).PosDef := by
  rw [empStateCovMat_multInflateEnsemble hM]
  exact hX.smul (sq_pos_of_ne_zero hγ)

end MultiplicativeInflation

end Papers.arxiv_2510_00937
