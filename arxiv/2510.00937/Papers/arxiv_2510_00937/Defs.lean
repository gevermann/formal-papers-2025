module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Opper, Sebastian Reich, "Digital
   Twins: McKean--Pontryagin Control for Partially Observed Physical Twins", arXiv:2510.00937
   (v3), https://arxiv.org/abs/2510.00937v3. Original paper copyright (c) 2026 by the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Calculus.JacobianHessian.Matrices
public import PaperLib.Analysis.Calculus.VectorCalculus.Operators
public import PaperLib.Optimization.Control.DiffusionGeneratorDuality
public import PaperLib.Probability.Control.ExitTimeVerification
public import PaperLib.Probability.Filtering.EnsembleFilter
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.PathwiseFlow
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Digital Twins: Differential Operators, Controlled Twins, Ensemble Moments, and Hamiltonians

Foundational definitions and calculus identities for McKean--Pontryagin stochastic optimal control
of partially observed physical twins on finite-dimensional Euclidean state, control, and
observation spaces (`EuclideanSpace ℝ (Fin dx)`, `EuclideanSpace ℝ (Fin du)`,
`EuclideanSpace ℝ (Fin dy)`):

1. **Euclidean matrix and differential operators**: Frobenius inner product `frobeniusInner`
   ($A : B$), coordinate Jacobian matrix `euclideanJacobianMat` ($D_x F$), Euclidean divergence
   `euclideanDiv` ($\nabla_x \cdot F$), logarithmic score drift `scoreDrift`
   ($\beta^{\mathrm{SOC}} = \frac{1}{2}\Sigma \nabla \log \pi$), Fokker--Planck and Liouville
   operators `fokkerPlanckRHS` and `liouvilleRHS` with their exact probability-flow equivalence,
   scalar and vector diffusion generators `diffusionGenScalar` and `diffusionGenVec`
   ($\mathcal{L}_\beta$), and the third-order Schwarz-symmetry identity linking
   $\frac{1}{2}\nabla(\nabla \cdot (\Sigma \psi)) + (D_x \psi)^\top \beta$ to
   $\mathcal{L}_\beta \psi$ for conservative co-state fields $\psi = \nabla v$.
2. **Physical twin SDE, discounted cost, and observation models**: controlled drift
   `twinControlledDrift`, pathwise controlled SDE solutions `SolvesTwinSDEOn` bridged to
   `ProbabilityTheory.SolvesAdditiveIntegralEqOn` and `ProbabilityTheory.pathwiseFlow`, infinite
   horizon discounted running, pathwise, and expected costs `twinRunningTotalCost`, `twinPathCost`,
   and `twinExpectedCost` with nonnegativity and uniform discounted bounds, certainty-equivalence
   control `certaintyEquivControl`, discrete noisy measurements `discreteObsSample`, and continuous
   observation integral trajectories `SolvesContObsOn`.
3. **Measure-level and empirical $M$-particle moments with covariance inflation**: measure moments
   `lawMean`, `lawObsMean`, `lawCrossCov`, and `lawStateCov`, finite-ensemble moments `empMeanVec`,
   `empObsMeanVec`, `empCrossCovMat`, `empStateCovMat`, and additive inflation
   `inflatedStateCovMat` bridged to `ProbabilityTheory.ensembleMean` and
   `ProbabilityTheory.centeredEnsembleCov`, linear-observation cross-covariance factorizations
   $C^{xh} = C^{xx} H^\top$, and strict positive definiteness and invertibility under inflation
   $\sigma > 0$.
4. **Partially observed McKean--Pontryagin Hamiltonian and open-loop control**: pointwise
   Hamiltonian density `dtHamiltonianDensity`, label-integrated Hamiltonian
   `dtIntegratedHamiltonian`, and open-loop control `dtOpenLoopControl`, together with control and
   co-state gradient identities and measure-pushforward invariance under $P_t(a) = \psi_t(X_t(a))$.

## Main declarations

* `frobeniusInner`, `euclideanJacobianMat`,
  `euclideanDiv`, `scoreDrift`,
  `fokkerPlanckRHS`, `liouvilleRHS`,
  `fokkerPlanckRHS_eq_liouvilleRHS_sub_scoreDrift`,
  `diffusionGenScalar`, `diffusionGenVec`,
  `smul_gradient_euclideanDiv_add_jacobian_eq_diffusionGenVec`.
* `twinControlledDrift`, `SolvesTwinSDEOn`,
  `twinRunningTotalCost`, `twinPathCost`,
  `twinExpectedCost`, `certaintyEquivControl`,
  `discreteObsSample`, `SolvesContObsOn`.
* `lawMean`, `lawObsMean`, `lawCrossCov`,
  `lawStateCov`, `empMeanVec`,
  `empObsMeanVec`, `empCrossCovMat`,
  `empStateCovMat`, `inflatedStateCovMat`,
  `posDef_inflatedStateCovMat`,
  `isUnit_det_inflatedStateCovMat`.
* `dtHamiltonianDensity`, `dtIntegratedHamiltonian`,
  `dtOpenLoopControl`.

## Source correspondence

From `main_JCP_DT.tex` (`arXiv:2510.00937v3`):
* Section 1 (`\label{eq:FSDE}`, certainty-equivalence display):
  `twinControlledDrift`, `SolvesTwinSDEOn`, `twinRunningTotalCost`, `twinPathCost`,
  `twinExpectedCost`, `certaintyEquivControl`, `discreteObsSample`.
* Section `\label{sec:EnKF}`: `SolvesContObsOn`, `lawMean`,
  `lawObsMean`, `lawCrossCov`, `lawStateCov`.
* Section `\label{sec:SOC}` (Frobenius product $A : B$):
  `frobeniusInner`, `scoreDrift`, `fokkerPlanckRHS`, `liouvilleRHS`,
  `fokkerPlanckRHS_eq_liouvilleRHS_sub_scoreDrift`.
* Section `\label{sec:McKean--Pontryagin}`: `euclideanJacobianMat`, `euclideanDiv`,
  `diffusionGenScalar`,
  `diffusionGenVec`, `smul_gradient_euclideanDiv_add_jacobian_eq_diffusionGenVec`,
  `dtHamiltonianDensity`, `dtIntegratedHamiltonian`, `dtOpenLoopControl`.
* Section `\label{sec:implementation}` (`\label{eq:inflation}` and ensemble moment displays):
  `empMeanVec`, `empObsMeanVec`, `empCrossCovMat`, `empStateCovMat`, `inflatedStateCovMat`.

## Formalization notes

* In Section `\label{sec:implementation}`, the displayed empirical cross-covariance formula for
  $C_t^{xh}$ omits the particle superscript $(i)$ on $X_t$; `empCrossCovMat` evaluates each
  particle $X_k$ explicitly.
* In Section `\label{sec:implementation}`, the displayed empirical
  control omits the leading minus sign from `\label{eq:openU}`; `dtOpenLoopControl` retains the
  minus sign of `\label{eq:openU}` and `\label{eq:openU2}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_00937

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient Matrix NNReal RealInnerProductSpace

/-! ### Section 1: Euclidean Matrix and Differential Operators -/

section FrobeniusInner
variable {m n d : ℕ}

/-- Frobenius inner product `A : B = ∑ i, ∑ j, A i j * B i j` of two real `m × n` matrices. -/
def frobeniusInner (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ := ∑ i : Fin m, ∑ j : Fin n, A i j * B i j
@[grind =] theorem frobeniusInner_apply (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner A B = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by rw [frobeniusInner]

/-- Symmetry `A : B = B : A` of `frobeniusInner`. -/
theorem frobeniusInner_comm (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner A B = frobeniusInner B A := by
  simp only [frobeniusInner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Trace representation `A : B = tr(Aᵀ B)` of `frobeniusInner`. -/
theorem frobeniusInner_eq_trace_transpose_mul (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner A B = Matrix.trace (Aᵀ * B) := by
  rw [frobeniusInner_apply, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Trace representation `A : B = tr(A Bᵀ)` of `frobeniusInner`. -/
theorem frobeniusInner_eq_trace_mul_transpose (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInner A B = Matrix.trace (A * Bᵀ) := by
  rw [frobeniusInner_apply, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- For a symmetric `d × d` matrix `A`, `A : B = tr(A B)`. -/
theorem frobeniusInner_eq_trace_mul_of_isSymm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (B : Matrix (Fin d) (Fin d) ℝ) : frobeniusInner A B = Matrix.trace (A * B) := by
  rw [frobeniusInner_eq_trace_transpose_mul, hA.eq]

/-- Nonnegativity `0 ≤ A : A` of the Frobenius inner product of any matrix with itself. -/
theorem frobeniusInner_self_nonneg (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobeniusInner A A := by
  rw [frobeniusInner_apply]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Nonnegativity `0 ≤ A : B` of the Frobenius inner product of two positive semidefinite
`d × d` real matrices. -/
theorem frobeniusInner_posSemidef_nonneg {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ frobeniusInner A B := by
  obtain ⟨k, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  have hentry : ∀ i j : Fin d,
      (∑ r : Fin k, Matrix.vecMulVec (v r) (star (v r))) i j = ∑ r : Fin k, v r i * v r j := by
    intro i j; rw [Matrix.sum_apply]; simp only [Matrix.vecMulVec_apply, star_trivial]
  have hrew : frobeniusInner (∑ r : Fin k, Matrix.vecMulVec (v r) (star (v r))) B =
      ∑ r : Fin k, dotProduct (v r) (B.mulVec (v r)) := by
    rw [frobeniusInner_apply]
    simp_rw [hentry, Finset.sum_mul]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew]
  exact Finset.sum_nonneg fun r _ ↦ by simpa using hB.dotProduct_mulVec_nonneg (v r)

end FrobeniusInner

section EuclideanCalculus
variable {m n d : ℕ}

private abbrev euclProj {k : ℕ} (i : Fin k) : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin k ↦ ℝ) i

private lemma euclidean_coord_eq_inner_single (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    v i = ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by simp [EuclideanSpace.inner_single_right]

private lemma toEuclideanLin_apply_coord (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (Matrix.toEuclideanLin A v) i = ∑ j : Fin n, A i j * v j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma inner_toEuclideanLin_eq_transpose (A : Matrix (Fin m) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) :
    ⟪p, Matrix.toEuclideanLin A u⟫_ℝ = ⟪Matrix.toEuclideanLin Aᵀ p, u⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_coord,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hasGradientAt_coord (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z i)
      (EuclideanSpace.single i (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (euclProj i).hasFDerivAt.congr_fderiv ?_
  ext v; simp [euclProj, EuclideanSpace.inner_single_left]

private lemma gradient_coord (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) x = EuclideanSpace.single i (1 : ℝ) :=
  (hasGradientAt_coord i x).gradient

private lemma hessianMatrix_coord (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) x = 0 := by
  ext j k
  have hf : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) = fun _ ↦ euclProj i :=
    funext fun z ↦ (euclProj i).hasFDerivAt.fderiv
  rw [hessianMatrix_apply, hf, fderiv_const_apply]; simp

/-- Coordinate Jacobian matrix `(D_x F(x))ᵢⱼ = (fderiv ℝ F x eⱼ)ᵢ` of a map between Euclidean
spaces. -/
def euclideanJacobianMat (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ F x (EuclideanSpace.single j 1)) i
@[grind =] theorem euclideanJacobianMat_apply
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    euclideanJacobianMat F x i j = (fderiv ℝ F x (EuclideanSpace.single j 1)) i := by
  rw [euclideanJacobianMat, Matrix.of_apply]

/-- Bridge identifying `euclideanJacobianMat` with `CalculusMatrix.euclideanJacobianMat`. -/
theorem euclideanJacobianMat_eq_calculusMatrix
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanJacobianMat F x = CalculusMatrix.euclideanJacobianMat F x := by
  ext i j; rw [euclideanJacobianMat_apply, CalculusMatrix.euclideanJacobianMat_apply]

/-- Action of `Matrix.toEuclideanLin (euclideanJacobianMat F x)` on any vector `v` recovers
`fderiv ℝ F x v`. -/
@[simp] theorem toEuclideanLin_euclideanJacobianMat
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (euclideanJacobianMat F x) v = fderiv ℝ F x v := by
  ext i; rw [toEuclideanLin_apply_coord]
  have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    change v k = (euclProj k) (∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ))
    rw [map_sum]; simp [euclProj, PiLp.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp only [ContinuousLinearMap.map_smul]
  change _ = (euclProj i) (∑ j : Fin n, v j • fderiv ℝ F x (EuclideanSpace.single j 1))
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [euclProj, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, euclideanJacobianMat_apply,
    mul_comm]

/-- When `F` is differentiable at `x`, `F` has Fréchet derivative given by the continuous linear map
associated with `euclideanJacobianMat F x`. -/
theorem hasFDerivAt_toEuclideanLin_euclideanJacobianMat
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) :
    HasFDerivAt F (Matrix.toEuclideanLin (euclideanJacobianMat F x)).toContinuousLinearMap x :=
  hF.hasFDerivAt.congr_fderiv <| ContinuousLinearMap.ext fun v ↦
    (toEuclideanLin_euclideanJacobianMat F x v).symm

/-- Gradient of `z ↦ ⟪p, F z⟫_ℝ` with constant `p`: when `F` is differentiable at `x`,
`∇(z ↦ ⟪p, F z⟫_ℝ)(x) = (D_x F(x))ᵀ p`. -/
theorem gradient_inner_const_left {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (p : EuclideanSpace ℝ (Fin m)) (hF : DifferentiableAt ℝ F x) :
    gradient (fun z ↦ ⟪p, F z⟫_ℝ) x = Matrix.toEuclideanLin (euclideanJacobianMat F x)ᵀ p := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((innerSL ℝ p).hasFDerivAt.comp x hF.hasFDerivAt).congr_fderiv ?_
  ext w; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, toDual_apply_apply]
  rw [← toEuclideanLin_euclideanJacobianMat F x w, inner_toEuclideanLin_eq_transpose]

/-- For `g : ℝᵈ → ℝ` twice continuously differentiable at `x`, the Jacobian of `gradient g` at `x`
equals `hessianMatrix g x`. -/
theorem euclideanJacobianMat_gradient_eq_hessianMatrix
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hg : ContDiffAt ℝ 2 g x) :
    euclideanJacobianMat (gradient g) x = hessianMatrix g x := by
  ext i j
  rw [euclideanJacobianMat_apply, TauCeti.fderiv_gradient, TauCeti.hessianOperator_single_apply hg,
    hessianMatrix_apply]

/-- For `g : ℝᵈ → ℝ` twice continuously differentiable at `x`, the Jacobian of `gradient g` at `x`
is symmetric. -/
theorem isSymm_euclideanJacobianMat_gradient
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hg : ContDiffAt ℝ 2 g x) :
    (euclideanJacobianMat (gradient g) x).IsSymm := by
  rw [euclideanJacobianMat_gradient_eq_hessianMatrix hg]; exact hessianMatrix_transpose hg

/-- Euclidean divergence `∇_x · F(x) = ∑ i, (fderiv ℝ F x eᵢ)ᵢ = tr(D_x F(x))` of a vector field
on `EuclideanSpace ℝ (Fin d)`. -/
def euclideanDiv (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (fderiv ℝ F x (EuclideanSpace.single i 1)) i
@[grind =] theorem euclideanDiv_apply
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv F x = ∑ i : Fin d, (fderiv ℝ F x (EuclideanSpace.single i 1)) i := by
  rw [euclideanDiv]

/-- Bridge identifying `euclideanDiv` with `EuclideanSpace.divergence`. -/
theorem euclideanDiv_eq_divergence
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv F x = EuclideanSpace.divergence F x := by
  rw [euclideanDiv_apply, EuclideanSpace.divergence_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [EuclideanSpace.coordPartialDeriv_def]

/-- Divergence equals the trace of the coordinate Jacobian matrix: `∇_x · F(x) = tr(D_x F(x))`. -/
theorem euclideanDiv_eq_trace_jacobian
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv F x = Matrix.trace (euclideanJacobianMat F x) := by
  simp only [euclideanDiv_apply, Matrix.trace, Matrix.diag_apply, euclideanJacobianMat_apply]

/-- Divergence of a constant vector field vanishes. -/
theorem euclideanDiv_const (c x : EuclideanSpace ℝ (Fin d)) : euclideanDiv (fun _ ↦ c) x = 0 := by
  simp [euclideanDiv_apply, fderiv_const_apply]

/-- Divergence commutes with negation. -/
theorem euclideanDiv_neg (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : euclideanDiv (fun z ↦ -F z) x = -euclideanDiv F x := by
  have hneg : (fun z ↦ -F z) = -F := rfl
  simp [euclideanDiv_apply, hneg, fderiv_neg, Finset.sum_neg_distrib]

/-- Divergence commutes with constant scalar multiplication. -/
theorem euclideanDiv_const_smul (r : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanDiv (fun z ↦ r • F z) x = r * euclideanDiv F x := by
  have hsmul : (fun z ↦ r • F z) = r • F := rfl
  simp [euclideanDiv_apply, hsmul, fderiv_const_smul_field, Finset.mul_sum]

/-- Additivity of `euclideanDiv` on vector fields differentiable at `x`. -/
theorem euclideanDiv_add {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    euclideanDiv (fun z ↦ F z + G z) x = euclideanDiv F x + euclideanDiv G x := by
  have hadd : (fun z ↦ F z + G z) = F + G := rfl
  simp [euclideanDiv_apply, hadd, fderiv_add hF hG, Finset.sum_add_distrib]

/-- Subtractivity of `euclideanDiv` on vector fields differentiable at `x`. -/
theorem euclideanDiv_sub {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    euclideanDiv (fun z ↦ F z - G z) x = euclideanDiv F x - euclideanDiv G x := by
  have hsub : (fun z ↦ F z - G z) = F - G := rfl
  simp [euclideanDiv_apply, hsub, fderiv_sub hF hG, Finset.sum_sub_distrib]

/-- Product rule `∇_x · (ρ F)(x) = ⟪∇ ρ(x), F(x)⟫_ℝ + ρ(x) (∇_x · F(x))` for a scalar field `ρ`
and vector field `F` differentiable at `x`. -/
theorem euclideanDiv_smul {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hρ : DifferentiableAt ℝ ρ x) (hF : DifferentiableAt ℝ F x) :
    euclideanDiv (fun z ↦ ρ z • F z) x = ⟪gradient ρ x, F x⟫_ℝ + ρ x * euclideanDiv F x := by
  have hderiv : HasFDerivAt (fun z ↦ ρ z • F z)
      (ρ x • fderiv ℝ F x + (fderiv ℝ ρ x).smulRight (F x)) x :=
    hρ.hasFDerivAt.smul hF.hasFDerivAt
  rw [euclideanDiv_apply, hderiv.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← euclideanDiv_apply]
  rw [add_comm]; congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inner_gradient_left (f := ρ) (x := x) (y := EuclideanSpace.single i 1),
    ← euclidean_coord_eq_inner_single (gradient ρ x) i, mul_comm]

/-- For a differentiable vector field `F : ℝᵈ → ℝᵈ`, `∇_x · (S F)(x) = Sᵀ : D_x F(x)`. -/
theorem euclideanDiv_toEuclideanLin_eq_frobeniusInner_transpose (S : Matrix (Fin d) (Fin d) ℝ)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F x) :
    euclideanDiv (fun z ↦ Matrix.toEuclideanLin S (F z)) x =
      frobeniusInner Sᵀ (euclideanJacobianMat F x) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin S).toContinuousLinearMap
  have hcomp : HasFDerivAt (fun z ↦ Matrix.toEuclideanLin S (F z)) (L.comp (fderiv ℝ F x)) x :=
    L.hasFDerivAt.comp x hF.hasFDerivAt
  rw [euclideanDiv_apply, hcomp.fderiv, frobeniusInner_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (Matrix.toEuclideanLin S (fderiv ℝ F x (EuclideanSpace.single i 1))) i = _
  rw [toEuclideanLin_apply_coord]; simp only [Matrix.transpose_apply, euclideanJacobianMat_apply]

/-- For a symmetric matrix `S` and vector field `F` differentiable at `x`,
`∇_x · (S F)(x) = S : D_x F(x)`. -/
theorem euclideanDiv_toEuclideanLin_eq_frobeniusInner {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) :
    euclideanDiv (fun z ↦ Matrix.toEuclideanLin S (F z)) x =
      frobeniusInner S (euclideanJacobianMat F x) := by
  rw [euclideanDiv_toEuclideanLin_eq_frobeniusInner_transpose S hF, hS.eq]

/-- Divergence of `z ↦ S ∇g(z)` at a `C²` point `x` equals `S : D_x² g(x)`. -/
theorem euclideanDiv_toEuclideanLin_gradient (S : Matrix (Fin d) (Fin d) ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hg : ContDiffAt ℝ 2 g x) :
    euclideanDiv (fun z ↦ Matrix.toEuclideanLin S (gradient g z)) x =
      frobeniusInner S (hessianMatrix g x) := by
  rw [euclideanDiv_toEuclideanLin_eq_frobeniusInner_transpose S
    hg.hasFDerivAt_gradient.differentiableAt,
    euclideanJacobianMat_gradient_eq_hessianMatrix hg,
    frobeniusInner_eq_trace_transpose_mul, Matrix.transpose_transpose,
    ← hessianMatrix_transpose hg, ← frobeniusInner_eq_trace_mul_transpose]
  rw [hessianMatrix_transpose hg]

/-- Score-based deterministic drift `β^SOC(x) = (1 / 2) S ∇_x log π(x)`. -/
def scoreDrift (S : Matrix (Fin d) (Fin d) ℝ) (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / 2 : ℝ) • Matrix.toEuclideanLin S (gradient (fun z ↦ Real.log (π z)) x)
@[grind =] theorem scoreDrift_apply (S : Matrix (Fin d) (Fin d) ℝ)
    (π : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scoreDrift S π x =
      (1 / 2 : ℝ) • Matrix.toEuclideanLin S (gradient (fun z ↦ Real.log (π z)) x) := by
  rw [scoreDrift]

section
open PaperLib

/-- Bridge identifying `scoreDrift` with `EuclideanGeometry.scoreDrift`. -/
theorem scoreDrift_eq_euclideanGeometry (S : Matrix (Fin d) (Fin d) ℝ)
    (π : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scoreDrift S π x = EuclideanGeometry.scoreDrift S π x := by
  rw [scoreDrift_apply, PaperLib.EuclideanGeometry.scoreDrift_apply]
  ext i
  rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    toEuclideanLin_apply_coord, _root_.EuclideanGeometry.matVecMul_apply]

end

/-- Logarithmic gradient identity `∇(log ∘ π)(x) = π(x)⁻¹ • ∇π(x)` when `π` is differentiable at
`x` and `0 < π x`. -/
theorem gradient_log_comp {π : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hπ : DifferentiableAt ℝ π x) (hpos : 0 < π x) :
    gradient (fun z ↦ Real.log (π z)) x = (π x)⁻¹ • gradient π x :=
  ((Real.hasDerivAt_log hpos.ne').comp_hasGradientAt hπ.hasGradientAt).gradient

/-- Density-weighted score identity `π(x) • β^SOC(x) = (1 / 2) • S ∇π(x)` when `π` is
differentiable at `x` and `0 < π x`. -/
theorem smul_scoreDrift_eq {S : Matrix (Fin d) (Fin d) ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hπ : DifferentiableAt ℝ π x) (hpos : 0 < π x) :
    π x • scoreDrift S π x = (1 / 2 : ℝ) • Matrix.toEuclideanLin S (gradient π x) := by
  rw [scoreDrift_apply, gradient_log_comp hπ hpos, LinearMap.map_smul, smul_smul, smul_smul]
  congr 1; field_simp [hpos.ne']

/-- Right-hand side `-∇_x · (π μ) + (1 / 2) ∇_x · (S ∇π)` of the Fokker--Planck equation. -/
def fokkerPlanckRHS (S : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (π : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -euclideanDiv (fun z ↦ π z • μ z) x +
    (1 / 2 : ℝ) * euclideanDiv (fun z ↦ Matrix.toEuclideanLin S (gradient π z)) x
@[grind =] theorem fokkerPlanckRHS_apply (S : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (π : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckRHS S μ π x = -euclideanDiv (fun z ↦ π z • μ z) x +
      (1 / 2 : ℝ) * euclideanDiv (fun z ↦ Matrix.toEuclideanLin S (gradient π z)) x := by
  rw [fokkerPlanckRHS]

/-- Right-hand side `-∇_x · (π v)` of the deterministic Liouville continuity equation. -/
def liouvilleRHS (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (π : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -euclideanDiv (fun z ↦ π z • v z) x
@[grind =] theorem liouvilleRHS_apply
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (π : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    liouvilleRHS v π x = -euclideanDiv (fun z ↦ π z • v z) x := by rw [liouvilleRHS]

/-- **Fokker--Planck to Liouville probability-flow equivalence**: for any `C²` strictly positive
density `π` and differentiable drift `μ`, the Fokker--Planck operator with drift `μ` and diffusion
`S` coincides pointwise with the Liouville operator driven by `μ - scoreDrift S π`. -/
theorem fokkerPlanckRHS_eq_liouvilleRHS_sub_scoreDrift (S : Matrix (Fin d) (Fin d) ℝ)
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ : ContDiff ℝ 2 π) (hμ : Differentiable ℝ μ) (hpos : ∀ z, 0 < π z)
    (x : EuclideanSpace ℝ (Fin d)) :
    fokkerPlanckRHS S μ π x = liouvilleRHS (fun z ↦ μ z - scoreDrift S π z) π x := by
  have hflux : (fun z ↦ π z • (μ z - scoreDrift S π z)) =
      fun z ↦ π z • μ z - (1 / 2 : ℝ) • Matrix.toEuclideanLin S (gradient π z) := by
    ext z i
    have hπz : DifferentiableAt ℝ π z := (hπ.contDiffAt (x := z)).differentiableAt (by norm_num)
    rw [smul_sub, smul_scoreDrift_eq hπz (hpos z)]
  have hπx : DifferentiableAt ℝ π x := (hπ.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hd1 : DifferentiableAt ℝ (fun z ↦ π z • μ z) x := hπx.smul (hμ x)
  have hd2 : DifferentiableAt ℝ
      (fun z ↦ (1 / 2 : ℝ) • Matrix.toEuclideanLin S (gradient π z)) x := by
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (Matrix.toEuclideanLin S).toContinuousLinearMap
    exact (L.differentiableAt.comp x
      (hπ.contDiffAt (x := x)).hasFDerivAt_gradient.differentiableAt).const_smul (1 / 2 : ℝ)
  rw [liouvilleRHS_apply, hflux, euclideanDiv_sub hd1 hd2, euclideanDiv_const_smul,
    fokkerPlanckRHS_apply]
  ring

/-- Scalar second-order diffusion generator
`(ℒ_β g)(x) = ⟪β(x), ∇g(x)⟫_ℝ + (1 / 2) (S : D_x² g)`. -/
def diffusionGenScalar (S : Matrix (Fin d) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪β x, gradient g x⟫_ℝ + (1 / 2 : ℝ) * frobeniusInner S (hessianMatrix g x)
@[grind =] theorem diffusionGenScalar_apply (S : Matrix (Fin d) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    diffusionGenScalar S β g x =
      ⟪β x, gradient g x⟫_ℝ + (1 / 2 : ℝ) * frobeniusInner S (hessianMatrix g x) := by
  rw [diffusionGenScalar]

end EuclideanCalculus

section DiffusionGenVec
variable {d m : ℕ}

/-- Componentwise vector-valued diffusion generator `((ℒ_β ψ)(x))ᵢ = ℒ_β (z ↦ (ψ z)ᵢ)(x)`. -/
def diffusionGenVec (S : Matrix (Fin d) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ diffusionGenScalar S β (fun z ↦ (ψ z) i) x
@[grind =] theorem diffusionGenVec_apply (S : Matrix (Fin d) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    (diffusionGenVec S β ψ x) i = diffusionGenScalar S β (fun z ↦ (ψ z) i) x := by
  rw [diffusionGenVec]

/-- Applying `diffusionGenVec S β` to the identity map recovers the drift `β x`. -/
@[simp] theorem diffusionGenVec_id (S : Matrix (Fin d) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    diffusionGenVec S β id x = β x := by
  ext i; rw [diffusionGenVec_apply, diffusionGenScalar_apply]
  change ⟪β x, gradient (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) x⟫_ℝ +
    (1 / 2 : ℝ) * frobeniusInner S (hessianMatrix (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) x) =
    (β x) i
  rw [gradient_coord, hessianMatrix_coord, ← euclidean_coord_eq_inner_single, frobeniusInner_apply]
  simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]

/-- Applying `diffusionGenVec S β` to a constant vector field yields `0`. -/
@[simp] theorem diffusionGenVec_const (S : Matrix (Fin d) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    diffusionGenVec S β (fun _ ↦ c) x = 0 := by
  ext i
  rw [diffusionGenVec_apply, diffusionGenScalar_apply, gradient, fderiv_const_apply, map_zero,
    hessianMatrix_const, inner_zero_right, frobeniusInner_apply]
  simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, PiLp.zero_apply]

/-- **Third-order Schwarz-symmetry identity**: if `v : ℝᵈ → ℝ` is `C³` and `ψ = gradient v`, then
at every `x`, `∇_x (∇ · (S ψ))(x)` has `i`-th coordinate `S : D_x² (ψᵢ)(x)`. -/
theorem gradient_euclideanDiv_toEuclideanLin_eq (S : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : ContDiff ℝ 3 v) (hψ : ψ = gradient v) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z ↦ euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (ψ w)) z) x =
      WithLp.toLp 2 fun i ↦ frobeniusInner S (hessianMatrix (fun z ↦ (ψ z) i) x) := by
  subst hψ
  have hdiv_eq : (fun z ↦ euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (gradient v w)) z) =
      fun z ↦ ∑ j : Fin d, ∑ k : Fin d, S j k *
        ⟪TauCeti.hessianOperator v z (EuclideanSpace.single j 1),
          EuclideanSpace.single k 1⟫_ℝ := by
    ext z
    have hvz : ContDiffAt ℝ 2 v z := (hv.contDiffAt (x := z)).of_le (by norm_num)
    rw [euclideanDiv_toEuclideanLin_gradient S hvz, frobeniusInner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [hessianMatrix_eq_inner_hessianOperator]
  have hvx : ContDiffAt ℝ 3 v x := hv.contDiffAt (x := x)
  have hH_diff : DifferentiableAt ℝ (TauCeti.hessianOperator v) x :=
    (hvx.contDiffAt_hessianOperator (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hentry_diff : ∀ j k : Fin d, DifferentiableAt ℝ
      (fun z ↦ ⟪TauCeti.hessianOperator v z (EuclideanSpace.single j 1),
        EuclideanSpace.single k 1⟫_ℝ) x := fun j k ↦
    (hH_diff.clm_apply (differentiableAt_const _)).inner ℝ (differentiableAt_const _)
  ext i
  rw [hdiv_eq]
  change (gradient _ x) i = frobeniusInner S (hessianMatrix (fun z ↦ (gradient v z) i) x)
  rw [euclidean_coord_eq_inner_single, inner_gradient_left]
  have hfderiv_sum : fderiv ℝ
      (fun z ↦ ∑ j : Fin d, ∑ k : Fin d, S j k *
        ⟪TauCeti.hessianOperator v z (EuclideanSpace.single j 1),
          EuclideanSpace.single k 1⟫_ℝ) x (EuclideanSpace.single i 1) =
      ∑ j : Fin d, ∑ k : Fin d, S j k *
        fderiv ℝ (fun z ↦ ⟪TauCeti.hessianOperator v z (EuclideanSpace.single j 1),
          EuclideanSpace.single k 1⟫_ℝ) x (EuclideanSpace.single i 1) := by
    rw [fderiv_fun_sum (fun j _ ↦ DifferentiableAt.fun_sum fun k _ ↦
      (hentry_diff j k).const_mul (S j k)), FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_fun_sum (fun k _ ↦ (hentry_diff j k).const_mul (S j k)),
      FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fderiv_const_mul (hentry_diff j k)]; rfl
  rw [hfderiv_sum, frobeniusInner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hinner := fderiv_inner_apply ℝ
    (hH_diff.clm_apply (differentiableAt_const (EuclideanSpace.single j 1)))
    (differentiableAt_const (EuclideanSpace.single k (1 : ℝ))) (EuclideanSpace.single i 1)
  rw [hinner]
  simp only [fderiv_const_apply, zero_apply, inner_zero_right, zero_add,
    TauCeti.fderiv_clm_apply_const_apply hH_diff, hvx.fderiv_hessianOperator_apply]
  have hdir : (fun z ↦ fderiv ℝ v z (EuclideanSpace.single i 1)) = fun z ↦ (gradient v z) i := by
    ext z
    rw [← inner_gradient_left (f := v) (x := z) (y := EuclideanSpace.single i 1),
      ← euclidean_coord_eq_inner_single]
  rw [hdir, ← hessianMatrix_eq_inner_hessianOperator]

/-- **Co-state generator identity**: if `v : ℝᵈ → ℝ` is `C³` and `ψ = gradient v`, then for every
drift `β` and diffusion matrix `S`,
`(1 / 2) • ∇_x (∇ · (S ψ))(x) + (D_x ψ(x))ᵀ β(x) = (ℒ_β ψ)(x)`. -/
theorem smul_gradient_euclideanDiv_add_jacobian_eq_diffusionGenVec (S : Matrix (Fin d) (Fin d) ℝ)
    (β : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : ContDiff ℝ 3 v) (hψ : ψ = gradient v) (x : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) • gradient (fun z ↦ euclideanDiv (fun w ↦ Matrix.toEuclideanLin S (ψ w)) z) x +
        Matrix.toEuclideanLin (euclideanJacobianMat ψ x)ᵀ (β x) =
      diffusionGenVec S β ψ x := by
  rw [gradient_euclideanDiv_toEuclideanLin_eq S hv hψ x]
  subst hψ
  have hvx2 : ContDiffAt ℝ 2 v x := (hv.contDiffAt (x := x)).of_le (by norm_num)
  have hψ_diff : DifferentiableAt ℝ (gradient v) x := hvx2.hasFDerivAt_gradient.differentiableAt
  have hsymm : (euclideanJacobianMat (gradient v) x)ᵀ = euclideanJacobianMat (gradient v) x :=
    isSymm_euclideanJacobianMat_gradient hvx2
  ext i
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diffusionGenVec_apply,
    diffusionGenScalar_apply, hsymm, toEuclideanLin_apply_coord]
  have hgrad_coord : ∀ j : Fin d,
      (gradient (fun z ↦ (gradient v z) i) x) j =
        euclideanJacobianMat (gradient v) x i j := by
    intro j
    rw [euclidean_coord_eq_inner_single, inner_gradient_left]
    have hcomp : HasFDerivAt (fun z ↦ (gradient v z) i)
        ((euclProj i).comp (fderiv ℝ (gradient v) x)) x :=
      (euclProj i).hasFDerivAt.comp x hψ_diff.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, euclProj, PiLp.proj_apply,
      euclideanJacobianMat_apply]
  have hinner : ⟪β x, gradient (fun z ↦ (gradient v z) i) x⟫_ℝ =
      ∑ j : Fin d, euclideanJacobianMat (gradient v) x i j * (β x) j := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hgrad_coord j]
  rw [hinner]
  change (1 / 2 : ℝ) * frobeniusInner S (hessianMatrix (fun z ↦ (gradient v z) i) x) +
      ∑ j : Fin d, euclideanJacobianMat (gradient v) x i j * (β x) j = _
  ring

end DiffusionGenVec

/-! ### Section 2: Physical Twin SDE, Discounted Cost, and Observation Models -/

section TwinSDEAndCost
variable {dx du dy : ℕ}

/-- Controlled physical-twin drift `b(x) + G(x) u` on `EuclideanSpace ℝ (Fin dx)`. -/
def twinControlledDrift (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (u : EuclideanSpace ℝ (Fin du)) (x : EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin dx) :=
  b x + Matrix.toEuclideanLin (G x) u
@[grind =] theorem twinControlledDrift_apply
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (u : EuclideanSpace ℝ (Fin du)) (x : EuclideanSpace ℝ (Fin dx)) :
    twinControlledDrift b G u x = b x + Matrix.toEuclideanLin (G x) u := by rw [twinControlledDrift]

/-- Pathwise controlled SDE predicate on `[0, T]` for the physical twin
`X_t = x₀ + ∫₀ᵗ (b(X_s) + G(X_s) U_s) ds + Shalf (B_t - B_0)`. -/
def SolvesTwinSDEOn (T : ℝ) (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (Shalf : Matrix (Fin dx) (Fin dx) ℝ) (U : ℝ → EuclideanSpace ℝ (Fin du))
    (B : ℝ → EuclideanSpace ℝ (Fin dx)) (x₀ : EuclideanSpace ℝ (Fin dx))
    (X : ℝ → EuclideanSpace ℝ (Fin dx)) : Prop :=
  ContinuousOn X (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
    X t = x₀ + (∫ s in (0 : ℝ)..t, (b (X s) + Matrix.toEuclideanLin (G (X s)) (U s))) +
      Matrix.toEuclideanLin Shalf (B t - B 0)
@[grind =] theorem solvesTwinSDEOn_iff {T : ℝ}
    {b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ}
    {Shalf : Matrix (Fin dx) (Fin dx) ℝ} {U : ℝ → EuclideanSpace ℝ (Fin du)}
    {B : ℝ → EuclideanSpace ℝ (Fin dx)} {x₀ : EuclideanSpace ℝ (Fin dx)}
    {X : ℝ → EuclideanSpace ℝ (Fin dx)} :
    SolvesTwinSDEOn T b G Shalf U B x₀ X ↔ ContinuousOn X (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
      X t = x₀ + (∫ s in (0 : ℝ)..t, (b (X s) + Matrix.toEuclideanLin (G (X s)) (U s))) +
        Matrix.toEuclideanLin Shalf (B t - B 0) := by rw [SolvesTwinSDEOn]

/-- At `t = 0` (`0 ≤ T`), any solution of `SolvesTwinSDEOn T b G Shalf U B x₀ X` satisfies
`X 0 = x₀`. -/
theorem SolvesTwinSDEOn.apply_zero {T : ℝ} (hT : 0 ≤ T)
    {b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ}
    {Shalf : Matrix (Fin dx) (Fin dx) ℝ} {U : ℝ → EuclideanSpace ℝ (Fin du)}
    {B : ℝ → EuclideanSpace ℝ (Fin dx)} {x₀ : EuclideanSpace ℝ (Fin dx)}
    {X : ℝ → EuclideanSpace ℝ (Fin dx)} (hX : SolvesTwinSDEOn T b G Shalf U B x₀ X) :
    X 0 = x₀ := by simpa using hX.2 0 ⟨le_rfl, hT⟩

/-- Equivalence between `SolvesTwinSDEOn` under autonomous feedback control `U s = uLaw (X s)` and
`ProbabilityTheory.SolvesAdditiveIntegralEqOn`. -/
theorem solvesTwinSDEOn_feedback_iff_solvesAdditiveIntegralEqOn (T : ℝ)
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (Shalf : Matrix (Fin dx) (Fin dx) ℝ)
    (uLaw : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du))
    (B : ℝ → EuclideanSpace ℝ (Fin dx)) (x₀ : EuclideanSpace ℝ (Fin dx))
    (X : ℝ → EuclideanSpace ℝ (Fin dx)) :
    SolvesTwinSDEOn T b G Shalf (fun s ↦ uLaw (X s)) B x₀ X ↔
      SolvesAdditiveIntegralEqOn T (fun x ↦ twinControlledDrift b G (uLaw x) x)
        (fun t ↦ Matrix.toEuclideanLin Shalf (B t)) x₀ X := by
  simp only [solvesTwinSDEOn_iff, solvesAdditiveIntegralEqOn_iff, twinControlledDrift_apply,
    map_sub]

/-- Equivalence between `SolvesTwinSDEOn` under constant control `u` and
`ProbabilityTheory.SolvesAdditiveIntegralEqOn` with drift `twinControlledDrift b G u`. -/
theorem solvesTwinSDEOn_const_iff_solvesAdditiveIntegralEqOn (T : ℝ)
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (Shalf : Matrix (Fin dx) (Fin dx) ℝ) (u : EuclideanSpace ℝ (Fin du))
    (B : ℝ → EuclideanSpace ℝ (Fin dx)) (x₀ : EuclideanSpace ℝ (Fin dx))
    (X : ℝ → EuclideanSpace ℝ (Fin dx)) :
    SolvesTwinSDEOn T b G Shalf (fun _ ↦ u) B x₀ X ↔
      SolvesAdditiveIntegralEqOn T (twinControlledDrift b G u)
        (fun t ↦ Matrix.toEuclideanLin Shalf (B t)) x₀ X :=
  solvesTwinSDEOn_feedback_iff_solvesAdditiveIntegralEqOn T b G Shalf (fun _ ↦ u) B x₀ X

/-- For globally Lipschitz closed-loop drift `x ↦ twinControlledDrift b G (uLaw x) x` and
continuous `B`, `pathwiseFlow` solves `SolvesTwinSDEOn` on `[0, T]` under `U s = uLaw (X s)`. -/
theorem solvesTwinSDEOn_feedback_pathwiseFlow (T : ℝ)
    {b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ}
    (Shalf : Matrix (Fin dx) (Fin dx) ℝ)
    {uLaw : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du)} {K : ℝ≥0}
    (hlip : LipschitzWith K (fun x ↦ twinControlledDrift b G (uLaw x) x))
    {B : ℝ → EuclideanSpace ℝ (Fin dx)} (hB : Continuous B) (x₀ : EuclideanSpace ℝ (Fin dx)) :
    SolvesTwinSDEOn T b G Shalf
      (fun s ↦ uLaw (pathwiseFlow (fun x ↦ twinControlledDrift b G (uLaw x) x)
        (fun t ↦ Matrix.toEuclideanLin Shalf (B t)) x₀ s)) B x₀
      (pathwiseFlow (fun x ↦ twinControlledDrift b G (uLaw x) x)
        (fun t ↦ Matrix.toEuclideanLin Shalf (B t)) x₀) := by
  rw [solvesTwinSDEOn_feedback_iff_solvesAdditiveIntegralEqOn]
  exact solvesAdditiveIntegralEqOn_pathwiseFlow T hlip
    ((Matrix.toEuclideanLin Shalf).toContinuousLinearMap.continuous.comp hB) x₀

/-- Pathwise uniqueness on `[0, T]` for `SolvesTwinSDEOn` under globally Lipschitz autonomous
feedback control `U s = uLaw (X s)`. -/
theorem eqOn_pathwiseFlow_of_solvesTwinSDEOn_feedback {T : ℝ}
    {b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ}
    {Shalf : Matrix (Fin dx) (Fin dx) ℝ}
    {uLaw : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du)} {K : ℝ≥0}
    (hlip : LipschitzWith K (fun x ↦ twinControlledDrift b G (uLaw x) x))
    {B : ℝ → EuclideanSpace ℝ (Fin dx)} (hB : Continuous B)
    {x₀ : EuclideanSpace ℝ (Fin dx)} {X : ℝ → EuclideanSpace ℝ (Fin dx)}
    (hX : SolvesTwinSDEOn T b G Shalf (fun s ↦ uLaw (X s)) B x₀ X) :
    EqOn X (pathwiseFlow (fun x ↦ twinControlledDrift b G (uLaw x) x)
      (fun t ↦ Matrix.toEuclideanLin Shalf (B t)) x₀) (Icc 0 T) := by
  rw [solvesTwinSDEOn_feedback_iff_solvesAdditiveIntegralEqOn] at hX
  exact eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn hlip
    ((Matrix.toEuclideanLin Shalf).toContinuousLinearMap.continuous.comp hB) hX

/-- For globally Lipschitz `twinControlledDrift b G u` and continuous `B`, `pathwiseFlow` solves
`SolvesTwinSDEOn` on `[0, T]`. -/
theorem solvesTwinSDEOn_const_pathwiseFlow (T : ℝ)
    {b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ}
    (Shalf : Matrix (Fin dx) (Fin dx) ℝ) {u : EuclideanSpace ℝ (Fin du)} {K : ℝ≥0}
    (hlip : LipschitzWith K (twinControlledDrift b G u))
    {B : ℝ → EuclideanSpace ℝ (Fin dx)} (hB : Continuous B) (x₀ : EuclideanSpace ℝ (Fin dx)) :
    SolvesTwinSDEOn T b G Shalf (fun _ ↦ u) B x₀
      (pathwiseFlow (twinControlledDrift b G u)
        (fun t ↦ Matrix.toEuclideanLin Shalf (B t)) x₀) :=
  solvesTwinSDEOn_feedback_pathwiseFlow T Shalf hlip hB x₀

/-- Pathwise uniqueness on `[0, T]` for `SolvesTwinSDEOn` with constant control `u`. -/
theorem eqOn_pathwiseFlow_of_solvesTwinSDEOn_const {T : ℝ}
    {b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ}
    {Shalf : Matrix (Fin dx) (Fin dx) ℝ} {u : EuclideanSpace ℝ (Fin du)} {K : ℝ≥0}
    (hlip : LipschitzWith K (twinControlledDrift b G u))
    {B : ℝ → EuclideanSpace ℝ (Fin dx)} (hB : Continuous B)
    {x₀ : EuclideanSpace ℝ (Fin dx)} {X : ℝ → EuclideanSpace ℝ (Fin dx)}
    (hX : SolvesTwinSDEOn T b G Shalf (fun _ ↦ u) B x₀ X) :
    EqOn X (pathwiseFlow (twinControlledDrift b G u)
      (fun t ↦ Matrix.toEuclideanLin Shalf (B t)) x₀) (Icc 0 T) :=
  eqOn_pathwiseFlow_of_solvesTwinSDEOn_feedback hlip hB hX

/-- Instantaneous running plus quadratic control cost `c(x) + (1 / 2) ‖u‖²`. -/
def twinRunningTotalCost (c : EuclideanSpace ℝ (Fin dx) → ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) : ℝ :=
  c x + (1 / 2 : ℝ) * ‖u‖ ^ 2
@[grind =] theorem twinRunningTotalCost_apply (c : EuclideanSpace ℝ (Fin dx) → ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (u : EuclideanSpace ℝ (Fin du)) :
    twinRunningTotalCost c x u = c x + (1 / 2 : ℝ) * ‖u‖ ^ 2 := by rw [twinRunningTotalCost]

/-- Nonnegativity of `twinRunningTotalCost c x u` when `0 ≤ c x`. -/
theorem twinRunningTotalCost_nonneg {c : EuclideanSpace ℝ (Fin dx) → ℝ}
    {x : EuclideanSpace ℝ (Fin dx)} (hc : 0 ≤ c x) (u : EuclideanSpace ℝ (Fin du)) :
    0 ≤ twinRunningTotalCost c x u := by rw [twinRunningTotalCost_apply]; positivity

/-- Pathwise infinite-horizon discounted cost
`∫ t in (0, ∞), exp(-γ t) (c(X_t) + (1 / 2) ‖U_t‖²) dt`. -/
def twinPathCost (γ : ℝ) (c : EuclideanSpace ℝ (Fin dx) → ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin dx)) (U : ℝ → EuclideanSpace ℝ (Fin du)) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-γ * t) * twinRunningTotalCost c (X t) (U t)
@[grind =] theorem twinPathCost_apply (γ : ℝ) (c : EuclideanSpace ℝ (Fin dx) → ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin dx)) (U : ℝ → EuclideanSpace ℝ (Fin du)) :
    twinPathCost γ c X U =
      ∫ t in Ioi (0 : ℝ), Real.exp (-γ * t) * twinRunningTotalCost c (X t) (U t) := by
  rw [twinPathCost]

/-- Nonnegativity of `twinPathCost γ c X U` whenever `0 ≤ c`. -/
theorem twinPathCost_nonneg (γ : ℝ) {c : EuclideanSpace ℝ (Fin dx) → ℝ} (hc : ∀ x, 0 ≤ c x)
    (X : ℝ → EuclideanSpace ℝ (Fin dx)) (U : ℝ → EuclideanSpace ℝ (Fin du)) :
    0 ≤ twinPathCost γ c X U := by
  rw [twinPathCost_apply]
  exact integral_nonneg fun t ↦
    mul_nonneg (Real.exp_nonneg _) (twinRunningTotalCost_nonneg (hc (X t)) (U t))

private lemma hasDerivAt_neg_div_exp {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ -(Real.exp (-γ * s) / γ)) (Real.exp (-γ * t)) t := by
  have h1 : HasDerivAt (fun s ↦ -γ * s) (-γ) t := by simpa using (hasDerivAt_id t).const_mul (-γ)
  exact ((h1.exp).div_const γ).neg.congr_deriv (by field_simp)

private lemma tendsto_neg_div_exp_atTop {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun s : ℝ ↦ -(Real.exp (-γ * s) / γ)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun s : ℝ ↦ -γ * s) atTop atBot := by
    simpa only [Function.comp_def, neg_mul, id_eq] using
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hγ)
  simpa using ((Real.tendsto_exp_atBot.comp hlin).div_const γ).neg

private lemma integrableOn_exp_neg_mul_Ioi {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-γ * t)) (Ioi 0) volume :=
  integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ))
    (fun t _ ↦ hasDerivAt_neg_div_exp hγ.ne' t)
    (fun _ _ ↦ Real.exp_nonneg _) (tendsto_neg_div_exp_atTop hγ)

private lemma setIntegral_exp_neg_mul_Ioi {γ : ℝ} (hγ : 0 < γ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-γ * t) = 1 / γ := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (fun t _ ↦ hasDerivAt_neg_div_exp hγ.ne' t)
    (fun _ _ ↦ Real.exp_nonneg _) (tendsto_neg_div_exp_atTop hγ)
  simpa using h

/-- Integrability of the discounted running-cost integrand on `(0, ∞)` for `0 < γ`, measurable
state and control paths, continuous `c`, `0 ≤ c ≤ C₀`, and `‖U‖ ≤ Umax`. -/
theorem integrableOn_twinPathCost {γ C₀ Umax : ℝ} (hγ : 0 < γ)
    {c : EuclideanSpace ℝ (Fin dx) → ℝ} (hc_cont : Continuous c)
    (hc_nonneg : ∀ x, 0 ≤ c x) (hc_le : ∀ x, c x ≤ C₀)
    {X : ℝ → EuclideanSpace ℝ (Fin dx)} (hX : Measurable X)
    {U : ℝ → EuclideanSpace ℝ (Fin du)} (hU : Measurable U) (hU_le : ∀ t, ‖U t‖ ≤ Umax) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-γ * t) * twinRunningTotalCost c (X t) (U t))
      (Ioi 0) volume := by
  have hdom : IntegrableOn
      (fun t : ℝ ↦ (C₀ + (1 / 2 : ℝ) * Umax ^ 2) * Real.exp (-γ * t)) (Ioi 0) volume :=
    (integrableOn_exp_neg_mul_Ioi hγ).const_mul _
  have hmeas : Measurable (fun t : ℝ ↦
      Real.exp (-γ * t) * twinRunningTotalCost c (X t) (U t)) := by
    have hUnorm : Measurable (fun t ↦ (1 / 2 : ℝ) * ‖U t‖ ^ 2) :=
      measurable_const.mul ((continuous_norm.measurable.comp hU).pow_const 2)
    have hcost : Measurable (fun t ↦ twinRunningTotalCost c (X t) (U t)) := by
      simp_rw [twinRunningTotalCost_apply]; exact (hc_cont.measurable.comp hX).add hUnorm
    exact (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul hcost
  refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  have hrun_nn : 0 ≤ twinRunningTotalCost c (X t) (U t) :=
    twinRunningTotalCost_nonneg (hc_nonneg (X t)) (U t)
  have hUmax_nn : 0 ≤ Umax := (norm_nonneg (U t)).trans (hU_le t)
  have hU_sq : ‖U t‖ ^ 2 ≤ Umax ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hUmax_nn]; exact hU_le t)
  have hrun_le : twinRunningTotalCost c (X t) (U t) ≤ C₀ + (1 / 2 : ℝ) * Umax ^ 2 := by
    rw [twinRunningTotalCost_apply]; linarith [hc_le (X t)]
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hrun_nn), mul_comm]
  exact mul_le_mul_of_nonneg_right hrun_le (Real.exp_nonneg _)

/-- Exact evaluation of `twinPathCost` for constant running cost `c₀` and constant control `u₀`
when `0 < γ`. -/
theorem twinPathCost_const {γ : ℝ} (hγ : 0 < γ) (c₀ : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin dx)) (u₀ : EuclideanSpace ℝ (Fin du)) :
    twinPathCost γ (fun _ ↦ c₀) X (fun _ ↦ u₀) = (c₀ + (1 / 2 : ℝ) * ‖u₀‖ ^ 2) / γ := by
  rw [twinPathCost_apply]
  have hrew : (fun t : ℝ ↦ Real.exp (-γ * t) * (c₀ + (1 / 2 : ℝ) * ‖u₀‖ ^ 2)) =
      fun t : ℝ ↦ (c₀ + (1 / 2 : ℝ) * ‖u₀‖ ^ 2) * Real.exp (-γ * t) := funext fun _ ↦ mul_comm _ _
  simp only [twinRunningTotalCost_apply]
  rw [hrew, integral_const_mul, setIntegral_exp_neg_mul_Ioi hγ]; ring

/-- Uniform discounted pathwise cost bound: if `0 < γ`, `0 ≤ c ≤ C₀`, and `‖U t‖ ≤ Umax`, then
`twinPathCost γ c X U ≤ (C₀ + (1 / 2) * Umax ^ 2) / γ`. -/
theorem twinPathCost_le {γ C₀ Umax : ℝ} (hγ : 0 < γ)
    {c : EuclideanSpace ℝ (Fin dx) → ℝ} (hc_nonneg : ∀ x, 0 ≤ c x) (hc_le : ∀ x, c x ≤ C₀)
    (X : ℝ → EuclideanSpace ℝ (Fin dx)) {U : ℝ → EuclideanSpace ℝ (Fin du)}
    (hU_le : ∀ t, ‖U t‖ ≤ Umax) :
    twinPathCost γ c X U ≤ (C₀ + (1 / 2 : ℝ) * Umax ^ 2) / γ := by
  have hC₀ : 0 ≤ C₀ := (hc_nonneg 0).trans (hc_le 0)
  have hM_nn : 0 ≤ C₀ + (1 / 2 : ℝ) * Umax ^ 2 := by positivity
  by_cases hint : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-γ * t) * twinRunningTotalCost c (X t) (U t)) (Ioi 0) volume
  · rw [twinPathCost_apply]
    have hdom : IntegrableOn
        (fun t : ℝ ↦ (C₀ + (1 / 2 : ℝ) * Umax ^ 2) * Real.exp (-γ * t)) (Ioi 0) volume :=
      (integrableOn_exp_neg_mul_Ioi hγ).const_mul _
    calc ∫ t in Ioi (0 : ℝ), Real.exp (-γ * t) * twinRunningTotalCost c (X t) (U t)
        ≤ ∫ t in Ioi (0 : ℝ), (C₀ + (1 / 2 : ℝ) * Umax ^ 2) * Real.exp (-γ * t) := by
          refine setIntegral_mono_on hint hdom measurableSet_Ioi fun t _ ↦ ?_
          have hUmax_nn : 0 ≤ Umax := (norm_nonneg (U t)).trans (hU_le t)
          have hU_sq : ‖U t‖ ^ 2 ≤ Umax ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hUmax_nn]; exact hU_le t)
          have hrun_le : twinRunningTotalCost c (X t) (U t) ≤ C₀ + (1 / 2 : ℝ) * Umax ^ 2 := by
            rw [twinRunningTotalCost_apply]; linarith [hc_le (X t)]
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hrun_le (Real.exp_nonneg _)
      _ = (C₀ + (1 / 2 : ℝ) * Umax ^ 2) / γ := by
          rw [integral_const_mul, setIntegral_exp_neg_mul_Ioi hγ]; ring
  · rw [twinPathCost_apply, integral_undef hint]; exact div_nonneg hM_nn hγ.le

/-- Certainty-equivalence control `U = ∫ u_*(x) dπ(x)` integrating a state-feedback law `uStar`
against a belief measure `π` on `EuclideanSpace ℝ (Fin dx)`. -/
def certaintyEquivControl (uStar : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du))
    (π : Measure (EuclideanSpace ℝ (Fin dx))) : EuclideanSpace ℝ (Fin du) := ∫ x, uStar x ∂π
@[grind =] theorem certaintyEquivControl_apply
    (uStar : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du))
    (π : Measure (EuclideanSpace ℝ (Fin dx))) :
    certaintyEquivControl uStar π = ∫ x, uStar x ∂π := by rw [certaintyEquivControl]

/-- On a Dirac point-mass belief `δ_x`, `certaintyEquivControl` recovers `uStar x`. -/
theorem certaintyEquivControl_dirac
    (uStar : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du))
    (x : EuclideanSpace ℝ (Fin dx)) :
    certaintyEquivControl uStar (Measure.dirac x) = uStar x := by
  rw [certaintyEquivControl_apply, integral_dirac]

/-- Discrete-time noisy observation map `y = h(x) + ξ`. -/
def discreteObsSample (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (x : EuclideanSpace ℝ (Fin dx)) (ξ : EuclideanSpace ℝ (Fin dy)) : EuclideanSpace ℝ (Fin dy) :=
  h x + ξ
@[grind =] theorem discreteObsSample_apply
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (x : EuclideanSpace ℝ (Fin dx)) (ξ : EuclideanSpace ℝ (Fin dy)) :
    discreteObsSample h x ξ = h x + ξ := by rw [discreteObsSample]

/-- Continuous-time observation integral equation on `[0, T]`:
`Y_t = Y_0 + ∫₀ᵗ h(X_s) ds + Rhalf (W_t - W_0)`. -/
def SolvesContObsOn (T : ℝ) (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (Rhalf : Matrix (Fin dy) (Fin dy) ℝ) (X : ℝ → EuclideanSpace ℝ (Fin dx))
    (W : ℝ → EuclideanSpace ℝ (Fin dy)) (Y : ℝ → EuclideanSpace ℝ (Fin dy)) : Prop :=
  ContinuousOn Y (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
    Y t = Y 0 + (∫ s in (0 : ℝ)..t, h (X s)) + Matrix.toEuclideanLin Rhalf (W t - W 0)
@[grind =] theorem solvesContObsOn_iff {T : ℝ}
    {h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy)}
    {Rhalf : Matrix (Fin dy) (Fin dy) ℝ} {X : ℝ → EuclideanSpace ℝ (Fin dx)}
    {W : ℝ → EuclideanSpace ℝ (Fin dy)} {Y : ℝ → EuclideanSpace ℝ (Fin dy)} :
    SolvesContObsOn T h Rhalf X W Y ↔ ContinuousOn Y (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
      Y t = Y 0 + (∫ s in (0 : ℝ)..t, h (X s)) + Matrix.toEuclideanLin Rhalf (W t - W 0) := by
  rw [SolvesContObsOn]

/-- Non-vacuity witness for `SolvesContObsOn` along constant state `c` and linear noise `t • w`. -/
theorem solvesContObsOn_linear_witness (T : ℝ) (c : EuclideanSpace ℝ (Fin dx))
    (w : EuclideanSpace ℝ (Fin dy)) (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (Rhalf : Matrix (Fin dy) (Fin dy) ℝ) :
    SolvesContObsOn T h Rhalf (fun _ ↦ c) (fun t ↦ t • w)
      (fun t ↦ t • (h c + Matrix.toEuclideanLin Rhalf w)) := by
  rw [solvesContObsOn_iff]
  refine ⟨(continuous_id.smul continuous_const).continuousOn, fun t _ ↦ ?_⟩
  simp [intervalIntegral.integral_const, smul_add]

end TwinSDEAndCost

section ExpectedCost
variable {Ω : Type*} [MeasurableSpace Ω] {dx du : ℕ}

/-- Expected infinite-horizon discounted cost
`J(U) = 𝔼[∫₀^∞ exp(-γ t) (c(X_t) + (1 / 2) ‖U_t‖²) dt]`. -/
def twinExpectedCost (P : Measure Ω) (γ : ℝ) (c : EuclideanSpace ℝ (Fin dx) → ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin dx)) (U : ℝ → Ω → EuclideanSpace ℝ (Fin du)) : ℝ :=
  ∫ ω, twinPathCost γ c (X · ω) (U · ω) ∂P
@[grind =] theorem twinExpectedCost_apply (P : Measure Ω) (γ : ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin dx))
    (U : ℝ → Ω → EuclideanSpace ℝ (Fin du)) :
    twinExpectedCost P γ c X U = ∫ ω, twinPathCost γ c (X · ω) (U · ω) ∂P := by
  rw [twinExpectedCost]

/-- Nonnegativity of `twinExpectedCost P γ c X U` whenever `0 ≤ c`. -/
theorem twinExpectedCost_nonneg (P : Measure Ω) (γ : ℝ)
    {c : EuclideanSpace ℝ (Fin dx) → ℝ} (hc : ∀ x, 0 ≤ c x)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin dx)) (U : ℝ → Ω → EuclideanSpace ℝ (Fin du)) :
    0 ≤ twinExpectedCost P γ c X U := by
  rw [twinExpectedCost_apply]
  exact integral_nonneg fun ω ↦ twinPathCost_nonneg γ hc (X · ω) (U · ω)

/-- Uniform discounted expected cost bound on a probability space: if `0 < γ`, `0 ≤ c ≤ C₀`, and
`‖U t ω‖ ≤ Umax`, then `twinExpectedCost P γ c X U ≤ (C₀ + (1 / 2) * Umax ^ 2) / γ`. -/
theorem twinExpectedCost_le (P : Measure Ω) [IsProbabilityMeasure P] {γ C₀ Umax : ℝ} (hγ : 0 < γ)
    {c : EuclideanSpace ℝ (Fin dx) → ℝ} (hc_nonneg : ∀ x, 0 ≤ c x) (hc_le : ∀ x, c x ≤ C₀)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin dx)) {U : ℝ → Ω → EuclideanSpace ℝ (Fin du)}
    (hU_le : ∀ t ω, ‖U t ω‖ ≤ Umax) :
    twinExpectedCost P γ c X U ≤ (C₀ + (1 / 2 : ℝ) * Umax ^ 2) / γ := by
  have hC₀ : 0 ≤ C₀ := (hc_nonneg 0).trans (hc_le 0)
  have hbd_nn : 0 ≤ (C₀ + (1 / 2 : ℝ) * Umax ^ 2) / γ := by positivity
  by_cases hint : Integrable (fun ω ↦ twinPathCost γ c (X · ω) (U · ω)) P
  · rw [twinExpectedCost_apply]
    calc ∫ ω, twinPathCost γ c (X · ω) (U · ω) ∂P
        ≤ ∫ _, (C₀ + (1 / 2 : ℝ) * Umax ^ 2) / γ ∂P :=
          integral_mono hint (integrable_const _) fun ω ↦
            twinPathCost_le hγ hc_nonneg hc_le (X · ω) fun t ↦ hU_le t ω
      _ = (C₀ + (1 / 2 : ℝ) * Umax ^ 2) / γ := by simp
  · rw [twinExpectedCost_apply, integral_undef hint]; exact hbd_nn

end ExpectedCost

/-! ### Section 3: Measure-Level and Empirical Ensemble Moments with Inflation -/

section MomentsAndInflation
variable {M dx dy : ℕ}

private abbrev stateProj {k : ℕ} (i : Fin k) : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin k ↦ ℝ) i

/-- Mean state `m^x = ∫ x dπ(x)` of a measure `π` on `EuclideanSpace ℝ (Fin dx)`. -/
def lawMean (π : Measure (EuclideanSpace ℝ (Fin dx))) : EuclideanSpace ℝ (Fin dx) := ∫ x, x ∂π
@[grind =] theorem lawMean_apply (π : Measure (EuclideanSpace ℝ (Fin dx))) :
    lawMean π = ∫ x, x ∂π := by rw [lawMean]

/-- Mean observation `m^h = ∫ h(x) dπ(x)` of `h` under `π`. -/
def lawObsMean (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (π : Measure (EuclideanSpace ℝ (Fin dx))) : EuclideanSpace ℝ (Fin dy) := ∫ x, h x ∂π
@[grind =] theorem lawObsMean_apply
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (π : Measure (EuclideanSpace ℝ (Fin dx))) : lawObsMean h π = ∫ x, h x ∂π := by rw [lawObsMean]

/-- For the identity observation map, `lawObsMean id π = lawMean π`. -/
theorem lawObsMean_id (π : Measure (EuclideanSpace ℝ (Fin dx))) :
    lawObsMean id π = lawMean π := by rw [lawObsMean_apply, lawMean_apply]; rfl

/-- Measure-level state-observation cross-covariance matrix
`(C^{xh})ᵢⱼ = ∫ (xᵢ - m^x_i) (h(x)ⱼ - m^h_j) dπ(x)`. -/
def lawCrossCov (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (π : Measure (EuclideanSpace ℝ (Fin dx))) : Matrix (Fin dx) (Fin dy) ℝ :=
  Matrix.of fun i j ↦ ∫ x, (x i - (lawMean π) i) * ((h x) j - (lawObsMean h π) j) ∂π
@[grind =] theorem lawCrossCov_apply
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (π : Measure (EuclideanSpace ℝ (Fin dx))) (i : Fin dx) (j : Fin dy) :
    lawCrossCov h π i j = ∫ x, (x i - (lawMean π) i) * ((h x) j - (lawObsMean h π) j) ∂π := by
  rw [lawCrossCov, Matrix.of_apply]

/-- Bridge identifying `lawCrossCov h π` with `ProbabilityTheory.crossCovMatrix π id h` under
integrability of `id` and `h`. -/
theorem lawCrossCov_eq_crossCovMatrix
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    {π : Measure (EuclideanSpace ℝ (Fin dx))} (hX : Integrable id π) (hh : Integrable h π) :
    lawCrossCov h π = ProbabilityTheory.crossCovMatrix π id h := by
  have hmx : ∀ i : Fin dx, (lawMean π) i = ∫ x, x i ∂π := fun i ↦ by
    rw [lawMean_apply]
    simpa using ((stateProj i).integral_comp_comm hX).symm
  have hmh : ∀ j : Fin dy, (lawObsMean h π) j = ∫ x, (h x) j ∂π := fun j ↦ by
    rw [lawObsMean_apply]
    simpa using ((stateProj j).integral_comp_comm hh).symm
  ext i j
  rw [lawCrossCov_apply, ProbabilityTheory.crossCovMatrix_apply, ProbabilityTheory.covariance,
    hmx i, hmh j]
  rfl

/-- Measure-level state covariance matrix `C^{xx} = lawCrossCov id π`. -/
def lawStateCov (π : Measure (EuclideanSpace ℝ (Fin dx))) : Matrix (Fin dx) (Fin dx) ℝ :=
  lawCrossCov id π
/-- Definitional unfolding of `lawStateCov`. -/
theorem lawStateCov_def (π : Measure (EuclideanSpace ℝ (Fin dx))) :
    lawStateCov π = lawCrossCov id π := by rw [lawStateCov]
@[grind =] theorem lawStateCov_apply (π : Measure (EuclideanSpace ℝ (Fin dx)))
    (i j : Fin dx) :
    lawStateCov π i j = ∫ x, (x i - (lawMean π) i) * (x j - (lawMean π) j) ∂π := by
  rw [lawStateCov_def, lawCrossCov_apply, lawObsMean_id]; rfl

/-- Bridge identifying `lawStateCov π` with `TauCeti.covMatrix π` when `id` is integrable. -/
theorem lawStateCov_eq_covMatrix {π : Measure (EuclideanSpace ℝ (Fin dx))} (hπ : Integrable id π) :
    lawStateCov π = TauCeti.covMatrix π := by
  rw [lawStateCov_def, lawCrossCov_eq_crossCovMatrix id hπ hπ]
  ext i j
  rw [ProbabilityTheory.crossCovMatrix_apply, TauCeti.covMatrix_apply]
  rfl

/-- Symmetry of the measure-level state covariance matrix `lawStateCov π`. -/
theorem isSymm_lawStateCov (π : Measure (EuclideanSpace ℝ (Fin dx))) :
    (lawStateCov π).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, lawStateCov_apply, mul_comm]

/-- Positive semidefiniteness of `lawStateCov π` for any finite measure `π` with `MemLp id 2 π`. -/
theorem posSemidef_lawStateCov {π : Measure (EuclideanSpace ℝ (Fin dx))} [IsFiniteMeasure π]
    (hπ : MemLp id 2 π) : (lawStateCov π).PosSemidef := by
  rw [lawStateCov_eq_covMatrix (hπ.integrable one_le_two)]
  exact TauCeti.posSemidef_covMatrix π hπ

/-- Linear-observation factorization `C^{xh} = C^{xx} Hᵀ` for `lawCrossCov` under a finite measure
with `MemLp id 2 π`. -/
theorem lawCrossCov_toEuclideanLin (H : Matrix (Fin dy) (Fin dx) ℝ)
    {π : Measure (EuclideanSpace ℝ (Fin dx))} [IsFiniteMeasure π] (hπ : MemLp id 2 π) :
    lawCrossCov (fun x ↦ Matrix.toEuclideanLin H x) π = lawStateCov π * Hᵀ := by
  let L : EuclideanSpace ℝ (Fin dx) →L[ℝ] EuclideanSpace ℝ (Fin dy) :=
    (Matrix.toEuclideanLin H).toContinuousLinearMap
  have hint_id : Integrable (fun x : EuclideanSpace ℝ (Fin dx) ↦ x) π := hπ.integrable one_le_two
  have hmean : lawObsMean (fun x ↦ Matrix.toEuclideanLin H x) π =
      Matrix.toEuclideanLin H (lawMean π) := by
    rw [lawObsMean_apply, lawMean_apply]; simpa [L] using L.integral_comp_comm hint_id
  have hproj_lp : ∀ k : Fin dx, MemLp (fun x : EuclideanSpace ℝ (Fin dx) ↦ x k) 2 π :=
    fun k ↦ (stateProj k).comp_memLp' hπ
  have hcoord : ∀ k : Fin dx,
      MemLp (fun x : EuclideanSpace ℝ (Fin dx) ↦ x k - (lawMean π) k) 2 π :=
    fun k ↦ (hproj_lp k).sub (memLp_const ((lawMean π) k))
  ext i j
  rw [lawCrossCov_apply, hmean, Matrix.mul_apply]
  have hpt : (fun x : EuclideanSpace ℝ (Fin dx) ↦
      (x i - (lawMean π) i) *
        ((Matrix.toEuclideanLin H x) j - (Matrix.toEuclideanLin H (lawMean π)) j)) =
      fun x ↦ ∑ k : Fin dx,
        ((x i - (lawMean π) i) * (x k - (lawMean π) k)) * Hᵀ k j := by
    ext x
    rw [toEuclideanLin_apply_coord, toEuclideanLin_apply_coord, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.transpose_apply]; ring
  rw [hpt, integral_finsetSum Finset.univ
    (f := fun k (x : EuclideanSpace ℝ (Fin dx)) ↦
      ((x i - (lawMean π) i) * (x k - (lawMean π) k)) * Hᵀ k j)
    (fun k _ ↦ ((hcoord i).integrable_mul (hcoord k)).mul_const (Hᵀ k j))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_mul_const, lawStateCov_apply]

/-- Finite-ensemble empirical state mean `m^x = M⁻¹ • ∑ k, X k`. -/
def empMeanVec (X : Fin M → EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin dx) :=
  (M : ℝ)⁻¹ • ∑ k : Fin M, X k
/-- Definitional unfolding of `empMeanVec`. -/
theorem empMeanVec_def (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empMeanVec X = (M : ℝ)⁻¹ • ∑ k : Fin M, X k := by rw [empMeanVec]
@[grind =] theorem empMeanVec_apply (X : Fin M → EuclideanSpace ℝ (Fin dx)) (i : Fin dx) :
    (empMeanVec X) i = (M : ℝ)⁻¹ * ∑ k : Fin M, (X k) i := by
  rw [empMeanVec_def, PiLp.smul_apply, smul_eq_mul]
  congr 1
  exact map_sum (stateProj i) X Finset.univ

/-- Coordinatewise bridge between `empMeanVec` and `ProbabilityTheory.ensembleMean`. -/
theorem empMeanVec_eq_ensembleMean (X : Fin M → EuclideanSpace ℝ (Fin dx)) (i : Fin dx) :
    (empMeanVec X) i = ensembleMean (fun k j ↦ (X k) j) i := by
  rw [empMeanVec_apply, ensembleMean_apply]

/-- Finite-ensemble empirical observation mean `m^h = M⁻¹ • ∑ k, h(X k)`. -/
def empObsMeanVec (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) : EuclideanSpace ℝ (Fin dy) :=
  empMeanVec (fun k ↦ h (X k))
/-- Definitional unfolding of `empObsMeanVec`. -/
theorem empObsMeanVec_def (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) : empObsMeanVec h X = empMeanVec (fun k ↦ h (X k)) := by
  rw [empObsMeanVec]
@[grind =] theorem empObsMeanVec_apply
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (j : Fin dy) :
    (empObsMeanVec h X) j = (M : ℝ)⁻¹ * ∑ k : Fin M, (h (X k)) j := by
  rw [empObsMeanVec_def, empMeanVec_apply]

/-- For the identity map, `empObsMeanVec id X = empMeanVec X`. -/
theorem empObsMeanVec_id (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empObsMeanVec id X = empMeanVec X := by rw [empObsMeanVec_def]; rfl

/-- Empirical $M$-particle cross-covariance matrix
`(C^{xh})ᵢⱼ = M⁻¹ ∑ k, (X_k,i - m^x_i) (h(X_k)_j - m^h_j)`. -/
def empCrossCovMat (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) : Matrix (Fin dx) (Fin dy) ℝ :=
  Matrix.of fun i j ↦
    (M : ℝ)⁻¹ * ∑ k : Fin M, ((X k) i - (empMeanVec X) i) * ((h (X k)) j - (empObsMeanVec h X) j)
@[grind =] theorem empCrossCovMat_apply
    (h : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dy))
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) (i : Fin dx) (j : Fin dy) :
    empCrossCovMat h X i j = (M : ℝ)⁻¹ * ∑ k : Fin M,
      ((X k) i - (empMeanVec X) i) * ((h (X k)) j - (empObsMeanVec h X) j) := by
  rw [empCrossCovMat, Matrix.of_apply]

/-- Empirical $M$-particle state covariance matrix `C^{xx} = empCrossCovMat id X`. -/
def empStateCovMat (X : Fin M → EuclideanSpace ℝ (Fin dx)) : Matrix (Fin dx) (Fin dx) ℝ :=
  empCrossCovMat id X
/-- Definitional unfolding of `empStateCovMat`. -/
theorem empStateCovMat_def (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empStateCovMat X = empCrossCovMat id X := by rw [empStateCovMat]
@[grind =] theorem empStateCovMat_apply (X : Fin M → EuclideanSpace ℝ (Fin dx))
    (i j : Fin dx) : empStateCovMat X i j =
      (M : ℝ)⁻¹ * ∑ k : Fin M, ((X k) i - (empMeanVec X) i) * ((X k) j - (empMeanVec X) j) := by
  rw [empStateCovMat_def, empCrossCovMat_apply, empObsMeanVec_id]; rfl

/-- Exact matrix equality between `empStateCovMat X` and `ProbabilityTheory.centeredEnsembleCov`. -/
theorem empStateCovMat_eq_centeredEnsembleCov (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empStateCovMat X = centeredEnsembleCov (fun k i ↦ (X k) i) := by
  ext i j; rw [empStateCovMat_apply, centeredEnsembleCov_apply]
  simp_rw [empMeanVec_eq_ensembleMean]

/-- Symmetry of `empStateCovMat X`. -/
theorem isSymm_empStateCovMat (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    (empStateCovMat X).IsSymm := by
  rw [empStateCovMat_eq_centeredEnsembleCov]; exact isSymm_centeredEnsembleCov _

/-- Positive semidefiniteness of `empStateCovMat X`. -/
theorem posSemidef_empStateCovMat (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    (empStateCovMat X).PosSemidef := by
  rw [empStateCovMat_eq_centeredEnsembleCov]; exact posSemidef_centeredEnsembleCov _

/-- Linear-observation factorization `empCrossCovMat (H ·) X = empStateCovMat X * Hᵀ` for every
ensemble size `M : ℕ`. -/
theorem empCrossCovMat_toEuclideanLin (H : Matrix (Fin dy) (Fin dx) ℝ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    empCrossCovMat (fun x ↦ Matrix.toEuclideanLin H x) X = empStateCovMat X * Hᵀ := by
  have hmean : ∀ j : Fin dy,
      (empObsMeanVec (fun x ↦ Matrix.toEuclideanLin H x) X) j =
        ∑ l : Fin dx, H j l * (empMeanVec X) l := by
    intro j; rw [empObsMeanVec_apply]
    simp only [toEuclideanLin_apply_coord, empMeanVec_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  ext i j
  rw [empCrossCovMat_apply, hmean j, Matrix.mul_apply]
  simp only [toEuclideanLin_apply_coord, ← Finset.sum_sub_distrib, empStateCovMat_apply,
    Matrix.transpose_apply]
  have hsum : ∀ k : Fin M,
      ((X k) i - (empMeanVec X) i) *
          (∑ l : Fin dx, (H j l * (X k) l - H j l * (empMeanVec X) l)) =
        ∑ l : Fin dx, ((X k) i - (empMeanVec X) i) * ((X k) l - (empMeanVec X) l) * H j l := by
    intro k; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hsum]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.sum_mul]; ring

/-- Additive covariance inflation `C^{xx}_σ = empStateCovMat X + σ • I`. -/
def inflatedStateCovMat (σ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    Matrix (Fin dx) (Fin dx) ℝ :=
  empStateCovMat X + σ • (1 : Matrix (Fin dx) (Fin dx) ℝ)
/-- Definitional unfolding of `inflatedStateCovMat`. -/
theorem inflatedStateCovMat_def (σ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    inflatedStateCovMat σ X = empStateCovMat X + σ • (1 : Matrix (Fin dx) (Fin dx) ℝ) := by
  rw [inflatedStateCovMat]
@[grind =] theorem inflatedStateCovMat_apply (σ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx))
    (i j : Fin dx) : inflatedStateCovMat σ X i j =
      empStateCovMat X i j + σ * (1 : Matrix (Fin dx) (Fin dx) ℝ) i j := by
  rw [inflatedStateCovMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- Symmetry of `inflatedStateCovMat σ X` for every `σ : ℝ`. -/
theorem isSymm_inflatedStateCovMat (σ : ℝ) (X : Fin M → EuclideanSpace ℝ (Fin dx)) :
    (inflatedStateCovMat σ X).IsSymm := by
  rw [inflatedStateCovMat_def]; exact (isSymm_empStateCovMat X).add (Matrix.isSymm_one.smul σ)

/-- Strict positive definiteness of `inflatedStateCovMat σ X` for every `0 < σ` and `M : ℕ`. -/
theorem posDef_inflatedStateCovMat {σ : ℝ} (hσ : 0 < σ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) : (inflatedStateCovMat σ X).PosDef := by
  rw [inflatedStateCovMat_def, add_comm]
  exact (Matrix.PosDef.one.smul hσ).add_posSemidef (posSemidef_empStateCovMat X)

/-- Strict positivity of `(inflatedStateCovMat σ X).det` for every `0 < σ` and `M : ℕ`. -/
theorem det_inflatedStateCovMat_pos {σ : ℝ} (hσ : 0 < σ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) : 0 < (inflatedStateCovMat σ X).det :=
  (posDef_inflatedStateCovMat hσ X).det_pos

/-- Unit invertibility of `(inflatedStateCovMat σ X).det` for every `0 < σ` and `M : ℕ`. -/
theorem isUnit_det_inflatedStateCovMat {σ : ℝ} (hσ : 0 < σ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) : IsUnit (inflatedStateCovMat σ X).det :=
  (det_inflatedStateCovMat_pos hσ X).ne'.isUnit

/-- Matrix invertibility `IsUnit (inflatedStateCovMat σ X)` for every `0 < σ` and `M : ℕ`. -/
theorem isUnit_inflatedStateCovMat {σ : ℝ} (hσ : 0 < σ)
    (X : Fin M → EuclideanSpace ℝ (Fin dx)) : IsUnit (inflatedStateCovMat σ X) :=
  (posDef_inflatedStateCovMat hσ X).isUnit

end MomentsAndInflation

/-! ### Section 4: Partially Observed Hamiltonian Density and Open-Loop Control -/

section HamiltonianDensity
variable {dx du : ℕ}
variable (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
variable (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
variable (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
variable (ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))

/-- Partially observed McKean--Pontryagin Hamiltonian density
`H(x, p, u; β)(a) = ⟪p(a), b(x(a)) + G(x(a)) u⟫_ℝ + c(x(a)) + (1 / 2) ‖u‖² +
  ⟪β(a), ψ(x(a)) - p(a)⟫_ℝ + (1 / 2) ∇_x · (S ψ)(x(a))`. -/
def dtHamiltonianDensity (βa : EuclideanSpace ℝ (Fin dx)) (xa pa : EuclideanSpace ℝ (Fin dx))
    (u : EuclideanSpace ℝ (Fin du)) : ℝ :=
  ⟪pa, b xa + Matrix.toEuclideanLin (G xa) u⟫_ℝ + c xa + (1 / 2 : ℝ) * ‖u‖ ^ 2 +
    ⟪βa, ψ xa - pa⟫_ℝ + (1 / 2 : ℝ) * euclideanDiv (fun z ↦ Matrix.toEuclideanLin S (ψ z)) xa
@[grind =] theorem dtHamiltonianDensity_apply (βa xa pa : EuclideanSpace ℝ (Fin dx))
    (u : EuclideanSpace ℝ (Fin du)) :
    dtHamiltonianDensity b G c S ψ βa xa pa u =
      ⟪pa, b xa + Matrix.toEuclideanLin (G xa) u⟫_ℝ + c xa + (1 / 2 : ℝ) * ‖u‖ ^ 2 +
        ⟪βa, ψ xa - pa⟫_ℝ +
        (1 / 2 : ℝ) * euclideanDiv (fun z ↦ Matrix.toEuclideanLin S (ψ z)) xa := by
  rw [dtHamiltonianDensity]

/-- Control-dependent decomposition of `dtHamiltonianDensity`: separates the `u = 0` base term
from the linear-quadratic control functional `⟪G(xa)ᵀ pa, u⟫_ℝ + (1 / 2) ‖u‖²`. -/
theorem dtHamiltonianDensity_eq_zero_add_control (βa xa pa : EuclideanSpace ℝ (Fin dx))
    (u : EuclideanSpace ℝ (Fin du)) :
    dtHamiltonianDensity b G c S ψ βa xa pa u =
      dtHamiltonianDensity b G c S ψ βa xa pa 0 +
        ⟪Matrix.toEuclideanLin (G xa)ᵀ pa, u⟫_ℝ + (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  rw [dtHamiltonianDensity_apply, dtHamiltonianDensity_apply, map_zero, add_zero, inner_add_right,
    inner_toEuclideanLin_eq_transpose, norm_zero]
  ring

/-- Control gradient `∇_u H(xa, pa, u; βa) = G(xa)ᵀ pa + u`. -/
theorem gradient_dtHamiltonianDensity_control (βa xa pa : EuclideanSpace ℝ (Fin dx))
    (u : EuclideanSpace ℝ (Fin du)) :
    gradient (fun v ↦ dtHamiltonianDensity b G c S ψ βa xa pa v) u =
      Matrix.toEuclideanLin (G xa)ᵀ pa + u := by
  let f₁ : EuclideanSpace ℝ (Fin du) → ℝ := fun v ↦ ⟪Matrix.toEuclideanLin (G xa)ᵀ pa, v⟫_ℝ
  let f₂ : EuclideanSpace ℝ (Fin du) → ℝ :=
    fun v ↦ (1 : ℝ) / 2 * ‖v‖ ^ 2 + dtHamiltonianDensity b G c S ψ βa xa pa 0
  have heq : (fun v ↦ dtHamiltonianDensity b G c S ψ βa xa pa v) = f₁ + f₂ := by
    ext v; dsimp [f₁, f₂]; rw [dtHamiltonianDensity_eq_zero_add_control]; ring
  have h1 : HasGradientAt f₁ (Matrix.toEuclideanLin (G xa)ᵀ pa) u := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (innerSL ℝ (Matrix.toEuclideanLin (G xa)ᵀ pa)).hasFDerivAt.congr_fderiv ?_
    ext w; simp only [innerSL_apply_apply, toDual_apply_apply]
  have h2 : HasGradientAt f₂ u u := by
    simpa only [one_smul] using TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ)
      (dtHamiltonianDensity b G c S ψ βa xa pa 0) u
  rw [heq, TauCeti.gradient_add h1.differentiableAt h2.differentiableAt, h1.gradient, h2.gradient]

/-- Co-state gradient `∇_p H(xa, pa, u; βa) = b(xa) + G(xa) u - βa`. -/
theorem gradient_dtHamiltonianDensity_costate (βa xa pa : EuclideanSpace ℝ (Fin dx))
    (u : EuclideanSpace ℝ (Fin du)) :
    gradient (fun q ↦ dtHamiltonianDensity b G c S ψ βa xa q u) pa =
      b xa + Matrix.toEuclideanLin (G xa) u - βa := by
  have heq : (fun q ↦ dtHamiltonianDensity b G c S ψ βa xa q u) =
      fun q ↦ ⟪b xa + Matrix.toEuclideanLin (G xa) u - βa, q⟫_ℝ +
        (c xa + (1 / 2 : ℝ) * ‖u‖ ^ 2 + ⟪βa, ψ xa⟫_ℝ +
          (1 / 2 : ℝ) * euclideanDiv (fun z ↦ Matrix.toEuclideanLin S (ψ z)) xa) := by
    ext q
    rw [dtHamiltonianDensity_apply, inner_sub_left, inner_sub_right,
      real_inner_comm q (b xa + Matrix.toEuclideanLin (G xa) u)]
    ring
  rw [heq]
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((innerSL ℝ (b xa + Matrix.toEuclideanLin (G xa) u - βa)).hasFDerivAt.add_const
    _).congr_fderiv ?_
  ext w; simp only [innerSL_apply_apply, toDual_apply_apply]

end HamiltonianDensity

section IntegratedHamiltonianAndControl
variable {Ω : Type*} [MeasurableSpace Ω] {dx du : ℕ}

/-- Label-integrated McKean--Pontryagin Hamiltonian
`ℋ(X, P, u; β) = ∫ H(X(a), P(a), u; β(a)) dπ₀(a)`. -/
def dtIntegratedHamiltonian (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (β X P : Ω → EuclideanSpace ℝ (Fin dx)) (π₀ : Measure Ω)
    (u : EuclideanSpace ℝ (Fin du)) : ℝ :=
  ∫ a, dtHamiltonianDensity b G c S ψ (β a) (X a) (P a) u ∂π₀
@[grind =] theorem dtIntegratedHamiltonian_apply
    (b : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (c : EuclideanSpace ℝ (Fin dx) → ℝ) (S : Matrix (Fin dx) (Fin dx) ℝ)
    (ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (β X P : Ω → EuclideanSpace ℝ (Fin dx)) (π₀ : Measure Ω)
    (u : EuclideanSpace ℝ (Fin du)) :
    dtIntegratedHamiltonian b G c S ψ β X P π₀ u =
      ∫ a, dtHamiltonianDensity b G c S ψ (β a) (X a) (P a) u ∂π₀ := by
  rw [dtIntegratedHamiltonian]

/-- Open-loop digital-twin control `U^* = -∫ G(X(a))ᵀ P(a) dπ₀(a)`. -/
def dtOpenLoopControl (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (X P : Ω → EuclideanSpace ℝ (Fin dx)) (π₀ : Measure Ω) : EuclideanSpace ℝ (Fin du) :=
  -∫ a, Matrix.toEuclideanLin (G (X a))ᵀ (P a) ∂π₀
@[grind =] theorem dtOpenLoopControl_apply
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (X P : Ω → EuclideanSpace ℝ (Fin dx)) (π₀ : Measure Ω) :
    dtOpenLoopControl G X P π₀ = -∫ a, Matrix.toEuclideanLin (G (X a))ᵀ (P a) ∂π₀ := by
  rw [dtOpenLoopControl]

/-- Under the co-state closure `P(a) = ψ(X(a))`, `dtOpenLoopControl` pushes forward from label
measure `π₀` to the state law `π = π₀.map X`. -/
theorem dtOpenLoopControl_comp_eq_map
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    {X : Ω → EuclideanSpace ℝ (Fin dx)} {π₀ : Measure Ω} (hX : AEMeasurable X π₀)
    (hψ : AEStronglyMeasurable (fun x ↦ Matrix.toEuclideanLin (G x)ᵀ (ψ x)) (π₀.map X)) :
    dtOpenLoopControl G X (fun a ↦ ψ (X a)) π₀ = dtOpenLoopControl G id ψ (π₀.map X) := by
  rw [dtOpenLoopControl_apply, dtOpenLoopControl_apply]
  simp only [id_eq]
  rw [integral_map hX hψ]

end IntegratedHamiltonianAndControl

/-- Bridge between `dtOpenLoopControl G id ψ π` and `certaintyEquivControl` for the state-feedback
policy `x ↦ -G(x)ᵀ ψ(x)`. -/
theorem dtOpenLoopControl_id_eq_certaintyEquivControl {dx du : ℕ}
    (G : EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ)
    (ψ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (π : Measure (EuclideanSpace ℝ (Fin dx))) :
    dtOpenLoopControl G id ψ π =
      certaintyEquivControl (fun x ↦ -Matrix.toEuclideanLin (G x)ᵀ (ψ x)) π := by
  rw [dtOpenLoopControl_apply, certaintyEquivControl_apply, integral_neg]
  simp only [id_eq]

end Papers.arxiv_2510_00937
