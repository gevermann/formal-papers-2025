module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Filip Bělík, Yanlai Chen, Akil Narayan, "Greedy Rational
Approximation for Frequency-Domain Model Reduction of Parametric LTI Systems",
arXiv:2512.23814 (v1), https://arxiv.org/abs/2512.23814. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2512_23814/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2512_23814.AffineDecomposition
public import Papers.arxiv_2512_23814.Dissipativity

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Time-Domain LTI Trajectories, Transfer Theory, and $\mathcal{H}_\infty$-to-$L^2$ Bounds

Time-domain trajectories and ODE satisfaction, Laplace–Fourier resolvent and transfer-function
identities, $\mathcal{H}_\infty$-to-$L^2(0, \infty)$ output error bounds, stationary reduced-basis
error propagation, strong-greedy snapshot exactness, and statement-discrepancy counterexamples for
Filip Bělík, Yanlai Chen, and Akil Narayan, *Greedy Rational Approximation for Frequency-Domain
Model Reduction of Parametric LTI Systems* (`arXiv:2512.23814v1`, Sections 2.1, 2.2, and 3.1).

## Main declarations

* `LTI.stateConvolution`, `LTI.stateTrajectory`, `LTI.outputTrajectory`,
  `LTI.hasDerivAt_stateConvolution`, `LTI.hasDerivAt_stateTrajectory`.
* `LTI.integrableOn_exp_neg_mul_smul_exp`, `LTI.integral_Ici_exp_neg_mul_smul_exp`,
  `LTI.integral_Ici_exp_neg_I_mul_smul_exp`,
  `LTI.integrableOn_exp_neg_mul_smul_stateConvolution`,
  `LTI.integral_Ici_exp_neg_mul_smul_stateConvolution`,
  `LTI.laplace_algebraic_eq_stateConvolution`,
  `LTI.integral_Ici_exp_neg_mul_smul_outputTrajectory`.
* `LTI.hInftyNorm`, `LTI.bddAbove_range_norm_pencilTransfer_im`,
  `LTI.bddAbove_range_norm_pencilTransfer_sub_im`,
  `LTI.memLp_outputTrajectory_sub`, `LTI.eLpNorm_outputTrajectory_sub_le`,
  `LTI.norm_toLp_outputTrajectory_sub_le`, `LTI.norm_toLp_outputTrajectory_sub_galerkin_le`.
* `LTI.hInftyNorm_pencilTransfer_sub_petrovGalerkin_of_stateTransfer_le`,
  `LTI.hInftyNorm_pencilTransfer_sub_petrovGalerkin_le`,
  `LTI.norm_toLp_outputTrajectory_sub_petrovGalerkin_le`,
  `LTI.hInftyNorm_pencilTransfer_sub_galerkin_le`,
  `LTI.norm_toLp_outputTrajectory_sub_galerkin_of_col_le`.
* `LTI.galerkinRomError`, `LTI.galerkinRomError_eq_zero_of_mem_range`,
  `LTI.galerkinRomError_eq_zero_of_col_eq`,
  `LTI.erratum_galerkin_rom_error_missing_proj_counterexample`,
  `LTI.erratum_petrovGalerkin_non_biorthogonal_counterexample`.

## Source correspondence

Corresponds to `contents.tex` (`arXiv:2512.23814v1`):
* Section 2.1: `LTI.stateConvolution`,
  `LTI.stateTrajectory`, `LTI.outputTrajectory`, `LTI.hasDerivAt_stateConvolution`,
  `LTI.hasDerivAt_stateTrajectory`, `LTI.integral_Ici_exp_neg_mul_smul_exp`,
  `LTI.laplace_algebraic_eq_stateConvolution`,
  `LTI.integral_Ici_exp_neg_mul_smul_stateConvolution`,
  `LTI.integral_Ici_exp_neg_mul_smul_outputTrajectory`.
* Section 2.2: `LTI.hInftyNorm`, `LTI.bddAbove_range_norm_pencilTransfer_im`,
  `LTI.bddAbove_range_norm_pencilTransfer_sub_im`, `LTI.memLp_outputTrajectory_sub`,
  `LTI.eLpNorm_outputTrajectory_sub_le`, `LTI.norm_toLp_outputTrajectory_sub_le`,
  `LTI.norm_toLp_outputTrajectory_sub_galerkin_le`.
* Section 3.1 (`\label{eq:transfer_function_stationary}`, `contents.tex:160–183`):
  `LTI.hInftyNorm_pencilTransfer_sub_petrovGalerkin_le`,
  `LTI.norm_toLp_outputTrajectory_sub_petrovGalerkin_le`,
  `LTI.hInftyNorm_pencilTransfer_sub_galerkin_le`,
  `LTI.norm_toLp_outputTrajectory_sub_galerkin_of_col_le`,
  `LTI.galerkinRomError`, `LTI.galerkinRomError_eq_zero_of_mem_range`,
  `LTI.galerkinRomError_eq_zero_of_col_eq`.

## Formalization Notes

Two statement discrepancies in Section 3.1 of `arXiv:2512.23814v1` are documented with concrete
counterexamples and repaired theorems:
1. In equation (11) (`\label{errore}`, `contents.tex:195`), the Galerkin reduced-order state error
   is written $\bs{e}_{\bs{\Phi}_k}(\bs{P}) = \bs{w}(\bs{P}) - \bs{\Phi}_k (\bs{\Phi}_k^*
   \bs{M}(\bs{P}) \bs{\Phi}_k)^{-1} \bs{b}(\bs{P})$, omitting the left test projection
   $\bs{\Phi}_k^*$ on $\bs{b}(\bs{P})$. `LTI.galerkinRomError` includes $\bs{\Phi}_k^* \bs{b}$,
   `LTI.galerkinRomError_eq_zero_of_mem_range` proves snapshot exactness, and
   `LTI.erratum_galerkin_rom_error_missing_proj_counterexample` shows that omitting $\bs{\Phi}_k^*$
   yields a nonzero vector even for a unitary basis on `Fin 2`.
2. In Section 3.1 (`contents.tex:160–183`), the reduced stationary system (6) uses
   $\widetilde{\bs{M}}(\bs{P}) = \bs{\Psi}^* (i\omega \bs{I} - \bs{A}(\bs{p})) \bs{\Phi}$, whereas
   the reduced LTI transfer function (4) of (3) uses $i\omega \bs{I}_r - \bs{\Psi}^* \bs{A}(\bs{p})
   \bs{\Phi}$. Identifying these two operators requires biorthogonality $\bs{\Psi}^* \bs{\Phi} =
   \bs{I}_r$ (satisfied automatically in the semiunitary Galerkin case $\bs{\Psi} = \bs{\Phi}$,
   $\bs{\Phi}^* \bs{\Phi} = \bs{I}_r$). `LTI.erratum_petrovGalerkin_non_biorthogonal_counterexample`
   exhibits semiunitary $\bs{\Phi}, \bs{\Psi}$ and strictly dissipative $\bs{A}$ with zero
   stationary error ($\varepsilon = 0$) in (6) yet strictly positive $\mathcal{H}_\infty$ transfer
   error, and `LTI.hInftyNorm_pencilTransfer_sub_petrovGalerkin_le` proves the sharp bound under
   $\bs{\Psi}^* \bs{\Phi} = \bs{I}_r$.
-/

public section
noncomputable section
open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology Convolution FourierTransform ENNReal NNReal

namespace Papers.arxiv_2512_23814

namespace LTI

private lemma toEuclideanLin_mul_apply {α β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (M : Matrix α β ℂ) (N : Matrix β γ ℂ) (v : EuclideanSpace ℂ γ) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec v.ofLp M N).symm

private lemma real_smul_eq_complex_smul {α β : Type*} (r : ℝ) (M : Matrix α β ℂ) :
    r • M = (r : ℂ) • M := by ext i j; simp [Complex.real_smul]

private lemma hasDerivAt_exp_smul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A)) (A * NormedSpace.exp (t • A)) t := by
  have hd := ((hasDerivAt_exp_smul_const' A (t : ℂ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    t (Complex.ofRealCLM.hasDerivAt (x := t))
  have hfun : ((fun u : ℂ ↦ NormedSpace.exp (u • A)) ∘ Complex.ofReal) =
      fun r : ℝ ↦ NormedSpace.exp (r • A) :=
    funext fun r ↦ by dsimp only [Function.comp_apply]; rw [← real_smul_eq_complex_smul]
  rw [hfun] at hd
  exact hd.congr_deriv (by simp [Complex.ofRealCLM_apply])

private lemma hasDerivAt_exp_smul_matrix_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A)) (NormedSpace.exp (t • A) * A) t := by
  have hd := ((hasDerivAt_exp_smul_const A (t : ℂ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    t (Complex.ofRealCLM.hasDerivAt (x := t))
  have hfun : ((fun u : ℂ ↦ NormedSpace.exp (u • A)) ∘ Complex.ofReal) =
      fun r : ℝ ↦ NormedSpace.exp (r • A) :=
    funext fun r ↦ by dsimp only [Function.comp_apply]; rw [← real_smul_eq_complex_smul]
  rw [hfun] at hd
  exact hd.congr_deriv (by simp [Complex.ofRealCLM_apply])

private lemma continuous_exp_smul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Continuous (fun r : ℝ ↦ NormedSpace.exp (r • A)) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_matrix A t).continuousAt

private lemma exp_sub_smul_eq_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (t s : ℝ) :
    NormedSpace.exp ((t - s) • A) = NormedSpace.exp (t • A) * NormedSpace.exp ((-s) • A) := by
  have hts : (t - s) • A = (t : ℂ) • A + ((-s : ℝ) : ℂ) • A := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_neg]
    push_cast; ring
  rw [hts, real_smul_eq_complex_smul t A, real_smul_eq_complex_smul (-s) A]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _)

/-! ### 1. Time-Domain LTI Trajectories and Differential Equation Satisfaction -/

section StateTrajectories
variable {ι ιIn : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιIn] [DecidableEq ιIn]

/-- Zero-initial-state Duhamel state convolution integral
$\int_0^t \exp((t - s) A) B u(s)\,ds$ of the linear time-invariant system $(A, B)$. -/
def stateConvolution (A : Matrix ι ι ℂ) (B : Matrix ι ιIn ℂ)
    (u : ℝ → EuclideanSpace ℂ ιIn) (t : ℝ) : EuclideanSpace ℂ ι :=
  ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • A)).toEuclideanLin (B.toEuclideanLin (u s))

theorem stateConvolution_def (A : Matrix ι ι ℂ) (B : Matrix ι ιIn ℂ)
    (u : ℝ → EuclideanSpace ℂ ιIn) (t : ℝ) :
    stateConvolution A B u t = ∫ s in (0 : ℝ)..t,
      (NormedSpace.exp ((t - s) • A)).toEuclideanLin (B.toEuclideanLin (u s)) := by rfl

@[simp, grind =] theorem stateConvolution_zero (A : Matrix ι ι ℂ) (B : Matrix ι ιIn ℂ)
    (u : ℝ → EuclideanSpace ℂ ιIn) : stateConvolution A B u 0 = 0 := by
  rw [stateConvolution_def, intervalIntegral.integral_same]

/-- State trajectory $x(t) = \exp(t A) x_0 + \int_0^t \exp((t - s) A) B u(s)\,ds$ of the linear
time-invariant system $\dot{x}(t) = A x(t) + B u(t)$ with initial state $x(0) = x_0$. -/
def stateTrajectory (A : Matrix ι ι ℂ) (B : Matrix ι ιIn ℂ) (x₀ : EuclideanSpace ℂ ι)
    (u : ℝ → EuclideanSpace ℂ ιIn) (t : ℝ) : EuclideanSpace ℂ ι :=
  (NormedSpace.exp (t • A)).toEuclideanLin x₀ + stateConvolution A B u t

theorem stateTrajectory_def (A : Matrix ι ι ℂ) (B : Matrix ι ιIn ℂ) (x₀ : EuclideanSpace ℂ ι)
    (u : ℝ → EuclideanSpace ℂ ιIn) (t : ℝ) :
    stateTrajectory A B x₀ u t =
      (NormedSpace.exp (t • A)).toEuclideanLin x₀ + stateConvolution A B u t := by rfl

@[simp, grind =] theorem stateTrajectory_zero (A : Matrix ι ι ℂ) (B : Matrix ι ιIn ℂ)
    (x₀ : EuclideanSpace ℂ ι) (u : ℝ → EuclideanSpace ℂ ιIn) :
    stateTrajectory A B x₀ u 0 = x₀ := by
  rw [stateTrajectory_def, zero_smul, NormedSpace.exp_zero, stateConvolution_zero, add_zero]
  exact WithLp.ofLp_injective 2 (Matrix.one_mulVec x₀.ofLp)

@[simp, grind =] theorem stateTrajectory_zero_x₀ (A : Matrix ι ι ℂ) (B : Matrix ι ιIn ℂ)
    (u : ℝ → EuclideanSpace ℂ ιIn) (t : ℝ) :
    stateTrajectory A B 0 u t = stateConvolution A B u t := by
  rw [stateTrajectory_def, map_zero, zero_add]

/-- For every continuous input `u`, the Duhamel state convolution `stateConvolution A B u` is
differentiable everywhere on `ℝ` and satisfies $\dot{x}(t) = A x(t) + B u(t)$. -/
theorem hasDerivAt_stateConvolution (A : Matrix ι ι ℂ) (B : Matrix ι ιIn ℂ)
    {u : ℝ → EuclideanSpace ℂ ιIn} (hu : Continuous u) (t : ℝ) :
    HasDerivAt (stateConvolution A B u)
      (A.toEuclideanLin (stateConvolution A B u t) + B.toEuclideanLin (u t)) t := by
  let toCLMℝ : Matrix ι ι ℂ →L[ℝ] (EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M).restrictScalars ℝ
        map_add' := fun M₁ M₂ ↦ by ext v i; simp
        map_smul' := fun r M ↦ by
          ext v i; simp [Matrix.smul_mulVec, Complex.real_smul] }
  let c : ℝ → EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι :=
    fun r ↦ toCLMℝ (NormedSpace.exp (r • A))
  let g : ℝ → EuclideanSpace ℂ ι :=
    fun s ↦ (NormedSpace.exp ((-s) • A)).toEuclideanLin (B.toEuclideanLin (u s))
  have hg_cont : Continuous g :=
    (Matrix.continuous_uncurry_toEuclideanCLM (𝕜 := ℂ) (n := ι)).comp
      (((continuous_exp_smul_matrix A).comp continuous_neg).prodMk
        (B.toEuclideanLin.toContinuousLinearMap.continuous.comp hu))
  have hstate_eq : stateConvolution A B u = fun r ↦ c r (∫ s in (0 : ℝ)..r, g s) := by
    funext r
    rw [stateConvolution_def, ← (c r).intervalIntegral_comp_comm (hg_cont.intervalIntegrable 0 r)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change (NormedSpace.exp ((r - s) • A)).toEuclideanLin (B.toEuclideanLin (u s)) =
      (NormedSpace.exp (r • A)).toEuclideanLin (g s)
    rw [exp_sub_smul_eq_mul, toEuclideanLin_mul_apply]
  have hc_deriv : HasDerivAt c (toCLMℝ (A * NormedSpace.exp (t • A))) t :=
    toCLMℝ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_matrix A t)
  have hprod := hc_deriv.clm_apply ((hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt)
  rw [← hstate_eq] at hprod
  convert hprod using 1
  have h1 : (toCLMℝ (A * NormedSpace.exp (t • A))) (∫ s in (0 : ℝ)..t, g s) =
      A.toEuclideanLin (stateConvolution A B u t) := by
    rw [hstate_eq]; exact toEuclideanLin_mul_apply A (NormedSpace.exp (t • A)) _
  have h2 : c t (g t) = B.toEuclideanLin (u t) := by
    change (NormedSpace.exp (t • A)).toEuclideanLin
      ((NormedSpace.exp ((-t) • A)).toEuclideanLin (B.toEuclideanLin (u t))) = _
    rw [← toEuclideanLin_mul_apply, ← exp_sub_smul_eq_mul, sub_self, zero_smul,
      NormedSpace.exp_zero]
    exact WithLp.ofLp_injective 2 (Matrix.one_mulVec _)
  rw [h1, h2]

/-- For every initial state `x₀` and continuous input `u`, `stateTrajectory A B x₀ u` satisfies
the linear time-invariant differential equation $\dot{x}(t) = A x(t) + B u(t)$ everywhere on `ℝ`. -/
theorem hasDerivAt_stateTrajectory (A : Matrix ι ι ℂ) (B : Matrix ι ιIn ℂ)
    (x₀ : EuclideanSpace ℂ ι) {u : ℝ → EuclideanSpace ℂ ιIn} (hu : Continuous u) (t : ℝ) :
    HasDerivAt (stateTrajectory A B x₀ u)
      (A.toEuclideanLin (stateTrajectory A B x₀ u t) + B.toEuclideanLin (u t)) t := by
  let evalx₀ : Matrix ι ι ℂ →L[ℝ] EuclideanSpace ℂ ι :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M.toEuclideanLin x₀
        map_add' := fun M₁ M₂ ↦ by simp
        map_smul' := fun r M ↦ by ext i; simp [Matrix.smul_mulVec, Complex.real_smul] }
  have hhom : HasDerivAt (fun r : ℝ ↦ (NormedSpace.exp (r • A)).toEuclideanLin x₀)
      (A.toEuclideanLin ((NormedSpace.exp (t • A)).toEuclideanLin x₀)) t := by
    have hd := evalx₀.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_matrix A t)
    have heq : evalx₀ (A * NormedSpace.exp (t • A)) =
        A.toEuclideanLin ((NormedSpace.exp (t • A)).toEuclideanLin x₀) :=
      toEuclideanLin_mul_apply A (NormedSpace.exp (t • A)) x₀
    rwa [heq] at hd
  have hsum := hhom.fun_add (hasDerivAt_stateConvolution A B hu t)
  have htraj : (fun r ↦ (NormedSpace.exp (r • A)).toEuclideanLin x₀ + stateConvolution A B u r) =
      stateTrajectory A B x₀ u := funext fun r ↦ (stateTrajectory_def A B x₀ u r).symm
  rw [htraj] at hsum
  convert hsum using 1
  rw [stateTrajectory_def, map_add, add_assoc]

end StateTrajectories

section OutputTrajectories
variable {ι ιIn ιOut : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιIn] [DecidableEq ιIn]

/-- Zero-initial-state output trajectory $y(t) = C \int_0^t \exp((t - s) A) B u(s)\,ds$ of the
linear time-invariant system $(A, B, C)$. -/
def outputTrajectory (A : Matrix ι ι ℂ) (B : Matrix ι ιIn ℂ) (C : Matrix ιOut ι ℂ)
    (u : ℝ → EuclideanSpace ℂ ιIn) (t : ℝ) : EuclideanSpace ℂ ιOut :=
  C.toEuclideanLin (stateConvolution A B u t)

theorem outputTrajectory_def (A : Matrix ι ι ℂ) (B : Matrix ι ιIn ℂ) (C : Matrix ιOut ι ℂ)
    (u : ℝ → EuclideanSpace ℂ ιIn) (t : ℝ) :
    outputTrajectory A B C u t = C.toEuclideanLin (stateConvolution A B u t) := by rfl

@[simp, grind =] theorem outputTrajectory_zero (A : Matrix ι ι ℂ) (B : Matrix ι ιIn ℂ)
    (C : Matrix ιOut ι ℂ) (u : ℝ → EuclideanSpace ℂ ιIn) : outputTrajectory A B C u 0 = 0 := by
  rw [outputTrajectory_def, stateConvolution_zero, map_zero]

end OutputTrajectories

/-! ### 2. Laplace–Fourier Resolvent and Frequency-Domain Algebraic Equations -/

section LaplaceResolvent
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a Hurwitz matrix `A` and any complex frequency `s` with `0 ≤ s.re`, the Laplace integrand
`t ↦ Complex.exp (-(s * t)) • NormedSpace.exp (t • A)` is Bochner-integrable on `[0, ∞)`. -/
theorem integrableOn_exp_neg_mul_smul_exp {A : Matrix ι ι ℂ} (hA : (IsHurwitzMatrix A)) {s : ℂ}
    (hs : 0 ≤ s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) • NormedSpace.exp (t • A))
      (Ici (0 : ℝ)) := by
  obtain ⟨K, α, _, hα, hdecay⟩ := hA.exists_norm_exp_smul_le
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have hdom : IntegrableOn (fun t : ℝ ↦ K * Real.exp (-α * t)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul K
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) • NormedSpace.exp (t • A)) :=
    (Complex.continuous_exp.comp (continuous_neg.comp (continuous_const.mul
      Complex.continuous_ofReal))).smul (continuous_exp_smul_matrix A)
  refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  rw [norm_smul, Complex.norm_exp]
  have hre : (-(s * (t : ℂ))).re = -(s.re * t) := by
    rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hexp_le : Real.exp (-(s * (t : ℂ))).re ≤ 1 := by rw [hre, Real.exp_le_one_iff]; nlinarith
  exact (mul_le_mul hexp_le (hdecay t ht0) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- **Laplace resolvent identity**: for a Hurwitz matrix `A` and any `s : ℂ` with `0 ≤ s.re`,
$\int_{[0, \infty)} e^{-s t} e^{t A}\,dt = (s I - A)^{-1}$. -/
theorem integral_Ici_exp_neg_mul_smul_exp {A : Matrix ι ι ℂ} (hA : (IsHurwitzMatrix A)) {s : ℂ}
    (hs : 0 ≤ s.re) :
    (∫ t in Ici (0 : ℝ), Complex.exp (-(s * (t : ℂ))) • NormedSpace.exp (t • A)) =
      (s • (1 : Matrix ι ι ℂ) - A)⁻¹ := by
  have hunit : IsUnit (s • (1 : Matrix ι ι ℂ) - A) :=
    ((Matrix.isHurwitzPencil_iff 1 A).mp hA.isHurwitzPencil).2 s hs
  have hdet : IsUnit (s • (1 : Matrix ι ι ℂ) - A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  let R : Matrix ι ι ℂ := (s • (1 : Matrix ι ι ℂ) - A)⁻¹
  let F : ℝ → Matrix ι ι ℂ :=
    fun t ↦ (-Complex.exp (-(s * (t : ℂ)))) • (NormedSpace.exp (t • A) * R)
  let f : ℝ → Matrix ι ι ℂ :=
    fun t ↦ Complex.exp (-(s * (t : ℂ))) • NormedSpace.exp (t • A)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (f t) t := by
    intro t _
    have hlin : HasDerivAt (fun r : ℝ ↦ -(s * (r : ℂ))) (-s) t := by
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul s).fun_neg
      exact h1.congr_deriv (by simp [Complex.ofRealCLM_apply])
    have hcexp : HasDerivAt (fun r : ℝ ↦ -Complex.exp (-(s * (r : ℂ))))
        (s * Complex.exp (-(s * (t : ℂ)))) t := by
      have hc := ((Complex.hasDerivAt_exp (-(s * (t : ℂ)))).hasFDerivAt.restrictScalars ℝ
        |>.comp_hasDerivAt t hlin).fun_neg
      exact hc.congr_deriv (by simp)
    have hexpR : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A) * R)
        ((NormedSpace.exp (t • A) * A) * R) t := by
      let mulR : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
        (ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)).flip R
      exact mulR.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_matrix_right A t)
    convert hcexp.smul hexpR using 1
    dsimp only [f]
    calc
      Complex.exp (-(s * (t : ℂ))) • NormedSpace.exp (t • A)
        = Complex.exp (-(s * (t : ℂ))) •
            (NormedSpace.exp (t • A) * ((s • (1 : Matrix ι ι ℂ) - A) * R)) := by
            rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = (-Complex.exp (-(s * (t : ℂ)))) • ((NormedSpace.exp (t • A) * A) * R) +
            (s * Complex.exp (-(s * (t : ℂ)))) • (NormedSpace.exp (t • A) * R) := by
            rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub,
              Matrix.mul_smul, Matrix.mul_assoc, smul_sub, smul_smul, mul_comm _ s,
              neg_smul, sub_eq_add_neg, add_comm]
  have htendsto : Tendsto F atTop (𝓝 0) := by
    obtain ⟨K, α, _, hα, hdecay⟩ := hA.exists_norm_exp_smul_le
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound_zero : Tendsto (fun t : ℝ ↦ K * Real.exp (-α * t) * ‖R‖) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hα) tendsto_id)
      simpa using (hexp0.const_mul K).mul_const ‖R‖
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_zero
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    have ht0 : 0 ≤ t := ht
    dsimp only [F]
    rw [norm_smul, norm_neg, Complex.norm_exp]
    have hre : (-(s * (t : ℂ))).re = -(s.re * t) := by
      rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hexp_le : Real.exp (-(s * (t : ℂ))).re ≤ 1 := by rw [hre, Real.exp_le_one_iff]; nlinarith
    calc
      Real.exp (-(s * (t : ℂ))).re * ‖NormedSpace.exp (t • A) * R‖
        ≤ 1 * (‖NormedSpace.exp (t • A)‖ * ‖R‖) :=
          mul_le_mul hexp_le (Matrix.l2_opNorm_mul _ _) (norm_nonneg _) zero_le_one
      _ ≤ K * Real.exp (-α * t) * ‖R‖ := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right (hdecay t ht0) (norm_nonneg _)
  have hint_Ioi : IntegrableOn f (Ioi (0 : ℝ)) :=
    Iff.mp integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_neg_mul_smul_exp hA hs)
  rw [integral_Ici_eq_integral_Ioi, integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_Ioi htendsto]
  dsimp only [F]
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, zero_smul,
    NormedSpace.exp_zero, Matrix.one_mul, neg_smul, one_smul, zero_sub, neg_neg]
  rfl

/-- Imaginary-axis specialization of the Laplace–Fourier resolvent integral at $s = i\omega$:
$\int_{[0, \infty)} e^{-i\omega t} e^{t A}\,dt = ((i\omega) I - A)^{-1}$ for all
$\omega \in \mathbb{R}$. -/
theorem integral_Ici_exp_neg_I_mul_smul_exp {A : Matrix ι ι ℂ} (hA : (IsHurwitzMatrix A)) (ω : ℝ) :
    (∫ t in Ici (0 : ℝ),
        Complex.exp (-((Complex.I * (ω : ℂ)) * (t : ℂ))) • NormedSpace.exp (t • A)) =
      ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹ :=
  integral_Ici_exp_neg_mul_smul_exp hA (by simp)

end LaplaceResolvent

section LaplaceTrajectories
variable {ι ιIn : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιIn] [DecidableEq ιIn]

private noncomputable def stateConvBilin (B : Matrix ι ιIn ℂ) :
    EuclideanSpace ℂ ιIn →L[ℝ] Matrix ι ι ℂ →L[ℝ] EuclideanSpace ℂ ι :=
  LinearMap.mkContinuous₂
    { toFun := fun v ↦
        { toFun := fun M ↦ M.toEuclideanLin (B.toEuclideanLin v)
          map_add' := fun M₁ M₂ ↦ by simp
          map_smul' := fun r M ↦ by ext i; simp [Matrix.smul_mulVec, Complex.real_smul] }
      map_add' := fun v₁ v₂ ↦ by ext M i; simp
      map_smul' := fun r v ↦ by ext M i; simp [Complex.real_smul] }
    ‖(B.toEuclideanLin).toContinuousLinearMap‖
    fun v M ↦ by
      have hM := M.l2_opNorm_mulVec (B.toEuclideanLin v)
      have heq : (EuclideanSpace.equiv ι ℂ).symm (M *ᵥ (B.toEuclideanLin v).ofLp) =
          M.toEuclideanLin (B.toEuclideanLin v) := rfl
      rw [heq] at hM
      calc
        ‖M.toEuclideanLin (B.toEuclideanLin v)‖
          ≤ ‖M‖ * ‖(B.toEuclideanLin).toContinuousLinearMap v‖ := hM
        _ ≤ ‖M‖ * (‖(B.toEuclideanLin).toContinuousLinearMap‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left
              ((B.toEuclideanLin).toContinuousLinearMap.le_opNorm v) (norm_nonneg M)
        _ = ‖(B.toEuclideanLin).toContinuousLinearMap‖ * ‖v‖ * ‖M‖ := by ring

private lemma stateConvBilin_apply (B : Matrix ι ιIn ℂ) (v : EuclideanSpace ℂ ιIn)
    (M : Matrix ι ι ℂ) : stateConvBilin B v M = M.toEuclideanLin (B.toEuclideanLin v) := rfl

private lemma exp_smul_stateConvolution_eq_posConvolution (A : Matrix ι ι ℂ) (B : Matrix ι ιIn ℂ)
    (u : ℝ → EuclideanSpace ℂ ιIn) (s : ℂ) {t : ℝ} (ht : 0 < t) :
    Complex.exp (-(s * (t : ℂ))) • stateConvolution A B u t =
      posConvolution (fun τ ↦ Complex.exp (-(s * (τ : ℂ))) • u τ)
        (fun r ↦ Complex.exp (-(s * (r : ℂ))) • NormedSpace.exp (r • A))
        (stateConvBilin B) volume t := by
  rw [posConvolution, indicator_of_mem ht, stateConvolution_def, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [stateConvBilin_apply, map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_smul]
  congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- For a Hurwitz matrix `A`, `0 ≤ s.re`, and any input `u` whose damped trajectory
`t ↦ Complex.exp (-(s * t)) • u t` is integrable on `[0, ∞)`, the damped zero-initial-state
trajectory `t ↦ Complex.exp (-(s * t)) • stateConvolution A B u t` is integrable on `[0, ∞)`. -/
theorem integrableOn_exp_neg_mul_smul_stateConvolution {A : Matrix ι ι ℂ}
    (hA : (IsHurwitzMatrix A)) (B : Matrix ι ιIn ℂ) {u : ℝ → EuclideanSpace ℂ ιIn} {s : ℂ}
    (hs : 0 ≤ s.re)
    (hu : Integrable (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) • u t)
      (volume.restrict (Ici (0 : ℝ)))) :
    Integrable (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) • stateConvolution A B u t)
      (volume.restrict (Ici (0 : ℝ))) := by
  change IntegrableOn _ (Ici (0 : ℝ)) volume
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have hu_Ioi : IntegrableOn (fun τ : ℝ ↦ Complex.exp (-(s * (τ : ℂ))) • u τ) (Ioi (0 : ℝ)) :=
    Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hu
  have hg_Ioi : IntegrableOn
      (fun r : ℝ ↦ Complex.exp (-(s * (r : ℂ))) • NormedSpace.exp (r • A)) (Ioi (0 : ℝ)) :=
    Iff.mp integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_neg_mul_smul_exp hA hs)
  refine ((integrable_posConvolution hu_Ioi hg_Ioi (stateConvBilin B)).integrableOn
    (s := Ioi (0 : ℝ))).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  exact (exp_smul_stateConvolution_eq_posConvolution A B u s ht).symm

/-- **Frequency-domain state transfer identity**: for Hurwitz `A`, `0 ≤ s.re`, and Laplace-
integrable `u`, the Laplace transform of the zero-initial-state trajectory equals `W(s) U(s)` where
`W(s) = stateTransfer A B s = (s • 1 - A)⁻¹ * B`. -/
theorem integral_Ici_exp_neg_mul_smul_stateConvolution {A : Matrix ι ι ℂ}
    (hA : (IsHurwitzMatrix A)) (B : Matrix ι ιIn ℂ) {u : ℝ → EuclideanSpace ℂ ιIn} {s : ℂ}
    (hs : 0 ≤ s.re)
    (hu : Integrable (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) • u t)
      (volume.restrict (Ici (0 : ℝ)))) :
    (∫ t in Ici (0 : ℝ), Complex.exp (-(s * (t : ℂ))) • stateConvolution A B u t) =
      (stateTransfer A B s).toEuclideanLin
        (∫ t in Ici (0 : ℝ), Complex.exp (-(s * (t : ℂ))) • u t) := by
  have hu_Ioi : IntegrableOn (fun τ : ℝ ↦ Complex.exp (-(s * (τ : ℂ))) • u τ) (Ioi (0 : ℝ)) :=
    Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hu
  have hg_Ioi : IntegrableOn
      (fun r : ℝ ↦ Complex.exp (-(s * (r : ℂ))) • NormedSpace.exp (r • A)) (Ioi (0 : ℝ)) :=
    Iff.mp integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_neg_mul_smul_exp hA hs)
  have hcongr : ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * (t : ℂ))) • stateConvolution A B u t =
      ∫ t in Ioi (0 : ℝ), ∫ τ in (0 : ℝ)..t,
        stateConvBilin B (Complex.exp (-(s * (τ : ℂ))) • u τ)
          (Complex.exp (-(s * ((t - τ : ℝ) : ℂ))) • NormedSpace.exp ((t - τ) • A)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [exp_smul_stateConvolution_eq_posConvolution A B u s ht, posConvolution,
        indicator_of_mem ht]
  rw [integral_Ici_eq_integral_Ioi, hcongr,
    integral_posConvolution hu_Ioi hg_Ioi (stateConvBilin B), ← integral_Ici_eq_integral_Ioi,
    ← integral_Ici_eq_integral_Ioi, integral_Ici_exp_neg_mul_smul_exp hA hs, stateConvBilin_apply,
    ← toEuclideanLin_mul_apply, ← stateTransfer_def]

/-- **Frequency-domain algebraic state equation**: under the hypotheses of
`integral_Ici_exp_neg_mul_smul_stateConvolution`, the Laplace transforms $X(s)$ and $U(s)$ satisfy
$s X(s) = A X(s) + B U(s)$. -/
theorem laplace_algebraic_eq_stateConvolution {A : Matrix ι ι ℂ} (hA : (IsHurwitzMatrix A))
    (B : Matrix ι ιIn ℂ) {u : ℝ → EuclideanSpace ℂ ιIn} {s : ℂ} (hs : 0 ≤ s.re)
    (hu : Integrable (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) • u t)
      (volume.restrict (Ici (0 : ℝ)))) :
    s • (∫ t in Ici (0 : ℝ), Complex.exp (-(s * (t : ℂ))) • stateConvolution A B u t) =
      A.toEuclideanLin
          (∫ t in Ici (0 : ℝ), Complex.exp (-(s * (t : ℂ))) • stateConvolution A B u t) +
        B.toEuclideanLin (∫ t in Ici (0 : ℝ), Complex.exp (-(s * (t : ℂ))) • u t) := by
  set U := ∫ t in Ici (0 : ℝ), Complex.exp (-(s * (t : ℂ))) • u t
  set X := ∫ t in Ici (0 : ℝ), Complex.exp (-(s * (t : ℂ))) • stateConvolution A B u t
  have hX : X = (stateTransfer A B s).toEuclideanLin U :=
    integral_Ici_exp_neg_mul_smul_stateConvolution hA B hs hu
  have hdet : IsUnit (s • (1 : Matrix ι ι ℂ) - A).det := (Matrix.isUnit_iff_isUnit_det _).mp
    (((Matrix.isHurwitzPencil_iff 1 A).mp hA.isHurwitzPencil).2 s hs)
  have hsub : (s • (1 : Matrix ι ι ℂ) - A).toEuclideanLin X = B.toEuclideanLin U := by
    rw [hX, ← toEuclideanLin_mul_apply, stateTransfer_def, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hone : (1 : Matrix ι ι ℂ).toEuclideanLin X = X :=
    WithLp.ofLp_injective 2 (Matrix.one_mulVec X.ofLp)
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hone,
    sub_eq_iff_eq_add'] at hsub
  exact hsub

/-- **Frequency-domain output transfer identity**: for Hurwitz `A`, `0 ≤ s.re`, and Laplace-
integrable `u`, the Laplace transform of `outputTrajectory A B C u` equals `H(s) U(s)` where
`H(s) = Matrix.pencilTransfer 1 A B C s = C * (s • 1 - A)⁻¹ * B`. -/
theorem integral_Ici_exp_neg_mul_smul_outputTrajectory {ιOut : Type*} [Fintype ιOut]
    {A : Matrix ι ι ℂ} (hA : (IsHurwitzMatrix A)) (B : Matrix ι ιIn ℂ) (C : Matrix ιOut ι ℂ)
    {u : ℝ → EuclideanSpace ℂ ιIn} {s : ℂ} (hs : 0 ≤ s.re)
    (hu : Integrable (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) • u t)
      (volume.restrict (Ici (0 : ℝ)))) :
    (∫ t in Ici (0 : ℝ), Complex.exp (-(s * (t : ℂ))) • outputTrajectory A B C u t) =
      (Matrix.pencilTransfer 1 A B C s).toEuclideanLin
        (∫ t in Ici (0 : ℝ), Complex.exp (-(s * (t : ℂ))) • u t) := by
  let cCLM : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ιOut :=
    ((C.toEuclideanLin).toContinuousLinearMap).restrictScalars ℝ
  have hcomm : (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) • outputTrajectory A B C u t) =
      fun t : ℝ ↦ cCLM (Complex.exp (-(s * (t : ℂ))) • stateConvolution A B u t) := by
    ext t i; rw [outputTrajectory_def]
    change (Complex.exp (-(s * (t : ℂ))) • C.toEuclideanLin (stateConvolution A B u t)).ofLp i =
      (C.toEuclideanLin (Complex.exp (-(s * (t : ℂ))) • stateConvolution A B u t)).ofLp i
    rw [map_smul]
  rw [hcomm, cCLM.integral_comp_comm (integrableOn_exp_neg_mul_smul_stateConvolution hA B hs hu)]
  change C.toEuclideanLin
      (∫ t in Ici (0 : ℝ), Complex.exp (-(s * (t : ℂ))) • stateConvolution A B u t) = _
  rw [integral_Ici_exp_neg_mul_smul_stateConvolution hA B hs hu, ← toEuclideanLin_mul_apply,
    ← pencilTransfer_one_eq_mul_stateTransfer]

end LaplaceTrajectories

/-! ### 3. $\mathcal{H}_\infty$ Norm and Frequency-to-Time $L^2(0, \infty)$ Error Bound -/

section HInftyNorm
variable {ιOut ιIn : Type*} [Fintype ιOut] [Fintype ιIn] [DecidableEq ιIn]

/-- Imaginary-axis $\mathcal{H}_\infty$ norm $\sup_{\omega \in \mathbb{R}} \|F(\omega)\|_2$ of a
frequency-response matrix function `F : ℝ → Matrix ιOut ιIn ℂ` under the Euclidean operator norm. -/
def hInftyNorm (F : ℝ → Matrix ιOut ιIn ℂ) : ℝ := sSup (Set.range fun ω : ℝ ↦ ‖F ω‖)

theorem hInftyNorm_def (F : ℝ → Matrix ιOut ιIn ℂ) :
    hInftyNorm F = sSup (Set.range fun ω : ℝ ↦ ‖F ω‖) := by rfl

/-- `LTI.hInftyNorm F` is nonnegative for every `F`. -/
theorem hInftyNorm_nonneg (F : ℝ → Matrix ιOut ιIn ℂ) : 0 ≤ hInftyNorm F := by
  rw [hInftyNorm_def]
  by_cases hb : BddAbove (Set.range fun ω : ℝ ↦ ‖F ω‖)
  · exact (norm_nonneg (F 0)).trans (le_csSup hb ⟨0, rfl⟩)
  · rw [csSup_of_not_bddAbove hb, Real.sSup_empty]

/-- When `ω ↦ ‖F ω‖` is bounded above, every frequency evaluation is bounded by `hInftyNorm F`. -/
theorem norm_le_hInftyNorm {F : ℝ → Matrix ιOut ιIn ℂ}
    (hb : BddAbove (Set.range fun ω : ℝ ↦ ‖F ω‖)) (ω : ℝ) : ‖F ω‖ ≤ hInftyNorm F := by
  rw [hInftyNorm_def]; exact le_csSup hb ⟨ω, rfl⟩

/-- Pointwise operator-norm bounds across all `ω : ℝ` bound `hInftyNorm F`. -/
theorem hInftyNorm_le_of_forall_le {F : ℝ → Matrix ιOut ιIn ℂ} {M : ℝ}
    (h : ∀ ω : ℝ, ‖F ω‖ ≤ M) : hInftyNorm F ≤ M := by
  rw [hInftyNorm_def]; refine csSup_le ⟨‖F 0‖, 0, rfl⟩ ?_; rintro _ ⟨ω, rfl⟩; exact h ω

end HInftyNorm

section FrequencyToTimeBound
variable {ι ρ ιIn ιOut : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
  [Fintype ιIn] [DecidableEq ιIn] [Fintype ιOut]

private noncomputable def matToEuclideanCLM :
    Matrix ιOut ιIn ℂ ≃ₗᵢ[ℂ] (EuclideanSpace ℂ ιIn →L[ℂ] EuclideanSpace ℂ ιOut) :=
  { (Matrix.toEuclideanLin (𝕜 := ℂ) (m := ιOut) (n := ιIn)).trans
      LinearMap.toContinuousLinearMap with
    norm_map' := fun M ↦ (Matrix.l2_opNorm_def M).symm }

omit [Fintype ρ] [DecidableEq ρ] [Fintype ιIn] [DecidableEq ιIn] [Fintype ιOut] in
/-- For a Hurwitz matrix `A`, the resolvent norm `‖(s • 1 - A)⁻¹‖` is uniformly bounded over the
closed right half-plane `{s : ℂ | 0 ≤ s.re}`. -/
theorem exists_norm_resolvent_le_of_re_nonneg {A : Matrix ι ι ℂ} (hA : (IsHurwitzMatrix A)) :
    ∃ M > 0, ∀ s : ℂ, 0 ≤ s.re → ‖(s • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ M := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := hA.exists_norm_exp_smul_le
  refine ⟨K / α, div_pos hK hα, fun s hs ↦ ?_⟩
  rw [← integral_Ici_exp_neg_mul_smul_exp hA hs]
  have hint : IntegrableOn
      (fun t : ℝ ↦ ‖Complex.exp (-(s * (t : ℂ))) • NormedSpace.exp (t • A)‖) (Ioi (0 : ℝ)) :=
    (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_neg_mul_smul_exp hA hs)).norm
  have hdom : IntegrableOn (fun t : ℝ ↦ K * Real.exp (-α * t)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul K
  calc
    ‖∫ t in Ici (0 : ℝ), Complex.exp (-(s * (t : ℂ))) • NormedSpace.exp (t • A)‖
      ≤ ∫ t in Ici (0 : ℝ), ‖Complex.exp (-(s * (t : ℂ))) • NormedSpace.exp (t • A)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t in Ioi (0 : ℝ), ‖Complex.exp (-(s * (t : ℂ))) • NormedSpace.exp (t • A)‖ :=
        integral_Ici_eq_integral_Ioi
    _ ≤ ∫ t in Ioi (0 : ℝ), K * Real.exp (-α * t) := by
        refine setIntegral_mono_on hint hdom measurableSet_Ioi fun t ht ↦ ?_
        rw [norm_smul, Complex.norm_exp]
        have hre : (-(s * (t : ℂ))).re = -(s.re * t) := by
          rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero]
        have hexp_le : Real.exp (-(s * (t : ℂ))).re ≤ 1 := by
          have ht0 : 0 ≤ t := le_of_lt ht
          rw [hre, Real.exp_le_one_iff]; nlinarith
        exact (mul_le_mul hexp_le (hdecay t (le_of_lt ht)) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _)
    _ = K / α := by
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hα) 0]
        simp only [mul_zero, Real.exp_zero, div_neg]; ring

omit [Fintype ρ] [DecidableEq ρ] in
/-- For any Hurwitz matrix `A`, the imaginary-axis transfer-function norm
`ω ↦ ‖Matrix.pencilTransfer 1 A B C (Complex.I * ω)‖` is bounded above on `ℝ`. -/
theorem bddAbove_range_norm_pencilTransfer_im {A : Matrix ι ι ℂ} (hA : (IsHurwitzMatrix A))
    (B : Matrix ι ιIn ℂ) (C : Matrix ιOut ι ℂ) :
    BddAbove (Set.range fun ω : ℝ ↦ ‖Matrix.pencilTransfer 1 A B C (Complex.I * (ω : ℂ))‖) := by
  obtain ⟨M, _, hres⟩ := exists_norm_resolvent_le_of_re_nonneg hA
  refine ⟨‖C‖ * M * ‖B‖, ?_⟩
  rintro _ ⟨ω, rfl⟩; dsimp only; rw [Matrix.pencilTransfer_def]
  calc
    ‖C * ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹ * B‖
      ≤ ‖C * ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ * ‖B‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖C‖ * ‖((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹‖) * ‖B‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg B)
    _ ≤ ‖C‖ * M * ‖B‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hres _ (by simp)) (norm_nonneg C)) (norm_nonneg B)

/-- For Hurwitz matrices `A` and `Atilde`, the imaginary-axis transfer-function difference norm is
bounded above on `ℝ`. -/
theorem bddAbove_range_norm_pencilTransfer_sub_im {A : Matrix ι ι ℂ} (hA : (IsHurwitzMatrix A))
    {Atilde : Matrix ρ ρ ℂ} (hAtilde : (IsHurwitzMatrix Atilde))
    (B : Matrix ι ιIn ℂ) (C : Matrix ιOut ι ℂ)
    (Btilde : Matrix ρ ιIn ℂ) (Ctilde : Matrix ιOut ρ ℂ) :
    BddAbove (Set.range fun ω : ℝ ↦
      ‖Matrix.pencilTransfer 1 A B C (Complex.I * (ω : ℂ)) -
        Matrix.pencilTransfer 1 Atilde Btilde Ctilde (Complex.I * (ω : ℂ))‖) := by
  obtain ⟨M₁, hM₁⟩ := bddAbove_range_norm_pencilTransfer_im hA B C
  obtain ⟨M₂, hM₂⟩ := bddAbove_range_norm_pencilTransfer_im hAtilde Btilde Ctilde
  refine ⟨M₁ + M₂, ?_⟩; rintro _ ⟨ω, rfl⟩
  exact (norm_sub_le _ _).trans (add_le_add (hM₁ ⟨ω, rfl⟩) (hM₂ ⟨ω, rfl⟩))

omit [Fintype ρ] [DecidableEq ρ] in
private noncomputable def sandwichCLM (B : Matrix ι ιIn ℂ) (C : Matrix ιOut ι ℂ) :
    Matrix ι ι ℂ →L[ℂ] Matrix ιOut ιIn ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ C * X * B
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun z X ↦ by
        ext i j; simp [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc] }

omit [Fintype ρ] [DecidableEq ρ] in
private lemma integrableOn_exp_impulse_matrix {A : Matrix ι ι ℂ} (hA : (IsHurwitzMatrix A))
    (B : Matrix ι ιIn ℂ) (C : Matrix ιOut ι ℂ) {s : ℂ} (hs : 0 ≤ s.re) :
    IntegrableOn (fun t : ℝ ↦
      Complex.exp (-(s * (t : ℂ))) • (C * NormedSpace.exp (t • A) * B)) (Ioi (0 : ℝ)) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ sandwichCLM B C
      (Complex.exp (-(s * (t : ℂ))) • NormedSpace.exp (t • A))) (Ioi (0 : ℝ)) :=
    (sandwichCLM B C).integrable_comp
      (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_neg_mul_smul_exp hA hs))
  refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  change sandwichCLM B C (Complex.exp _ • NormedSpace.exp (t • A)) = _
  rw [map_smul]; rfl

omit [Fintype ρ] [DecidableEq ρ] in
private lemma integral_Ioi_exp_impulse_eq_pencilTransfer {A : Matrix ι ι ℂ}
    (hA : (IsHurwitzMatrix A)) (B : Matrix ι ιIn ℂ) (C : Matrix ιOut ι ℂ) (ω : ℝ) :
    (∫ t in Ioi (0 : ℝ),
        Complex.exp (-((Complex.I * (ω : ℂ)) * (t : ℂ))) •
          (C * NormedSpace.exp (t • A) * B)) =
      Matrix.pencilTransfer 1 A B C (Complex.I * (ω : ℂ)) := by
  let sR := (sandwichCLM B C).restrictScalars ℝ
  have hcomm : (fun t : ℝ ↦ Complex.exp (-((Complex.I * (ω : ℂ)) * (t : ℂ))) •
        (C * NormedSpace.exp (t • A) * B)) =
      fun t : ℝ ↦ sR (Complex.exp (-((Complex.I * (ω : ℂ)) * (t : ℂ))) •
        NormedSpace.exp (t • A)) := by
    funext t; exact ((sandwichCLM B C).map_smul _ _).symm
  have hint := Iff.mp integrableOn_Ici_iff_integrableOn_Ioi
    (integrableOn_exp_neg_mul_smul_exp hA (s := Complex.I * (ω : ℂ)) (by simp))
  rw [hcomm, sR.integral_comp_comm hint, ← integral_Ici_eq_integral_Ioi,
    integral_Ici_exp_neg_I_mul_smul_exp hA ω, Matrix.pencilTransfer_def]
  rfl

omit [Fintype ρ] [DecidableEq ρ] in
private lemma intervalIntegrable_impulse_smul {A : Matrix ι ι ℂ} (B : Matrix ι ιIn ℂ)
    {u : ℝ → EuclideanSpace ℂ ιIn}
    (hu : MemLp u 2 (volume.restrict (Ici (0 : ℝ)))) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable
      (fun s ↦ (NormedSpace.exp ((t - s) • A)).toEuclideanLin (B.toEuclideanLin (u s)))
      volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have : Fact (volume (Ioc (0 : ℝ) t) < ⊤) := ⟨measure_Ioc_lt_top⟩
  have hsub_t : Ioc (0 : ℝ) t ⊆ Ici (0 : ℝ) := fun _ hx ↦ le_of_lt hx.1
  have hu_mem : MemLp u 2 (volume.restrict (Ioc (0 : ℝ) t)) :=
    hu.mono_measure (Measure.restrict_mono hsub_t le_rfl)
  have hBu : IntegrableOn (fun s ↦ B.toEuclideanLin (u s)) (Ioc (0 : ℝ) t) volume :=
    (B.toEuclideanLin).toContinuousLinearMap.integrable_comp (hu_mem.integrable one_le_two)
  have hexp_cont : Continuous (fun s : ℝ ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
      (NormedSpace.exp ((t - s) • A))) :=
    Matrix.continuous_toEuclideanCLM.comp
      ((continuous_exp_smul_matrix A).comp (continuous_const.sub continuous_id))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).bddAbove_image
    hexp_cont.norm.continuousOn
  have hmeas : AEStronglyMeasurable
      (fun s ↦ (NormedSpace.exp ((t - s) • A)).toEuclideanLin (B.toEuclideanLin (u s)))
      (volume.restrict (Ioc (0 : ℝ) t)) :=
    (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)).continuous₂
      |>.comp_aestronglyMeasurable
        (hexp_cont.aestronglyMeasurable.restrict.prodMk hBu.aestronglyMeasurable)
  refine (hBu.norm.const_mul M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hnorm_le : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((t - s) • A))‖ ≤ M :=
    hM ⟨s, Ioc_subset_Icc_self hs, rfl⟩
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _))

private lemma fourier_impulse_diff_norm_le {A : Matrix ι ι ℂ} (hA : (IsHurwitzMatrix A))
    {Atilde : Matrix ρ ρ ℂ} (hAtilde : (IsHurwitzMatrix Atilde))
    (B : Matrix ι ιIn ℂ) (C : Matrix ιOut ι ℂ)
    (Btilde : Matrix ρ ιIn ℂ) (Ctilde : Matrix ιOut ρ ℂ) (ξ : ℝ) :
    let kRawMat := fun r : ℝ ↦
      C * NormedSpace.exp (r • A) * B - Ctilde * NormedSpace.exp (r • Atilde) * Btilde
    let k := indicator (Ioi (0 : ℝ)) (fun r ↦ matToEuclideanCLM (kRawMat r))
    ‖𝓕 k ξ‖ ≤ hInftyNorm (fun ω : ℝ ↦
      Matrix.pencilTransfer 1 A B C (Complex.I * (ω : ℂ)) -
        Matrix.pencilTransfer 1 Atilde Btilde Ctilde (Complex.I * (ω : ℂ))) := by
  intro kRawMat k
  set ω : ℝ := 2 * Real.pi * ξ
  let matCLMℝ := (matToEuclideanCLM (ιOut := ιOut)
    (ιIn := ιIn)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hk_eq : k = fun r ↦ matToEuclideanCLM (indicator (Ioi (0 : ℝ)) kRawMat r) := by
    ext r v i
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · simp only [k, indicator_of_mem hr]
    · simp only [k, indicator_of_notMem hr, map_zero, zero_apply]
  have hfk_eq : 𝓕 k ξ = matToEuclideanCLM
      (Matrix.pencilTransfer 1 A B C (Complex.I * (ω : ℂ)) -
        Matrix.pencilTransfer 1 Atilde Btilde Ctilde (Complex.I * (ω : ℂ))) := by
    rw [Real.fourier_real_eq_integral_exp_smul, hk_eq]
    have hind : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) •
          matToEuclideanCLM (indicator (Ioi (0 : ℝ)) kRawMat v)) =
        indicator (Ioi (0 : ℝ)) (fun v : ℝ ↦
          matCLMℝ (Complex.exp (-((Complex.I * (ω : ℂ)) * (v : ℂ))) • kRawMat v)) := by
      funext v
      by_cases hv : v ∈ Ioi (0 : ℝ)
      · simp only [indicator_of_mem hv]
        have hexp_arg : (↑(-2 * Real.pi * v * ξ) * Complex.I : ℂ) =
            -((Complex.I * (ω : ℂ)) * (v : ℂ)) := by dsimp only [ω]; push_cast; ring
        rw [hexp_arg]
        exact (matToEuclideanCLM.map_smul _ _).symm
      · simp only [indicator_of_notMem hv, map_zero]
        rw [smul_zero]
    have hi1 := integrableOn_exp_impulse_matrix hA B C (s := Complex.I * (ω : ℂ)) (by simp)
    have hi2 := integrableOn_exp_impulse_matrix hAtilde Btilde Ctilde
      (s := Complex.I * (ω : ℂ)) (by simp)
    have hi_diff : IntegrableOn
        (fun v : ℝ ↦ Complex.exp (-((Complex.I * (ω : ℂ)) * (v : ℂ))) • kRawMat v)
        (Ioi (0 : ℝ)) := by
      have hsub := hi1.sub hi2
      exact IntegrableOn.congr_fun hsub (fun v _ ↦ (smul_sub _ _ _).symm) measurableSet_Ioi
    rw [hind, integral_indicator measurableSet_Ioi, matCLMℝ.integral_comp_comm hi_diff]
    change matToEuclideanCLM _ = matToEuclideanCLM _
    congr 1
    simp only [kRawMat, smul_sub]
    rw [integral_sub hi1 hi2, integral_Ioi_exp_impulse_eq_pencilTransfer hA B C ω,
      integral_Ioi_exp_impulse_eq_pencilTransfer hAtilde Btilde Ctilde ω]
  rw [hfk_eq, matToEuclideanCLM.norm_map]
  exact norm_le_hInftyNorm
    (bddAbove_range_norm_pencilTransfer_sub_im hA hAtilde B C Btilde Ctilde) ω

private lemma truncated_conv_spec {A : Matrix ι ι ℂ} (hA : (IsHurwitzMatrix A))
    {Atilde : Matrix ρ ρ ℂ} (hAtilde : (IsHurwitzMatrix Atilde))
    (B : Matrix ι ιIn ℂ) (C : Matrix ιOut ι ℂ)
    (Btilde : Matrix ρ ιIn ℂ) (Ctilde : Matrix ιOut ρ ℂ)
    {u : ℝ → EuclideanSpace ℂ ιIn}
    (hu : MemLp u 2 (volume.restrict (Ici (0 : ℝ)))) (n : ℕ) :
    ∃ w : ℝ → EuclideanSpace ℂ ιOut,
      AEStronglyMeasurable w volume ∧
      eLpNorm w 2 volume ≤ ENNReal.ofReal (hInftyNorm fun ω : ℝ ↦
        Matrix.pencilTransfer 1 A B C (Complex.I * (ω : ℂ)) -
          Matrix.pencilTransfer 1 Atilde Btilde Ctilde (Complex.I * (ω : ℂ))) *
        eLpNorm u 2 (volume.restrict (Ici (0 : ℝ))) ∧
      ∀ t ∈ Ioc (0 : ℝ) (n : ℝ),
        w t = outputTrajectory A B C u t - outputTrajectory Atilde Btilde Ctilde u t := by
  let L_ev := ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ιIn →L[ℂ] EuclideanSpace ℂ ιOut)
  let kRawMat := fun r : ℝ ↦
    C * NormedSpace.exp (r • A) * B - Ctilde * NormedSpace.exp (r • Atilde) * Btilde
  let kRaw := fun r : ℝ ↦ matToEuclideanCLM (kRawMat r)
  let k := indicator (Ioi (0 : ℝ)) kRaw
  let uTrunc := indicator (Ioc (0 : ℝ) (n : ℝ)) u
  let w := k ⋆[L_ev, volume] uTrunc
  let L_flip_ℝ : EuclideanSpace ℂ ιIn →L[ℝ]
      (EuclideanSpace ℂ ιIn →L[ℂ] EuclideanSpace ℂ ιOut) →L[ℝ] EuclideanSpace ℂ ιOut :=
    LinearMap.mkContinuous₂
      { toFun := fun v ↦
          { toFun := fun T ↦ T v
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        map_add' := fun _ _ ↦ by ext T i; simp
        map_smul' := fun r v ↦ by ext T i; simp [Complex.real_smul] }
      1 (fun v T ↦ by rw [one_mul, mul_comm]; exact T.le_opNorm v)
  have hkMat_int : Integrable (indicator (Ioi (0 : ℝ)) kRawMat) volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    have h1 := integrableOn_exp_impulse_matrix hA B C (s := 0) (by simp)
    have h2 := integrableOn_exp_impulse_matrix hAtilde Btilde Ctilde (s := 0) (by simp)
    refine IntegrableOn.congr_fun (h1.sub h2) (fun r _ ↦ ?_) measurableSet_Ioi
    simp [kRawMat]
  have hk_int : Integrable k volume := by
    have hk_eq : k = fun r ↦ matToEuclideanCLM (indicator (Ioi (0 : ℝ)) kRawMat r) := by
      ext r v i
      by_cases hr : r ∈ Ioi (0 : ℝ)
      · simp only [k, kRaw, indicator_of_mem hr]
      · simp only [k, indicator_of_notMem hr, map_zero, zero_apply]
    rw [hk_eq]
    exact matToEuclideanCLM.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hkMat_int
  have : Fact (volume (Ioc (0 : ℝ) (n : ℝ)) < ⊤) := ⟨measure_Ioc_lt_top⟩
  have hsub_n : Ioc (0 : ℝ) (n : ℝ) ⊆ Ici (0 : ℝ) := fun _ hx ↦ le_of_lt hx.1
  have hu_n_mem_Ioc : MemLp u 2 (volume.restrict (Ioc (0 : ℝ) (n : ℝ))) :=
    hu.mono_measure (Measure.restrict_mono hsub_n le_rfl)
  have hu_n_mem : MemLp uTrunc 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr hu_n_mem_Ioc
  have hu_n_int : Integrable uTrunc volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hu_n_mem_Ioc.integrable one_le_two)
  have hw_int : Integrable w volume := hk_int.integrable_convolution L_ev hu_n_int
  have hw_mem : MemLp w 2 volume := by
    rw [memLp_iff]
    refine (MeasureTheory.eLpNorm_convolution_le L_ev hk_int.aestronglyMeasurable
      hu_n_mem.aestronglyMeasurable (p := 2) one_le_two).trans_lt ?_
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top eNorm_ne_top (memLp_one_iff_integrable.mpr hk_int).eLpNorm_ne_top)
      hu_n_mem.eLpNorm_ne_top)
  set M_inf := hInftyNorm fun ω : ℝ ↦
    Matrix.pencilTransfer 1 A B C (Complex.I * (ω : ℂ)) -
      Matrix.pencilTransfer 1 Atilde Btilde Ctilde (Complex.I * (ω : ℂ))
  let cNN : ℝ≥0 := M_inf.toNNReal
  have hpoint : ∀ᵐ ξ : ℝ ∂volume, ‖𝓕 w ξ‖₊ ≤ cNN * ‖𝓕 uTrunc ξ‖₊ :=
    Eventually.of_forall fun ξ ↦ by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm,
        Real.coe_toNNReal M_inf (hInftyNorm_nonneg _)]
      change ‖𝓕 (k ⋆[L_ev, volume] uTrunc) ξ‖ ≤ M_inf * ‖𝓕 uTrunc ξ‖
      rw [Real.fourier_bilin_convolution_eq L_ev hk_int hu_n_int ξ]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (fourier_impulse_diff_norm_le hA hAtilde B C Btilde Ctilde ξ) (norm_nonneg _))
  have hf_bound := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    (hw_int.memLp_fourier_two hw_mem).aestronglyMeasurable hpoint 2
  rw [hw_int.eLpNorm_fourier_two_eq hw_mem, hu_n_int.eLpNorm_fourier_two_eq hu_n_mem,
    ENNReal.smul_def, ← ENNReal.ofReal_coe_nnreal] at hf_bound
  have hu_le : eLpNorm uTrunc 2 volume ≤ eLpNorm u 2 (volume.restrict (Ici (0 : ℝ))) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet]
    exact eLpNorm_mono_measure u (Measure.restrict_mono hsub_n le_rfl)
  have hw_le_B : eLpNorm w 2 volume ≤
      ENNReal.ofReal M_inf * eLpNorm u 2 (volume.restrict (Ici (0 : ℝ))) := by
    refine hf_bound.trans ?_
    rw [Real.coe_toNNReal M_inf (hInftyNorm_nonneg _), smul_eq_mul]
    gcongr
  refine ⟨w, hw_int.aestronglyMeasurable, hw_le_B, fun t ht ↦ ?_⟩
  have hu_ind : uTrunc = indicator (Ioi (0 : ℝ)) uTrunc := by
    ext s i
    by_cases hs : s ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hs]
    · have hs_not : s ∉ Ioc (0 : ℝ) (n : ℝ) := fun h ↦ hs h.1
      simp only [uTrunc, indicator_of_notMem hs, indicator_of_notMem hs_not]
  have hflip : w t = posConvolution uTrunc kRaw L_flip_ℝ volume t := by
    have hc1 : w t = (uTrunc ⋆[L_ev.flip, volume] k) t := by rw [convolution_flip]
    have hc2 : (uTrunc ⋆[L_ev.flip, volume] k) t =
        (indicator (Ioi (0 : ℝ)) uTrunc ⋆[L_flip_ℝ, volume] indicator (Ioi (0 : ℝ)) kRaw) t := by
      rw [← hu_ind]; rfl
    rw [hc1, hc2, ← posConvolution_eq_convolution_indicator uTrunc kRaw L_flip_ℝ volume]
  rw [hflip, posConvolution, indicator_of_mem ht.1,
    intervalIntegral.integral_of_le (le_of_lt ht.1)]
  have hcongr_Ioc : (∫ s in Ioc (0 : ℝ) t, L_flip_ℝ (uTrunc s) (kRaw (t - s))) =
      ∫ s in Ioc (0 : ℝ) t, L_flip_ℝ (u s) (kRaw (t - s)) :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      have hs_n : s ∈ Ioc (0 : ℝ) (n : ℝ) := ⟨hs.1, hs.2.trans ht.2⟩
      simp only [uTrunc, indicator_of_mem hs_n]
  rw [hcongr_Ioc, ← intervalIntegral.integral_of_le (le_of_lt ht.1)]
  let cCLM := ((C.toEuclideanLin).toContinuousLinearMap).restrictScalars ℝ
  let ctildeCLM := ((Ctilde.toEuclideanLin).toContinuousLinearMap).restrictScalars ℝ
  have hexpand : ∀ s : ℝ, L_flip_ℝ (u s) (kRaw (t - s)) =
      cCLM ((NormedSpace.exp ((t - s) • A)).toEuclideanLin (B.toEuclideanLin (u s))) -
      ctildeCLM ((NormedSpace.exp ((t - s) • Atilde)).toEuclideanLin
        (Btilde.toEuclideanLin (u s))) := by
    intro s
    change (kRawMat (t - s)).toEuclideanLin (u s) = _
    dsimp only [kRawMat]
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
    rfl
  simp_rw [hexpand]
  have hiA := intervalIntegrable_impulse_smul B hu (A := A) (le_of_lt ht.1)
  have hiAtilde := intervalIntegrable_impulse_smul Btilde hu (A := Atilde) (le_of_lt ht.1)
  have hiCA : IntervalIntegrable (fun s ↦ cCLM
      ((NormedSpace.exp ((t - s) • A)).toEuclideanLin (B.toEuclideanLin (u s)))) volume 0 t :=
    ⟨cCLM.integrable_comp hiA.1, cCLM.integrable_comp hiA.2⟩
  have hiCAtilde : IntervalIntegrable (fun s ↦ ctildeCLM
      ((NormedSpace.exp ((t - s) • Atilde)).toEuclideanLin (Btilde.toEuclideanLin (u s))))
      volume 0 t :=
    ⟨ctildeCLM.integrable_comp hiAtilde.1, ctildeCLM.integrable_comp hiAtilde.2⟩
  rw [intervalIntegral.integral_sub hiCA hiCAtilde,
    cCLM.intervalIntegral_comp_comm hiA, ctildeCLM.intervalIntegral_comp_comm hiAtilde,
    outputTrajectory_def, outputTrajectory_def, stateConvolution_def, stateConvolution_def]
  rfl

/-- Core `ℝ≥0∞` frequency-to-time bound: for Hurwitz `A` and `Atilde` and any
`u ∈ L²([0, ∞))`, the output difference is a.e. strongly measurable on `[0, ∞)` and its
`eLpNorm` on `[0, ∞)` is bounded by `ENNReal.ofReal (hInftyNorm (H - Htilde)) * eLpNorm u 2`. -/
theorem eLpNorm_outputTrajectory_sub_le {A : Matrix ι ι ℂ} (hA : (IsHurwitzMatrix A))
    {Atilde : Matrix ρ ρ ℂ} (hAtilde : (IsHurwitzMatrix Atilde))
    (B : Matrix ι ιIn ℂ) (C : Matrix ιOut ι ℂ)
    (Btilde : Matrix ρ ιIn ℂ) (Ctilde : Matrix ιOut ρ ℂ)
    {u : ℝ → EuclideanSpace ℂ ιIn}
    (hu : MemLp u 2 (volume.restrict (Ici (0 : ℝ)))) :
    AEStronglyMeasurable
        (fun t ↦ outputTrajectory A B C u t - outputTrajectory Atilde Btilde Ctilde u t)
        (volume.restrict (Ici (0 : ℝ))) ∧
      eLpNorm (fun t ↦ outputTrajectory A B C u t - outputTrajectory Atilde Btilde Ctilde u t)
          2 (volume.restrict (Ici (0 : ℝ))) ≤
        ENNReal.ofReal
          (hInftyNorm fun ω : ℝ ↦
            Matrix.pencilTransfer 1 A B C (Complex.I * (ω : ℂ)) -
              Matrix.pencilTransfer 1 Atilde Btilde Ctilde (Complex.I * (ω : ℂ))) *
          eLpNorm u 2 (volume.restrict (Ici (0 : ℝ))) := by
  set eOut := fun t ↦ outputTrajectory A B C u t - outputTrajectory Atilde Btilde Ctilde u t
  set B_bound : ℝ≥0∞ := ENNReal.ofReal (hInftyNorm fun ω : ℝ ↦
      Matrix.pencilTransfer 1 A B C (Complex.I * (ω : ℂ)) -
        Matrix.pencilTransfer 1 Atilde Btilde Ctilde (Complex.I * (ω : ℂ))) *
    eLpNorm u 2 (volume.restrict (Ici (0 : ℝ)))
  have hspec := truncated_conv_spec hA hAtilde B C Btilde Ctilde hu
  have hIoi_eq : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (0 : ℝ) (n : ℝ) := by
    ext x; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_ge x; ⟨n, hx, hn⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  have heOut_meas_Ioi : AEStronglyMeasurable eOut (volume.restrict (Ioi (0 : ℝ))) := by
    rw [hIoi_eq]
    refine AEStronglyMeasurable.iUnion fun n ↦ ?_
    obtain ⟨w, hwm, -, hw_eq⟩ := hspec n
    refine hwm.restrict.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hw_eq t ht
  have heOut_meas : AEStronglyMeasurable eOut (volume.restrict (Ici (0 : ℝ))) := by
    rwa [← restrict_Ioi_eq_restrict_Ici]
  refine ⟨heOut_meas, ?_⟩
  rw [← restrict_Ioi_eq_restrict_Ici,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top heOut_meas_Ioi]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hmono : Directed (· ⊆ ·) (fun n : ℕ ↦ Ioc (0 : ℝ) (n : ℝ)) :=
    Monotone.directed_le fun _ _ hmn _ ht ↦ ⟨ht.1, ht.2.trans (Nat.cast_le.mpr hmn)⟩
  have hlint_le : (∫⁻ t in Ioi (0 : ℝ), ‖eOut t‖ₑ ^ (2 : ℝ)) ≤ B_bound ^ (2 : ℝ) := by
    rw [hIoi_eq, setLIntegral_iUnion_of_directed _ hmono]
    refine iSup_le fun n ↦ ?_
    obtain ⟨w, hwm, hw_le, hw_eq⟩ := hspec n
    have hcongr_l : (∫⁻ t in Ioc (0 : ℝ) (n : ℝ), ‖eOut t‖ₑ ^ (2 : ℝ)) =
        ∫⁻ t in Ioc (0 : ℝ) (n : ℝ), ‖w t‖ₑ ^ (2 : ℝ) :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [hw_eq t ht]
    rw [hcongr_l]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hwm] at hw_le
    simp only [ENNReal.toReal_ofNat, one_div] at hw_le
    have hp := ENNReal.rpow_le_rpow hw_le (zero_le_two : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one] at hp
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans hp
  have hfin := ENNReal.rpow_le_rpow hlint_le (by positivity : (0 : ℝ) ≤ 2⁻¹)
  rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one] at hfin

/-- For Hurwitz `A` and `Atilde` and any `u ∈ L²([0, ∞))`, the output trajectory difference
belongs to `L²([0, ∞))`. -/
theorem memLp_outputTrajectory_sub {A : Matrix ι ι ℂ} (hA : (IsHurwitzMatrix A))
    {Atilde : Matrix ρ ρ ℂ} (hAtilde : (IsHurwitzMatrix Atilde))
    (B : Matrix ι ιIn ℂ) (C : Matrix ιOut ι ℂ)
    (Btilde : Matrix ρ ιIn ℂ) (Ctilde : Matrix ιOut ρ ℂ)
    {u : ℝ → EuclideanSpace ℂ ιIn}
    (hu : MemLp u 2 (volume.restrict (Ici (0 : ℝ)))) :
    MemLp (fun t ↦ outputTrajectory A B C u t - outputTrajectory Atilde Btilde Ctilde u t)
      2 (volume.restrict (Ici (0 : ℝ))) := by
  rw [memLp_iff]
  exact (eLpNorm_outputTrajectory_sub_le hA hAtilde B C Btilde Ctilde hu).2.trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.eLpNorm_ne_top))

/-- **Frequency-to-time $L^2(0, \infty)$ output error bound**: for Hurwitz systems `(A, B, C)` and
`(Atilde, Btilde, Ctilde)` and any input `u ∈ L²([0, ∞))`,
$\|y - \widetilde{y}\|_{L^2(0, \infty)} \le \|H - \widetilde{H}\|_{\mathcal{H}_\infty}
\|u\|_{L^2(0, \infty)}$. -/
theorem norm_toLp_outputTrajectory_sub_le {A : Matrix ι ι ℂ} (hA : (IsHurwitzMatrix A))
    {Atilde : Matrix ρ ρ ℂ} (hAtilde : (IsHurwitzMatrix Atilde))
    (B : Matrix ι ιIn ℂ) (C : Matrix ιOut ι ℂ)
    (Btilde : Matrix ρ ιIn ℂ) (Ctilde : Matrix ιOut ρ ℂ)
    {u : ℝ → EuclideanSpace ℂ ιIn}
    (hu : MemLp u 2 (volume.restrict (Ici (0 : ℝ)))) :
    ‖(memLp_outputTrajectory_sub hA hAtilde B C Btilde Ctilde hu).toLp
        (fun t ↦ outputTrajectory A B C u t - outputTrajectory Atilde Btilde Ctilde u t)‖ ≤
      hInftyNorm (fun ω : ℝ ↦
        Matrix.pencilTransfer 1 A B C (Complex.I * (ω : ℂ)) -
          Matrix.pencilTransfer 1 Atilde Btilde Ctilde (Complex.I * (ω : ℂ))) *
        ‖hu.toLp u‖ := by
  set M_inf := hInftyNorm (fun ω : ℝ ↦
    Matrix.pencilTransfer 1 A B C (Complex.I * (ω : ℂ)) -
      Matrix.pencilTransfer 1 Atilde Btilde Ctilde (Complex.I * (ω : ℂ)))
  have hle := (eLpNorm_outputTrajectory_sub_le hA hAtilde B C Btilde Ctilde hu).2
  rw [Lp.norm_toLp, Lp.norm_toLp]
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.eLpNorm_ne_top) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hInftyNorm_nonneg _)] at htoReal

/-- **Parametric strictly dissipative semiunitary Galerkin $L^2(0, \infty)$ bound**: for any
strictly dissipative full-order matrix `A p` and semiunitary basis `Φ` (`Φᴴ * Φ = 1`), the Galerkin
reduced system is automatically Hurwitz-stable and satisfies the $\mathcal{H}_\infty$-to-$L^2$
output bound without any additional reduced-order stability hypothesis. -/
theorem norm_toLp_outputTrajectory_sub_galerkin_le {param : Type*}
    (A : param → Matrix ι ι ℂ) (B : param → Matrix ι ιIn ℂ) (C : param → Matrix ιOut ι ℂ)
    {p : param} (hA : (IsStrictlyDissipative (A p))) {Φ : Matrix ι ρ ℂ} (hΦ : Φᴴ * Φ = 1)
    {u : ℝ → EuclideanSpace ℂ ιIn}
    (hu : MemLp u 2 (volume.restrict (Ici (0 : ℝ)))) :
    let hHurwRed : IsHurwitzMatrix (galerkinProjA Φ (A p)) := by
      rw [galerkinProjA_def]; exact hA.isHurwitzMatrix_galerkin hΦ
    let hmem := memLp_outputTrajectory_sub hA.isHurwitzMatrix hHurwRed (B p) (C p)
      (galerkinProjB Φ (B p)) (galerkinProjC Φ (C p)) hu
    ‖hmem.toLp (fun t ↦ outputTrajectory (A p) (B p) (C p) u t -
        outputTrajectory (galerkinProjA Φ (A p)) (galerkinProjB Φ (B p))
          (galerkinProjC Φ (C p)) u t)‖ ≤
      hInftyNorm (fun ω : ℝ ↦
        Matrix.pencilTransfer 1 (A p) (B p) (C p) (Complex.I * (ω : ℂ)) -
          Matrix.pencilTransfer 1 (galerkinProjA Φ (A p))
            (galerkinProjB Φ (B p)) (galerkinProjC Φ (C p))
            (Complex.I * (ω : ℂ))) * ‖hu.toLp u‖ :=
  norm_toLp_outputTrajectory_sub_le hA.isHurwitzMatrix
    (by rw [galerkinProjA_def]; exact hA.isHurwitzMatrix_galerkin hΦ)
    (B p) (C p) (galerkinProjB Φ (B p)) (galerkinProjC Φ (C p)) hu

end FrequencyToTimeBound

/-! ### 4. Stationary Frequency Problem, Petrov–Galerkin Bounds, Greedy Exactness, and Errata -/

section PetrovGalerkinErrorBound
variable {ι ρ ιIn ιOut : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
  [Fintype ιIn] [DecidableEq ιIn] [Fintype ιOut]

/-- **Transfer-function $\mathcal{H}_\infty$ bound from reduced state-transfer column errors**:
if every column `k` of `stateTransfer A B (I * ω) - Φ * stateTransfer Atilde Btilde (I * ω)` has
Euclidean norm at most `ε` (`0 ≤ ε`) for all `ω : ℝ`, where `Atilde = petrovGalerkinProjA Ψ Φ A`,
`Btilde = petrovGalerkinProjB Ψ B`, and `Ctilde = petrovGalerkinProjC Φ C`, then the
$\mathcal{H}_\infty$ transfer error is at most `ε * Real.sqrt (Fintype.card ιIn) * ‖C‖`. -/
theorem hInftyNorm_pencilTransfer_sub_petrovGalerkin_of_stateTransfer_le
    (A : Matrix ι ι ℂ) (B : Matrix ι ιIn ℂ) (C : Matrix ιOut ι ℂ)
    (Ψ Φ : Matrix ι ρ ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ (ω : ℝ) (k : ιIn),
      ‖WithLp.toLp 2 ((stateTransfer A B (Complex.I * (ω : ℂ))).col k -
        Φ *ᵥ (stateTransfer (petrovGalerkinProjA Ψ Φ A)
          (petrovGalerkinProjB Ψ B) (Complex.I * (ω : ℂ))).col k)‖ ≤ ε) :
    hInftyNorm (fun ω : ℝ ↦
      Matrix.pencilTransfer 1 A B C (Complex.I * (ω : ℂ)) -
        Matrix.pencilTransfer 1 (petrovGalerkinProjA Ψ Φ A)
          (petrovGalerkinProjB Ψ B) (petrovGalerkinProjC Φ C)
          (Complex.I * (ω : ℂ))) ≤
      ε * Real.sqrt (Fintype.card ιIn) * ‖C‖ := by
  refine hInftyNorm_le_of_forall_le fun ω ↦ ?_
  set s : ℂ := Complex.I * (ω : ℂ)
  set W := stateTransfer A B s
  set Wtilde := stateTransfer (petrovGalerkinProjA Ψ Φ A)
    (petrovGalerkinProjB Ψ B) s
  set E : Matrix ι ιIn ℂ := W - Φ * Wtilde
  have hH_eq : Matrix.pencilTransfer 1 A B C s -
      Matrix.pencilTransfer 1 (petrovGalerkinProjA Ψ Φ A)
        (petrovGalerkinProjB Ψ B) (petrovGalerkinProjC Φ C) s = C * E := by
    rw [pencilTransfer_one_eq_mul_stateTransfer, pencilTransfer_one_eq_mul_stateTransfer,
      petrovGalerkinProjC_def, Matrix.mul_assoc, ← Matrix.mul_sub]
  have hcol_E : ∀ k : ιIn, E.col k = W.col k - Φ *ᵥ Wtilde.col k := fun k ↦ by
    ext i
    simp only [E, Matrix.col_apply, Matrix.sub_apply, Pi.sub_apply, Matrix.mul_apply,
      Matrix.mulVec, dotProduct]
  have hsum_le : (∑ i : ι, ∑ k : ιIn, ‖E i k‖ ^ 2) ≤ (Fintype.card ιIn : ℝ) * ε ^ 2 := by
    rw [Finset.sum_comm]
    calc
      (∑ k : ιIn, ∑ i : ι, ‖E i k‖ ^ 2)
        = ∑ k : ιIn, ‖(WithLp.toLp 2 (E.col k) : EuclideanSpace ℂ ι)‖ ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ by rw [EuclideanSpace.norm_sq_eq]; rfl
      _ ≤ ∑ _k : ιIn, ε ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            rw [hcol_E k]; exact pow_le_pow_left₀ (norm_nonneg _) (herr ω k) 2
      _ = (Fintype.card ιIn : ℝ) * ε ^ 2 := by simp
  have hE_norm : ‖E‖ ≤ ε * Real.sqrt (Fintype.card ιIn) := by
    calc
      ‖E‖ ≤ Real.sqrt (∑ i : ι, ∑ k : ιIn, ‖E i k‖ ^ 2) :=
        (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul E).1
      _ ≤ Real.sqrt ((Fintype.card ιIn : ℝ) * ε ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt (Fintype.card ιIn : ℝ) * Real.sqrt (ε ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg _) _
      _ = ε * Real.sqrt (Fintype.card ιIn) := by rw [Real.sqrt_sq hε, mul_comm]
  rw [hH_eq]
  exact (Matrix.l2_opNorm_mul C E).trans
    ((mul_le_mul_of_nonneg_left hE_norm (norm_nonneg C)).trans_eq (by ring))

/-- **Stationary Petrov–Galerkin $\mathcal{H}_\infty$ error propagation**: under biorthogonality
`Ψᴴ * Φ = 1`, uniform Euclidean error `≤ ε` (`0 ≤ ε`) between the full-order state transfer columns
`w_k(iω)` and the reconstructed stationary Petrov–Galerkin solutions
`Φ *ᵥ ((Ψᴴ * ((iω) • 1 - A) * Φ)⁻¹ *ᵥ (Ψᴴ *ᵥ B.col k))` implies
$\|H - \widetilde{H}\|_{\mathcal{H}_\infty} \le \varepsilon \sqrt{|\iota_{\mathrm{in}}|} \|C\|$. -/
theorem hInftyNorm_pencilTransfer_sub_petrovGalerkin_le
    (A : Matrix ι ι ℂ) (B : Matrix ι ιIn ℂ) (C : Matrix ιOut ι ℂ)
    {Ψ Φ : Matrix ι ρ ℂ} (hΨΦ : Ψᴴ * Φ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ (ω : ℝ) (k : ιIn),
      ‖WithLp.toLp 2 ((stateTransfer A B (Complex.I * (ω : ℂ))).col k -
        Φ *ᵥ ((Ψᴴ * ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A) * Φ)⁻¹ *ᵥ
          (Ψᴴ *ᵥ B.col k)))‖ ≤ ε) :
    hInftyNorm (fun ω : ℝ ↦
      Matrix.pencilTransfer 1 A B C (Complex.I * (ω : ℂ)) -
        Matrix.pencilTransfer 1 (petrovGalerkinProjA Ψ Φ A)
          (petrovGalerkinProjB Ψ B) (petrovGalerkinProjC Φ C)
          (Complex.I * (ω : ℂ))) ≤
      ε * Real.sqrt (Fintype.card ιIn) * ‖C‖ := by
  refine hInftyNorm_pencilTransfer_sub_petrovGalerkin_of_stateTransfer_le A B C Ψ Φ hε fun ω k ↦ ?_
  have hpencil : (Complex.I * (ω : ℂ)) • (1 : Matrix ρ ρ ℂ) - petrovGalerkinProjA Ψ Φ A =
      Ψᴴ * ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A) * Φ := by
    rw [petrovGalerkinProjA_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hΨΦ]
  have hcol : (stateTransfer (petrovGalerkinProjA Ψ Φ A)
        (petrovGalerkinProjB Ψ B) (Complex.I * (ω : ℂ))).col k =
      (Ψᴴ * ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A) * Φ)⁻¹ *ᵥ (Ψᴴ *ᵥ B.col k) := by
    ext j
    simp only [Matrix.col_apply, stateTransfer_apply, hpencil, petrovGalerkinProjB_def,
      Matrix.mul_assoc, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol]; exact herr ω k

/-- **Stationary Petrov–Galerkin time-domain $L^2(0, \infty)$ output error bound**: under
biorthogonality `Ψᴴ * Φ = 1`, Hurwitz stability of `A` and `petrovGalerkinProjA Ψ Φ A`, and uniform
stationary state error `≤ ε`, the time-domain $L^2(0, \infty)$ output error is at most
`ε * Real.sqrt (Fintype.card ιIn) * ‖C‖ * ‖hu.toLp u‖`. -/
theorem norm_toLp_outputTrajectory_sub_petrovGalerkin_le
    {A : Matrix ι ι ℂ} (hA : (IsHurwitzMatrix A)) (B : Matrix ι ιIn ℂ) (C : Matrix ιOut ι ℂ)
    {Ψ Φ : Matrix ι ρ ℂ} (hΨΦ : Ψᴴ * Φ = 1)
    (hAtilde : (IsHurwitzMatrix (petrovGalerkinProjA Ψ Φ A)))
    {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ (ω : ℝ) (k : ιIn),
      ‖WithLp.toLp 2 ((stateTransfer A B (Complex.I * (ω : ℂ))).col k -
        Φ *ᵥ ((Ψᴴ * ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A) * Φ)⁻¹ *ᵥ
          (Ψᴴ *ᵥ B.col k)))‖ ≤ ε)
    {u : ℝ → EuclideanSpace ℂ ιIn}
    (hu : MemLp u 2 (volume.restrict (Ici (0 : ℝ)))) :
    ‖(memLp_outputTrajectory_sub hA hAtilde B C (petrovGalerkinProjB Ψ B)
        (petrovGalerkinProjC Φ C) hu).toLp
      (fun t ↦ outputTrajectory A B C u t -
        outputTrajectory (petrovGalerkinProjA Ψ Φ A) (petrovGalerkinProjB Ψ B)
          (petrovGalerkinProjC Φ C) u t)‖ ≤
      ε * Real.sqrt (Fintype.card ιIn) * ‖C‖ * ‖hu.toLp u‖ :=
  (norm_toLp_outputTrajectory_sub_le hA hAtilde B C (petrovGalerkinProjB Ψ B)
    (petrovGalerkinProjC Φ C) hu).trans
    (mul_le_mul_of_nonneg_right
      (hInftyNorm_pencilTransfer_sub_petrovGalerkin_le A B C hΨΦ hε herr) (norm_nonneg _))

/-- Semiunitary Galerkin (`Ψ = Φ`, `Φᴴ * Φ = 1`) specialization of the stationary-to-
$\mathcal{H}_\infty$ transfer error bound. -/
theorem hInftyNorm_pencilTransfer_sub_galerkin_le
    (A : Matrix ι ι ℂ) (B : Matrix ι ιIn ℂ) (C : Matrix ιOut ι ℂ)
    {Φ : Matrix ι ρ ℂ} (hΦ : Φᴴ * Φ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ (ω : ℝ) (k : ιIn),
      ‖WithLp.toLp 2 ((stateTransfer A B (Complex.I * (ω : ℂ))).col k -
        Φ *ᵥ ((Φᴴ * ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A) * Φ)⁻¹ *ᵥ
          (Φᴴ *ᵥ B.col k)))‖ ≤ ε) :
    hInftyNorm (fun ω : ℝ ↦
      Matrix.pencilTransfer 1 A B C (Complex.I * (ω : ℂ)) -
        Matrix.pencilTransfer 1 (galerkinProjA Φ A)
          (galerkinProjB Φ B) (galerkinProjC Φ C)
          (Complex.I * (ω : ℂ))) ≤
      ε * Real.sqrt (Fintype.card ιIn) * ‖C‖ := by
  obtain ⟨hA_eq, hB_eq, hC_eq⟩ := petrovGalerkinProj_self Φ A B C
  rw [← hA_eq, ← hB_eq, ← hC_eq]
  exact hInftyNorm_pencilTransfer_sub_petrovGalerkin_le A B C hΦ hε herr

/-- **Strictly dissipative semiunitary Galerkin stationary-to-$L^2(0, \infty)$ bound**: for strictly
dissipative `A` and semiunitary `Φ` (`Φᴴ * Φ = 1`), uniform stationary state error `≤ ε` bounds the
$L^2(0, \infty)$ output error without any separate reduced-order stability hypothesis. -/
theorem norm_toLp_outputTrajectory_sub_galerkin_of_col_le
    {A : Matrix ι ι ℂ} (hA : (IsStrictlyDissipative A)) (B : Matrix ι ιIn ℂ) (C : Matrix ιOut ι ℂ)
    {Φ : Matrix ι ρ ℂ} (hΦ : Φᴴ * Φ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ (ω : ℝ) (k : ιIn),
      ‖WithLp.toLp 2 ((stateTransfer A B (Complex.I * (ω : ℂ))).col k -
        Φ *ᵥ ((Φᴴ * ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A) * Φ)⁻¹ *ᵥ
          (Φᴴ *ᵥ B.col k)))‖ ≤ ε)
    {u : ℝ → EuclideanSpace ℂ ιIn}
    (hu : MemLp u 2 (volume.restrict (Ici (0 : ℝ)))) :
    let hHurwRed : (IsHurwitzMatrix (galerkinProjA Φ A)) := by
      rw [galerkinProjA_def]; exact hA.isHurwitzMatrix_galerkin hΦ
    ‖(memLp_outputTrajectory_sub hA.isHurwitzMatrix hHurwRed B C (galerkinProjB Φ B)
        (galerkinProjC Φ C) hu).toLp
      (fun t ↦ outputTrajectory A B C u t -
        outputTrajectory (galerkinProjA Φ A) (galerkinProjB Φ B)
          (galerkinProjC Φ C) u t)‖ ≤
      ε * Real.sqrt (Fintype.card ιIn) * ‖C‖ * ‖hu.toLp u‖ :=
  (norm_toLp_outputTrajectory_sub_le hA.isHurwitzMatrix
    (by rw [galerkinProjA_def]; exact hA.isHurwitzMatrix_galerkin hΦ)
    B C (galerkinProjB Φ B) (galerkinProjC Φ C) hu).trans
    (mul_le_mul_of_nonneg_right
      (hInftyNorm_pencilTransfer_sub_galerkin_le A B C hΦ hε herr) (norm_nonneg _))

end PetrovGalerkinErrorBound

section GreedyExactnessAndErrata
variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]

/-- Galerkin reduced-order state error
$e_\Phi = M^{-1} b - \Phi (\Phi^* M \Phi)^{-1} (\Phi^* b)$ for the stationary linear system
$M w = b$ with trial/test basis matrix `Φ`. -/
def galerkinRomError (M : Matrix ι ι ℂ) (b : ι → ℂ) (Φ : Matrix ι ρ ℂ) : ι → ℂ :=
  M⁻¹ *ᵥ b - Φ *ᵥ ((Φᴴ * M * Φ)⁻¹ *ᵥ (Φᴴ *ᵥ b))

theorem galerkinRomError_def (M : Matrix ι ι ℂ) (b : ι → ℂ) (Φ : Matrix ι ρ ℂ) :
    galerkinRomError M b Φ = M⁻¹ *ᵥ b - Φ *ᵥ ((Φᴴ * M * Φ)⁻¹ *ᵥ (Φᴴ *ᵥ b)) := by rfl

@[simp, grind =]
theorem galerkinRomError_apply (M : Matrix ι ι ℂ) (b : ι → ℂ) (Φ : Matrix ι ρ ℂ) (i : ι) :
    galerkinRomError M b Φ i = (M⁻¹ *ᵥ b) i - (Φ *ᵥ ((Φᴴ * M * Φ)⁻¹ *ᵥ (Φᴴ *ᵥ b))) i := by rfl

/-- **Strong-greedy snapshot exactness**: if `M` and `Φᴴ * M * Φ` are invertible and the full-order
solution `M⁻¹ *ᵥ b` belongs to the column space of `Φ`, then `galerkinRomError M b Φ = 0`. -/
theorem galerkinRomError_eq_zero_of_mem_range {M : Matrix ι ι ℂ} {b : ι → ℂ} {Φ : Matrix ι ρ ℂ}
    (hM : IsUnit M) (hM_red : IsUnit (Φᴴ * M * Φ))
    (hrange : ∃ c : ρ → ℂ, Φ *ᵥ c = M⁻¹ *ᵥ b) :
    galerkinRomError M b Φ = 0 := by
  obtain ⟨c, hc⟩ := hrange
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hdetRed : IsUnit (Φᴴ * M * Φ).det := (Matrix.isUnit_iff_isUnit_det _).mp hM_red
  have hb : b = M *ᵥ (Φ *ᵥ c) := by
    rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdetM, Matrix.one_mulVec]
  have hproj : Φᴴ *ᵥ b = (Φᴴ * M * Φ) *ᵥ c := by
    rw [hb, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hsol : (Φᴴ * M * Φ)⁻¹ *ᵥ (Φᴴ *ᵥ b) = c := by
    rw [hproj, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetRed, Matrix.one_mulVec]
  rw [galerkinRomError_def, hsol, hc, sub_self]

/-- Snapshot column specialization of `galerkinRomError_eq_zero_of_mem_range`: if column `j` of `Φ`
equals `M⁻¹ *ᵥ b` and both `M` and `Φᴴ * M * Φ` are invertible, then
`galerkinRomError M b Φ = 0`. -/
theorem galerkinRomError_eq_zero_of_col_eq {M : Matrix ι ι ℂ} {b : ι → ℂ} {Φ : Matrix ι ρ ℂ}
    (hM : IsUnit M) (hM_red : IsUnit (Φᴴ * M * Φ)) {j : ρ} (hj : Φ.col j = M⁻¹ *ᵥ b) :
    galerkinRomError M b Φ = 0 :=
  galerkinRomError_eq_zero_of_mem_range hM hM_red
    ⟨Pi.single j 1, by rw [Matrix.mulVec_single_one, hj]⟩

omit [Fintype ρ] [DecidableEq ρ] in
private lemma isStrictlyDissipative_neg_real_smul_one {c : ℝ} (hc : 0 < c) :
    IsStrictlyDissipative ((-(c : ℂ)) • (1 : Matrix ι ι ℂ)) := by
  rw [isStrictlyDissipative_iff]
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Matrix.mem_numericalRange_iff.mp hz
  have hact : ((-(c : ℂ)) • (1 : Matrix ι ι ℂ)).toEuclideanLin x = (-(c : ℂ)) • x :=
    WithLp.ofLp_injective 2 (by
      change ((-(c : ℂ)) • (1 : Matrix ι ι ℂ)) *ᵥ x.ofLp = (-(c : ℂ)) • x.ofLp
      rw [Matrix.smul_mulVec, Matrix.one_mulVec])
  rw [hact, inner_smul_right, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow,
    mul_one, Complex.neg_re, Complex.ofReal_re]
  linarith

omit [Fintype ρ] [DecidableEq ρ] in
private lemma inv_smul_one {z : ℂ} (hz : z ≠ 0) :
    (z • (1 : Matrix ι ι ℂ))⁻¹ = z⁻¹ • (1 : Matrix ι ι ℂ) :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hz, one_smul]

/-- **Counterexample for missing $\Phi^*$ right-hand side projection**: on `Fin 2` with strictly
dissipative `A = -1` (`M = (I * 0) • 1 - A = 1`), `b = ![1, 0]`, and unitary `Φ = -1`
(`Φᴴ * Φ = 1`), the snapshot `M⁻¹ *ᵥ b` lies in the column space of `Φ` and
`galerkinRomError M b Φ = 0`, whereas the unprojected formula
`M⁻¹ *ᵥ b - Φ *ᵥ ((Φᴴ * M * Φ)⁻¹ *ᵥ b)` equals `![2, 0] ≠ 0`. -/
theorem erratum_galerkin_rom_error_missing_proj_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := -1
    let M : Matrix (Fin 2) (Fin 2) ℂ := (Complex.I * ((0 : ℝ) : ℂ)) • 1 - A
    let b : Fin 2 → ℂ := ![1, 0]
    let Φ : Matrix (Fin 2) (Fin 2) ℂ := -1
    (IsStrictlyDissipative A) ∧ Φᴴ * Φ = 1 ∧ IsUnit M ∧ IsUnit (Φᴴ * M * Φ) ∧
      (∃ c : Fin 2 → ℂ, Φ *ᵥ c = M⁻¹ *ᵥ b) ∧
      galerkinRomError M b Φ = 0 ∧
      M⁻¹ *ᵥ b - Φ *ᵥ ((Φᴴ * M * Φ)⁻¹ *ᵥ b) = ![(2 : ℂ), 0] ∧
      M⁻¹ *ᵥ b - Φ *ᵥ ((Φᴴ * M * Φ)⁻¹ *ᵥ b) ≠ 0 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℂ := -1
  let M : Matrix (Fin 2) (Fin 2) ℂ := (Complex.I * ((0 : ℝ) : ℂ)) • 1 - A
  let b : Fin 2 → ℂ := ![1, 0]
  let Φ : Matrix (Fin 2) (Fin 2) ℂ := -1
  have hA : (IsStrictlyDissipative A) := by
    simpa [A] using isStrictlyDissipative_neg_real_smul_one (ι := Fin 2) zero_lt_one
  have hΦ : Φᴴ * Φ = 1 := by simp [Φ]
  have hM_eq : M = 1 := by simp [M, A]
  have hM_unit : IsUnit M := hM_eq ▸ isUnit_one
  have hMred_eq : Φᴴ * M * Φ = 1 := by simp [M, A, Φ]
  have hMred_unit : IsUnit (Φᴴ * M * Φ) := hMred_eq ▸ isUnit_one
  have hrange : ∃ c : Fin 2 → ℂ, Φ *ᵥ c = M⁻¹ *ᵥ b := by
    refine ⟨-b, ?_⟩
    rw [hM_eq, inv_one, Matrix.one_mulVec]
    dsimp [Φ]
    rw [Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]
  have herr0 : galerkinRomError M b Φ = 0 :=
    galerkinRomError_eq_zero_of_mem_range hM_unit hMred_unit hrange
  have hunproj : M⁻¹ *ᵥ b - Φ *ᵥ ((Φᴴ * M * Φ)⁻¹ *ᵥ b) = ![(2 : ℂ), 0] := by
    rw [hMred_eq, hM_eq, inv_one, Matrix.one_mulVec]
    dsimp [Φ]; rw [Matrix.neg_mulVec, Matrix.one_mulVec, sub_neg_eq_add]
    ext i; fin_cases i <;> norm_num [b]
  have hne : M⁻¹ *ᵥ b - Φ *ᵥ ((Φᴴ * M * Φ)⁻¹ *ᵥ b) ≠ 0 := by
    rw [hunproj]; intro h0; have h00 := congr_fun h0 0; norm_num at h00
  exact ⟨hA, hΦ, hM_unit, hMred_unit, hrange, herr0, hunproj, hne⟩

/-- **Counterexample for non-biorthogonal Petrov–Galerkin transfer bound**: on `ι = Fin 2`,
`ρ = Fin 1`, `ιIn = Fin 1`, `ιOut = Fin 1`, with strictly dissipative `A = -1`,
`B = ![![1], ![0]]`, `C = ![![1, 0]]`, semiunitary `Φ = ![![1], ![0]]`, and semiunitary
`Ψ = ![![(√2)⁻¹], ![(√2)⁻¹]]`, both full and reduced LTI systems are strictly dissipative and
Hurwitz-stable, and the stationary Petrov–Galerkin error vanishes identically (`ε = 0`) for all
`ω : ℝ`, yet at `ω = 1` the full and reduced LTI transfer functions disagree and have strictly
positive $\mathcal{H}_\infty$ distance because `Ψᴴ * Φ ≠ 1`. -/
theorem erratum_petrovGalerkin_non_biorthogonal_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := -1
    let B : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![0]]
    let C : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 0]]
    let r : ℝ := (Real.sqrt 2)⁻¹
    let Φ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![0]]
    let Ψ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(r : ℂ)], ![(r : ℂ)]]
    (IsStrictlyDissipative A) ∧ Φᴴ * Φ = 1 ∧ Ψᴴ * Ψ = 1 ∧ Ψᴴ * Φ ≠ 1 ∧
      (IsStrictlyDissipative (petrovGalerkinProjA Ψ Φ A)) ∧
      (IsHurwitzMatrix (petrovGalerkinProjA Ψ Φ A)) ∧
      (∀ (ω : ℝ) (k : Fin 1),
        (stateTransfer A B (Complex.I * (ω : ℂ))).col k -
          Φ *ᵥ ((Ψᴴ * ((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A) * Φ)⁻¹ *ᵥ
            (Ψᴴ *ᵥ B.col k)) = 0) ∧
      Matrix.pencilTransfer 1 A B C (Complex.I * ((1 : ℝ) : ℂ)) ≠
        Matrix.pencilTransfer 1 (petrovGalerkinProjA Ψ Φ A)
          (petrovGalerkinProjB Ψ B) (petrovGalerkinProjC Φ C)
          (Complex.I * ((1 : ℝ) : ℂ)) ∧
      0 < hInftyNorm (fun ω : ℝ ↦
        Matrix.pencilTransfer 1 A B C (Complex.I * (ω : ℂ)) -
          Matrix.pencilTransfer 1 (petrovGalerkinProjA Ψ Φ A)
            (petrovGalerkinProjB Ψ B) (petrovGalerkinProjC Φ C)
            (Complex.I * (ω : ℂ))) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℂ := -1
  let B : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![0]]
  let C : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 0]]
  let r : ℝ := (Real.sqrt 2)⁻¹
  let Φ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![0]]
  let Ψ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(r : ℂ)], ![(r : ℂ)]]
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
  have hr_sq : r * r = 1 / 2 := by
    dsimp only [r]; rw [← mul_inv, Real.mul_self_sqrt zero_le_two]; ring
  have hr_ne_zero : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hr_ne_one : (r : ℂ) ≠ 1 := fun h1 ↦ by
    have : (1 : ℝ) * 1 = 1 / 2 := (Complex.ofReal_injective h1) ▸ hr_sq
    norm_num at this
  have hA : (IsStrictlyDissipative A) := by
    simpa [A] using isStrictlyDissipative_neg_real_smul_one (ι := Fin 2) zero_lt_one
  have hΦ : Φᴴ * Φ = 1 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Φ, Matrix.mul_apply, Fin.sum_univ_two]
  have hΨ : Ψᴴ * Ψ = 1 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [Ψ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hr_sq, ← Complex.ofReal_add]
    norm_num
  have hΨΦ_val : (Ψᴴ * Φ) 0 0 = (r : ℂ) := by simp [Ψ, Φ, Matrix.mul_apply, Fin.sum_univ_two]
  have hΨΦ_ne : Ψᴴ * Φ ≠ 1 := fun h ↦ hr_ne_one (hΨΦ_val ▸ congr_fun (congr_fun h 0) 0)
  have hAtilde_eq : petrovGalerkinProjA Ψ Φ A =
      (-(r : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [petrovGalerkinProjA_apply, Ψ, Φ, A, Matrix.mul_apply, Fin.sum_univ_two]
  have hAtilde_diss : (IsStrictlyDissipative (petrovGalerkinProjA Ψ Φ A)) := by
    rw [hAtilde_eq]; exact isStrictlyDissipative_neg_real_smul_one hr_pos
  have hAtilde_hurw : (IsHurwitzMatrix (petrovGalerkinProjA Ψ Φ A)) :=
    hAtilde_diss.isHurwitzMatrix
  have hstat_zero : ∀ (ω : ℝ) (k : Fin 1),
      (stateTransfer A B (Complex.I * (ω : ℂ))).col k -
        Φ *ᵥ ((Ψᴴ * ((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A) * Φ)⁻¹ *ᵥ
          (Ψᴴ *ᵥ B.col k)) = 0 := by
    intro ω k; rw [Subsingleton.elim k 0]
    set z : ℂ := Complex.I * (ω : ℂ) + 1
    have hz_ne : z ≠ 0 := fun hz0 ↦ by have hre := congrArg Complex.re hz0; simp [z] at hre
    have hM_eq : (Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A =
        z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, z]
    have hw_col : (stateTransfer A B (Complex.I * (ω : ℂ))).col 0 = ![z⁻¹, 0] := by
      ext i; rw [Matrix.col_apply, stateTransfer_apply, hM_eq, inv_smul_one hz_ne]
      fin_cases i <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    have hMtilde_eq : Ψᴴ * ((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A) * Φ =
        (z * (r : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hM_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.smul_apply, hΨΦ_val,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one]
    have hbtilde : Ψᴴ *ᵥ B.col 0 = ![(r : ℂ)] := by
      ext i; rw [Subsingleton.elim i 0]; simp [Ψ, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hwtilde : ((Ψᴴ * ((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A) * Φ)⁻¹ *ᵥ
        (Ψᴴ *ᵥ B.col 0)) = ![z⁻¹] := by
      rw [hMtilde_eq, inv_smul_one (mul_ne_zero hz_ne hr_ne_zero), hbtilde]
      ext i; rw [Subsingleton.elim i 0]
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, Matrix.cons_val_zero,
        smul_eq_mul, mul_inv_rev]
      rw [mul_right_comm, inv_mul_cancel₀ hr_ne_zero, one_mul]
    rw [hw_col, hwtilde]; ext i; fin_cases i <;> simp [Φ]
  have hH_ne : Matrix.pencilTransfer 1 A B C (Complex.I * ((1 : ℝ) : ℂ)) ≠
      Matrix.pencilTransfer 1 (petrovGalerkinProjA Ψ Φ A)
        (petrovGalerkinProjB Ψ B) (petrovGalerkinProjC Φ C)
        (Complex.I * ((1 : ℝ) : ℂ)) := by
    intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    have h1_ne : (Complex.I + 1 : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre
    have hfull_pen : (Complex.I * ((1 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A =
        (Complex.I + 1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    have hfull_00 : Matrix.pencilTransfer 1 A B C (Complex.I * ((1 : ℝ) : ℂ)) 0 0 =
        (Complex.I + 1 : ℂ)⁻¹ := by
      rw [Matrix.pencilTransfer_apply, hfull_pen, inv_smul_one h1_ne]
      simp [B, C, Matrix.mul_apply, Fin.sum_univ_two]
    have hred_ne : (Complex.I + (r : ℂ)) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.I_re, Complex.ofReal_re, zero_add, Complex.zero_re] at hre
      linarith
    have hred_pen : (Complex.I * ((1 : ℝ) : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
        petrovGalerkinProjA Ψ Φ A =
        (Complex.I + (r : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hAtilde_eq]; ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [sub_neg_eq_add]
    have hred_00 : Matrix.pencilTransfer 1 (petrovGalerkinProjA Ψ Φ A)
        (petrovGalerkinProjB Ψ B) (petrovGalerkinProjC Φ C)
        (Complex.I * ((1 : ℝ) : ℂ)) 0 0 = (Complex.I + (r : ℂ))⁻¹ * (r : ℂ) := by
      rw [Matrix.pencilTransfer_apply, hred_pen, inv_smul_one hred_ne,
        petrovGalerkinProjB_def, petrovGalerkinProjC_def]
      simp [B, C, Ψ, Φ, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hfull_00, hred_00] at h00
    have hcross : Complex.I + (r : ℂ) = (r : ℂ) * (Complex.I + 1) := by
      have hm := congrArg (fun x : ℂ ↦ x * (Complex.I + 1) * (Complex.I + (r : ℂ))) h00
      have hl : (Complex.I + 1 : ℂ)⁻¹ * (Complex.I + 1) * (Complex.I + (r : ℂ)) =
          Complex.I + (r : ℂ) := by rw [inv_mul_cancel₀ h1_ne, one_mul]
      have hr_rhs : (Complex.I + (r : ℂ))⁻¹ * (r : ℂ) * (Complex.I + 1) *
          (Complex.I + (r : ℂ)) = (r : ℂ) * (Complex.I + 1) := by
        calc
          (Complex.I + (r : ℂ))⁻¹ * (r : ℂ) * (Complex.I + 1) * (Complex.I + (r : ℂ))
            = ((Complex.I + (r : ℂ))⁻¹ * (Complex.I + (r : ℂ))) *
                ((r : ℂ) * (Complex.I + 1)) := by ring
          _ = (r : ℂ) * (Complex.I + 1) := by rw [inv_mul_cancel₀ hred_ne, one_mul]
      rwa [hl, hr_rhs] at hm
    have him := congrArg Complex.im hcross
    simp only [Complex.add_im, Complex.I_im, Complex.ofReal_im, add_zero, Complex.mul_im,
      Complex.ofReal_re, Complex.add_re, Complex.I_re, Complex.one_re, Complex.one_im,
      mul_one, zero_mul] at him
    exact hr_ne_one (Complex.ofReal_eq_one.mpr him.symm)
  have hH_pos : 0 < hInftyNorm (fun ω : ℝ ↦
      Matrix.pencilTransfer 1 A B C (Complex.I * (ω : ℂ)) -
        Matrix.pencilTransfer 1 (petrovGalerkinProjA Ψ Φ A)
          (petrovGalerkinProjB Ψ B) (petrovGalerkinProjC Φ C)
          (Complex.I * (ω : ℂ))) := by
    have hbdd := bddAbove_range_norm_pencilTransfer_sub_im hA.isHurwitzMatrix hAtilde_hurw
      B C (petrovGalerkinProjB Ψ B) (petrovGalerkinProjC Φ C)
    exact (norm_pos_iff.mpr (sub_ne_zero.mpr hH_ne)).trans_le (norm_le_hInftyNorm hbdd 1)
  exact ⟨hA, hΦ, hΨ, hΨΦ_ne, hAtilde_diss, hAtilde_hurw, hstat_zero, hH_ne, hH_pos⟩

end GreedyExactnessAndErrata
end LTI
end Papers.arxiv_2512_23814
end
