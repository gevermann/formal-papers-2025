module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Bordyuh, Djork-Arné Clevert, Marco
   Bertolini, "Exact Solutions to the Quantum Schrödinger Bridge Problem", arXiv:2509.25980
   (v1), https://arxiv.org/abs/2509.25980. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25980.GaussianCalculus
public import Papers.arxiv_2509_25980.SchrodingerEquiv

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed-Form Gaussian Solution of the Quantum Schrödinger Bridge Problem

Formalization under standard Lean axioms of the PDE-level Gaussian Quantum Schrödinger Bridge
synthesis from Bordyuh, Clevert, and Bertolini, *Exact Solutions to the Quantum Schrödinger Bridge
Problem* (`arXiv:2509.25980v1`), connecting the Gaussian continuity and Quantum Hamilton–Jacobi
calculus in `Papers.arxiv_2509_25980.GaussianCalculus` with the matrix Riccati ODE solution in
`Papers.arxiv_2509_25980.RiccatiODE`:

1. **Closed-Form Gaussian QSBP Solution and Literal-`deriv` PDE Synthesis**:
   Gaussian QSBP density trajectory `qsbGaussianDensity`, scalar phase offset `qsbPhaseOffset`,
   quadratic phase trajectory `qsbGaussianPhase`, velocity `qsbGaussianVelocity`, optimal forward
   drift `qsbGaussianForwardDrift`, Madelung wavefunction `qsbMadelungWavefunction`, time
   derivatives `hasDerivAt_qsbGaussianDensity_time`, `hasDerivAt_qsbGaussianPhase_time`, and
   `hasDerivAt_qsbMadelungWavefunction_time`, and main synthesis theorem
   `qsbGaussianDensity_solves_qsbp` certifying boundary conditions at $t \in \{0, 1\}$, positive
   definiteness on $[0, 1]$, and the literal-`deriv` continuity, Fokker–Planck, Quantum
   Hamilton–Jacobi, Born-rule, and time-dependent Schrödinger PDEs.
2. **PDE-Level Errata Disproofs and Non-Commuting 2D Inhabitation Witness**:
   Dimension-general quadratic-phase PDE disproof `qsbDisplayedCovariance_not_solves_qsbp_pde`
   ($[NeZero d]$), ansatz-free $d = 1$ disproof `qsbDisplayedCovariance_not_solves_qsbp_pde_general`
   ruling out any $C^2$ phase $S(x, t)$ for the linear-in-$t$ displayed covariance formula, and
   non-commuting anisotropic 2D intended-domain witness `qsb_intended_domain_nonvacuity_d2`
   ($\Sigma_0 \Sigma_1 \neq \Sigma_1 \Sigma_0$).

## Main declarations

* `Papers.arxiv_2509_25980.qsbGaussianDensity`,
  `Papers.arxiv_2509_25980.qsbGaussianDensityTimeDeriv`,
  `Papers.arxiv_2509_25980.qsbPhaseOffsetDeriv`,
  `Papers.arxiv_2509_25980.qsbPhaseOffset`,
  `Papers.arxiv_2509_25980.qsbGaussianPhase`,
  `Papers.arxiv_2509_25980.qsbGaussianPhaseTimeDeriv`,
  `Papers.arxiv_2509_25980.qsbGaussianVelocity`,
  `Papers.arxiv_2509_25980.qsbGaussianForwardDrift`,
  `Papers.arxiv_2509_25980.qsbMadelungWavefunction`.
* `Papers.arxiv_2509_25980.hasDerivAt_qsbGaussianDensity_time`,
  `Papers.arxiv_2509_25980.hasDerivAt_qsbGaussianPhase_time`,
  `Papers.arxiv_2509_25980.hasDerivAt_qsbMadelungWavefunction_time`,
  `Papers.arxiv_2509_25980.qsbGaussianDensity_solves_qsbp`.
* `Papers.arxiv_2509_25980.qsbDisplayedCovariance_not_solves_qsbp_pde`,
  `Papers.arxiv_2509_25980.qsbDisplayedCovariance_not_solves_qsbp_pde_general`,
  `Papers.arxiv_2509_25980.qsb_intended_domain_nonvacuity_d2`.

## Source correspondence

* `main_text_arxiv.tex`, Section 3, Table 1, Theorem 4 (`\label{eq:multi_gaussian_t}`, lines
  338–415), and Appendix B (`\label{app:proof_thorem}`,
  Theorem 7, lines 703–870): `qsbGaussianDensity`, `qsbGaussianPhase`, `qsbGaussianVelocity`,
  `qsbGaussianForwardDrift`, `qsbMadelungWavefunction`, `qsbGaussianDensity_solves_qsbp`,
  `qsb_intended_domain_nonvacuity_d2`.

## Formalization notes

* As documented in `Papers/arxiv_2509_25980/README.md` (`## Formalization Notes`) and
  `Papers.arxiv_2509_25980.MatrixRiccati`, the complex Riccati sandwich expansion in Appendix B,
  Equation `\label{eq:sigma_partial_app}` (lines 975–981) produces the quadratic remainder
  $+ t^2 \beta^2 \Sigma_0^{-1}$ (`qsbExactCovariance`), whereas the displayed formula in Theorem 4
  Equation `\label{eq:gauss_solution}`, Table 1, and Theorem 7 Equation
  `\label{eq:gauss_solution_app}` writes linear $+ t \beta^2 \Sigma_0^{-1}$
  (`qsbDisplayedCovariance`). In this module, `qsbGaussianDensity_solves_qsbp` proves the full
  literal-`deriv` PDE-level theorem for the repaired trajectory `qsbExactCovariance`;
  `qsbDisplayedCovariance_not_solves_qsbp_pde` refutes any differentiable quadratic phase in every
  dimension $d \ge 1$; and `qsbDisplayedCovariance_not_solves_qsbp_pde_general` rules out any $C^2$
  phase trajectory $S(x, t)$ whatsoever in $d = 1$ on the benchmark $\Sigma_0 = I$,
  $\Sigma_1 = 2I$, $\beta = 1$, $\mu_0 = \mu_1 = 0$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology Matrix
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix.Norms.Operator

namespace Papers.arxiv_2509_25980

variable {d : ℕ}

private lemma toEuclideanLin_mul_apply' (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    A.toEuclideanLin (B.toEuclideanLin v) = (A * B).toEuclideanLin v := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma isSymm_inv_of_posDef' {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) : S⁻¹.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hS.isHermitian.inv

/-! ### 1. Closed-Form Gaussian Solution of the Quantum Schrödinger Bridge Problem -/

/-- Exact Quantum Schrödinger Bridge Gaussian marginal density trajectory
$p(x, t) = \mathcal{N}(x; \mu(t), \Sigma(t))$ with linear mean $\mu(t) = \mu_0 + t(\mu_1 - \mu_0)$
and exact covariance $\Sigma(t) =$ `qsbExactCovariance Sig₀ Sig₁ β t`. -/
def qsbGaussianDensity (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal
    (meanTrajectory μ₀ μ₁ t) (qsbExactCovariance Sig₀ Sig₁ β t) x

/-- Definitional unfolding of `qsbGaussianDensity`. -/
theorem qsbGaussianDensity_def (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t =
      TauCeti.Probability.multivariateGaussianPDFReal
        (meanTrajectory μ₀ μ₁ t) (qsbExactCovariance Sig₀ Sig₁ β t) := by rfl

/-- Pointwise evaluation of `qsbGaussianDensity`. -/
@[simp, grind =]
theorem qsbGaussianDensity_apply (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t x =
      TauCeti.Probability.multivariateGaussianPDFReal
        (meanTrajectory μ₀ μ₁ t) (qsbExactCovariance Sig₀ Sig₁ β t) x := by rfl

/-- Boundary condition of `qsbGaussianDensity` at $t = 0$. -/
@[simp]
theorem qsbGaussianDensity_zero (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    {Sig₀ : Matrix (Fin d) (Fin d) ℝ} (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ)
    (hSig₀ : Sig₀.PosDef) :
    qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β 0 =
      TauCeti.Probability.multivariateGaussianPDFReal μ₀ Sig₀ := by
  ext x; simp [qsbGaussianDensity_apply, qsbExactCovariance_zero Sig₁ β hSig₀]

/-- Boundary condition of `qsbGaussianDensity` at $t = 1$. -/
@[simp]
theorem qsbGaussianDensity_one (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β : ℝ}
    (hSig₀ : Sig₀.PosDef) (hsq : (squeezingArg Sig₀ Sig₁ β).PosSemidef) :
    qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β 1 =
      TauCeti.Probability.multivariateGaussianPDFReal μ₁ Sig₁ := by
  ext x; simp [qsbGaussianDensity_apply, qsbExactCovariance_one hSig₀ hsq]

/-- Boundary condition of the Gaussian QSBP measure at $t = 0$. -/
theorem qsbGaussianMeasure_zero (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    {Sig₀ : Matrix (Fin d) (Fin d) ℝ} (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ)
    (hSig₀ : Sig₀.PosDef) :
    multivariateGaussian (meanTrajectory μ₀ μ₁ 0) (qsbExactCovariance Sig₀ Sig₁ β 0) =
      multivariateGaussian μ₀ Sig₀ := by
  rw [meanTrajectory_zero, qsbExactCovariance_zero Sig₁ β hSig₀]

/-- Boundary condition of the Gaussian QSBP measure at $t = 1$. -/
theorem qsbGaussianMeasure_one (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β : ℝ}
    (hSig₀ : Sig₀.PosDef) (hsq : (squeezingArg Sig₀ Sig₁ β).PosSemidef) :
    multivariateGaussian (meanTrajectory μ₀ μ₁ 1) (qsbExactCovariance Sig₀ Sig₁ β 1) =
      multivariateGaussian μ₁ Sig₁ := by
  rw [meanTrajectory_one, qsbExactCovariance_one hSig₀ hsq]

/-- Time derivative expression $\partial_t p(x, t)$ of `qsbGaussianDensity`. -/
def qsbGaussianDensityTimeDeriv (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussianDensityTimeDeriv (meanTrajectory μ₀ μ₁ t) (μ₁ - μ₀)
    (qsbExactCovariance Sig₀ Sig₁ β t) (qsbExactCovarianceDeriv Sig₀ Sig₁ β t) x

/-- Definitional unfolding of `qsbGaussianDensityTimeDeriv`. -/
theorem qsbGaussianDensityTimeDeriv_def (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    qsbGaussianDensityTimeDeriv μ₀ μ₁ Sig₀ Sig₁ β t =
      gaussianDensityTimeDeriv (meanTrajectory μ₀ μ₁ t) (μ₁ - μ₀)
        (qsbExactCovariance Sig₀ Sig₁ β t) (qsbExactCovarianceDeriv Sig₀ Sig₁ β t) := by rfl

/-- Pointwise evaluation of `qsbGaussianDensityTimeDeriv`. -/
@[simp, grind =]
theorem qsbGaussianDensityTimeDeriv_apply (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qsbGaussianDensityTimeDeriv μ₀ μ₁ Sig₀ Sig₁ β t x =
      gaussianDensityTimeDeriv (meanTrajectory μ₀ μ₁ t) (μ₁ - μ₀)
        (qsbExactCovariance Sig₀ Sig₁ β t) (qsbExactCovarianceDeriv Sig₀ Sig₁ β t) x := by rfl

/-- Scalar phase offset derivative $\dot{f}(t) = \frac{1}{2}\|\mu_1 - \mu_0\|^2 -
\beta^2 \mathrm{Tr}(\Sigma(t)^{-1})$ satisfying the 0th-order Quantum Hamilton–Jacobi equation. -/
def qsbPhaseOffsetDeriv (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖μ₁ - μ₀‖ ^ 2 - β ^ 2 * (qsbExactCovariance Sig₀ Sig₁ β t)⁻¹.trace

/-- Definitional unfolding of `qsbPhaseOffsetDeriv`. -/
theorem qsbPhaseOffsetDeriv_def (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    qsbPhaseOffsetDeriv μ₀ μ₁ Sig₀ Sig₁ β t =
      (1 / 2 : ℝ) * ‖μ₁ - μ₀‖ ^ 2 - β ^ 2 * (qsbExactCovariance Sig₀ Sig₁ β t)⁻¹.trace := by rfl

/-- Scalar phase offset trajectory $f(t) = \int_0^t \dot{f}(s)\,\mathrm{d}s$. -/
def qsbPhaseOffset (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, qsbPhaseOffsetDeriv μ₀ μ₁ Sig₀ Sig₁ β s

/-- Definitional unfolding of `qsbPhaseOffset`. -/
theorem qsbPhaseOffset_def (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    qsbPhaseOffset μ₀ μ₁ Sig₀ Sig₁ β t =
      ∫ s in (0 : ℝ)..t, qsbPhaseOffsetDeriv μ₀ μ₁ Sig₀ Sig₁ β s := by rfl

/-- Time derivative of `qsbPhaseOffset` at any $t \in [0, 1]$. -/
theorem hasDerivAt_qsbPhaseOffset (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSig₁ : Sig₁.PosDef) (hsq : (squeezingArg Sig₀ Sig₁ β).PosSemidef)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (qsbPhaseOffset μ₀ μ₁ Sig₀ Sig₁ β)
      (qsbPhaseOffsetDeriv μ₀ μ₁ Sig₀ Sig₁ β t) t := by
  set U : Set ℝ := {s : ℝ | (qsbExactCovariance Sig₀ Sig₁ β s).det ≠ 0}
  have hdet_cont : Continuous (fun s : ℝ ↦ (qsbExactCovariance Sig₀ Sig₁ β s).det) :=
    continuous_iff_continuousAt.mpr fun s ↦
      ((Matrix.differentiable_det _).comp s
        (hasDerivAt_qsbExactCovariance Sig₁ β s hSig₀).differentiableAt).continuousAt
  have hU_open : IsOpen U := isOpen_ne.preimage hdet_cont
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ U := fun s hs ↦
    (posDef_qsbExactCovariance hSig₀ hSig₁ hsq hs).det_pos.ne'
  have hdiff_on_U : ∀ s ∈ U, DifferentiableAt ℝ (qsbPhaseOffsetDeriv μ₀ μ₁ Sig₀ Sig₁ β) s := by
    intro s hs
    have hfun : qsbPhaseOffsetDeriv μ₀ μ₁ Sig₀ Sig₁ β = fun u ↦
        (1 / 2 : ℝ) * ‖μ₁ - μ₀‖ ^ 2 - β ^ 2 * (qsbExactCovariance Sig₀ Sig₁ β u)⁻¹.trace :=
      funext fun u ↦ qsbPhaseOffsetDeriv_def μ₀ μ₁ Sig₀ Sig₁ β u
    rw [hfun]
    have hinv := (hasDerivAt_matrix_inv (hasDerivAt_qsbExactCovariance Sig₁ β s hSig₀) hs)
      |>.differentiableAt
    have htr : DifferentiableAt ℝ (fun u ↦ (qsbExactCovariance Sig₀ Sig₁ β u)⁻¹.trace) s := by
      simp only [Matrix.trace, Matrix.diag]
      exact DifferentiableAt.fun_sum fun i _ ↦
        differentiableAt_pi.1 (differentiableAt_pi.1 hinv i) i
    exact (differentiableAt_const _).sub ((differentiableAt_const _).mul htr)
  have hcont_U : ContinuousOn (qsbPhaseOffsetDeriv μ₀ μ₁ Sig₀ Sig₁ β) U :=
    hU_open.continuousOn_iff.mpr fun s hs ↦ (hdiff_on_U s hs).continuousAt
  have huIcc_sub : Set.uIcc (0 : ℝ) t ⊆ U := by
    rw [Set.uIcc_of_le ht.1]; exact (Set.Icc_subset_Icc_right ht.2).trans hIcc_sub
  have hint : IntervalIntegrable (qsbPhaseOffsetDeriv μ₀ μ₁ Sig₀ Sig₁ β) volume 0 t :=
    (hcont_U.mono huIcc_sub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (qsbPhaseOffsetDeriv μ₀ μ₁ Sig₀ Sig₁ β) (𝓝 t) volume :=
    hcont_U.stronglyMeasurableAtFilter hU_open t (hIcc_sub ht)
  have hfun_off : qsbPhaseOffset μ₀ μ₁ Sig₀ Sig₁ β =
      fun u ↦ ∫ s in (0 : ℝ)..u, qsbPhaseOffsetDeriv μ₀ μ₁ Sig₀ Sig₁ β s :=
    funext fun u ↦ qsbPhaseOffset_def μ₀ μ₁ Sig₀ Sig₁ β u
  rw [hfun_off]
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hdiff_on_U t (hIcc_sub ht)).continuousAt

/-- Exact Quantum Schrödinger Bridge quadratic phase trajectory $S(x, t)$. -/
def qsbGaussianPhase (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussianPhasePotential (meanTrajectory μ₀ μ₁ t) (μ₁ - μ₀)
    (qsbPhaseMatrix Sig₀ Sig₁ β t) (qsbPhaseOffset μ₀ μ₁ Sig₀ Sig₁ β t) x

/-- Definitional unfolding of `qsbGaussianPhase`. -/
theorem qsbGaussianPhase_def (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t =
      gaussianPhasePotential (meanTrajectory μ₀ μ₁ t) (μ₁ - μ₀)
        (qsbPhaseMatrix Sig₀ Sig₁ β t) (qsbPhaseOffset μ₀ μ₁ Sig₀ Sig₁ β t) := by rfl

/-- Pointwise evaluation of `qsbGaussianPhase`. -/
@[simp, grind =]
theorem qsbGaussianPhase_apply (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t x =
      gaussianPhasePotential (meanTrajectory μ₀ μ₁ t) (μ₁ - μ₀)
        (qsbPhaseMatrix Sig₀ Sig₁ β t) (qsbPhaseOffset μ₀ μ₁ Sig₀ Sig₁ β t) x := by rfl

/-- Time derivative expression $\partial_t S(x, t)$ of `qsbGaussianPhase`. -/
def qsbGaussianPhaseTimeDeriv (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussianPhaseTimeDeriv (meanTrajectory μ₀ μ₁ t) (μ₁ - μ₀) 0
    (qsbPhaseMatrix Sig₀ Sig₁ β t) (qsbPhaseMatrixDeriv Sig₀ Sig₁ β t)
    (qsbPhaseOffsetDeriv μ₀ μ₁ Sig₀ Sig₁ β t) x

/-- Definitional unfolding of `qsbGaussianPhaseTimeDeriv`. -/
theorem qsbGaussianPhaseTimeDeriv_def (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    qsbGaussianPhaseTimeDeriv μ₀ μ₁ Sig₀ Sig₁ β t =
      gaussianPhaseTimeDeriv (meanTrajectory μ₀ μ₁ t) (μ₁ - μ₀) 0
        (qsbPhaseMatrix Sig₀ Sig₁ β t) (qsbPhaseMatrixDeriv Sig₀ Sig₁ β t)
        (qsbPhaseOffsetDeriv μ₀ μ₁ Sig₀ Sig₁ β t) := by rfl

/-- Pointwise evaluation of `qsbGaussianPhaseTimeDeriv`. -/
@[simp, grind =]
theorem qsbGaussianPhaseTimeDeriv_apply (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qsbGaussianPhaseTimeDeriv μ₀ μ₁ Sig₀ Sig₁ β t x =
      gaussianPhaseTimeDeriv (meanTrajectory μ₀ μ₁ t) (μ₁ - μ₀) 0
        (qsbPhaseMatrix Sig₀ Sig₁ β t) (qsbPhaseMatrixDeriv Sig₀ Sig₁ β t)
        (qsbPhaseOffsetDeriv μ₀ μ₁ Sig₀ Sig₁ β t) x := by rfl

/-- Exact Quantum Schrödinger Bridge drift velocity field $\mathbf{v}(x, t) = \nabla S(x, t)$. -/
def qsbGaussianVelocity (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gaussianBridgeVelocity (μ₁ - μ₀) (meanTrajectory μ₀ μ₁ t)
    (qsbExactCovarianceDeriv Sig₀ Sig₁ β t) (qsbExactCovariance Sig₀ Sig₁ β t)
    (-qsbRotationMatrix Sig₀ Sig₁ β t) x

/-- Definitional unfolding of `qsbGaussianVelocity`. -/
theorem qsbGaussianVelocity_def (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    qsbGaussianVelocity μ₀ μ₁ Sig₀ Sig₁ β t =
      gaussianBridgeVelocity (μ₁ - μ₀) (meanTrajectory μ₀ μ₁ t)
        (qsbExactCovarianceDeriv Sig₀ Sig₁ β t) (qsbExactCovariance Sig₀ Sig₁ β t)
        (-qsbRotationMatrix Sig₀ Sig₁ β t) := by rfl

/-- Pointwise evaluation of `qsbGaussianVelocity`. -/
@[simp, grind =]
theorem qsbGaussianVelocity_apply (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qsbGaussianVelocity μ₀ μ₁ Sig₀ Sig₁ β t x =
      gaussianBridgeVelocity (μ₁ - μ₀) (meanTrajectory μ₀ μ₁ t)
        (qsbExactCovarianceDeriv Sig₀ Sig₁ β t) (qsbExactCovariance Sig₀ Sig₁ β t)
        (-qsbRotationMatrix Sig₀ Sig₁ β t) x := by rfl

/-- Exact Quantum Schrödinger Bridge optimal forward drift
$\mathbf{b}_+^\star(x, t) = \beta \nabla \log p(x, t) + \nabla S(x, t)$. -/
def qsbGaussianForwardDrift (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  optimalForwardDrift β (qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t)
    (qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t) x

/-- Definitional unfolding of `qsbGaussianForwardDrift`. -/
theorem qsbGaussianForwardDrift_def (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    qsbGaussianForwardDrift μ₀ μ₁ Sig₀ Sig₁ β t =
      optimalForwardDrift β (qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t)
        (qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t) := by rfl

/-- Pointwise evaluation of `qsbGaussianForwardDrift`. -/
@[simp, grind =]
theorem qsbGaussianForwardDrift_apply (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qsbGaussianForwardDrift μ₀ μ₁ Sig₀ Sig₁ β t x =
      optimalForwardDrift β (qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t)
        (qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t) x := by rfl

/-- Exact Quantum Schrödinger Bridge Madelung wavefunction
$\psi(x, t) = \sqrt{p(x, t)} \exp\left(\frac{i}{2\beta} S(x, t)\right)$. -/
def qsbMadelungWavefunction (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  madelungWavefunction β (qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t)
    (qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t) x

/-- Definitional unfolding of `qsbMadelungWavefunction`. -/
theorem qsbMadelungWavefunction_def (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    qsbMadelungWavefunction μ₀ μ₁ Sig₀ Sig₁ β t =
      madelungWavefunction β (qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t)
        (qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t) := by rfl

/-- Pointwise evaluation of `qsbMadelungWavefunction`. -/
@[simp, grind =]
theorem qsbMadelungWavefunction_apply (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qsbMadelungWavefunction μ₀ μ₁ Sig₀ Sig₁ β t x =
      madelungWavefunction β (qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t)
        (qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t) x := by rfl

/-- The spatial gradient of `qsbGaussianPhase` equals `qsbGaussianVelocity`. -/
theorem eucGrad_qsbGaussianPhase_eq_qsbGaussianVelocity (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSig₁ : Sig₁.PosDef) (hsq : (squeezingArg Sig₀ Sig₁ β).PosSemidef)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t) x =
      qsbGaussianVelocity μ₀ μ₁ Sig₀ Sig₁ β t x := by
  have hSigt := posDef_qsbExactCovariance hSig₀ hSig₁ hsq ht
  have hCSymm : (qsbPhaseMatrix Sig₀ Sig₁ β t).IsSymm := isSymm_qsbPhaseMatrix hSig₀ hSigt
  have hCeq := qsbPhaseMatrix_eq_phaseQuadraticMatrix hSigt
  rw [qsbGaussianPhase_def]; rw [hCeq] at hCSymm ⊢
  exact eucGrad_gaussianPhasePotential_eq_gaussianBridgeVelocity
    (meanTrajectory μ₀ μ₁ t) (μ₁ - μ₀) hCSymm (qsbPhaseOffset μ₀ μ₁ Sig₀ Sig₁ β t) x

/-- Time derivative of `qsbGaussianDensity` along $t \in [0, 1]$. -/
theorem hasDerivAt_qsbGaussianDensity_time (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSig₁ : Sig₁.PosDef) (hsq : (squeezingArg Sig₀ Sig₁ β).PosSemidef)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β s x)
      (qsbGaussianDensityTimeDeriv μ₀ μ₁ Sig₀ Sig₁ β t x) t :=
  hasDerivAt_multivariateGaussianPDFReal_time (hasDerivAt_meanTrajectory μ₀ μ₁ t)
    (hasDerivAt_qsbExactCovariance Sig₁ β t hSig₀)
    (posDef_qsbExactCovariance hSig₀ hSig₁ hsq ht) x

/-- Time derivative of `qsbGaussianPhase` along $t \in [0, 1]$. -/
theorem hasDerivAt_qsbGaussianPhase_time (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSig₁ : Sig₁.PosDef) (hsq : (squeezingArg Sig₀ Sig₁ β).PosSemidef)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β s x)
      (qsbGaussianPhaseTimeDeriv μ₀ μ₁ Sig₀ Sig₁ β t x) t := by
  have hSigt := posDef_qsbExactCovariance hSig₀ hSig₁ hsq ht
  exact hasDerivAt_gaussianPhasePotential_time (dotMu := fun _ ↦ μ₁ - μ₀)
    (hasDerivAt_meanTrajectory μ₀ μ₁ t) (hasDerivAt_const t (μ₁ - μ₀))
    (hasDerivAt_qsbPhaseMatrix hSig₀ hSigt)
    (hasDerivAt_qsbPhaseOffset μ₀ μ₁ hSig₀ hSig₁ hsq ht)
    (isSymm_qsbPhaseMatrix hSig₀ hSigt) x

/-- Time derivative of the Madelung wavefunction `qsbMadelungWavefunction` along $t \in [0, 1]$. -/
theorem hasDerivAt_qsbMadelungWavefunction_time (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSig₁ : Sig₁.PosDef) (hsq : (squeezingArg Sig₀ Sig₁ β).PosSemidef)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ qsbMadelungWavefunction μ₀ μ₁ Sig₀ Sig₁ β s x)
      ((((qsbGaussianDensityTimeDeriv μ₀ μ₁ Sig₀ Sig₁ β t x /
          (2 * qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t x) : ℝ) : ℂ) +
        (Complex.I / (2 * (β : ℂ))) *
          (qsbGaussianPhaseTimeDeriv μ₀ μ₁ Sig₀ Sig₁ β t x : ℂ)) *
        qsbMadelungWavefunction μ₀ μ₁ Sig₀ Sig₁ β t x) t := by
  have hSigt := posDef_qsbExactCovariance hSig₀ hSig₁ hsq ht
  have hp_pos : 0 < qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t x :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos hSigt.det_pos (meanTrajectory μ₀ μ₁ t) x
  exact hasDerivAt_madelungWavefunction β hp_pos
    (hasDerivAt_qsbGaussianDensity_time μ₀ μ₁ hSig₀ hSig₁ hsq ht x)
    (hasDerivAt_qsbGaussianPhase_time μ₀ μ₁ hSig₀ hSig₁ hsq ht x)

/-- `qsbPhaseMatrixDeriv` is symmetric at every $t$ where `qsbExactCovariance` is positive
definite. -/
theorem isSymm_qsbPhaseMatrixDeriv {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSigt : (qsbExactCovariance Sig₀ Sig₁ β t).PosDef) :
    (qsbPhaseMatrixDeriv Sig₀ Sig₁ β t).IsSymm := by
  have hRic := qsbPhaseMatrix_satisfies_quantumRiccati hSig₀ hSigt
  have hCSymm : (qsbPhaseMatrix Sig₀ Sig₁ β t).IsSymm := isSymm_qsbPhaseMatrix hSig₀ hSigt
  have hC2Symm : (qsbPhaseMatrix Sig₀ Sig₁ β t ^ 2).IsSymm := by
    rw [Matrix.IsSymm, sq, Matrix.transpose_mul, hCSymm.eq]
  have hSiginv2Symm : ((qsbExactCovariance Sig₀ Sig₁ β t)⁻¹ ^ 2).IsSymm := by
    rw [Matrix.IsSymm, sq, Matrix.transpose_mul, (isSymm_inv_of_posDef' hSigt).eq]
  rw [eq_sub_of_add_eq hRic]
  exact (hSiginv2Symm.smul (2 * β ^ 2 : ℝ)).sub (hC2Symm.smul (1 / 2 : ℝ))

/-- **Main Theorem (Gaussian Solution of the Quantum Schrödinger Bridge Problem)**:
for any endpoint means $\mu_0, \mu_1 \in \mathbb{R}^d$, positive-definite endpoint covariances
$\Sigma_0, \Sigma_1 \in \mathbb{R}^{d \times d}$, and diffusivity $\beta \in \mathbb{R}$ satisfying
the quantum Gaussian squeezing condition `(squeezingArg Sig₀ Sig₁ β).PosSemidef`:
1. **Boundary conditions**: `qsbGaussianDensity` and `multivariateGaussian` match the prescribed
   Gaussian marginals $\mathcal{N}(\mu_0, \Sigma_0)$ at $t = 0$ and $\mathcal{N}(\mu_1, \Sigma_1)$
   at $t = 1$.
2. **Interior evolution on $t \in [0, 1]$**: for every $t \in [0, 1]$ and $x \in \mathbb{R}^d$:
   - the covariance `qsbExactCovariance Sig₀ Sig₁ β t` is positive definite,
   - `qsbGaussianDensity`, `qsbGaussianPhase`, and `qsbMadelungWavefunction` are differentiable in
     $t$ with their exact analytical time derivatives,
   - the literal-`deriv` continuity equation $\partial_t p + \nabla \cdot (p \nabla S) = 0$ and
     Fokker–Planck equation $\partial_t p = -\nabla \cdot (p \mathbf{b}_+^\star) + \beta \Delta p$
     hold,
   - the literal-`deriv` Quantum Hamilton–Jacobi Equation
     $\partial_t S + \frac{1}{2}\|\nabla S\|^2 = -Q$ holds,
   - the Madelung wavefunction `qsbMadelungWavefunction` satisfies the Born rule
     $\psi \overline{\psi} = p$, and when $\beta \neq 0$, the literal-`deriv` time-dependent
     Schrödinger equation $i \partial_t \psi = -\beta \Delta \psi$. -/
theorem qsbGaussianDensity_solves_qsbp (μ₀ μ₁ : EuclideanSpace ℝ (Fin d))
    {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSig₁ : Sig₁.PosDef) (hsq : (squeezingArg Sig₀ Sig₁ β).PosSemidef) :
    (qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β 0 =
        TauCeti.Probability.multivariateGaussianPDFReal μ₀ Sig₀ ∧
      qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β 1 =
        TauCeti.Probability.multivariateGaussianPDFReal μ₁ Sig₁ ∧
      multivariateGaussian (meanTrajectory μ₀ μ₁ 0) (qsbExactCovariance Sig₀ Sig₁ β 0) =
        multivariateGaussian μ₀ Sig₀ ∧
      multivariateGaussian (meanTrajectory μ₀ μ₁ 1) (qsbExactCovariance Sig₀ Sig₁ β 1) =
        multivariateGaussian μ₁ Sig₁) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (qsbExactCovariance Sig₀ Sig₁ β t).PosDef ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        HasDerivAt (fun s ↦ qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β s x)
          (qsbGaussianDensityTimeDeriv μ₀ μ₁ Sig₀ Sig₁ β t x) t ∧
        HasDerivAt (fun s ↦ qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β s x)
          (qsbGaussianPhaseTimeDeriv μ₀ μ₁ Sig₀ Sig₁ β t x) t ∧
        HasDerivAt (fun s ↦ qsbMadelungWavefunction μ₀ μ₁ Sig₀ Sig₁ β s x)
          ((((qsbGaussianDensityTimeDeriv μ₀ μ₁ Sig₀ Sig₁ β t x /
              (2 * qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t x) : ℝ) : ℂ) +
            (Complex.I / (2 * (β : ℂ))) *
              (qsbGaussianPhaseTimeDeriv μ₀ μ₁ Sig₀ Sig₁ β t x : ℂ)) *
            qsbMadelungWavefunction μ₀ μ₁ Sig₀ Sig₁ β t x) t ∧
        eucGrad (qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t) x =
          qsbGaussianVelocity μ₀ μ₁ Sig₀ Sig₁ β t x ∧
        deriv (fun s ↦ qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β s x) t +
          eucDiv (fun y ↦ qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t y •
            eucGrad (qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t) y) x = 0 ∧
        deriv (fun s ↦ qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β s x) t =
          -eucDiv (fun y ↦ qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t y •
            qsbGaussianForwardDrift μ₀ μ₁ Sig₀ Sig₁ β t y) x +
          β * eucLaplacian (qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t) x ∧
        SatisfiesQuantumHJ β (qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t)
          (fun y ↦ deriv (fun s ↦ qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β s y) t)
          (qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t) x ∧
        qsbMadelungWavefunction μ₀ μ₁ Sig₀ Sig₁ β t x *
          starRingEnd ℂ (qsbMadelungWavefunction μ₀ μ₁ Sig₀ Sig₁ β t x) =
          (qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t x : ℂ) ∧
        (β ≠ 0 →
          Complex.I * deriv (fun s ↦ qsbMadelungWavefunction μ₀ μ₁ Sig₀ Sig₁ β s x) t =
            -(β : ℂ) * complexEucLaplacian (qsbMadelungWavefunction μ₀ μ₁ Sig₀ Sig₁ β t) x) := by
  refine ⟨⟨qsbGaussianDensity_zero μ₀ μ₁ Sig₁ β hSig₀, qsbGaussianDensity_one μ₀ μ₁ hSig₀ hsq,
    qsbGaussianMeasure_zero μ₀ μ₁ Sig₁ β hSig₀, qsbGaussianMeasure_one μ₀ μ₁ hSig₀ hsq⟩, ?_⟩
  intro t ht
  have hSigt := posDef_qsbExactCovariance hSig₀ hSig₁ hsq ht
  refine ⟨hSigt, fun x ↦ ?_⟩
  have hdtp := hasDerivAt_qsbGaussianDensity_time μ₀ μ₁ hSig₀ hSig₁ hsq ht x
  have hdtS := hasDerivAt_qsbGaussianPhase_time μ₀ μ₁ hSig₀ hSig₁ hsq ht x
  have hdtψ := hasDerivAt_qsbMadelungWavefunction_time μ₀ μ₁ hSig₀ hSig₁ hsq ht x
  have hgrad_eq : eucGrad (qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t) =
      qsbGaussianVelocity μ₀ μ₁ Sig₀ Sig₁ β t :=
    funext fun y ↦ eucGrad_qsbGaussianPhase_eq_qsbGaussianVelocity μ₀ μ₁ hSig₀ hSig₁ hsq ht y
  have hnegΨ : (-qsbRotationMatrix Sig₀ Sig₁ β t)ᵀ = -(-qsbRotationMatrix Sig₀ Sig₁ β t) := by
    rw [Matrix.transpose_neg, transpose_qsbRotationMatrix hSig₀ hSigt]
  have hcont_expr : qsbGaussianDensityTimeDeriv μ₀ μ₁ Sig₀ Sig₁ β t x +
      eucDiv (fun y ↦ qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t y •
        eucGrad (qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t) y) x = 0 := by
    rw [hgrad_eq, qsbGaussianDensityTimeDeriv_apply, qsbGaussianDensity_def,
      qsbGaussianVelocity_def]
    exact gaussian_continuity_equation (μ₁ - μ₀) (meanTrajectory μ₀ μ₁ t) hSigt hnegΨ x
  have hcont : deriv (fun s ↦ qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β s x) t +
      eucDiv (fun y ↦ qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t y •
        eucGrad (qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t) y) x = 0 := by
    rw [hdtp.deriv]; exact hcont_expr
  have hp_cd : ContDiff ℝ 2 (qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t) :=
    contDiff_multivariateGaussianPDFReal 2 (meanTrajectory μ₀ μ₁ t)
      (qsbExactCovariance Sig₀ Sig₁ β t)
  have hS_cd : ContDiff ℝ 2 (qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t) :=
    contDiff_gaussianPhasePotential (meanTrajectory μ₀ μ₁ t) (μ₁ - μ₀)
      (qsbPhaseMatrix Sig₀ Sig₁ β t) (qsbPhaseOffset μ₀ μ₁ Sig₀ Sig₁ β t)
  have hp_pos : ∀ y, 0 < qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t y := fun y ↦
    TauCeti.Probability.multivariateGaussianPDFReal_pos hSigt.det_pos (meanTrajectory μ₀ μ₁ t) y
  have hfpe : deriv (fun s ↦ qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β s x) t =
      -eucDiv (fun y ↦ qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t y •
        qsbGaussianForwardDrift μ₀ μ₁ Sig₀ Sig₁ β t y) x +
      β * eucLaplacian (qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t) x := by
    have hb_diff : DifferentiableAt ℝ (qsbGaussianForwardDrift μ₀ μ₁ Sig₀ Sig₁ β t) x := by
      have heq : qsbGaussianForwardDrift μ₀ μ₁ Sig₀ Sig₁ β t =
          fun y ↦ β • (-((qsbExactCovariance Sig₀ Sig₁ β t)⁻¹.toEuclideanLin
            (y - meanTrajectory μ₀ μ₁ t))) + qsbGaussianVelocity μ₀ μ₁ Sig₀ Sig₁ β t y := by
        ext y i
        rw [qsbGaussianForwardDrift_apply, optimalForwardDrift_apply, qsbGaussianDensity_def,
          logGrad_multivariateGaussianPDFReal (meanTrajectory μ₀ μ₁ t) hSigt y,
          eucGrad_qsbGaussianPhase_eq_qsbGaussianVelocity μ₀ μ₁ hSig₀ hSig₁ hsq ht y]
      rw [heq]
      have hsub : DifferentiableAt ℝ (fun y ↦ y - meanTrajectory μ₀ μ₁ t) x :=
        differentiableAt_id.sub (differentiableAt_const _)
      have hL : DifferentiableAt ℝ (fun y ↦
          (qsbExactCovariance Sig₀ Sig₁ β t)⁻¹.toEuclideanLin (y - meanTrajectory μ₀ μ₁ t)) x := by
        have hCLM : (fun y ↦ (qsbExactCovariance Sig₀ Sig₁ β t)⁻¹.toEuclideanLin y) =
            ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) (qsbExactCovariance Sig₀ Sig₁ β t)⁻¹) :=
          funext fun y ↦ (Matrix.toEuclideanCLM_apply _ y).symm
        rw [show (fun y ↦ (qsbExactCovariance Sig₀ Sig₁ β t)⁻¹.toEuclideanLin
          (y - meanTrajectory μ₀ μ₁ t)) =
          (fun y ↦ (qsbExactCovariance Sig₀ Sig₁ β t)⁻¹.toEuclideanLin y) ∘
            (fun y ↦ y - meanTrajectory μ₀ μ₁ t) from rfl, hCLM]
        exact (Matrix.toEuclideanCLM (𝕜 := ℝ) _).differentiableAt.comp x hsub
      have hv : DifferentiableAt ℝ (qsbGaussianVelocity μ₀ μ₁ Sig₀ Sig₁ β t) x :=
        ((contDiff_gaussianBridgeVelocity (μ₁ - μ₀) (meanTrajectory μ₀ μ₁ t)
          (qsbExactCovarianceDeriv Sig₀ Sig₁ β t) (qsbExactCovariance Sig₀ Sig₁ β t)
          (-qsbRotationMatrix Sig₀ Sig₁ β t) (n := 1)).contDiffAt (x := x))
          |>.differentiableAt one_ne_zero
      exact (hL.neg.const_smul β).add hv
    rw [fokkerPlanck_rhs_eq_neg_eucDiv_driftVelocity β hp_cd hp_pos hb_diff]
    have hdrift : (fun y ↦ qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t y •
        driftVelocity β (qsbGaussianForwardDrift μ₀ μ₁ Sig₀ Sig₁ β t)
          (qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t) y) =
        fun y ↦ qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t y •
          eucGrad (qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t) y := by
      ext y i; rw [qsbGaussianForwardDrift_def, driftVelocity_optimalForwardDrift]
    rw [hdrift]; linarith [hcont]
  have hdtS_fn : (fun y ↦ deriv (fun s ↦ qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β s y) t) =
      qsbGaussianPhaseTimeDeriv μ₀ μ₁ Sig₀ Sig₁ β t :=
    funext fun y ↦ (hasDerivAt_qsbGaussianPhase_time μ₀ μ₁ hSig₀ hSig₁ hsq ht y).deriv
  have hHJ : SatisfiesQuantumHJ β (qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t)
      (fun y ↦ deriv (fun s ↦ qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β s y) t)
      (qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t) x := by
    rw [hdtS_fn]
    have hall : ∀ y : EuclideanSpace ℝ (Fin d),
        SatisfiesQuantumHJ β (qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t)
          (qsbGaussianPhaseTimeDeriv μ₀ μ₁ Sig₀ Sig₁ β t)
          (qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t) y := by
      rw [qsbGaussianDensity_def, qsbGaussianPhaseTimeDeriv_def, qsbGaussianPhase_def,
        satisfiesQuantumHJ_gaussianPhasePotential_iff β (meanTrajectory μ₀ μ₁ t) (μ₁ - μ₀) 0
          (qsbPhaseOffset μ₀ μ₁ Sig₀ Sig₁ β t) (qsbPhaseOffsetDeriv μ₀ μ₁ Sig₀ Sig₁ β t)
          (isSymm_qsbPhaseMatrix hSig₀ hSigt) (isSymm_qsbPhaseMatrixDeriv hSig₀ hSigt) hSigt]
      exact ⟨by rw [qsbPhaseOffsetDeriv_def]; ring, rfl,
        qsbPhaseMatrix_satisfies_quantumRiccati hSig₀ hSigt⟩
    exact hall x
  have hBorn := madelungWavefunction_mul_conj β (qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t) (hp_pos x).le
  have hSchrod (hβ : β ≠ 0) :
      Complex.I * deriv (fun s ↦ qsbMadelungWavefunction μ₀ μ₁ Sig₀ Sig₁ β s x) t =
        -(β : ℂ) * complexEucLaplacian (qsbMadelungWavefunction μ₀ μ₁ Sig₀ Sig₁ β t) x := by
    have hψ_fun : (fun s ↦ qsbMadelungWavefunction μ₀ μ₁ Sig₀ Sig₁ β s x) =
        fun s ↦ madelungWavefunction β (qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β s)
          (qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β s) x :=
      funext fun s ↦ qsbMadelungWavefunction_apply μ₀ μ₁ Sig₀ Sig₁ β s x
    rw [hψ_fun, qsbMadelungWavefunction_def,
      schrodinger_eq_iff_continuity_and_quantumHJ_time hp_cd hS_cd hp_pos hβ
        hdtp.differentiableAt hdtS.differentiableAt]
    exact ⟨hcont, hHJ⟩
  exact ⟨hdtp, hdtS, hdtψ, congrFun hgrad_eq x, hcont, hfpe, hHJ, hBorn, hSchrod⟩

/-! ### 2. PDE-Level Disproofs for `qsbDisplayedCovariance` and Non-Commuting 2D Witness -/

/-- **PDE-level disproof for the displayed covariance formula (quadratic phase, any $d \ge 1$)**:
in any positive dimension $d \ge 1$ (`[NeZero d]`), for the benchmark parameters
$\Sigma_0 = I$, $\Sigma_1 = 2 I$, $\beta = 1$, $\mu_0 = \mu_1 = 0$, the displayed Gaussian density
trajectory $p_{\mathrm{disp}}(x, t) = \mathcal{N}(x; 0, \Sigma_{\mathrm{disp}}(t))$ satisfies all
endpoint and squeezing hypotheses ($\Sigma_0 \succ 0$, $\Sigma_1 \succ 0$, and
$\Sigma_0^{1/2}\Sigma_1\Sigma_0^{1/2} - \beta^2 I = I \succ 0$), yet there is no differentiable
symmetric quadratic phase trajectory $S(x, t) = \frac{1}{4}\langle x, C(t)x\rangle + f(t)$ whose
velocity $\mathbf{v} = \nabla S$ satisfies both the continuity PDE
$\partial_t p_{\mathrm{disp}} + \nabla \cdot (p_{\mathrm{disp}} \nabla S) = 0$ and the Quantum
Hamilton–Jacobi PDE $\partial_t S + \frac{1}{2}\|\nabla S\|^2 = -Q$ on $t \in [0, 1]$. -/
theorem qsbDisplayedCovariance_not_solves_qsbp_pde [NeZero d] :
    let Sig₀ : Matrix (Fin d) (Fin d) ℝ := 1
    let Sig₁ : Matrix (Fin d) (Fin d) ℝ := (2 : ℝ) • 1
    let β : ℝ := 1
    let p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 (qsbDisplayedCovariance Sig₀ Sig₁ β s)
    Sig₀.PosDef ∧ Sig₁.PosDef ∧ (squeezingArg Sig₀ Sig₁ β).PosDef ∧
      ∀ (C : ℝ → Matrix (Fin d) (Fin d) ℝ) (f : ℝ → ℝ) (t : ℝ),
        t ∈ Set.Icc (0 : ℝ) 1 → (∀ s ∈ Set.Icc (0 : ℝ) 1, (C s).IsSymm) →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin d),
          gaussianDensityTimeDeriv 0 0 (qsbDisplayedCovariance Sig₀ Sig₁ β s) 1 x +
            eucDiv (fun y ↦ p s y • eucGrad (gaussianPhasePotential 0 0 (C s) (f s)) y) x = 0) →
        ∀ (dotC : Matrix (Fin d) (Fin d) ℝ) (dotf : ℝ),
          HasDerivAt C dotC t → dotC.IsSymm →
            ¬(∀ x : EuclideanSpace ℝ (Fin d),
              SatisfiesQuantumHJ β (p t) (gaussianPhaseTimeDeriv 0 0 0 (C t) dotC dotf)
                (gaussianPhasePotential 0 0 (C t) (f t)) x) := by
  intro Sig₀ Sig₁ β p
  have hSig₀ : Sig₀.PosDef := Matrix.PosDef.one
  have hSig₁ : Sig₁.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hsq : (squeezingArg Sig₀ Sig₁ β).PosDef := by
    rw [squeezingArg_one_two_one]; exact Matrix.PosDef.one
  refine ⟨hSig₀, hSig₁, hsq, ?_⟩
  intro C f t ht hCSymm hcont_pde dotC dotf hCderiv hdotCSymm hHJ_pde
  have hCt_eq (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      C s = (1 + s)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have h1s : 0 < 1 + s := by linarith [hs.1]
    have hPos : (qsbDisplayedCovariance Sig₀ Sig₁ β s).PosDef := by
      rw [qsbDisplayedCovariance_one_two_one s]; exact Matrix.PosDef.one.smul h1s
    have hdisp_inv : (qsbDisplayedCovariance Sig₀ Sig₁ β s)⁻¹ =
        (1 + s)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [qsbDisplayedCovariance_one_two_one s]
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        mul_inv_cancel₀ h1s.ne', one_smul]
    have hpde_s (x : EuclideanSpace ℝ (Fin d)) :
        -(1 / 2 : ℝ) * ((qsbDisplayedCovariance Sig₀ Sig₁ β s)⁻¹ * 1).trace +
          (1 / 2 : ℝ) * ⟪x, ((qsbDisplayedCovariance Sig₀ Sig₁ β s)⁻¹ * 1 *
            (qsbDisplayedCovariance Sig₀ Sig₁ β s)⁻¹).toEuclideanLin x⟫ +
          ((1 / 2 : ℝ) * (C s).trace - (1 / 2 : ℝ) *
            ⟪x, ((qsbDisplayedCovariance Sig₀ Sig₁ β s)⁻¹ * C s).toEuclideanLin x⟫) = 0 := by
      have hx := hcont_pde s hs x
      have hgrad : eucGrad (gaussianPhasePotential 0 0 (C s) (f s)) =
          fun y ↦ ((1 / 2 : ℝ) • C s).toEuclideanLin (y - 0) := by
        ext y i
        rw [eucGrad_gaussianPhasePotential 0 0 (hCSymm s hs) (f s) y, zero_add,
          LinearEquiv.map_smul, LinearMap.smul_apply]
      have hv_diff : DifferentiableAt ℝ (eucGrad (gaussianPhasePotential 0 0 (C s) (f s))) x := by
        rw [hgrad]
        have hCLM : (fun y ↦ ((1 / 2 : ℝ) • C s).toEuclideanLin (y - 0)) =
            ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 / 2 : ℝ) • C s)) := by
          ext y i; simp [Matrix.toEuclideanCLM_apply]
        rw [hCLM]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 / 2 : ℝ) • C s)).differentiableAt
      have hdiv_grad : eucDiv (eucGrad (gaussianPhasePotential 0 0 (C s) (f s))) x =
          (1 / 2 : ℝ) * (C s).trace := by
        rw [hgrad, eucDiv_toEuclideanLin_sub, Matrix.trace_smul, smul_eq_mul]
      rw [eucDiv_multivariateGaussianPDFReal_smul 0 hPos hv_diff, hdiv_grad,
        eucGrad_gaussianPhasePotential 0 0 (hCSymm s hs) (f s) x, zero_add, sub_zero,
        LinearMap.map_smul, inner_smul_right, toEuclideanLin_mul_apply',
        gaussianDensityTimeDeriv_apply, sub_zero, LinearMap.map_zero, inner_zero_right] at hx
      have hp_pos : 0 < p s x :=
        TauCeti.Probability.multivariateGaussianPDFReal_pos hPos.det_pos 0 x
      have hfac : p s x *
          (-(1 / 2 : ℝ) * ((qsbDisplayedCovariance Sig₀ Sig₁ β s)⁻¹ * 1).trace +
            (1 / 2 : ℝ) * ⟪x, ((qsbDisplayedCovariance Sig₀ Sig₁ β s)⁻¹ * 1 *
              (qsbDisplayedCovariance Sig₀ Sig₁ β s)⁻¹).toEuclideanLin x⟫ +
            ((1 / 2 : ℝ) * (C s).trace - (1 / 2 : ℝ) *
              ⟪x, ((qsbDisplayedCovariance Sig₀ Sig₁ β s)⁻¹ * C s).toEuclideanLin x⟫)) = 0 := by
        dsimp only [p] at hx ⊢; linarith
      exact (mul_eq_zero.mp hfac).resolve_left hp_pos.ne'
    have h0 := hpde_s 0
    simp only [LinearMap.map_zero, inner_zero_left, mul_zero, add_zero, sub_zero] at h0
    have hquad_eq (x : EuclideanSpace ℝ (Fin d)) :
        ⟪x, ((1 + s)⁻¹ • C s).toEuclideanLin x⟫ =
          ⟪x, (((1 + s)⁻¹ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin x⟫ := by
      have hx := hpde_s x
      have hdiff : (1 / 2 : ℝ) * ⟪x, ((qsbDisplayedCovariance Sig₀ Sig₁ β s)⁻¹ * 1 *
            (qsbDisplayedCovariance Sig₀ Sig₁ β s)⁻¹).toEuclideanLin x⟫ -
          (1 / 2 : ℝ) * ⟪x, ((qsbDisplayedCovariance Sig₀ Sig₁ β s)⁻¹ * C s).toEuclideanLin x⟫ =
          0 := by linarith [hx, h0]
      simp only [hdisp_inv, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        smul_smul] at hdiff
      rw [← sq] at hdiff; linarith
    have hmat_eq : (1 + s)⁻¹ • C s = ((1 + s)⁻¹ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
      eq_of_isSymm_of_inner_toEuclideanLin_eq
        ((hCSymm s hs).smul (1 + s)⁻¹) (Matrix.isSymm_one.smul ((1 + s)⁻¹ ^ 2)) hquad_eq
    calc
      C s = (1 + s) • ((1 + s)⁻¹ • C s) := by rw [smul_smul, mul_inv_cancel₀ h1s.ne', one_smul]
      _ = (1 + s) • (((1 + s)⁻¹ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rw [hmat_eq]
      _ = (1 + s)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        rw [smul_smul, sq, ← mul_assoc, mul_inv_cancel₀ h1s.ne', one_mul]
  have h1t : 0 < 1 + t := by linarith [ht.1]
  have hPos_t : (qsbDisplayedCovariance Sig₀ Sig₁ β t).PosDef := by
    rw [qsbDisplayedCovariance_one_two_one t]; exact Matrix.PosDef.one.smul h1t
  have hRiccati_t : dotC + (1 / 2 : ℝ) • (C t ^ 2) =
      (2 * β ^ 2 : ℝ) • ((qsbDisplayedCovariance Sig₀ Sig₁ β t)⁻¹ ^ 2) :=
    ((satisfiesQuantumHJ_gaussianPhasePotential_iff β 0 0 0 (f t) dotf
      (hCSymm t ht) hdotCSymm hPos_t).mp hHJ_pde).2.2
  have hC_entry (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : (1 + s) * C s 0 0 = 1 := by
    have h1s : 0 < 1 + s := by linarith [hs.1]
    rw [hCt_eq s hs, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      mul_inv_cancel₀ h1s.ne']
  have hCt00 : C t 0 0 = (1 + t)⁻¹ := by
    rw [hCt_eq t ht, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hC00_deriv : HasDerivAt (fun s : ℝ ↦ C s 0 0) (dotC 0 0) t :=
    hasFDerivAtFilter_pi'.1 (hasFDerivAtFilter_pi'.1 hCderiv 0) 0
  have hprod_within : HasDerivWithinAt (fun s : ℝ ↦ (1 + s) * C s 0 0)
      (1 * C t 0 0 + (1 + t) * dotC 0 0) (Set.Icc (0 : ℝ) 1) t :=
    (((hasDerivAt_id' t).const_add (1 : ℝ)).fun_mul hC00_deriv).hasDerivWithinAt
  have hconst_within : HasDerivWithinAt (fun s : ℝ ↦ (1 + s) * C s 0 0) 0
      (Set.Icc (0 : ℝ) 1) t :=
    (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (1 : ℝ)).congr
      (fun s hs ↦ hC_entry s hs) (hC_entry t ht)
  have hdotC_eq : 1 * C t 0 0 + (1 + t) * dotC 0 0 = 0 :=
    (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv (Set.Icc (0 : ℝ) 1) hprod_within hconst_within
  have hdotC00 : dotC 0 0 = -((1 + t)⁻¹ ^ 2) := by
    apply mul_left_cancel₀ h1t.ne'
    have h1 : (1 + t) * dotC 0 0 = -(1 + t)⁻¹ := by linarith [hdotC_eq, hCt00]
    have h2 : (1 + t) * -((1 + t)⁻¹ ^ 2) = -(1 + t)⁻¹ := by
      calc
        (1 + t) * -((1 + t)⁻¹ ^ 2) = -(((1 + t) * (1 + t)⁻¹) * (1 + t)⁻¹) := by ring
        _ = -(1 + t)⁻¹ := by rw [mul_inv_cancel₀ h1t.ne', one_mul]
    linarith
  have hdisp_inv_t : (qsbDisplayedCovariance Sig₀ Sig₁ β t)⁻¹ =
      (1 + t)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [qsbDisplayedCovariance_one_two_one t]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      mul_inv_cancel₀ h1t.ne', one_smul]
  have hRic00 := congrFun (congrFun hRiccati_t 0) 0
  rw [hCt_eq t ht, hdisp_inv_t, sq, sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, ← sq] at hRic00
  simp only [β, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, one_pow] at hRic00
  rw [hdotC00] at hRic00
  have hpos : 0 < (1 + t)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.2 h1t)
  linarith

private lemma deriv_smul_single_eq_eucPartial {g : EuclideanSpace ℝ (Fin 1) → ℝ} {u : ℝ}
    (hg : DifferentiableAt ℝ g (u • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) :
    deriv (fun w : ℝ ↦ g (w • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) u =
      eucPartial 0 g (u • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hline : HasDerivAt (fun w : ℝ ↦ w • e₀) e₀ u :=
    ((hasDerivAt_id' u).smul_const e₀).congr_deriv (one_smul ℝ e₀)
  rw [eucPartial_apply]
  exact (hg.hasFDerivAt.comp_hasDerivAt u hline).deriv

private lemma contDiff_mixed_deriv_eq {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (t u : ℝ) :
    HasDerivAt (fun w : ℝ ↦ deriv (fun s : ℝ ↦ F (s, w)) t)
      (deriv (fun s : ℝ ↦ deriv (fun w : ℝ ↦ F (s, w)) u) t) u ∧
    DifferentiableAt ℝ (fun s : ℝ ↦ deriv (fun w : ℝ ↦ F (s, w)) u) t := by
  have hF_diff : ∀ q : ℝ × ℝ, DifferentiableAt ℝ F q := fun q ↦
    (hF.contDiffAt (x := q)).differentiableAt (by norm_num)
  have h1 (w : ℝ) : deriv (fun s : ℝ ↦ F (s, w)) t = fderiv ℝ F (t, w) (1, 0) := by
    have hpath : HasDerivAt (fun s : ℝ ↦ (s, w)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t w)
    exact ((hF_diff (t, w)).hasFDerivAt.comp_hasDerivAt t hpath).deriv
  have h2 (s : ℝ) : deriv (fun w : ℝ ↦ F (s, w)) u = fderiv ℝ F (s, u) (0, 1) := by
    have hpath : HasDerivAt (fun w : ℝ ↦ (s, w)) ((0 : ℝ), (1 : ℝ)) u :=
      (hasDerivAt_const u s).prodMk (hasDerivAt_id' u)
    exact ((hF_diff (s, u)).hasFDerivAt.comp_hasDerivAt u hpath).deriv
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ F) (t, u) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).contDiffAt (x := (t, u))).differentiableAt one_ne_zero
  have hpath2 : HasDerivAt (fun w : ℝ ↦ (t, w)) ((0 : ℝ), (1 : ℝ)) u :=
    (hasDerivAt_const u t).prodMk (hasDerivAt_id' u)
  have hpath1 : HasDerivAt (fun s : ℝ ↦ (s, u)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t u)
  have hd_wu : HasDerivAt (fun w : ℝ ↦ fderiv ℝ F (t, w) (1, 0))
      ((fderiv ℝ (fderiv ℝ F) (t, u) (0, 1)) (1, 0)) u :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (t, u)
      hfd_diff.hasFDerivAt).comp_hasDerivAt u hpath2
  have hd_st : HasDerivAt (fun s : ℝ ↦ fderiv ℝ F (s, u) (0, 1))
      ((fderiv ℝ (fderiv ℝ F) (t, u) (1, 0)) (0, 1)) t :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t
      (hfd_diff.hasFDerivAt.comp_hasDerivAt t hpath1)
  have hsymm : (fderiv ℝ (fderiv ℝ F) (t, u) (0, 1)) (1, 0) =
      (fderiv ℝ (fderiv ℝ F) (t, u) (1, 0)) (0, 1) :=
    (hF.contDiffAt (x := (t, u))).isSymmSndFDerivAt (by norm_num) (0, 1) (1, 0)
  have hd_wu' : HasDerivAt (fun w : ℝ ↦ deriv (fun s : ℝ ↦ F (s, w)) t)
      ((fderiv ℝ (fderiv ℝ F) (t, u) (0, 1)) (1, 0)) u := by
    simpa only [h1] using hd_wu
  have hd_st' : HasDerivAt (fun s : ℝ ↦ deriv (fun w : ℝ ↦ F (s, w)) u)
      ((fderiv ℝ (fderiv ℝ F) (t, u) (1, 0)) (0, 1)) t := by
    simpa only [h2] using hd_st
  rw [hsymm, ← hd_st'.deriv] at hd_wu'
  exact ⟨hd_wu', hd_st'.differentiableAt⟩

/-- **Ansatz-free PDE-level disproof for the displayed covariance formula (`d = 1`)**:
on the 1D benchmark $\Sigma_0 = 1$, $\Sigma_1 = 2$, $\beta = 1$, $\mu_0 = \mu_1 = 0$, the displayed
Gaussian density trajectory $p_{\mathrm{disp}}(x, t) = \mathcal{N}(x; 0, 1 + t)$ satisfies all
endpoint and squeezing hypotheses, yet **no** $C^2$ phase function $S(x, t)$ whatsoever (without
any quadratic or polynomial ansatz) can satisfy both the continuity PDE
$\partial_t p_{\mathrm{disp}} + \nabla \cdot (p_{\mathrm{disp}} \nabla S) = 0$ and the Quantum
Hamilton–Jacobi PDE $\partial_t S + \frac{1}{2}\|\nabla S\|^2 = -Q$ on $t \in [0, 1]$. -/
theorem qsbDisplayedCovariance_not_solves_qsbp_pde_general :
    let Sig₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Sig₁ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let β : ℝ := 1
    let p : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun s ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 (qsbDisplayedCovariance Sig₀ Sig₁ β s)
    Sig₀.PosDef ∧ Sig₁.PosDef ∧ (squeezingArg Sig₀ Sig₁ β).PosDef ∧
      ¬∃ S : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ,
        ContDiff ℝ 2 (Function.uncurry S) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
          deriv (fun s ↦ p s x) t +
            eucDiv (fun y ↦ p t y • eucGrad (S t) y) x = 0) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
          SatisfiesQuantumHJ β (p t) (fun y ↦ deriv (fun s ↦ S s y) t) (S t) x) := by
  intro Sig₀ Sig₁ β p
  have hSig₀ : Sig₀.PosDef := Matrix.PosDef.one
  have hSig₁ : Sig₁.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hsq : (squeezingArg Sig₀ Sig₁ β).PosDef := by
    rw [squeezingArg_one_two_one]; exact Matrix.PosDef.one
  refine ⟨hSig₀, hSig₁, hsq, ?_⟩
  rintro ⟨S, hS_cd, hcont_pde, hHJ_pde⟩
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  set r : ℝ → ℝ := fun s ↦ 1 + s
  set v : ℝ → ℝ → ℝ := fun s u ↦ eucPartial 0 (S s) (u • e₀)
  set k : ℝ → ℝ := fun s ↦ v s 0
  have he₀_norm : ⟪e₀, e₀⟫ = 1 := by simp [e₀]
  have hr_pos {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < r s := by simp only [r]; linarith [hs.1]
  have hdisp_eq (s : ℝ) :
      qsbDisplayedCovariance Sig₀ Sig₁ β s = r s • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    qsbDisplayedCovariance_one_two_one s
  have hdisp_pos {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      (qsbDisplayedCovariance Sig₀ Sig₁ β s).PosDef := by
    rw [hdisp_eq s]; exact Matrix.PosDef.one.smul (hr_pos hs)
  have hdisp_inv {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      (qsbDisplayedCovariance Sig₀ Sig₁ β s)⁻¹ = (r s)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hdisp_eq s]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      mul_inv_cancel₀ (hr_pos hs).ne', one_smul]
  have hdisp_deriv (s : ℝ) : HasDerivAt (fun τ ↦ qsbDisplayedCovariance Sig₀ Sig₁ β τ) 1 s := by
    have hfun : (fun τ ↦ qsbDisplayedCovariance Sig₀ Sig₁ β τ) =
        fun τ ↦ (1 + τ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := funext hdisp_eq
    rw [hfun]
    exact (((hasDerivAt_id' s).const_add (1 : ℝ)).smul_const
      (1 : Matrix (Fin 1) (Fin 1) ℝ)).congr_deriv (one_smul ℝ 1)
  have h1_lin (y : EuclideanSpace ℝ (Fin 1)) :
      (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin y = y := by
    ext i; simp
  have hp_form {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
      p s (u • e₀) = p s 0 * Real.exp (-(u ^ 2) / (2 * r s)) := by
    have hp_apply (y : EuclideanSpace ℝ (Fin 1)) :
        p s y = (2 * Real.pi) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) *
          (qsbDisplayedCovariance Sig₀ Sig₁ β s).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪y - 0,
            (qsbDisplayedCovariance Sig₀ Sig₁ β s)⁻¹.toEuclideanLin (y - 0)⟫ / 2) :=
      congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def 0 _) y
    rw [hp_apply (u • e₀), hp_apply 0, hdisp_inv hs]
    simp only [sub_zero, LinearMap.map_zero, inner_zero_right, neg_zero, zero_div, Real.exp_zero,
      mul_one, LinearEquiv.map_smul, LinearMap.smul_apply, h1_lin, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, he₀_norm]
    have hrs : r s ≠ 0 := (hr_pos hs).ne'
    congr 2; field_simp [hrs]
  have hp0_pos {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < p s 0 :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos (hdisp_pos hs).det_pos 0 0
  have hp_time_deriv {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
      deriv (fun τ ↦ p τ (u • e₀)) s =
        p s (u • e₀) * (-(1 / (2 * r s)) + u ^ 2 / (2 * (r s) ^ 2)) := by
    have hdt := hasDerivAt_multivariateGaussianPDFReal_time
      (hasDerivAt_const s (0 : EuclideanSpace ℝ (Fin 1)))
      (hdisp_deriv s) (hdisp_pos hs) (u • e₀)
    rw [hdt.deriv, gaussianDensityTimeDeriv_apply, hdisp_inv hs]
    simp only [sub_zero, LinearMap.map_zero, inner_zero_right, Matrix.mul_smul, smul_smul,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul, mul_one,
      LinearEquiv.map_smul, LinearMap.smul_apply, h1_lin, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, he₀_norm]
    dsimp only [p]
    have hrs : r s ≠ 0 := (hr_pos hs).ne'
    field_simp [hrs]; ring
  have hS_slice (s : ℝ) : ContDiff ℝ 2 (S s) := by
    have h : S s = Function.uncurry S ∘ fun y : EuclideanSpace ℝ (Fin 1) ↦ (s, y) := rfl
    rw [h]
    exact hS_cd.comp (contDiff_const.prodMk contDiff_id)
  -- Step (a)–(b): integrate the continuity PDE in 1D to obtain the closed form for `v s u`.
  have hv_closed {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
      v s u = u / (2 * r s) + k s * Real.exp (u ^ 2 / (2 * r s)) := by
    have hrs : r s ≠ 0 := (hr_pos hs).ne'
    have hps_diff : ∀ w : ℝ, DifferentiableAt ℝ (fun τ : ℝ ↦ p s (τ • e₀)) w := fun w ↦ by
      have h : (fun τ : ℝ ↦ p s (τ • e₀)) = fun τ ↦ p s 0 * Real.exp (-(τ ^ 2) / (2 * r s)) :=
        funext (hp_form hs)
      rw [h]
      exact (differentiableAt_const _).mul
        (((differentiableAt_id.pow 2).neg.div_const (2 * r s)).exp)
    have hps_deriv (w : ℝ) :
        HasDerivAt (fun τ : ℝ ↦ p s (τ • e₀)) (-(w / r s) * p s (w • e₀)) w := by
      have hfun : (fun τ : ℝ ↦ p s (τ • e₀)) =
          fun τ ↦ p s 0 * Real.exp (-(τ ^ 2) / (2 * r s)) :=
        funext (hp_form hs)
      rw [hfun]
      have hexp : HasDerivAt (fun τ : ℝ ↦ -(τ ^ 2) / (2 * r s)) (-(w / r s)) w := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ -(τ ^ 2) / (2 * r s))
            (-(2 * w ^ (2 - 1)) / (2 * r s)) w :=
          ((hasDerivAt_pow 2 w).neg.div_const (2 * r s)).congr_deriv (by push_cast; ring)
        refine h1.congr_deriv ?_; field_simp [hrs]; ring
      refine (hexp.exp.const_mul (p s 0)).congr_deriv ?_
      rw [hp_form hs w]; ring
    have hv_diff : ∀ w : ℝ, DifferentiableAt ℝ (v s) w := fun w ↦ by
      have hline : DifferentiableAt ℝ (fun τ : ℝ ↦ τ • e₀) w :=
        differentiableAt_id.smul_const e₀
      have hpart : DifferentiableAt ℝ (eucPartial 0 (S s)) (w • e₀) :=
        ((contDiff_one_eucPartial (hS_slice s) 0).contDiffAt (x := w • e₀)).differentiableAt
          one_ne_zero
      exact hpart.comp w hline
    set g : ℝ → ℝ := fun w ↦ p s (w • e₀) * (v s w - w / (2 * r s))
    have hg_diff : Differentiable ℝ g := fun w ↦
      (hps_diff w).mul ((hv_diff w).sub (differentiableAt_id.div_const (2 * r s)))
    have hg_deriv_zero (w : ℝ) : deriv g w = 0 := by
      have hcont_w := hcont_pde s hs (w • e₀)
      have hdiv_eq : eucDiv (fun y ↦ p s y • eucGrad (S s) y) (w • e₀) =
          deriv (fun τ : ℝ ↦ p s (τ • e₀) * v s τ) w := by
        rw [eucDiv_apply, Fin.sum_univ_one]
        have hcomp : (fun y ↦ (p s y • eucGrad (S s) y) 0) =
            fun y ↦ p s y * eucPartial 0 (S s) y := by
          ext y; simp [eucGrad_coord]
        rw [hcomp]
        have hdiff_prod : DifferentiableAt ℝ (fun y ↦ p s y * eucPartial 0 (S s) y) (w • e₀) :=
          (differentiableAt_multivariateGaussianPDFReal 0 _ (w • e₀)).mul
            (((contDiff_one_eucPartial (hS_slice s) 0).contDiffAt (x := w • e₀)).differentiableAt
              one_ne_zero)
        exact (deriv_smul_single_eq_eucPartial hdiff_prod).symm
      have hpv_deriv : deriv (fun τ : ℝ ↦ p s (τ • e₀) * v s τ) w =
          -deriv (fun τ ↦ p τ (w • e₀)) s := by
        rw [hdiv_eq] at hcont_w; linarith
      have hlin_deriv : HasDerivAt (fun τ : ℝ ↦ p s (τ • e₀) * (τ / (2 * r s)))
          (-(w / r s) * p s (w • e₀) * (w / (2 * r s)) + p s (w • e₀) * (1 / (2 * r s))) w :=
        (hps_deriv w).fun_mul ((hasDerivAt_id' w).div_const (2 * r s))
      have hsub_eq : g = fun τ ↦ p s (τ • e₀) * v s τ - p s (τ • e₀) * (τ / (2 * r s)) := by
        funext τ; simp only [g]; ring
      have hd1 : DifferentiableAt ℝ (fun τ : ℝ ↦ p s (τ • e₀) * v s τ) w :=
        (hps_diff w).mul (hv_diff w)
      rw [hsub_eq, deriv_fun_sub hd1 hlin_deriv.differentiableAt, hpv_deriv, hlin_deriv.deriv,
        hp_time_deriv hs w]
      field_simp [hrs]; ring
    have hg_const : g u = g 0 := is_const_of_deriv_eq_zero hg_diff hg_deriv_zero u 0
    simp only [g, zero_smul, zero_div, sub_zero] at hg_const
    rw [hp_form hs u] at hg_const
    have hcancel : Real.exp (-(u ^ 2) / (2 * r s)) * (v s u - u / (2 * r s)) = k s := by
      have hmul : p s 0 * (Real.exp (-(u ^ 2) / (2 * r s)) * (v s u - u / (2 * r s))) =
          p s 0 * k s := by linarith
      exact mul_left_cancel₀ (hp0_pos hs).ne' hmul
    have hexp_inv : Real.exp (u ^ 2 / (2 * r s)) * Real.exp (-(u ^ 2) / (2 * r s)) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
    have hmul := congrArg (Real.exp (u ^ 2 / (2 * r s)) * ·) hcancel
    rw [← mul_assoc, hexp_inv, one_mul] at hmul
    linarith
  -- Step (c): Schwarz symmetry of mixed second derivatives at `t = 1/2`.
  set t : ℝ := 1 / 2
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [t], by norm_num [t]⟩
  have hrt_val : r t = 3 / 2 := by simp [r, t]; norm_num
  have hrt_pos : 0 < r t := hr_pos ht_mem
  have hrt_ne : r t ≠ 0 := hrt_pos.ne'
  set F : ℝ × ℝ → ℝ := fun q ↦ Function.uncurry S (q.1, q.2 • e₀)
  have hF_cd : ContDiff ℝ 2 F := by
    have hmap : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ (q.1, q.2 • e₀)) :=
      contDiff_fst.prodMk (contDiff_snd.smul contDiff_const)
    exact hS_cd.comp hmap
  have hv_eq_deriv (s u : ℝ) : v s u = deriv (fun w : ℝ ↦ F (s, w)) u := by
    have hdiff : DifferentiableAt ℝ (S s) (u • e₀) :=
      ((hS_slice s).contDiffAt (x := u • e₀)).differentiableAt (by norm_num)
    exact (deriv_smul_single_eq_eucPartial hdiff).symm
  have hschwarz (u : ℝ) :
      HasDerivAt (fun w : ℝ ↦ deriv (fun s : ℝ ↦ S s (w • e₀)) t)
        (deriv (fun s : ℝ ↦ v s u) t) u ∧
      DifferentiableAt ℝ (fun s : ℝ ↦ v s u) t := by
    have h := contDiff_mixed_deriv_eq hF_cd t u
    have hv_fun : (fun s : ℝ ↦ deriv (fun w : ℝ ↦ F (s, w)) u) = fun s ↦ v s u :=
      funext fun s ↦ (hv_eq_deriv s u).symm
    rw [hv_fun] at h
    exact h
  -- Step (d): differentiate the QHJ PDE wrt `u` at `t = 1/2`.
  have hQHJ_diff (u : ℝ) :
      deriv (fun s : ℝ ↦ v s u) t + v t u * deriv (fun w : ℝ ↦ v t w) u = u / (r t) ^ 2 := by
    have hQHJ_eq (w : ℝ) :
        deriv (fun s : ℝ ↦ S s (w • e₀)) t + (1 / 2 : ℝ) * (v t w) ^ 2 =
          -(1 / r t) + w ^ 2 / (2 * (r t) ^ 2) := by
      have hq := hHJ_pde t ht_mem (w • e₀)
      rw [satisfiesQuantumHJ_iff, bohmPotential_multivariateGaussianPDFReal β 0 (hdisp_pos ht_mem),
        gaussianBohmPotential_apply, hdisp_inv ht_mem] at hq
      have hnorm : ‖eucGrad (S t) (w • e₀)‖ ^ 2 = (v t w) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, eucGrad_coord]
      rw [hnorm] at hq
      simp only [β, one_mul, sub_zero, sq, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, Nat.cast_one, smul_eq_mul, mul_one, Matrix.mul_smul,
        smul_smul, LinearEquiv.map_smul, LinearMap.smul_apply, h1_lin,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, he₀_norm] at hq
      field_simp [hrt_ne] at hq ⊢; linarith
    have hv_diff_u : DifferentiableAt ℝ (v t) u := by
      have hline : DifferentiableAt ℝ (fun τ : ℝ ↦ τ • e₀) u :=
        differentiableAt_id.smul_const e₀
      have hpart : DifferentiableAt ℝ (eucPartial 0 (S t)) (u • e₀) :=
        ((contDiff_one_eucPartial (hS_slice t) 0).contDiffAt (x := u • e₀)).differentiableAt
          one_ne_zero
      exact hpart.comp u hline
    have hsq_deriv : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * (v t w) ^ 2)
        (v t u * deriv (fun w : ℝ ↦ v t w) u) u := by
      have h1 := ((hv_diff_u.hasDerivAt.pow 2).const_mul (1 / 2 : ℝ))
      refine h1.congr_deriv ?_; push_cast; ring
    have hlhs : HasDerivAt (fun w : ℝ ↦ deriv (fun s : ℝ ↦ S s (w • e₀)) t +
        (1 / 2 : ℝ) * (v t w) ^ 2)
        (deriv (fun s : ℝ ↦ v s u) t + v t u * deriv (fun w : ℝ ↦ v t w) u) u :=
      (hschwarz u).1.add hsq_deriv
    have hrhs : HasDerivAt (fun w : ℝ ↦ -(1 / r t) + w ^ 2 / (2 * (r t) ^ 2))
        (u / (r t) ^ 2) u := by
      have h1 := ((hasDerivAt_pow 2 u).div_const (2 * (r t) ^ 2)).const_add (-(1 / r t))
      refine h1.congr_deriv ?_; push_cast; field_simp [hrt_ne]
    have heq_fun : (fun w : ℝ ↦ deriv (fun s : ℝ ↦ S s (w • e₀)) t + (1 / 2 : ℝ) * (v t w) ^ 2) =
        fun w ↦ -(1 / r t) + w ^ 2 / (2 * (r t) ^ 2) := funext hQHJ_eq
    rw [heq_fun] at hlhs
    exact hlhs.unique hrhs
  -- Step (e): compute `deriv (v · u) t` and `deriv (v t ·) u` from the closed form.
  have hk_diff : DifferentiableAt ℝ k t := (hschwarz 0).2
  set k' : ℝ := deriv k t
  have hIcc_nhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t :=
    Icc_mem_nhds (by norm_num [t]) (by norm_num [t])
  have hr_deriv : HasDerivAt r 1 t := (hasDerivAt_id' t).const_add (1 : ℝ)
  have hdt_v (u : ℝ) : deriv (fun s : ℝ ↦ v s u) t =
      -u / (2 * (r t) ^ 2) +
        (k' - k t * u ^ 2 / (2 * (r t) ^ 2)) * Real.exp (u ^ 2 / (2 * r t)) := by
    have hev : (fun s : ℝ ↦ v s u) =ᶠ[𝓝 t]
        fun s ↦ u / (2 * r s) + k s * Real.exp (u ^ 2 / (2 * r s)) := by
      filter_upwards [hIcc_nhds] with s hs
      exact hv_closed hs u
    have h2r : HasDerivAt (fun s : ℝ ↦ 2 * r s) 2 t := by
      simpa only [mul_one] using hr_deriv.const_mul (2 : ℝ)
    have h2r_ne : 2 * r t ≠ 0 := mul_ne_zero two_ne_zero hrt_ne
    have hterm1 : HasDerivAt (fun s : ℝ ↦ u / (2 * r s)) (-u / (2 * (r t) ^ 2)) t := by
      have h := ((hasDerivAt_const t u).fun_div h2r h2r_ne)
      refine h.congr_deriv ?_; field_simp [hrt_ne]; ring
    have hexp_arg : HasDerivAt (fun s : ℝ ↦ u ^ 2 / (2 * r s))
        (-(u ^ 2) / (2 * (r t) ^ 2)) t := by
      have h := ((hasDerivAt_const t (u ^ 2)).fun_div h2r h2r_ne)
      refine h.congr_deriv ?_; field_simp [hrt_ne]; ring
    have hterm2 : HasDerivAt (fun s : ℝ ↦ k s * Real.exp (u ^ 2 / (2 * r s)))
        ((k' - k t * u ^ 2 / (2 * (r t) ^ 2)) * Real.exp (u ^ 2 / (2 * r t))) t := by
      refine (hk_diff.hasDerivAt.fun_mul hexp_arg.exp).congr_deriv ?_
      change k' * Real.exp (u ^ 2 / (2 * r t)) +
        k t * (Real.exp (u ^ 2 / (2 * r t)) * (-(u ^ 2) / (2 * (r t) ^ 2))) = _
      ring
    exact ((hterm1.add hterm2).congr_of_eventuallyEq hev).deriv
  have hdu_v (u : ℝ) : deriv (fun w : ℝ ↦ v t w) u =
      1 / (2 * r t) + k t * (u / r t) * Real.exp (u ^ 2 / (2 * r t)) := by
    have hfun : (fun w : ℝ ↦ v t w) =
        fun w ↦ w / (2 * r t) + k t * Real.exp (w ^ 2 / (2 * r t)) :=
      funext (hv_closed ht_mem)
    rw [hfun]
    have h1 : HasDerivAt (fun w : ℝ ↦ w / (2 * r t)) (1 / (2 * r t)) u :=
      (hasDerivAt_id' u).div_const (2 * r t)
    have harg : HasDerivAt (fun w : ℝ ↦ w ^ 2 / (2 * r t)) (u / r t) u := by
      have h := (hasDerivAt_pow 2 u).div_const (2 * r t)
      refine h.congr_deriv ?_; push_cast; field_simp [hrt_ne]
    have h2 : HasDerivAt (fun w : ℝ ↦ k t * Real.exp (w ^ 2 / (2 * r t)))
        (k t * (u / r t) * Real.exp (u ^ 2 / (2 * r t))) u := by
      refine (harg.exp.const_mul (k t)).congr_deriv ?_; ring
    exact (h1.add h2).deriv
  have hmaster (u : ℝ) :
      -u / (4 * (r t) ^ 2) + (k' + k t / (2 * r t)) * Real.exp (u ^ 2 / (2 * r t)) +
        (k t ^ 2 * u / r t) * Real.exp (u ^ 2 / r t) = u / (r t) ^ 2 := by
    have hq := hQHJ_diff u
    rw [hdt_v u, hv_closed ht_mem u, hdu_v u] at hq
    have hexp_sq : Real.exp (u ^ 2 / (2 * r t)) * Real.exp (u ^ 2 / (2 * r t)) =
        Real.exp (u ^ 2 / r t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hlin : -u / (2 * (r t) ^ 2) +
        (k' - k t * u ^ 2 / (2 * (r t) ^ 2)) * Real.exp (u ^ 2 / (2 * r t)) +
        (u / (2 * r t) + k t * Real.exp (u ^ 2 / (2 * r t))) *
          (1 / (2 * r t) + k t * (u / r t) * Real.exp (u ^ 2 / (2 * r t))) =
        -u / (4 * (r t) ^ 2) + (k' + k t / (2 * r t)) * Real.exp (u ^ 2 / (2 * r t)) +
          (k t ^ 2 * u / r t) * (Real.exp (u ^ 2 / (2 * r t)) * Real.exp (u ^ 2 / (2 * r t))) := by
      field_simp [hrt_ne]; ring
    rw [hlin, hexp_sq] at hq
    exact hq
  -- Step (f)–(g): evaluate at `u = 0`, `u = 1`, and `u = 2` for a contradiction.
  have hk_rel : k' + k t / (2 * r t) = 0 := by
    have h0 := hmaster 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero, mul_one, mul_zero, zero_add, add_zero] at h0
    exact h0
  have h1 := hmaster 1
  have h2 := hmaster 2
  rw [hk_rel] at h1 h2
  have he1 : k t ^ 2 * Real.exp (1 / r t) = 5 / (4 * r t) := by
    field_simp [hrt_ne] at h1 ⊢; linarith
  have he2 : k t ^ 2 * Real.exp (4 / r t) = 5 / (4 * r t) := by
    have h2' : -2 / (4 * (r t) ^ 2) + (k t ^ 2 * 2 / r t) * Real.exp (4 / r t) =
        2 / (r t) ^ 2 := by
      simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num, zero_mul, add_zero] using h2
    field_simp [hrt_ne] at h2' ⊢; linarith
  have hk2_ne : k t ^ 2 ≠ 0 := by
    intro hk0; rw [hk0, zero_mul] at he1
    have hpos : (0 : ℝ) < 5 / (4 * r t) := by positivity
    linarith
  have hexp_eq : Real.exp (1 / r t) = Real.exp (4 / r t) :=
    mul_left_cancel₀ hk2_ne (he1.trans he2.symm)
  have hfrac_eq : 1 / r t = 4 / r t := Real.exp_injective hexp_eq
  have : (1 : ℝ) = 4 := by
    have h := congrArg (· * r t) hfrac_eq
    rwa [div_mul_cancel₀ _ hrt_ne, div_mul_cancel₀ _ hrt_ne] at h
  norm_num at this

private lemma posDef_two_by_two {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
  have hdot : star x ⬝ᵥ !![a, b; b, c] *ᵥ x =
      a * (x 0) ^ 2 + 2 * b * (x 0) * (x 1) + c * (x 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hdot]
  have hident : a * (a * (x 0) ^ 2 + 2 * b * (x 0) * (x 1) + c * (x 1) ^ 2) =
      (a * x 0 + b * x 1) ^ 2 + (a * c - b ^ 2) * (x 1) ^ 2 := by ring
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (by ext i; fin_cases i <;> [exact h.1; exact h.2])
  have hpos_prod : 0 < a * (a * (x 0) ^ 2 + 2 * b * (x 0) * (x 1) + c * (x 1) ^ 2) := by
    rw [hident]
    rcases eq_or_ne (x 1) 0 with hx1 | hx1
    · have hx0 : x 0 ≠ 0 := hne.resolve_right (not_not.mpr hx1)
      rw [hx1]; simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx0)
    · have hterm2 : 0 < (a * c - b ^ 2) * (x 1) ^ 2 := mul_pos hdet (sq_pos_of_ne_zero hx1)
      linarith [sq_nonneg (a * x 0 + b * x 1)]
  exact pos_of_mul_pos_right hpos_prod ha.le

/-- **Intended-domain non-commuting 2D inhabitation witness (`d = 2`)**:
instantiates `qsbGaussianDensity_solves_qsbp` in dimension $d = 2$ with distinct endpoint means
$\mu_0 = 0 \neq e_0 = \mu_1$, non-commuting anisotropic positive-definite covariances
$\Sigma_0 = \mathrm{diag}(1, 4)$ and $\Sigma_1 = \begin{pmatrix} 3 & 1 \\ 1 & 2 \end{pmatrix}$
($\Sigma_0 \Sigma_1 \neq \Sigma_1 \Sigma_0$), and quantum diffusivity $\beta = 1 > 0$, verifying
that all hypotheses hold simultaneously (with strictly positive-definite squeezing matrix
$\Sigma_0^{1/2}\Sigma_1\Sigma_0^{1/2} - \beta^2 I = \begin{pmatrix} 2 & 2 \\ 2 & 7 \end{pmatrix}$)
and that the closed-form Gaussian solution satisfies the boundary conditions and the literal-`deriv`
continuity, Quantum Hamilton–Jacobi, and time-dependent Schrödinger PDEs for all $t \in [0, 1]$ and
$x \in \mathbb{R}^2$. -/
theorem qsb_intended_domain_nonvacuity_d2 :
    let μ₀ : EuclideanSpace ℝ (Fin 2) := 0
    let μ₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let Sig₀ : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, 4]
    let Sig₁ : Matrix (Fin 2) (Fin 2) ℝ := !![(3 : ℝ), 1; 1, 2]
    let β : ℝ := 1
    μ₀ ≠ μ₁ ∧ β ≠ 0 ∧ Sig₀ * Sig₁ ≠ Sig₁ * Sig₀ ∧
      Sig₀.PosDef ∧ Sig₁.PosDef ∧ (squeezingArg Sig₀ Sig₁ β).PosDef ∧
      qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β 0 =
        TauCeti.Probability.multivariateGaussianPDFReal μ₀ Sig₀ ∧
      qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β 1 =
        TauCeti.Probability.multivariateGaussianPDFReal μ₁ Sig₁ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (qsbExactCovariance Sig₀ Sig₁ β t).PosDef ∧
        ∀ x : EuclideanSpace ℝ (Fin 2),
          deriv (fun s ↦ qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β s x) t +
            eucDiv (fun y ↦ qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t y •
              eucGrad (qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t) y) x = 0 ∧
          SatisfiesQuantumHJ β (qsbGaussianDensity μ₀ μ₁ Sig₀ Sig₁ β t)
            (fun y ↦ deriv (fun s ↦ qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β s y) t)
            (qsbGaussianPhase μ₀ μ₁ Sig₀ Sig₁ β t) x ∧
          Complex.I * deriv (fun s ↦ qsbMadelungWavefunction μ₀ μ₁ Sig₀ Sig₁ β s x) t =
            -(β : ℂ) * complexEucLaplacian (qsbMadelungWavefunction μ₀ μ₁ Sig₀ Sig₁ β t) x := by
  intro μ₀ μ₁ Sig₀ Sig₁ β
  have hμ_ne : μ₀ ≠ μ₁ := fun h ↦ by
    have h0 : μ₀ 0 = μ₁ 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [μ₀, μ₁] at h0
  have hβ : β ≠ 0 := one_ne_zero
  have hnc : Sig₀ * Sig₁ ≠ Sig₁ * Sig₀ := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [Sig₀, Sig₁, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hSig₀ : Sig₀.PosDef := posDef_two_by_two (by norm_num) (by norm_num)
  have hSig₁ : Sig₁.PosDef := posDef_two_by_two (by norm_num) (by norm_num)
  have hsqrt₀ : CFC.sqrt Sig₀ = !![(1 : ℝ), 0; 0, 2] := by
    have hS : (!![(1 : ℝ), 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
      posDef_two_by_two (by norm_num) (by norm_num)
    refine (CFC.sqrt_eq_iff Sig₀ !![(1 : ℝ), 0; 0, 2]
      hSig₀.posSemidef.nonneg hS.posSemidef.nonneg).2 ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Sig₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hsq_eq : squeezingArg Sig₀ Sig₁ β = !![(2 : ℝ), 2; 2, 7] := by
    rw [squeezingArg_def, tildeSigma01_def, hsqrt₀]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Sig₁, β] <;> norm_num
  have hsq_pd : (squeezingArg Sig₀ Sig₁ β).PosDef := by
    rw [hsq_eq]; exact posDef_two_by_two (by norm_num) (by norm_num)
  obtain ⟨⟨hbc0, hbc1, _, _⟩, hint⟩ :=
    qsbGaussianDensity_solves_qsbp μ₀ μ₁ hSig₀ hSig₁ hsq_pd.posSemidef
  refine ⟨hμ_ne, hβ, hnc, hSig₀, hSig₁, hsq_pd, hbc0, hbc1, fun t ht ↦ ?_⟩
  obtain ⟨hPos, hx⟩ := hint t ht
  refine ⟨hPos, fun x ↦ ?_⟩
  obtain ⟨_, _, _, _, hcont, _, hHJ, _, hSchrod⟩ := hx x
  exact ⟨hcont, hHJ, hSchrod hβ⟩

end Papers.arxiv_2509_25980
