module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Welker, Lorenz Kuger, Tim Roith,
   Berthy Feng, Martin Burger, Timo Gerkmann, Henry Chapman, "Position-Blind Ptychography:
   Viability of image reconstruction via data-driven variational inference", arXiv:2509.25269
   (v1), https://arxiv.org/abs/2509.25269v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.Adam
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2509_25269.PriorsAndMetrics
public import Papers.arxiv_2509_25269.VariationalBayes

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Position-Blind Ptychography: Probability-Flow ODE, VP-SDE ELBO, RED-Diff, EM, and Algorithms

Formalization (under standard Lean axioms) of the score-based diffusion prior, ELBO surrogate,
importance sampling, RED-Diff detached gradient, EM/MAP reductions, cosine schedule, and
blind alternating Adam / RED-Diff updates of `arXiv:2509.25269v1` (`sections/3recmethods.tex`,
`sections/4experiments.tex`, `sections/95appendix.tex`):

1. **VP-SDE noise schedule & Erratum #7**: repaired `vpSigma β t = √(1 - exp(-∫_0^t β))` and
   `vpAlpha β t = exp(-(1/2) ∫_0^t β)`, together with the literal source expression `vpSigmaLit`
   and compiling witness `vpSigma_missing_sqrt_erratum_witness` refuting the missing square root in
   `sections/3recmethods.tex` L76.
2. **Multivariate probability-flow ODE**: finite-dimensional inner-product-space divergence
   `spatialDiv`, product rule `spatialDiv_smul`, probability-flow velocity `probFlowVelocity`,
   continuity-equation change of variables (`probFlowODE_instantaneous_change_of_variables`,
   `probFlowODE_log_density_change_of_variables`), and a contracting 2D Gaussian witness on
   `EuclideanSpace ℝ (Fin 2)`.
3. **SDE ELBO surrogate, time importance sampling, and OU bound**: `perturbationKernel`,
   `elboSurrogate`, `importanceProposalMeasure`, `importance_sample_elbo_unbiased`, and the exact
   1D Ornstein–Uhlenbeck gap identity, pointwise bound, sharpness at the true score, and expected
   ELBO inequality.
4. **RED-Diff detached gradient & Gaussian sanity**: `redDiffInvSnrWeight`, `defaultLambdaRD`,
   `redDiffObj`, `redDiffGrad`, zero-mean Gaussian residual identity, Gaussian reparametrization
   differentiation without score backpropagation (`redDiff_reparam_hasDerivAt`,
   `redDiff_time_weighted_ibp_hasDerivAt`), and closed-form standard Gaussian sanity theorem.
5. **EM, MAP, cosine schedule, and blind Adam / RED-Diff algorithms**: `emJointObj`, `emStep`,
   `emStep_descent`, `emStep_iff_dirac_meanField`, `emImageObj_eq_klDiv_tilted`, guarded
   `cosineSchedule` / `viCosineSchedule`, `viImageAdamParams`, `varBayesOuterStep` using inner
   rollouts and `viCosineSchedule`, and `blindRedDiffStep` / `blindRedDiffImageInnerStep` descent
   and fixed-point characterization.
-/

@[expose] public section

namespace Papers.arxiv_2509_25269

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal Topology BigOperators Matrix ComplexOrder RealInnerProductSpace

private lemma integral_comp_mp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} (hmp : MeasurePreserving f μ ν)
    {g : B → ℝ} (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν :=
  (hmp.map_eq ▸ integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg)).symm

private lemma exp_neg_half_sq (t : ℝ) : Real.exp (-t / 2) ^ 2 = Real.exp (-t) := by
  rw [sq, ← Real.exp_add]; congr 1; ring

private lemma log_gaussianPDFReal_eq (m : ℝ) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    Real.log (gaussianPDFReal m (NNReal.mk v hv.le) x) =
      -(1 / 2) * Real.log (2 * Real.pi * v) - (x - m) ^ 2 / (2 * v) := by
  rw [gaussianPDFReal, NNReal.coe_mk, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt (mul_pos Real.two_pi_pos hv).le, Real.log_exp]
  field_simp [hv.ne']; ring

/-! ### 1. VP-SDE Schedule, Erratum #7, and Multivariate Probability-Flow ODE -/

section ProbabilityFlowAndVPSDE

/-- Default minimum noise schedule value $\beta_{\min} = 0.01$ for the VP-SDE. -/
noncomputable def defaultBetaMin : ℝ := 1 / 100

/-- Default maximum noise schedule value $\beta_{\max} = 20$ for the VP-SDE. -/
def defaultBetaMax : ℝ := 20

/-- Linear VP-SDE noise schedule $\beta(t) = \beta_{\min} + t(\beta_{\max} - \beta_{\min})$. -/
def linearBetaSchedule (βmin βmax t : ℝ) : ℝ := βmin + t * (βmax - βmin)

theorem linearBetaSchedule_nonneg {βmin βmax t : ℝ} (h0 : 0 ≤ βmin) (hle : βmin ≤ βmax)
    (ht : 0 ≤ t) : 0 ≤ linearBetaSchedule βmin βmax t := by
  rw [linearBetaSchedule]; nlinarith

/-- Repaired VP-SDE noise standard deviation $\sigma(t) = \sqrt{1 - \exp(-\int_0^t \beta(s)\,ds)}$
(`sections/3recmethods.tex`, L76; restoring the missing square root). -/
noncomputable def vpSigma (β : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (1 - Real.exp (-∫ s in (0 : ℝ)..t, β s))

/-- Repaired VP-SDE signal scale $\alpha(t) = \sqrt{1 - \sigma(t)^2}$. -/
noncomputable def vpAlpha (β : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (1 - vpSigma β t ^ 2)

theorem vpSigma_sq_eq {β : ℝ → ℝ} {t : ℝ} (hβ : 0 ≤ ∫ s in (0 : ℝ)..t, β s) :
    vpSigma β t ^ 2 = 1 - Real.exp (-∫ s in (0 : ℝ)..t, β s) :=
  Real.sq_sqrt (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))

theorem vpAlpha_sq_add_vpSigma_sq {β : ℝ → ℝ} {t : ℝ} (hβ : 0 ≤ ∫ s in (0 : ℝ)..t, β s) :
    vpAlpha β t ^ 2 + vpSigma β t ^ 2 = 1 := by
  have h1 : 0 ≤ 1 - vpSigma β t ^ 2 := by
    rw [vpSigma_sq_eq hβ]; linarith [Real.exp_pos (-∫ s in (0 : ℝ)..t, β s)]
  rw [vpAlpha, Real.sq_sqrt h1, sub_add_cancel]

theorem vpAlpha_eq_exp {β : ℝ → ℝ} {t : ℝ} (hβ : 0 ≤ ∫ s in (0 : ℝ)..t, β s) :
    vpAlpha β t = Real.exp (-(1 / 2) * ∫ s in (0 : ℝ)..t, β s) := by
  rw [vpAlpha, vpSigma_sq_eq hβ, sub_sub_cancel]
  have hsq : Real.exp (-∫ s in (0 : ℝ)..t, β s) =
      (Real.exp (-(1 / 2) * ∫ s in (0 : ℝ)..t, β s)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]

/-- Literal VP-SDE $\sigma_{\mathrm{lit}}(t) = 1 - \exp(-\int_0^t \beta(s)\,ds)$ from
`sections/3recmethods.tex` (L76) omitting the outer square root. -/
noncomputable def vpSigmaLit (β : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - Real.exp (-∫ s in (0 : ℝ)..t, β s)

/-- Literal VP-SDE $\alpha_{\mathrm{lit}}(t) = \sqrt{1 - \sigma_{\mathrm{lit}}(t)^2}$ induced by
`vpSigmaLit`. -/
noncomputable def vpAlphaLit (β : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (1 - vpSigmaLit β t ^ 2)

/-- **Disproof of `sections/3recmethods.tex` L76 (missing `\sqrt{\cdot}` in VP-SDE `\sigma(t)`)**:
for constant $\beta \equiv 1$ at $t = 1$, the repaired schedule recovers the true OU kernel
$(\alpha(1), \sigma(1)^2) = (e^{-1/2}, 1 - e^{-1})$, whereas `vpSigmaLit` gives
$\sigma_{\mathrm{lit}}(1)^2 = (1 - e^{-1})^2 \ne 1 - e^{-1}$ and
$\alpha_{\mathrm{lit}}(1) \ne e^{-1/2}$. -/
theorem vpSigma_missing_sqrt_erratum_witness :
    let β : ℝ → ℝ := fun _ ↦ 1
    vpSigma β 1 ^ 2 = 1 - Real.exp (-1) ∧
      vpAlpha β 1 = Real.exp (-1 / 2) ∧
      vpSigmaLit β 1 ^ 2 ≠ 1 - Real.exp (-1) ∧
      vpAlphaLit β 1 ≠ Real.exp (-1 / 2) := by
  intro β
  have hint : ∫ s in (0 : ℝ)..1, β s = 1 := by simp [β]
  have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have h1e_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr he
  have hsig_sq : vpSigma β 1 ^ 2 = 1 - Real.exp (-1) := by
    rw [vpSigma_sq_eq (by rw [hint]; exact zero_le_one), hint]
  have halp : vpAlpha β 1 = Real.exp (-1 / 2) := by
    rw [vpAlpha_eq_exp (by rw [hint]; exact zero_le_one), hint]; congr 1; ring
  have hlit_ne : vpSigmaLit β 1 ^ 2 ≠ 1 - Real.exp (-1) := by
    rw [vpSigmaLit, hint]
    intro h
    have hfac : (1 - Real.exp (-1)) * Real.exp (-1) = 0 := by nlinarith
    exact (mul_pos h1e_pos hpos).ne' hfac
  have halp_lit_ne : vpAlphaLit β 1 ≠ Real.exp (-1 / 2) := by
    intro h
    have hsq := congrArg (fun z : ℝ ↦ z ^ 2) h
    have hnn : 0 ≤ 1 - vpSigmaLit β 1 ^ 2 := by
      rw [vpSigmaLit, hint]; nlinarith
    rw [vpAlphaLit, Real.sq_sqrt hnn, exp_neg_half_sq] at hsq
    exact hlit_ne (by linarith)
  exact ⟨hsig_sq, halp, hlit_ne, halp_lit_ne⟩

/-- Spatial divergence $\nabla \cdot v(x) = \mathrm{tr}(Dv(x))$ via `LinearMap.trace` (coinciding
with the classical divergence on finite-dimensional real normed spaces). -/
noncomputable def spatialDiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ v x).toLinearMap

theorem spatialDiv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (x : E) :
    spatialDiv v x = LinearMap.trace ℝ E (fderiv ℝ v x).toLinearMap :=
  rfl

/-- Product rule for spatial divergence on a finite-dimensional real inner product space:
$\nabla \cdot (p \cdot v)(x) = \langle \nabla p(x), v(x) \rangle + p(x) (\nabla \cdot v)(x)$. -/
theorem spatialDiv_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : E → ℝ} {v : E → E} {x : E} {gp : E}
    (hp : HasFDerivAt p (innerSL ℝ gp) x) (hv : DifferentiableAt ℝ v x) :
    spatialDiv (fun y ↦ p y • v y) x = ⟪gp, v x⟫ + p x * spatialDiv v x := by
  have hprod : HasFDerivAt (fun y ↦ p y • v y)
      ((innerSL ℝ gp).smulRight (v x) + p x • fderiv ℝ v x) x := by
    have h := hp.smul hv.hasFDerivAt
    exact h.congr_fderiv (add_comm _ _)
  rw [spatialDiv_def, spatialDiv_def, hprod.fderiv]
  change LinearMap.trace ℝ E
      (((innerSL ℝ gp).toLinearMap).smulRight (v x) + p x • (fderiv ℝ v x).toLinearMap) =
    ⟪gp, v x⟫ + p x * LinearMap.trace ℝ E (fderiv ℝ v x).toLinearMap
  rw [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul]
  rfl

/-- Probability-flow ODE velocity field (`eq:probability-flow-ode`, `3recmethods.tex` L81):
$v(x, t) = f(x, t) - \frac{1}{2} g(t)^2 s(x, t)$. -/
noncomputable def probFlowVelocity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f score : E → ℝ → E) (g : ℝ → ℝ) (x : E) (t : ℝ) : E :=
  f x t - ((1 / 2) * g t ^ 2) • score x t

theorem probFlowVelocity_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f score : E → ℝ → E) (g : ℝ → ℝ) (x : E) (t : ℝ) :
    probFlowVelocity f score g x t = f x t - ((1 / 2) * g t ^ 2) • score x t :=
  rfl

theorem spatialDiv_probFlowVelocity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f score : E → ℝ → E} {g : ℝ → ℝ} {x : E} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f y t) x)
    (hs : DifferentiableAt ℝ (fun y ↦ score y t) x) :
    spatialDiv (fun y ↦ probFlowVelocity f score g y t) x =
      spatialDiv (fun y ↦ f y t) x - ((1 / 2) * g t ^ 2) * spatialDiv (fun y ↦ score y t) x := by
  have hd : HasFDerivAt (fun y ↦ probFlowVelocity f score g y t)
      (fderiv ℝ (fun y ↦ f y t) x - ((1 / 2) * g t ^ 2) • fderiv ℝ (fun y ↦ score y t) x) x := by
    exact hf.hasFDerivAt.sub (hs.hasFDerivAt.const_smul ((1 / 2) * g t ^ 2))
  rw [spatialDiv_def, spatialDiv_def, spatialDiv_def, hd.fderiv]
  change LinearMap.trace ℝ E ((fderiv ℝ (fun y ↦ f y t) x).toLinearMap -
      ((1 / 2) * g t ^ 2) • (fderiv ℝ (fun y ↦ score y t) x).toLinearMap) = _
  rw [map_sub, map_smul, smul_eq_mul]

/-- **Multivariate Instantaneous Change of Variables (`sections/3recmethods.tex`, L85–88)**:
along a trajectory $x : \mathbb{R} \to E$ solving the ODE $\dot{x}(t) = v(x(t), t)$ for a density
$p : E \times \mathbb{R} \to \mathbb{R}_{>0}$ satisfying the continuity equation
$\partial_t p(x(t), t) + \nabla \cdot (p(\cdot, t) v(\cdot, t))(x(t)) = 0$, the total derivative
along the flow satisfies $\frac{d}{dt} p(x(t), t) = -p(x(t), t) (\nabla \cdot v(\cdot, t))(x(t))$
and $\frac{d}{dt} \log p(x(t), t) = -(\nabla \cdot v(\cdot, t))(x(t))$. -/
theorem probFlowODE_instantaneous_change_of_variables {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : E → ℝ → ℝ} {v : E → ℝ → E} {x : ℝ → E} {t : ℝ} {gp : E} {pt : ℝ}
    (hp_pos : 0 < p (x t) t)
    (hp_joint : HasFDerivAt (Function.uncurry p)
      ((innerSL ℝ gp).comp (ContinuousLinearMap.fst ℝ E ℝ) +
        pt • (ContinuousLinearMap.snd ℝ E ℝ)) (x t, t))
    (hv_diff : DifferentiableAt ℝ (fun y ↦ v y t) (x t))
    (hode : HasDerivAt x (v (x t) t) t)
    (hcont : pt + spatialDiv (fun y ↦ p y t • v y t) (x t) = 0) :
    HasDerivAt (fun s ↦ p (x s) s)
        (-p (x t) t * spatialDiv (fun y ↦ v y t) (x t)) t ∧
      HasDerivAt (fun s ↦ Real.log (p (x s) s))
        (-spatialDiv (fun y ↦ v y t) (x t)) t := by
  have hp_space : HasFDerivAt (fun y ↦ p y t) (innerSL ℝ gp) (x t) := by
    have hcomp := hp_joint.comp (x t) ((ContinuousLinearMap.id ℝ E).hasFDerivAt.prodMk
      (hasFDerivAt_const t (x t)))
    refine hcomp.congr_fderiv ?_
    ext w; simp [innerSL_apply_apply]
  have hdiv_prod := spatialDiv_smul hp_space hv_diff
  have hcurve : HasDerivAt (fun s ↦ (x s, s)) (v (x t) t, (1 : ℝ)) t :=
    hode.prodMk (hasDerivAt_id t)
  have htotal : HasDerivAt (fun s ↦ p (x s) s) (⟪gp, v (x t) t⟫ + pt) t := by
    have hc := HasFDerivAt.comp (g := Function.uncurry p) (f := fun s ↦ (x s, s)) t
      hp_joint hcurve.hasFDerivAt
    simpa [Function.comp_def, Function.uncurry, innerSL_apply_apply, smul_eq_mul] using
      hc.hasDerivAt
  have hval : ⟪gp, v (x t) t⟫ + pt = -p (x t) t * spatialDiv (fun y ↦ v y t) (x t) := by
    linarith
  have hdp : HasDerivAt (fun s ↦ p (x s) s) (-p (x t) t * spatialDiv (fun y ↦ v y t) (x t)) t :=
    htotal.congr_deriv hval
  have hdlog : HasDerivAt (fun s ↦ Real.log (p (x s) s)) (-spatialDiv (fun y ↦ v y t) (x t)) t := by
    refine (hdp.log hp_pos.ne').congr_deriv ?_
    field_simp [hp_pos.ne']
  exact ⟨hdp, hdlog⟩

/-- **Multivariate Probability-Flow Log-Density Integral Formula (`sections/3recmethods.tex`,
L93–95)**: integrating the instantaneous change of variables on $[0, T]$ yields
$\log p_0(x(0)) = \log p_T(x(T)) + \int_0^T (\nabla \cdot v(\cdot, t))(x(t))\,dt$. -/
theorem probFlowODE_log_density_change_of_variables {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : E → ℝ → ℝ} {v : E → ℝ → E} {x : ℝ → E} {T : ℝ}
    (hp_pos : ∀ t ∈ uIcc 0 T, 0 < p (x t) t)
    (hp_joint : ∀ t ∈ uIcc 0 T, ∃ (gp : E) (pt : ℝ),
      HasFDerivAt (Function.uncurry p)
        ((innerSL ℝ gp).comp (ContinuousLinearMap.fst ℝ E ℝ) +
          pt • (ContinuousLinearMap.snd ℝ E ℝ)) (x t, t) ∧
      pt + spatialDiv (fun y ↦ p y t • v y t) (x t) = 0)
    (hv_diff : ∀ t ∈ uIcc 0 T, DifferentiableAt ℝ (fun y ↦ v y t) (x t))
    (hode : ∀ t ∈ uIcc 0 T, HasDerivAt x (v (x t) t) t)
    (hi : IntervalIntegrable (fun t ↦ spatialDiv (fun y ↦ v y t) (x t)) volume 0 T) :
    Real.log (p (x 0) 0) =
      Real.log (p (x T) T) + ∫ t in (0 : ℝ)..T, spatialDiv (fun y ↦ v y t) (x t) := by
  have hderiv : ∀ t ∈ uIcc 0 T,
      HasDerivAt (fun s ↦ -Real.log (p (x s) s)) (spatialDiv (fun y ↦ v y t) (x t)) t := by
    intro t ht
    obtain ⟨gp, pt, hpd, hcont⟩ := hp_joint t ht
    have hlog := (probFlowODE_instantaneous_change_of_variables (hp_pos t ht) hpd
      (hv_diff t ht) (hode t ht) hcont).2
    simpa [neg_neg] using hlog.fun_neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi
  linarith

/-- Contracting 2D Gaussian witness on `EuclideanSpace ℝ (Fin 2)` verifying joint satisfiability
of the multivariate probability-flow ODE and continuity equation: for $x(t) = e^{-t} x_0$,
$v(y, t) = -y$ ($\nabla \cdot v = -2$), and $p(y, t) = e^{2t} \exp(-e^{2t} \|y\|^2)$,
`probFlowODE_log_density_change_of_variables` gives $\log p(x(0), 0) = \log p(x(T), T) - 2T$. -/
theorem probFlowODE_gaussian2D_witness (x₀ : EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    let p : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun y t ↦ Real.exp (2 * t) * Real.exp (-(Real.exp (2 * t) * ‖y‖ ^ 2))
    let v : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun y _ ↦ -y
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-t) • x₀
    (∀ t, spatialDiv (fun y ↦ v y t) (x t) = -2) ∧
      Real.log (p (x 0) 0) =
        Real.log (p (x T) T) + ∫ t in (0 : ℝ)..T, spatialDiv (fun y ↦ v y t) (x t) := by
  intro p v x
  have hdiv (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : spatialDiv (fun z ↦ v z t) y = -2 := by
    have hv_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z)
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y :=
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.neg
    rw [spatialDiv_def, show (fun z ↦ v z t) = fun z ↦ -z from rfl, hv_fd.fderiv]
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (-LinearMap.id) = -2
    rw [map_neg, LinearMap.trace_id, finrank_euclideanSpace_fin]; norm_num
  have hpos : ∀ t ∈ uIcc 0 T, 0 < p (x t) t := fun t _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hv_diff : ∀ t ∈ uIcc 0 T, DifferentiableAt ℝ (fun y ↦ v y t) (x t) := fun t _ ↦
    differentiableAt_id.neg
  have hode : ∀ t ∈ uIcc 0 T, HasDerivAt x (v (x t) t) t := fun t _ ↦ by
    simpa [x, v, neg_smul] using ((hasDerivAt_id t).neg.exp).smul_const x₀
  have hp_joint : ∀ t ∈ uIcc 0 T, ∃ (gp : EuclideanSpace ℝ (Fin 2)) (pt : ℝ),
      HasFDerivAt (Function.uncurry p)
        ((innerSL ℝ gp).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) +
          pt • (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) (x t, t) ∧
      pt + spatialDiv (fun y ↦ p y t • v y t) (x t) = 0 := fun t _ ↦ by
    let y := x t; let e2 := Real.exp (2 * t)
    let gp : EuclideanSpace ℝ (Fin 2) := (-2 * e2 * p y t) • y
    let pt : ℝ := 2 * p y t * (1 - e2 * ‖y‖ ^ 2)
    refine ⟨gp, pt, ?_, ?_⟩
    · let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
      let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
      have hfst : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q.1) fstL (y, t) :=
        fstL.hasFDerivAt
      have hsnd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q.2) sndL (y, t) :=
        sndL.hasFDerivAt
      have he2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Real.exp (2 * q.2))
          ((2 * e2) • sndL) (y, t) := by
        have hd := (hsnd.const_mul (2 : ℝ)).exp
        refine hd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
        simp [e2, smul_eq_mul]; ring
      have hnsq : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖q.1‖ ^ 2)
          ((2 : ℝ) • ((innerSL ℝ y).comp fstL)) (y, t) := by
        have hd := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.comp (y, t) hfst
        refine hd.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
        simp [innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
      have harg : HasFDerivAt
          (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ -(Real.exp (2 * q.2) * ‖q.1‖ ^ 2))
          (-(e2 • ((2 : ℝ) • ((innerSL ℝ y).comp fstL)) + (‖y‖ ^ 2) • ((2 * e2) • sndL)))
          (y, t) := (he2.mul hnsq).neg
      refine (he2.mul harg.exp).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, smul_eq_mul, real_inner_smul_left, gp, pt, p, e2, fstL, sndL]; ring
    · have hp_space : HasFDerivAt (fun z ↦ p z t) (innerSL ℝ gp) y := by
        have hnsq := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
        have harg : HasFDerivAt (fun z ↦ -(e2 * ‖z‖ ^ 2)) ((-(2 * e2)) • innerSL ℝ y) y :=
          ((hnsq.const_mul e2).neg).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
            simp [innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]; ring)
        refine (harg.exp.const_mul e2).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
        simp [gp, p, e2, innerSL_apply_apply]; ring
      have hdiv_s := spatialDiv_smul (v := fun z ↦ v z t) hp_space
        (differentiableAt_id.neg : DifferentiableAt ℝ (fun z ↦ v z t) y)
      rw [hdiv_s, hdiv y t]
      simp only [gp, pt, v, inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq, e2]
      ring
  exact ⟨fun t ↦ hdiv (x t) t, probFlowODE_log_density_change_of_variables hpos hp_joint hv_diff
    hode (by simp_rw [hdiv]; exact intervalIntegrable_const)⟩

end ProbabilityFlowAndVPSDE

/-! ### 2. SDE ELBO Surrogate, Time Importance Sampling, and 1D OU Bound -/

section ElboSurrogateAndImportanceSampling

/-- Standard Gaussian product measure $\mathcal{N}(0, I)$ on `ι → ℝ`. -/
noncomputable def stdNormalPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ ↦ (gaussianReal 0 1 : Measure ℝ)

/-- Probability measure instance for `stdNormalPi`. -/
instance instIsProbabilityMeasureStdNormalPi (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (stdNormalPi ι) := by rw [stdNormalPi]; infer_instance

/-- Affine Gaussian perturbation kernel $x_t = \alpha(t) x_0 + \beta(t) z$. -/
def perturbationKernel {ι : Type*} (α β : ℝ → ℝ) (t : ℝ) (x₀ z : ι → ℝ) : ι → ℝ :=
  fun k ↦ α t * x₀ k + β t * z k

/-- Pointwise score-matching ELBO integrand at noise draw `z` and time `t`. -/
noncomputable def elboIntegrandPoint {ι : Type*} [Fintype ι] (s : (ι → ℝ) → ℝ → (ι → ℝ))
    (divF : (ι → ℝ) → ℝ → ℝ) (α β g : ℝ → ℝ) (t : ℝ) (x₀ z : ι → ℝ) : ℝ :=
  let x := perturbationKernel α β t x₀ z
  (∑ k : ι, (s x t k + z k / β t) ^ 2) - (∑ k : ι, (z k / β t) ^ 2) - (2 / g t ^ 2) * divF x t

/-- Expected score-matching ELBO integrand $h(t, x_0)$ over $z \sim \mathcal{N}(0, I)$. -/
noncomputable def elboIntegrand {ι : Type*} [Fintype ι] (s : (ι → ℝ) → ℝ → (ι → ℝ))
    (divF : (ι → ℝ) → ℝ → ℝ) (α β g : ℝ → ℝ) (t : ℝ) (x₀ : ι → ℝ) : ℝ :=
  ∫ z, elboIntegrandPoint s divF α β g t x₀ z ∂(stdNormalPi ι)

/-- Continuous-time SDE ELBO surrogate $b_\theta^{\mathrm{SDE}}(x_0)$ on $[0, T]$. -/
noncomputable def elboSurrogate {ι : Type*} [Fintype ι] (T : ℝ) (logPi : (ι → ℝ) → ℝ)
    (s : (ι → ℝ) → ℝ → (ι → ℝ)) (divF : (ι → ℝ) → ℝ → ℝ) (α β g : ℝ → ℝ) (x₀ : ι → ℝ) : ℝ :=
  (∫ z, logPi (perturbationKernel α β T x₀ z) ∂(stdNormalPi ι)) -
    (1 / 2) * ∫ t in (0 : ℝ)..T, g t ^ 2 * elboIntegrand s divF α β g t x₀

/-- Normalizing constant $Z = \int_0^T g(t)^2 / \beta(t)^2\,\mathrm{d}t$ for time importance
sampling. -/
noncomputable def importanceNormConst (β g : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, g t ^ 2 / β t ^ 2

/-- Importance-sampling time proposal density $p(t) = g(t)^2 / (\beta(t)^2 Z)$ on $[0, T]$. -/
noncomputable def importanceProposalDensity (β g : ℝ → ℝ) (T t : ℝ) : ℝ :=
  if t ∈ Set.Icc 0 T then g t ^ 2 / (β t ^ 2 * importanceNormConst β g T) else 0

/-- Time importance-sampling proposal probability measure supported on $[0, T]$. -/
noncomputable def importanceProposalMeasure (β g : ℝ → ℝ) (T : ℝ) : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (importanceProposalDensity β g T t)

/-- Unbiased Monte Carlo estimator $\tilde{b}_\theta^{\mathrm{SDE}}(x_0)$ with $N_t, N_z$
draws. -/
noncomputable def empiricalElboSurrogate {ι : Type*} [Fintype ι] {N_t N_z : ℕ}
    (logPi : (ι → ℝ) → ℝ) (s : (ι → ℝ) → ℝ → (ι → ℝ)) (divF : (ι → ℝ) → ℝ → ℝ)
    (α β g : ℝ → ℝ) (T : ℝ) (x₀ : ι → ℝ) (t : Fin N_t → ℝ) (zT : Fin N_z → ι → ℝ)
    (z : Fin N_t → Fin N_z → ι → ℝ) : ℝ :=
  (1 / (N_z : ℝ)) * ∑ j : Fin N_z, logPi (perturbationKernel α β T x₀ (zT j)) -
    (1 / (2 * (N_t : ℝ) * (N_z : ℝ))) * ∑ i : Fin N_t, importanceNormConst β g T * β (t i) ^ 2 *
      ∑ j : Fin N_z, elboIntegrandPoint s divF α β g (t i) x₀ (z i j)

private lemma importanceProposalDensity_nonneg {β g : ℝ → ℝ} {T : ℝ}
    (hZ : 0 < importanceNormConst β g T) (t : ℝ) : 0 ≤ importanceProposalDensity β g T t := by
  have := hZ.le; dsimp only [importanceProposalDensity]; split_ifs <;> positivity

private lemma importanceProposalDensity_eq_indicator (β g : ℝ → ℝ) (T : ℝ) :
    importanceProposalDensity β g T = Set.indicator (Set.Icc 0 T)
      fun t ↦ g t ^ 2 / (β t ^ 2 * importanceNormConst β g T) :=
  funext fun t ↦ by by_cases ht : t ∈ Set.Icc 0 T <;> simp [importanceProposalDensity, ht]

theorem importanceProposalDensity_integral_eq_one {β g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hZ : 0 < importanceNormConst β g T) : ∫ t, importanceProposalDensity β g T t = 1 := by
  rw [importanceProposalDensity_eq_indicator, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  simp_rw [← div_div, intervalIntegral.integral_div]; exact div_self hZ.ne'

theorem isProbabilityMeasure_importanceProposal {β g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hZ : 0 < importanceNormConst β g T)
    (hi : IntervalIntegrable (fun t ↦ g t ^ 2 / β t ^ 2) volume 0 T) :
    IsProbabilityMeasure (importanceProposalMeasure β g T) := by
  have hi_ind : Integrable (importanceProposalDensity β g T) volume := by
    have hdiv := hi.div_const (importanceNormConst β g T); simp_rw [div_div] at hdiv
    rw [importanceProposalDensity_eq_indicator]; exact IntegrableOn.integrable_indicator
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hdiv) measurableSet_Icc
  exact ⟨by rw [importanceProposalMeasure, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi_ind (ae_of_all _ (importanceProposalDensity_nonneg
      hZ)), importanceProposalDensity_integral_eq_one hT hZ, ENNReal.ofReal_one]⟩

theorem integral_importanceProposalDensity_mul_eq {β g F : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hZ : 0 < importanceNormConst β g T) (hβ : ∀ t ∈ Set.Icc 0 T, β t ≠ 0) :
    ∫ t, importanceProposalDensity β g T t * (importanceNormConst β g T * β t ^ 2 * F t) =
      ∫ t in (0 : ℝ)..T, g t ^ 2 * F t := by
  rw [show (fun t ↦ importanceProposalDensity β g T t * (importanceNormConst β g T * β t ^ 2 *
      F t)) = Set.indicator (Set.Icc 0 T) (fun t ↦ g t ^ 2 * F t) from funext fun t ↦ by
    by_cases ht : t ∈ Set.Icc 0 T
    · simp only [importanceProposalDensity, ht, ↓reduceIte, Set.indicator_of_mem]
      field_simp [hβ t ht, hZ.ne']
    · simp [importanceProposalDensity, ht], integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]

/-- **Unbiasedness of empirical importance-sampled ELBO (`eq:bsde-empirical`)** (`N_t, N_z ≥ 1`). -/
theorem importance_sample_elbo_unbiased {ι : Type*} [Fintype ι] {N_t N_z : ℕ}
    (hNt : 0 < N_t) (hNz : 0 < N_z) (T : ℝ) (hT : 0 ≤ T) (logPi : (ι → ℝ) → ℝ)
    (s : (ι → ℝ) → ℝ → (ι → ℝ)) (divF : (ι → ℝ) → ℝ → ℝ) (α β g : ℝ → ℝ) (x₀ : ι → ℝ)
    (hm_β : Measurable β) (hm_g : Measurable g) (hZ : 0 < importanceNormConst β g T)
    (hi_prop : IntervalIntegrable (fun t ↦ g t ^ 2 / β t ^ 2) volume 0 T)
    (hβ : ∀ t ∈ Set.Icc 0 T, β t ≠ 0)
    (hi_logPi : Integrable (fun z ↦ logPi (perturbationKernel α β T x₀ z)) (stdNormalPi ι))
    (hi_joint : Integrable (fun p : ℝ × (ι → ℝ) ↦ importanceNormConst β g T * β p.1 ^ 2 *
      elboIntegrandPoint s divF α β g p.1 x₀ p.2)
      ((importanceProposalMeasure β g T).prod (stdNormalPi ι))) :
    let μt : Measure (Fin N_t → ℝ) := Measure.pi fun _ ↦ importanceProposalMeasure β g T
    let μzT : Measure (Fin N_z → ι → ℝ) := Measure.pi fun _ ↦ stdNormalPi ι
    let μz : Measure (Fin N_t → Fin N_z → ι → ℝ) :=
      Measure.pi fun _ ↦ Measure.pi fun _ ↦ stdNormalPi ι
    ∫ ω : (Fin N_t → ℝ) × (Fin N_z → ι → ℝ) × (Fin N_t → Fin N_z → ι → ℝ),
        empiricalElboSurrogate logPi s divF α β g T x₀ ω.1 ω.2.1 ω.2.2 ∂(μt.prod (μzT.prod μz)) =
      elboSurrogate T logPi s divF α β g x₀ := by
  intro μt μzT μz; have _ := isProbabilityMeasure_importanceProposal hT hZ hi_prop
  let μAll := μt.prod (μzT.prod μz)
  let Ω := (Fin N_t → ℝ) × (Fin N_z → ι → ℝ) × (Fin N_t → Fin N_z → ι → ℝ)
  have hmp_zT (j : Fin N_z) : MeasurePreserving (fun ω : Ω ↦ ω.2.1 j) μAll (stdNormalPi ι) :=
    (measurePreserving_eval _ j).comp (measurePreserving_fst.comp measurePreserving_snd)
  have hmp_ij (i : Fin N_t) (j : Fin N_z) : MeasurePreserving (fun ω : Ω ↦ (ω.1 i, ω.2.2 i j))
      μAll ((importanceProposalMeasure β g T).prod (stdNormalPi ι)) :=
    ((measurePreserving_eval _ i).prod ((measurePreserving_eval _ j).comp
      (measurePreserving_eval (fun _ : Fin N_t ↦ μzT) i))).comp
      ((MeasurePreserving.id μt).prod measurePreserving_snd)
  have hi1 (j) : Integrable (fun ω ↦ logPi (perturbationKernel α β T x₀ (ω.2.1 j))) μAll :=
    (hmp_zT j).integrable_comp hi_logPi.aestronglyMeasurable |>.2 hi_logPi
  have hi2 (i j) : Integrable (fun ω ↦ importanceNormConst β g T * β (ω.1 i) ^ 2 *
      elboIntegrandPoint s divF α β g (ω.1 i) x₀ (ω.2.2 i j)) μAll :=
    (hmp_ij i j).integrable_comp hi_joint.aestronglyMeasurable |>.2 hi_joint
  have hint1 (j) : ∫ ω, logPi (perturbationKernel α β T x₀ (ω.2.1 j)) ∂μAll =
      ∫ z, logPi (perturbationKernel α β T x₀ z) ∂(stdNormalPi ι) :=
    integral_comp_mp (hmp_zT j) hi_logPi.aestronglyMeasurable
  have hint2 (i j) : ∫ ω, importanceNormConst β g T * β (ω.1 i) ^ 2 *
      elboIntegrandPoint s divF α β g (ω.1 i) x₀ (ω.2.2 i j) ∂μAll =
      ∫ t in (0 : ℝ)..T, g t ^ 2 * elboIntegrand s divF α β g t x₀ := by
    rw [integral_comp_mp (hmp_ij i j) hi_joint.aestronglyMeasurable, integral_prod _ hi_joint]
    simp_rw [integral_const_mul]
    have hm_dens : Measurable fun t ↦ ENNReal.ofReal (importanceProposalDensity β g T t) :=
      (Measurable.ite measurableSet_Icc ((hm_g.pow_const 2).div ((hm_β.pow_const 2).mul
        measurable_const)) measurable_const).ennreal_ofReal
    rw [importanceProposalMeasure, integral_withDensity_eq_integral_toReal_smul hm_dens
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]; simp_rw [smul_eq_mul, fun t ↦
      ENNReal.toReal_ofReal (importanceProposalDensity_nonneg hZ t)]
    exact integral_importanceProposalDensity_mul_eq (F := fun t ↦ elboIntegrand s divF α β g t x₀)
      hT hZ hβ
  have hi2_row (i : Fin N_t) : Integrable (fun ω ↦ importanceNormConst β g T * β (ω.1 i) ^ 2 *
      ∑ j : Fin N_z, elboIntegrandPoint s divF α β g (ω.1 i) x₀ (ω.2.2 i j)) μAll := by
    simp_rw [Finset.mul_sum]; exact integrable_finsetSum Finset.univ fun j _ ↦ hi2 i j
  simp only [empiricalElboSurrogate]; rw [integral_sub ((integrable_finsetSum Finset.univ fun j _ ↦
    hi1 j).const_mul _) ((integrable_finsetSum Finset.univ fun i _ ↦ hi2_row i).const_mul _),
    integral_const_mul, integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hi1 j,
    integral_finsetSum Finset.univ fun i _ ↦ hi2_row i]
  simp_rw [Finset.mul_sum, integral_finsetSum Finset.univ fun j _ ↦ hi2 _ j, hint1, hint2,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, elboSurrogate]
  field_simp [Nat.cast_ne_zero.mpr hNt.ne', Nat.cast_ne_zero.mpr hNz.ne']

end ElboSurrogateAndImportanceSampling

section OUELBOBound

/-- Pointwise affine-score OU ELBO integrand at time $t$ and sample $x_0$. -/
noncomputable def ouElboIntegrand (a c : ℝ → ℝ) (t x₀ : ℝ) : ℝ :=
  a t ^ 2 * (1 - Real.exp (-t)) + 2 * a t + 1 + (a t * Real.exp (-t / 2) * x₀ + c t) ^ 2

/-- Closed-form 1D affine-score OU ELBO surrogate $b_\theta^{\mathrm{SDE}}(x_0)$ on $[0, T]$. -/
noncomputable def ouElboSurrogate (T : ℝ) (a c : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  -(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * (Real.exp (-T) * x₀ ^ 2 + (1 - Real.exp (-T))) -
    (1 / 2) * ∫ t in (0 : ℝ)..T, ouElboIntegrand a c t x₀

private lemma integral_quad_gaussianReal (v : ℝ≥0) (A B C : ℝ) :
    ∫ x, (A * x ^ 2 + B * x + C) ∂(gaussianReal 0 v) = A * (v : ℝ) + C := by
  have hm2 : MemLp id 2 (gaussianReal (0 : ℝ) v) := memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have h1 : Integrable (fun x : ℝ ↦ A * x ^ 2) (gaussianReal 0 v) := hm2.integrable_sq.const_mul A
  have h2 : Integrable (fun x : ℝ ↦ B * x) _ := (hm2.integrable one_le_two).const_mul B
  rw [integral_add (h1.fun_add h2) (integrable_const C), integral_add h1 h2, integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul, integral_id_gaussianReal,
    TauCeti.Probability.integral_sq_gaussianReal]; simp

private lemma integral_quad_stdNormalPi_fin1 (A B C : ℝ) :
    ∫ z : Fin 1 → ℝ, (A * z 0 ^ 2 + B * z 0 + C) ∂(stdNormalPi (Fin 1)) = A + C := by
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ (gaussianReal 0 1 : Measure ℝ)) 0
  rw [stdNormalPi]; simpa using (integral_comp_mp hmp (by fun_prop : Measurable fun x : ℝ ↦
    A * x ^ 2 + B * x + C).aestronglyMeasurable).trans (integral_quad_gaussianReal 1 A B C)

theorem ou_elboIntegrand_eq (a c : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (x₀ : ℝ) :
    elboIntegrand (fun (x : Fin 1 → ℝ) s _ ↦ a s * x 0 + c s) (fun _ _ ↦ -1 / 2)
        (fun s ↦ Real.exp (-s / 2)) (fun s ↦ Real.sqrt (1 - Real.exp (-s))) (fun _ ↦ 1)
        t (fun _ : Fin 1 ↦ x₀) = ouElboIntegrand a c t x₀ := by
  have h1e : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  set β := Real.sqrt (1 - Real.exp (-t)); set m := a t * Real.exp (-t / 2) * x₀ + c t
  have hpt (z : Fin 1 → ℝ) : elboIntegrandPoint (fun (x : Fin 1 → ℝ) s _ ↦ a s * x 0 + c s)
      (fun _ _ ↦ -1 / 2) (fun s ↦ Real.exp (-s / 2)) (fun s ↦ Real.sqrt (1 - Real.exp (-s)))
      (fun _ ↦ 1) t (fun _ : Fin 1 ↦ x₀) z = (a t ^ 2 * (1 - Real.exp (-t)) + 2 * a t) *
        z 0 ^ 2 + (2 * m * (a t * β + β⁻¹)) * z 0 + (m ^ 2 + 1) := by
    simp only [elboIntegrandPoint, perturbationKernel, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    rw [show (a t * (Real.exp (-t / 2) * x₀ + β * z 0) + c t + z 0 / β) ^ 2 - (z 0 / β) ^ 2 -
        2 / 1 ^ 2 * (-1 / 2) = (a t ^ 2 * β ^ 2 + 2 * a t * (β * β⁻¹)) * z 0 ^ 2 +
        (2 * m * (a t * β + β⁻¹)) * z 0 + (m ^ 2 + 1) by dsimp only [m]; rw [div_eq_mul_inv]; ring,
      Real.sq_sqrt h1e.le, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr h1e), mul_one]
  simp only [elboIntegrand, hpt, integral_quad_stdNormalPi_fin1, ouElboIntegrand, m]; ring

theorem ou_elboSurrogate_eq {T : ℝ} (hT : 0 ≤ T) (a c : ℝ → ℝ) (x₀ : ℝ) :
    elboSurrogate T (fun x : Fin 1 → ℝ ↦ Real.log (gaussianPDFReal 0 1 (x 0)))
        (fun (x : Fin 1 → ℝ) s _ ↦ a s * x 0 + c s) (fun _ _ ↦ -1 / 2)
        (fun s ↦ Real.exp (-s / 2)) (fun s ↦ Real.sqrt (1 - Real.exp (-s))) (fun _ ↦ 1)
        (fun _ : Fin 1 ↦ x₀) = ouElboSurrogate T a c x₀ := by
  have hpt (z : Fin 1 → ℝ) : Real.log (gaussianPDFReal 0 1 (perturbationKernel
      (fun s ↦ Real.exp (-s / 2)) (fun s ↦ Real.sqrt (1 - Real.exp (-s))) T
      (fun _ : Fin 1 ↦ x₀) z 0)) = (-(1 / 2) * Real.sqrt (1 - Real.exp (-T)) ^ 2) * z 0 ^ 2 +
        (-(Real.exp (-T / 2) * x₀ * Real.sqrt (1 - Real.exp (-T)))) * z 0 +
        (-(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * (Real.exp (-T / 2) * x₀) ^ 2) := by
    rw [show (1 : ℝ≥0) = NNReal.mk 1 zero_le_one from rfl, log_gaussianPDFReal_eq 0 one_pos]
    simp only [perturbationKernel, mul_one, sub_zero, Fin.isValue]; ring
  rw [elboSurrogate, show (∫ t in (0 : ℝ)..T, (1 : ℝ) ^ 2 * elboIntegrand
        (fun (x : Fin 1 → ℝ) s _ ↦ a s * x 0 + c s) (fun _ _ ↦ -1 / 2)
        (fun s ↦ Real.exp (-s / 2)) (fun s ↦ Real.sqrt (1 - Real.exp (-s))) (fun _ ↦ 1) t
        (fun _ : Fin 1 ↦ x₀)) = ∫ t in (0 : ℝ)..T, ouElboIntegrand a c t x₀ by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        simpa only [one_pow, one_mul] using ou_elboIntegrand_eq a c ht.1 x₀]
  simp_rw [hpt]; rw [integral_quad_stdNormalPi_fin1, mul_pow, exp_neg_half_sq,
    Real.sq_sqrt (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))), ouElboSurrogate]; ring

/-- Integrating factor $\Phi(t) = \exp(\int_0^t (1 + 2a(s))\,\mathrm{d}s)$ for the OU variance
ODE. -/
noncomputable def ouModelPhi (a : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (∫ s in (0 : ℝ)..t, (1 + 2 * a s))

/-- Marginal variance $w(t)$ of the time-$t$ OU reverse-SDE marginal initialized at
$\mathcal{N}(0, 1)$. -/
noncomputable def ouModelVar (a : ℝ → ℝ) (T t : ℝ) : ℝ := (ouModelPhi a t)⁻¹ *
  (ouModelPhi a T + ((∫ s in (0 : ℝ)..T, ouModelPhi a s) - ∫ s in (0 : ℝ)..t, ouModelPhi a s))

/-- Integrating factor $\Psi(t) = \exp(\int_0^t (1/2 + a(s))\,\mathrm{d}s)$ for the OU mean
ODE. -/
noncomputable def ouModelPsi (a : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (∫ s in (0 : ℝ)..t, (1 / 2 + a s))

/-- Marginal mean $\mu(t)$ of the time-$t$ OU reverse-SDE marginal initialized at
$\mathcal{N}(0, 1)$. -/
noncomputable def ouModelMean (a c : ℝ → ℝ) (T t : ℝ) : ℝ := (ouModelPsi a t)⁻¹ *
  ((∫ s in (0 : ℝ)..T, ouModelPsi a s * c s) - ∫ s in (0 : ℝ)..t, ouModelPsi a s * c s)

private lemma continuousOn_int0 {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, f s) (Icc 0 T) := by
  rw [← uIcc_of_le hT]; exact intervalIntegral.continuousOn_primitive_interval'
    (hf.intervalIntegrable_of_Icc (μ := volume) hT) (uIcc_of_le hT ▸ left_mem_Icc.mpr hT)

private lemma hasDerivAt_int0 {f : ℝ → ℝ} {T t : ℝ} (ht : t ∈ Ioo 0 T)
    (hf : ContinuousOn f (Icc 0 T)) : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc (μ := volume) ht.1.le)
    (nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2) ▸
      hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (hf.continuousAt (Icc_mem_nhds ht.1 ht.2))

theorem ouModelVar_pos {a : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (ha : ContinuousOn a (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < ouModelVar a T t := by
  have hPhi_c : ContinuousOn (ouModelPhi a) (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_int0 hT (by fun_prop))
  have h1 := (hPhi_c.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
  have h2 := (hPhi_c.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) ht.2
  rw [ouModelVar, sub_eq_iff_eq_add'.mpr
    (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm]
  exact mul_pos (inv_pos.mpr (Real.exp_pos _)) (add_pos_of_pos_of_nonneg (Real.exp_pos _)
    (intervalIntegral.integral_nonneg ht.2 fun s _ ↦ (Real.exp_pos _).le))

/-- Exact OU ELBO gap identity (`eq:bsdebound`):
`ouElboSurrogate T a c x₀ - log(p_0^θ(x₀)) = -(1/2) ∫_0^T [...] dt`. -/
theorem ou_elboSurrogate_gap_eq {T : ℝ} (hT : 0 < T) {a c : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 T)) (hc : ContinuousOn c (Icc 0 T)) (x₀ : ℝ) :
    let w := ouModelVar a T; let μ := ouModelMean a c T
    have hw0 : 0 < w 0 := ouModelVar_pos hT.le ha (left_mem_Icc.mpr hT.le)
    ouElboSurrogate T a c x₀ - Real.log (gaussianPDFReal (μ 0) (NNReal.mk (w 0) hw0.le) x₀) =
      -(1 / 2) * ∫ t in (0 : ℝ)..T,
        ((a t * (Real.exp (-t / 2) * x₀) + c t + (Real.exp (-t / 2) * x₀ - μ t) / w t) ^ 2 +
          (1 - Real.exp (-t)) * (a t + (w t)⁻¹) ^ 2) := by
  intro w μ hw0; have ha1 : ContinuousOn (fun s ↦ (1 : ℝ) + 2 * a s) (Icc 0 T) := by fun_prop
  have ha2 : ContinuousOn (fun s ↦ (1 / 2 : ℝ) + a s) (Icc 0 T) := by fun_prop
  have hPhi_c : ContinuousOn (ouModelPhi a) (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_int0 hT.le ha1)
  have hPsi_c : ContinuousOn (ouModelPsi a) (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_int0 hT.le ha2)
  have hw_c : ContinuousOn w (Icc 0 T) := (hPhi_c.inv₀ fun _ _ ↦ (Real.exp_pos _).ne').fun_mul
    (continuousOn_const.fun_add (continuousOn_const.fun_sub (continuousOn_int0 hT.le hPhi_c)))
  have hμ_c : ContinuousOn μ (Icc 0 T) := (hPsi_c.inv₀ fun _ _ ↦ (Real.exp_pos _).ne').fun_mul
    (continuousOn_const.fun_sub (continuousOn_int0 hT.le (hPsi_c.fun_mul hc)))
  let E : ℝ → ℝ := fun t ↦ -(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log (w t) -
    (1 / 2) * ((1 - Real.exp (-t)) + (Real.exp (-t / 2) * x₀ - μ t) ^ 2) / w t
  let gap : ℝ → ℝ := fun t ↦ (a t * (Real.exp (-t / 2) * x₀) + c t +
    (Real.exp (-t / 2) * x₀ - μ t) / w t) ^ 2 + (1 - Real.exp (-t)) * (a t + (w t)⁻¹) ^ 2
  have hw_ne : ∀ t ∈ Icc 0 T, w t ≠ 0 := fun t ht ↦ (ouModelVar_pos hT.le ha ht).ne'
  have hE_c : ContinuousOn E (Icc 0 T) := by fun_prop (disch := exact hw_ne)
  have hgap_c : ContinuousOn gap (Icc 0 T) := by fun_prop (disch := exact hw_ne)
  have hou_c : ContinuousOn (fun t ↦ ouElboIntegrand a c t x₀) (Icc 0 T) := by
    unfold_projs; dsimp only [ouElboIntegrand]; fun_prop
  have hE_d : ∀ t ∈ Ioo 0 T, HasDerivAt E ((1 / 2) * (ouElboIntegrand a c t x₀ - gap t)) t := by
    intro t ht; have hwt : 0 < w t := ouModelVar_pos hT.le ha (Ioo_subset_Icc_self ht)
    have hw_d : HasDerivAt w (-(1 + 2 * a t) * w t - 1) t :=
      ((((hasDerivAt_int0 ht ha1).exp.congr_deriv (mul_comm _ _)).inv (Real.exp_pos _).ne').fun_mul
        ((hasDerivAt_const t _).fun_add ((hasDerivAt_const t _).fun_sub (hasDerivAt_int0 ht
          hPhi_c)))).congr_deriv (by
        dsimp [w, ouModelVar, ouModelPhi, Pi.inv_apply]; field_simp [(Real.exp_pos _).ne']; ring)
    have hμ_d : HasDerivAt μ (-(1 / 2 + a t) * μ t - c t) t :=
      ((((hasDerivAt_int0 ht ha2).exp.congr_deriv (mul_comm _ _)).inv (Real.exp_pos _).ne').fun_mul
        ((hasDerivAt_const t _).fun_sub (hasDerivAt_int0 ht (hPsi_c.fun_mul hc)))).congr_deriv (by
        dsimp [μ, ouModelMean, ouModelPsi, Pi.inv_apply]; field_simp [(Real.exp_pos _).ne']; ring)
    refine (((hasDerivAt_const t _).fun_sub ((hw_d.log hwt.ne').const_mul (1 / 2))).fun_sub
      ((((((hasDerivAt_const t 1).fun_sub (hasDerivAt_id' t).fun_neg.exp)).fun_add
        (((((hasDerivAt_id' t).fun_neg.div_const 2).exp.mul_const x₀).fun_sub hμ_d).fun_pow
          2)).const_mul (1 / 2)).div hw_d hwt.ne')).congr_deriv ?_
    dsimp only [E, gap, ouElboIntegrand]; field_simp [hwt.ne']; ring
  have hi_cc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) : IntervalIntegrable f volume 0 T :=
    hf.intervalIntegrable_of_Icc (μ := volume) hT.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hE_c hE_d
    ((hi_cc (hou_c.fun_sub hgap_c)).const_mul (1 / 2))
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hi_cc hou_c)
    (hi_cc hgap_c)] at hftc
  have hET : E T = -(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * (Real.exp (-T) * x₀ ^ 2 +
      (1 - Real.exp (-T))) := by
    simp only [E, show w T = 1 by simp [w, ouModelVar, ouModelPhi, (Real.exp_pos _).ne'],
      show μ T = 0 by simp [μ, ouModelMean], Real.log_one, mul_zero, sub_zero, div_one,
      mul_pow, exp_neg_half_sq]; ring
  have hE0 : E 0 = Real.log (gaussianPDFReal (μ 0) (NNReal.mk (w 0) hw0.le) x₀) := by
    rw [log_gaussianPDFReal_eq _ hw0, Real.log_mul (by positivity) hw0.ne']
    dsimp only [E]; simp [one_mul]; ring
  rw [ouElboSurrogate, ← hET, ← hE0]; linarith

/-- **Pointwise SDE ELBO bound (`eq:bsdebound`)**: `b_θ^{SDE}(x₀) ≤ log p_0^θ(x₀)`. -/
theorem ou_elboSurrogate_le_log_model_density {T : ℝ} (hT : 0 < T) {a c : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 T)) (hc : ContinuousOn c (Icc 0 T)) (x₀ : ℝ) :
    let w := ouModelVar a T; let μ := ouModelMean a c T
    have hw0 : 0 < w 0 := ouModelVar_pos hT.le ha (left_mem_Icc.mpr hT.le)
    ouElboSurrogate T a c x₀ ≤ Real.log (gaussianPDFReal (μ 0) (NNReal.mk (w 0) hw0.le) x₀) := by
  intro w μ hw0
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, ((a t * (Real.exp (-t / 2) * x₀) + c t +
      (Real.exp (-t / 2) * x₀ - μ t) / w t) ^ 2 + (1 - Real.exp (-t)) * (a t + (w t)⁻¹) ^ 2) :=
    intervalIntegral.integral_nonneg hT.le fun t ht ↦ add_nonneg (sq_nonneg _)
      (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))) (sq_nonneg _))
  linarith [ou_elboSurrogate_gap_eq hT ha hc x₀]

/-- **Sharpness at the true OU score (`a = -1, c = 0`)**: equality `b_θ^{SDE} = log N(0, 1)`. -/
theorem ou_elboSurrogate_eq_at_true_score {T : ℝ} (hT : 0 < T) (x₀ : ℝ) :
    ouElboSurrogate T (fun _ ↦ -1) (fun _ ↦ 0) x₀ = Real.log (gaussianPDFReal 0 1 x₀) := by
  have hPhi (t) : ouModelPhi (fun _ ↦ -1) t = Real.exp (-t) := by simp [ouModelPhi]; ring
  have hPhi_int (t) : (∫ s in (0 : ℝ)..t, ouModelPhi (fun _ ↦ -1) s) = 1 - Real.exp (-t) := by
    simp_rw [hPhi]; have hd (s) : HasDerivAt (fun u ↦ -Real.exp (-u)) (Real.exp (-s)) s :=
      ((hasDerivAt_id' s).fun_neg.exp.fun_neg).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((Real.continuous_exp.comp continuous_id.neg).intervalIntegrable _ _)]; simp; ring
  have hw (t) : ouModelVar (fun _ ↦ -1) T t = 1 := by
    rw [ouModelVar, hPhi_int T, hPhi_int t, hPhi T, hPhi t]; field_simp [(Real.exp_pos _).ne']; ring
  have hgap := ou_elboSurrogate_gap_eq hT (continuousOn_const (c := (-1 : ℝ)))
    (continuousOn_const (c := (0 : ℝ))) x₀
  simp_rw [hw, show ∀ t, ouModelMean (fun _ ↦ -1) (fun _ ↦ 0) T t = 0 by simp [ouModelMean]] at hgap
  have hzero : ∫ t in (0 : ℝ)..T, ((-1 : ℝ) * (Real.exp (-t / 2) * x₀) + 0 + (Real.exp (-t / 2) *
      x₀ - 0) / 1) ^ 2 + (1 - Real.exp (-t)) * ((-1 : ℝ) + (1 : ℝ)⁻¹) ^ 2 = 0 := by simp
  rw [hzero, mul_zero] at hgap; exact sub_eq_zero.mp hgap

/-- **Expected ELBO inequality under `x₀ ~ N(0, v₀)` (`v₀ > 0`)**. -/
theorem ou_expected_elboSurrogate_le_log_density {T v₀ : ℝ} (hT : 0 < T) (hv₀ : 0 < v₀)
    {a c : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 T)) (hc : ContinuousOn c (Icc 0 T)) :
    let P := gaussianReal 0 (NNReal.mk v₀ hv₀.le); let w := ouModelVar a T
    let μ := ouModelMean a c T
    have hw0 : 0 < w 0 := ouModelVar_pos hT.le ha (left_mem_Icc.mpr hT.le)
    (∫ x₀, ouElboSurrogate T a c x₀ ∂P) ≤
        (∫ x₀, Real.log (gaussianPDFReal (μ 0) (NNReal.mk (w 0) hw0.le) x₀) ∂P) ∧
      (∫ x₀, Real.log (gaussianPDFReal (μ 0) (NNReal.mk (w 0) hw0.le) x₀) ∂P) ≤
        ∫ x₀, Real.log (gaussianPDFReal 0 (NNReal.mk v₀ hv₀.le) x₀) ∂P := by
  intro P w μ hw0; have hm2 : MemLp id 2 P := memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  let c2 := fun t ↦ a t ^ 2 * Real.exp (-t); let c1 := fun t ↦ 2 * a t * c t * Real.exp (-t / 2)
  let c0 := fun t ↦ a t ^ 2 * (1 - Real.exp (-t)) + 2 * a t + 1 + c t ^ 2
  have hi_cc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) : IntervalIntegrable f volume 0 T :=
    hf.intervalIntegrable_of_Icc (μ := volume) hT.le
  have hpoly (x₀) : ouElboSurrogate T a c x₀ = (-(1 / 2) * Real.exp (-T) -
      (1 / 2) * ∫ t in (0 : ℝ)..T, c2 t) * x₀ ^ 2 + (-(1 / 2) * ∫ t in (0 : ℝ)..T, c1 t) * x₀ +
      (-(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * (1 - Real.exp (-T)) -
        (1 / 2) * ∫ t in (0 : ℝ)..T, c0 t) := by
    have hexp (t) : ouElboIntegrand a c t x₀ = c2 t * x₀ ^ 2 + c1 t * x₀ + c0 t := by
      simp only [ouElboIntegrand, c2, c1, c0]; rw [add_sq, mul_pow, mul_pow, exp_neg_half_sq]; ring
    simp_rw [ouElboSurrogate, hexp]; rw [intervalIntegral.integral_add
        (((hi_cc (by fun_prop)).mul_const _).add ((hi_cc (by fun_prop)).mul_const _))
        (hi_cc (by fun_prop)), intervalIntegral.integral_add ((hi_cc (by fun_prop)).mul_const _)
        ((hi_cc (by fun_prop)).mul_const _), intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const]; ring
  have hlog_fn (m : ℝ) {v : ℝ} (hv : 0 < v) (x₀ : ℝ) : Real.log (gaussianPDFReal m
      (NNReal.mk v hv.le) x₀) = (-(1 / (2 * v))) * x₀ ^ 2 + (m / v) * x₀ +
        (-(1 / 2) * Real.log (2 * Real.pi * v) - m ^ 2 / (2 * v)) := by
    rw [log_gaussianPDFReal_eq m hv]; field_simp [hv.ne']; ring
  have hint_log (m : ℝ) {v : ℝ} (hv : 0 < v) :
      ∫ x₀, Real.log (gaussianPDFReal m (NNReal.mk v hv.le) x₀) ∂P =
        -(1 / 2) * (Real.log (2 * Real.pi) + Real.log v) - (v₀ + m ^ 2) / (2 * v) := by
    simp_rw [hlog_fn m hv]; dsimp only [P]; rw [integral_quad_gaussianReal (NNReal.mk v₀ hv₀.le)]
    simp only [NNReal.coe_mk]; rw [Real.log_mul (by positivity) hv.ne']; field_simp [hv.ne']; ring
  have hint_quad (k₂ k₁ k₀ : ℝ) : Integrable (fun x₀ ↦ k₂ * x₀ ^ 2 + k₁ * x₀ + k₀) P :=
    ((hm2.integrable_sq.const_mul _).fun_add ((hm2.integrable one_le_two).const_mul _)).fun_add
      (integrable_const _)
  refine ⟨integral_mono (f := fun x₀ ↦ ouElboSurrogate T a c x₀) (g := fun x₀ ↦ Real.log
    (gaussianPDFReal (μ 0) (NNReal.mk (w 0) hw0.le) x₀)) (by simp_rw [hpoly]; exact hint_quad _ _ _)
    (by simp_rw [hlog_fn (μ 0) hw0]; exact hint_quad _ _ _)
    (ou_elboSurrogate_le_log_model_density hT ha hc), ?_⟩; rw [hint_log (μ 0) hw0, hint_log 0 hv₀]
  have hgibbs := Real.log_div hv₀.ne' hw0.ne' ▸ Real.log_le_sub_one_of_pos (div_pos hv₀ hw0)
  linarith [div_nonneg (sq_nonneg (μ 0)) hw0.le, show -(1 / 2) * (Real.log (2 * Real.pi) +
    Real.log (w 0)) - (v₀ + μ 0 ^ 2) / (2 * w 0) - (-(1 / 2) * (Real.log (2 * Real.pi) +
    Real.log v₀) - (v₀ + 0 ^ 2) / (2 * v₀)) = -(1 / 2) * ((v₀ / w 0 - 1 - (Real.log v₀ -
    Real.log (w 0))) + μ 0 ^ 2 / w 0) by field_simp [hw0.ne', hv₀.ne']; ring]

end OUELBOBound

/-! ### 3. RED-Diff Detached Gradient, EM/MAP Reductions, and Blind Algorithms -/

section RedDiffEmMapAndAlgorithms

/-- Inverse-SNR time weighting $\tilde{\omega}(t) = \lambda_{\mathrm{RD}} \sigma(t) / \alpha(t)$
for RED-Diff (`sections/4experiments.tex`, L143). -/
noncomputable def redDiffInvSnrWeight (lamRD : ℝ) (α σ : ℝ → ℝ) (t : ℝ) : ℝ :=
  lamRD * (σ t / α t)

/-- Default RED-Diff prior weight $\lambda_{\mathrm{RD}} = 20$ used in Section 4. -/
def defaultLambdaRD : ℝ := 20

theorem redDiffInvSnrWeight_zero_eq (lamRD : ℝ) (β : ℝ → ℝ) :
    redDiffInvSnrWeight lamRD (vpAlpha β) (vpSigma β) 0 = 0 := by
  simp [redDiffInvSnrWeight, vpSigma, vpAlpha]

theorem redDiffInvSnrWeight_eq_mul_sqrt (lamRD : ℝ) {β : ℝ → ℝ} {t : ℝ}
    (hβ : 0 ≤ ∫ s in (0 : ℝ)..t, β s) :
    redDiffInvSnrWeight lamRD (vpAlpha β) (vpSigma β) t =
      lamRD * Real.sqrt (Real.exp (∫ s in (0 : ℝ)..t, β s) - 1) := by
  rw [redDiffInvSnrWeight, vpSigma, vpAlpha_eq_exp hβ]
  congr 1
  have h1 : 0 ≤ 1 - Real.exp (-∫ s in (0 : ℝ)..t, β s) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have he : 0 < Real.exp (-(1 / 2) * ∫ s in (0 : ℝ)..t, β s) := Real.exp_pos _
  rw [show Real.exp (-(1 / 2) * ∫ s in (0 : ℝ)..t, β s) =
      Real.sqrt (Real.exp (-∫ s in (0 : ℝ)..t, β s)) by
        rw [show Real.exp (-∫ s in (0 : ℝ)..t, β s) =
          Real.exp (-(1 / 2) * ∫ s in (0 : ℝ)..t, β s) ^ 2 by
            rw [sq, ← Real.exp_add]; congr 1; ring, Real.sqrt_sq he.le],
    ← Real.sqrt_div h1]
  congr 1
  rw [sub_div, div_self (Real.exp_pos _).ne', one_div, ← Real.exp_neg, neg_neg]

/-- Blind RED-Diff variational image subproblem objective at fixed position estimate
(`eq:blind-red-diff-image-step`, `sections/3recmethods.tex` L231). -/
noncomputable def redDiffObj {ι : Type*} [Fintype ι] (nll : (ι → ℝ) → ℝ)
    (score : (ι → ℝ) → ℝ → (ι → ℝ)) (w α σ : ℝ → ℝ) (T : ℝ) (x : ι → ℝ) : ℝ :=
  nll x + ∫ t in (0 : ℝ)..T, w t * ∫ x_t, (∑ i : ι, (score x_t t i + (x_t i - α t * x i) /
    σ t ^ 2) ^ 2) ∂(Measure.pi fun i ↦ gaussianReal (α t * x i) (NNReal.mk (σ t ^ 2) (sq_nonneg _)))

/-- Detached score-residual gradient $\nabla_x \mathcal{L}^{\mathrm{REDdiff}}$ avoiding
backpropagation through the score network (`eq:blind-red-diff-image-gradient`,
`sections/3recmethods.tex` L237). -/
noncomputable def redDiffGrad {ι : Type*} [Fintype ι] (gradNll : (ι → ℝ) → (ι → ℝ))
    (score : (ι → ℝ) → ℝ → (ι → ℝ)) (w α σ : ℝ → ℝ) (T : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  gradNll x i - ∫ t in (0 : ℝ)..T, w t * ∫ x_t, (score x_t t i + (x_t i - α t * x i) /
    σ t ^ 2) ∂(Measure.pi fun i ↦ gaussianReal (α t * x i) (NNReal.mk (σ t ^ 2) (sq_nonneg _)))

/-- Zero-mean Gaussian score residual: under $x_t \sim \mathcal{N}(\alpha(t) x, \sigma(t)^2 I)$,
$\mathbb{E}[(x_{t,i} - \alpha(t) x_i) / \sigma(t)^2] = 0$. -/
theorem integral_gaussian_noise_residual_eq_zero {ι : Type*} [Fintype ι]
    (α σ : ℝ → ℝ) (t : ℝ) (x : ι → ℝ) (i : ι) :
    ∫ x_t, ((x_t i - α t * x i) / σ t ^ 2)
      ∂(Measure.pi fun j : ι ↦ gaussianReal (α t * x j) (NNReal.mk (σ t ^ 2) (sq_nonneg _))) =
      0 := by
  have hmp := measurePreserving_eval
    (fun j : ι ↦ (gaussianReal (α t * x j) (NNReal.mk (σ t ^ 2) (sq_nonneg _)) : Measure ℝ)) i
  have hid : Integrable (fun u : ℝ ↦ u)
      (gaussianReal (α t * x i) (NNReal.mk (σ t ^ 2) (sq_nonneg _))) :=
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable one_le_two
  rw [integral_comp_mp hmp (by fun_prop : Measurable fun u : ℝ ↦
    (u - α t * x i) / σ t ^ 2).aestronglyMeasurable, integral_div,
    integral_sub hid (integrable_const _), integral_id_gaussianReal, integral_const, probReal_univ,
    one_smul, sub_self, zero_div]

/-- Gaussian reparametrization differentiation of the diffused prior negative log-density
$x \mapsto \mathbb{E}_{x_t \sim \mathcal{N}(\alpha x, \sigma^2 I)}[-\log p_t(x_t)]$: the
coordinate derivative equals $-\alpha \mathbb{E}_{x_t}[\nabla_{x_t} \log p_t(x_t) +
(x_t - \alpha x)/\sigma^2]$ with zero backpropagation through the score network
(`sections/3recmethods.tex`, L234–238; Mardani et al. 2024, Prop. 2). -/
theorem redDiff_reparam_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {logP : (ι → ℝ) → ℝ} {score : (ι → ℝ) → (ι → ℝ)} {α σ : ℝ}
    (x : ι → ℝ) (i : ι)
    (hlogP_meas : Measurable logP) (hscore_meas : Measurable fun y ↦ score y i)
    (hdiff : ∀ y, HasFDerivAt logP (∑ j : ι, score y j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) y)
    {bound : (ι → ℝ) → ℝ} (hbound_int : Integrable bound (stdNormalPi ι))
    (hdom : ∃ ε > 0, ∀ z, ∀ s ∈ Metric.ball (x i) ε,
      |α * score (Function.update (fun j ↦ α * x j + σ * z j) i (α * s + σ * z i)) i| ≤ bound z)
    (hint0 : Integrable (fun z ↦ -logP (fun j ↦ α * x j + σ * z j)) (stdNormalPi ι))
    (hint_score : Integrable (fun z ↦ score (fun j ↦ α * x j + σ * z j) i) (stdNormalPi ι)) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ x_t, -logP x_t
        ∂(Measure.pi fun j : ι ↦ gaussianReal (α * Function.update x i s j)
          (NNReal.mk (σ ^ 2) (sq_nonneg _))))
      (-α * ∫ x_t, (score x_t i + (x_t i - α * x i) / σ ^ 2)
        ∂(Measure.pi fun j : ι ↦ gaussianReal (α * x j) (NNReal.mk (σ ^ 2) (sq_nonneg _))))
      (x i) := by
  let reparam : ℝ → (ι → ℝ) → (ι → ℝ) :=
    fun s z j ↦ α * Function.update x i s j + σ * z j
  have hreparam_eq (s : ℝ) (z : ι → ℝ) :
      reparam s z = Function.update (fun j ↦ α * x j + σ * z j) i (α * s + σ * z i) := by
    ext j; by_cases hj : j = i <;> simp [reparam, hj]
  have hmap (s : ℝ) : (stdNormalPi ι).map (reparam s) =
      Measure.pi fun j : ι ↦ gaussianReal (α * Function.update x i s j)
        (NNReal.mk (σ ^ 2) (sq_nonneg _)) :=
    map_add_mul_pi_gaussianReal_zero_one (fun j ↦ α * Function.update x i s j) (fun _ ↦ σ)
  have hfun_eq : (fun s : ℝ ↦ ∫ x_t, -logP x_t
      ∂(Measure.pi fun j : ι ↦ gaussianReal (α * Function.update x i s j)
        (NNReal.mk (σ ^ 2) (sq_nonneg _)))) =
      fun s ↦ ∫ z, -logP (reparam s z) ∂(stdNormalPi ι) := funext fun s ↦ by
    rw [← hmap s, integral_map (f := fun x_t ↦ -logP x_t)
      (by fun_prop : Continuous (reparam s)).aemeasurable hlogP_meas.neg.aestronglyMeasurable]
  obtain ⟨ε, hε, hdom'⟩ := hdom
  have hpt_deriv (z : ι → ℝ) (s : ℝ) :
      HasDerivAt (fun u : ℝ ↦ -logP (reparam u z)) (-α * score (reparam s z) i) s := by
    have hcurve_fd : HasFDerivAt (fun u : ℝ ↦ reparam u z)
        (ContinuousLinearMap.pi fun j ↦
          (Pi.single (M := fun _ : ι ↦ ℝ) i α j) • ContinuousLinearMap.id ℝ ℝ) s := by
      refine hasFDerivAt_pi.mpr fun j ↦ ?_
      by_cases hj : j = i
      · subst hj
        have hd : HasDerivAt (fun u : ℝ ↦ α * u + σ * z j) α s := by
          simpa using ((hasDerivAt_id s).const_mul α).add_const (σ * z j)
        have hfd : HasFDerivAt (fun u : ℝ ↦ reparam u z j)
            (α • ContinuousLinearMap.id ℝ ℝ) s := by
          refine (hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
            simp [mul_comm])).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by simp [reparam])
        exact hfd.congr_fderiv (by simp [Pi.single_eq_same])
      · have hfd : HasFDerivAt (fun u : ℝ ↦ reparam u z j) (0 : ℝ →L[ℝ] ℝ) s :=
          (hasFDerivAt_const (α * x j + σ * z j) s).congr_of_eventuallyEq
            (Eventually.of_forall fun u ↦ by simp [reparam, hj])
        exact hfd.congr_fderiv (by simp [Pi.single_eq_of_ne hj])
    have hcurve : HasDerivAt (fun u : ℝ ↦ reparam u z) (Pi.single i α) s :=
      hcurve_fd.hasDerivAt.congr_deriv (by ext j; simp)
    have hval : (∑ j : ι, score (reparam s z) j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) (Pi.single i α) =
        α * score (reparam s z) i := by simp [Pi.single_apply, mul_comm]
    exact ((hdiff (reparam s z)).comp_hasDerivAt s hcurve).neg.congr_deriv (by rw [hval]; ring)
  have hint_reparam : Integrable (fun z ↦ -logP (reparam (x i) z)) (stdNormalPi ι) := by
    simpa [reparam, Function.update_eq_self] using hint0
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (x i) hε)
    (Eventually.of_forall fun s ↦
      (hlogP_meas.neg.comp (by fun_prop : Continuous (reparam s)).measurable).aestronglyMeasurable)
    hint_reparam
    ((hscore_meas.comp (by fun_prop : Continuous (reparam (x i))).measurable).const_mul
      (-α)).aestronglyMeasurable
    (ae_of_all _ fun z s hs ↦ by
      rw [Real.norm_eq_abs, neg_mul, abs_neg, hreparam_eq]; exact hdom' z s hs)
    hbound_int (ae_of_all _ fun z s _ ↦ hpt_deriv z s)
  rw [hfun_eq]; refine hderiv.2.congr_deriv ?_
  have hmapx : (stdNormalPi ι).map (reparam (x i)) =
      Measure.pi fun j : ι ↦ gaussianReal (α * x j) (NNReal.mk (σ ^ 2) (sq_nonneg _)) := by
    simpa [reparam] using hmap (x i)
  have hzero := integral_gaussian_noise_residual_eq_zero (fun _ ↦ α) (fun _ ↦ σ) 0 x i
  have hres_int : Integrable (fun x_t : ι → ℝ ↦ (x_t i - α * x i) / σ ^ 2)
      (Measure.pi fun j : ι ↦ gaussianReal (α * x j) (NNReal.mk (σ ^ 2) (sq_nonneg _))) :=
    (measurePreserving_eval (fun j : ι ↦ (gaussianReal (α * x j)
      (NNReal.mk (σ ^ 2) (sq_nonneg _)) : Measure ℝ)) i).integrable_comp_of_integrable
      ((((memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable one_le_two).sub
        (integrable_const _)).div_const _)
  have hsc_int : Integrable (fun x_t : ι → ℝ ↦ score x_t i)
      (Measure.pi fun j : ι ↦ gaussianReal (α * x j) (NNReal.mk (σ ^ 2) (sq_nonneg _))) := by
    rw [← hmapx]
    have hsc_reparam : Integrable (fun z ↦ score (reparam (x i) z) i) (stdNormalPi ι) := by
      simpa [reparam, Function.update_eq_self] using hint_score
    exact (integrable_map_measure hscore_meas.aestronglyMeasurable
      (by fun_prop : Continuous (reparam (x i))).aemeasurable).mpr hsc_reparam
  rw [integral_const_mul, integral_add hsc_int hres_int, hzero, add_zero, ← hmapx,
    integral_map (by fun_prop : Continuous (reparam (x i))).aemeasurable
      hscore_meas.aestronglyMeasurable]

/-- Diffused prior cross-entropy `t ↦ ∫ (-logP t x_t) ∂N(α(t)x, σ(t)^2 I)` minus an `x`-independent
offset `baseline t` (such as differential entropy when evaluating `KL(q_t || p_t)`). -/
noncomputable def redDiffCrossEntropy {ι : Type*} [Fintype ι] (logP : ℝ → (ι → ℝ) → ℝ)
    (baseline α σ : ℝ → ℝ) (x : ι → ℝ) (t : ℝ) : ℝ :=
  (∫ x_t, -logP t x_t
    ∂(Measure.pi fun j : ι ↦ gaussianReal (α t * x j) (NNReal.mk (σ t ^ 2) (sq_nonneg _)))) -
    baseline t

/-- **Time-weighted RED-Diff detached gradient and IBP identity (`sections/3recmethods.tex`,
L231--238; Mardani et al. 2024, Prop. 2)**:
Given a diffused log-density family `logP t` with spatial gradient `score · t` and an IBP weight
`v` vanishing at `0` with derivative `v'`, differentiating the `v'`-weighted time integral of
`redDiffCrossEntropy logP baseline α σ (Function.update x i s) t` under `∫ t in 0..T` using
`redDiff_reparam_hasDerivAt` recovers the detached `redDiffGrad` with effective gradient weight
`w t = v' t * α t` (zero backpropagation through `score`), while integrating `t ↦ v'(t) K(x, t)`
by parts eliminates the `t = 0` boundary term via `v 0 = 0`. -/
theorem redDiff_time_weighted_ibp_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {nll : (ι → ℝ) → ℝ} {gradNll : (ι → ℝ) → (ι → ℝ)}
    {logP : ℝ → (ι → ℝ) → ℝ} {score : (ι → ℝ) → ℝ → (ι → ℝ)}
    {v v' baseline dK α σ : ℝ → ℝ} {T : ℝ} (x : ι → ℝ) (i : ι)
    (hv0 : v 0 = 0)
    (hv_deriv : ∀ t ∈ uIcc 0 T, HasDerivAt v (v' t) t)
    (hv'_int : IntervalIntegrable v' volume 0 T)
    (hK_deriv : ∀ t ∈ uIcc 0 T,
      HasDerivAt (redDiffCrossEntropy logP baseline α σ x) (dK t) t)
    (hdK_int : IntervalIntegrable dK volume 0 T)
    (hKT : redDiffCrossEntropy logP baseline α σ x T = 0)
    (hnll_d : HasDerivAt (fun s : ℝ ↦ nll (Function.update x i s)) (gradNll x i) (x i))
    (hlogP_meas : ∀ t ∈ uIoc 0 T, Measurable (logP t))
    (hscore_meas : ∀ t ∈ uIoc 0 T, Measurable fun y ↦ score y t i)
    (hdiff : ∀ t ∈ uIoc 0 T, ∀ y, HasFDerivAt (logP t) (∑ j : ι, score y t j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) y)
    {δ : ℝ} (hδ : 0 < δ)
    {zBound : ℝ → (ι → ℝ) → ℝ}
    (hzBound_int : ∀ t ∈ uIoc 0 T, Integrable (zBound t) (stdNormalPi ι))
    (hzDom : ∀ t ∈ uIoc 0 T, ∀ z, ∀ s ∈ Metric.ball (x i) δ, ∀ u ∈ Metric.ball s (δ / 2),
      |α t * score (Function.update (fun j ↦ α t * x j + σ t * z j) i
        (α t * u + σ t * z i)) t i| ≤ zBound t z)
    (hpt_int : ∀ t ∈ uIoc 0 T, ∀ s ∈ Metric.ball (x i) δ,
      Integrable (fun z ↦ -logP t (Function.update (fun j ↦ α t * x j + σ t * z j) i
        (α t * s + σ t * z i))) (stdNormalPi ι))
    (hscore_int : ∀ t ∈ uIoc 0 T, ∀ s ∈ Metric.ball (x i) δ,
      Integrable (fun z ↦ score (Function.update (fun j ↦ α t * x j + σ t * z j) i
        (α t * s + σ t * z i)) t i) (stdNormalPi ι))
    (hobj_meas : ∀ s ∈ Metric.ball (x i) δ, AEStronglyMeasurable
      (fun t ↦ v' t * redDiffCrossEntropy logP baseline α σ (Function.update x i s) t)
      (volume.restrict (uIoc 0 T)))
    (hobj_int : IntervalIntegrable
      (fun t ↦ v' t * redDiffCrossEntropy logP baseline α σ x t) volume 0 T)
    (hd_meas : AEStronglyMeasurable
      (fun t ↦ -(v' t * α t) * ∫ x_t, (score x_t t i + (x_t i - α t * x i) / σ t ^ 2)
        ∂(Measure.pi fun j : ι ↦ gaussianReal (α t * x j) (NNReal.mk (σ t ^ 2) (sq_nonneg _))))
      (volume.restrict (uIoc 0 T)))
    {tBound : ℝ → ℝ} (htBound_int : IntervalIntegrable tBound volume 0 T)
    (htDom : ∀ᵐ t ∂volume, t ∈ uIoc 0 T → ∀ s ∈ Metric.ball (x i) δ,
      |v' t * (-α t * ∫ x_t, (score x_t t i + (x_t i - α t * s) / σ t ^ 2)
        ∂(Measure.pi fun j : ι ↦
          gaussianReal (α t * Function.update x i s j) (NNReal.mk (σ t ^ 2) (sq_nonneg _))))| ≤
        tBound t) :
    (∫ t in (0 : ℝ)..T, v' t * redDiffCrossEntropy logP baseline α σ x t) =
        -(∫ t in (0 : ℝ)..T, v t * dK t) ∧
      HasDerivAt
        (fun s : ℝ ↦ nll (Function.update x i s) +
          ∫ t in (0 : ℝ)..T, v' t * redDiffCrossEntropy logP baseline α σ (Function.update x i s) t)
        (redDiffGrad gradNll score (fun t ↦ v' t * α t) α σ T x i) (x i) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hv_deriv hK_deriv hv'_int hdK_int
  have hibp' : (∫ t in (0 : ℝ)..T, v' t * redDiffCrossEntropy logP baseline α σ x t) =
      -(∫ t in (0 : ℝ)..T, v t * dK t) := by
    rw [hv0, hKT, mul_zero, zero_mul, sub_self] at hibp; linarith
  refine ⟨hibp', ?_⟩
  let F : ℝ → ℝ → ℝ := fun s t ↦
    v' t * redDiffCrossEntropy logP baseline α σ (Function.update x i s) t
  let F' : ℝ → ℝ → ℝ := fun s t ↦
    v' t * (-α t * ∫ x_t, (score x_t t i + (x_t i - α t * s) / σ t ^ 2)
      ∂(Measure.pi fun j : ι ↦
        gaussianReal (α t * Function.update x i s j) (NNReal.mk (σ t ^ 2) (sq_nonneg _))))
  have hF_meas : ∀ᶠ s in 𝓝 (x i), AEStronglyMeasurable (F s) (volume.restrict (uIoc 0 T)) :=
    eventually_of_mem (Metric.ball_mem_nhds (x i) hδ) hobj_meas
  have hF_int : IntervalIntegrable (F (x i)) volume 0 T := by simpa [F] using hobj_int
  have hF'_meas : AEStronglyMeasurable (F' (x i)) (volume.restrict (uIoc 0 T)) :=
    hd_meas.congr (ae_of_all _ fun t ↦ by simp only [F', Function.update_eq_self]; ring)
  have hdiff_pt : ∀ᵐ t ∂volume, t ∈ uIoc 0 T → ∀ s ∈ Metric.ball (x i) δ,
      HasDerivAt (fun u ↦ F u t) (F' s t) s := ae_of_all _ fun t ht s hs ↦ by
    let x_s : ι → ℝ := Function.update x i s
    have hre_s (u : ℝ) : Function.update x i u = Function.update x_s i u := by
      ext j; by_cases hj : j = i <;> simp [x_s, hj]
    have hupd_eq (z : ι → ℝ) (u : ℝ) : (fun j ↦ α t * x_s j + σ t * z j) =
        Function.update (fun j ↦ α t * x j + σ t * z j) i (α t * s + σ t * z i) ∧
        Function.update (fun j ↦ α t * x_s j + σ t * z j) i (α t * u + σ t * z i) =
          Function.update (fun j ↦ α t * x j + σ t * z j) i (α t * u + σ t * z i) :=
      ⟨funext fun j ↦ by by_cases hj : j = i <;> simp [x_s, hj],
       funext fun j ↦ by by_cases hj : j = i <;> simp [x_s, hj]⟩
    have hrep := redDiff_reparam_hasDerivAt (ι := ι) (logP := logP t)
      (score := fun y ↦ score y t) (α := α t) (σ := σ t) x_s i
      (hlogP_meas t ht) (hscore_meas t ht) (hdiff t ht) (hzBound_int t ht)
      ⟨δ / 2, half_pos hδ, fun z u hu ↦ by
        rw [(hupd_eq z u).2]; exact hzDom t ht z s hs u (by simpa [x_s] using hu)⟩
      ((hpt_int t ht s hs).congr (ae_of_all _ fun z ↦ by dsimp only; rw [(hupd_eq z 0).1]))
      ((hscore_int t ht s hs).congr (ae_of_all _ fun z ↦ by dsimp only; rw [(hupd_eq z 0).1]))
    have hmul := (hrep.sub_const (baseline t)).const_mul (v' t)
    rw [show (fun u ↦ F u t) = fun u ↦ v' t * ((∫ x_t, -logP t x_t
        ∂(Measure.pi fun j : ι ↦ gaussianReal (α t * Function.update x_s i u j)
          (NNReal.mk (σ t ^ 2) (sq_nonneg _)))) - baseline t) from
        funext fun u ↦ by simp [F, redDiffCrossEntropy, hre_s u],
      show F' s t = v' t * (-α t * ∫ x_t, (score x_t t i + (x_t i - α t * x_s i) / σ t ^ 2)
        ∂(Measure.pi fun j : ι ↦ gaussianReal (α t * x_s j) (NNReal.mk (σ t ^ 2) (sq_nonneg _))))
        from by simp [F', x_s]]
    simpa [x_s] using hmul
  have hderiv_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (x i) hδ) hF_meas hF_int hF'_meas
    (by filter_upwards [htDom] with t htb ht s hs; rw [Real.norm_eq_abs]; exact htb ht s hs)
    htBound_int hdiff_pt).2
  refine (hnll_d.add hderiv_int).congr_deriv ?_
  have h_eq_fn : (fun t ↦ F' (x i) t) = fun t ↦ -(v' t * α t) * ∫ x_t,
      (score x_t t i + (x_t i - α t * x i) / σ t ^ 2)
        ∂(Measure.pi fun j : ι ↦ gaussianReal (α t * x j) (NNReal.mk (σ t ^ 2) (sq_nonneg _))) :=
    funext fun t ↦ by simp only [F', Function.update_eq_self]; ring
  rw [h_eq_fn]; simp only [neg_mul, intervalIntegral.integral_neg, redDiffGrad, sub_eq_add_neg]

/-- **Standard Gaussian prior sanity theorem for `redDiffObj` and `redDiffGrad`**: for
$p_0 = \mathcal{N}(0, I)$, the VP-SDE marginal score is $s(x_t, t) = -x_t$ for all $t$, so
`redDiffGrad` simplifies to $\nabla_x \mathrm{nll}(x) + (\int_0^T \tilde{\omega}\alpha\,dt)\,x$
(a positive multiple of the exact prior gradient $\nabla_x (\frac{1}{2} \|x\|^2) = x$). -/
theorem redDiffGrad_stdGaussian_score_eq {ι : Type*} [Fintype ι]
    (gradNll : (ι → ℝ) → (ι → ℝ)) (w α σ : ℝ → ℝ) (T : ℝ)
    (x : ι → ℝ) (i : ι) :
    redDiffGrad gradNll (fun x_t _ ↦ -x_t) w α σ T x i =
      gradNll x i + (∫ t in (0 : ℝ)..T, w t * α t) * x i := by
  have hinner (t : ℝ) :
      ∫ x_t, ((-x_t) i + (x_t i - α t * x i) / σ t ^ 2)
        ∂(Measure.pi fun j : ι ↦ gaussianReal (α t * x j) (NNReal.mk (σ t ^ 2) (sq_nonneg _))) =
      -(α t * x i) := by
    have hmp := measurePreserving_eval
      (fun j : ι ↦ (gaussianReal (α t * x j) (NNReal.mk (σ t ^ 2) (sq_nonneg _)) : Measure ℝ)) i
    have hid : Integrable (fun u : ℝ ↦ u)
        (gaussianReal (α t * x i) (NNReal.mk (σ t ^ 2) (sq_nonneg _))) :=
      (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable one_le_two
    have hi1 : Integrable (fun u : ℝ ↦ -u)
        (gaussianReal (α t * x i) (NNReal.mk (σ t ^ 2) (sq_nonneg _))) := hid.neg
    have hi2 : Integrable (fun u : ℝ ↦ (u - α t * x i) / σ t ^ 2)
        (gaussianReal (α t * x i) (NNReal.mk (σ t ^ 2) (sq_nonneg _))) :=
      (hid.sub (integrable_const _)).div_const _
    have hpi : (fun x_t : ι → ℝ ↦ (-x_t) i + (x_t i - α t * x i) / σ t ^ 2) =
        fun x_t ↦ -x_t i + (x_t i - α t * x i) / σ t ^ 2 := rfl
    rw [hpi, integral_comp_mp hmp (by fun_prop : Measurable fun u : ℝ ↦
        -u + (u - α t * x i) / σ t ^ 2).aestronglyMeasurable,
      integral_add hi1 hi2, integral_neg, integral_id_gaussianReal, integral_div,
      integral_sub hid (integrable_const _), integral_id_gaussianReal, integral_const,
      probReal_univ, one_smul, sub_self, zero_div, add_zero]
  rw [redDiffGrad]; simp_rw [hinner, mul_neg, ← mul_assoc]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const, sub_neg_eq_add]

/-- Expectation-maximization E-step variational image objective at point parameter `r`. -/
noncomputable def emImageObj {X R : Type*} [MeasurableSpace X] (nll : X × R → ℝ)
    (surrPrior : X → ℝ) (m_x q_x : Measure X) (r : R) : EReal :=
  ((∫ x, nll (x, r) - surrPrior x ∂q_x : ℝ) : EReal) - relDiffEntropy m_x q_x
/-- Expectation-maximization M-step parameter objective given image posterior `q_x`. -/
noncomputable def emParamObj {X R : Type*} [MeasurableSpace X] (nll : X × R → ℝ)
    (negLogPriorPos : R → ℝ) (q_x : Measure X) (r : R) : ℝ :=
  (∫ x, nll (x, r) ∂q_x) + negLogPriorPos r
/-- Joint EM extended-real free energy `emImageObj + negLogPriorPos r` minimized alternatingly by
`emStep` (`eq:em-scheme`, `sections/3recmethods.tex` L284–289). -/
noncomputable def emJointObj {X R : Type*} [MeasurableSpace X] (nll : X × R → ℝ)
    (surrPrior : X → ℝ) (negLogPriorPos : R → ℝ) (m_x q_x : Measure X) (r : R) : EReal :=
  emImageObj nll surrPrior m_x q_x r + (negLogPriorPos r : EReal)
/-- One alternating EM step updating image distribution `q_x'` and point parameter `r'`. -/
def emStep {X R : Type*} [MeasurableSpace X] (nll : X × R → ℝ) (surrPrior : X → ℝ)
    (negLogPriorPos : R → ℝ) (m_x : Measure X) (Q_x : Set (Measure X)) (Rset : Set R)
    (q_x' : Measure X) (r r' : R) : Prop :=
  IsMinOn (fun q ↦ emImageObj nll surrPrior m_x q r) Q_x q_x' ∧
    IsMinOn (fun r₀ ↦ emParamObj nll negLogPriorPos q_x' r₀) Rset r'

/-- **Monotonic descent of `emStep`** on the joint EM free energy `emJointObj`. -/
theorem emStep_descent {X R : Type*} [MeasurableSpace X] {nll : X × R → ℝ}
    {surrPrior : X → ℝ} {negLogPriorPos : R → ℝ} {m_x : Measure X}
    {Q_x : Set (Measure X)} {Rset : Set R} {q_x q_x' : Measure X} {r r' : R}
    (hq : q_x ∈ Q_x) (hr : r ∈ Rset)
    (hstep : emStep nll surrPrior negLogPriorPos m_x Q_x Rset q_x' r r')
    (hi_r : Integrable (fun x ↦ nll (x, r)) q_x')
    (hi_r' : Integrable (fun x ↦ nll (x, r')) q_x')
    (hi_sp : Integrable surrPrior q_x') :
    emJointObj nll surrPrior negLogPriorPos m_x q_x' r' ≤
      emJointObj nll surrPrior negLogPriorPos m_x q_x' r ∧
    emJointObj nll surrPrior negLogPriorPos m_x q_x' r ≤
      emJointObj nll surrPrior negLogPriorPos m_x q_x r ∧
    emJointObj nll surrPrior negLogPriorPos m_x q_x' r' ≤
      emJointObj nll surrPrior negLogPriorPos m_x q_x r := by
  have he_step : emJointObj nll surrPrior negLogPriorPos m_x q_x' r ≤
      emJointObj nll surrPrior negLogPriorPos m_x q_x r :=
    add_le_add_left (hstep.1 hq) (negLogPriorPos r : EReal)
  have hm_real : emParamObj nll negLogPriorPos q_x' r' ≤ emParamObj nll negLogPriorPos q_x' r :=
    hstep.2 hr
  have hrewrite (r₀ : R) (hi₀ : Integrable (fun x ↦ nll (x, r₀)) q_x') :
      emJointObj nll surrPrior negLogPriorPos m_x q_x' r₀ =
        ((emParamObj nll negLogPriorPos q_x' r₀ - ∫ x, surrPrior x ∂q_x' : ℝ) : EReal) -
          relDiffEntropy m_x q_x' := by
    rw [emJointObj, emImageObj, emParamObj, integral_sub hi₀ hi_sp]
    cases hrel : relDiffEntropy m_x q_x' using EReal.rec with
    | bot => simp [sub_eq_add_neg]
    | top => simp [sub_eq_add_neg]
    | coe c => norm_cast; ring
  have hm_step : emJointObj nll surrPrior negLogPriorPos m_x q_x' r' ≤
      emJointObj nll surrPrior negLogPriorPos m_x q_x' r := by
    rw [hrewrite r' hi_r', hrewrite r hi_r]
    exact EReal.sub_le_sub (EReal.coe_le_coe_iff.mpr (by linarith)) le_rfl
  exact ⟨hm_step, he_step, hm_step.trans he_step⟩
/-- **Exact E-step KL characterization (`eq:em-scheme-e-step`)**: for a tilted surrogate prior
`m_x.tilted surrPrior`, `emImageObj` differs from `klDiv q_x (bayesPosterior ...)` only by a
$q_x$-independent evidence constant. -/
theorem emImageObj_eq_klDiv_tilted {X R : Type*} [MeasurableSpace X]
    {m_x q_x : Measure X} [NeZero m_x] [IsProbabilityMeasure q_x]
    {nll : X × R → ℝ} {surrPrior : X → ℝ} (r : R)
    (hexp : Integrable (fun x ↦ Real.exp (surrPrior x)) m_x)
    (hi_sp : Integrable surrPrior q_x) (hi_nll : Integrable (fun x ↦ nll (x, r)) q_x)
    (hm_nll : AEMeasurable (fun x ↦ nll (x, r)) (m_x.tilted surrPrior))
    (h0 : ∀ x, 0 ≤ nll (x, r)) :
    (klDiv q_x (bayesPosterior (m_x.tilted surrPrior) (fun x ↦ nll (x, r))) : EReal) =
      emImageObj nll surrPrior m_x q_x r +
        ((Real.log (∫ x, Real.exp (surrPrior x) ∂m_x) +
          Real.log (bayesEvidence (m_x.tilted surrPrior) (fun x ↦ nll (x, r))) : ℝ) : EReal) := by
  have hvi := klDiv_bayesPosterior_eq_viNegElbo (m := m_x) (q := q_x) hexp hi_sp hi_nll hm_nll h0
  rw [hvi, viNegElbo_def, emImageObj, integral_sub hi_nll hi_sp, EReal.coe_sub]
/-- Joint maximum a posteriori (MAP) objective for deterministic image and position estimates. -/
def mapObj {X R : Type*} (nll : X × R → ℝ) (negLogPriorImg : X → ℝ) (negLogPriorPos : R → ℝ)
    (x : X) (r : R) : ℝ := nll (x, r) + negLogPriorImg x + negLogPriorPos r
theorem meanField_dirac_param_eq_em {X R : Type*} [MeasurableSpace X] [MeasurableSpace R]
    [MeasurableSingletonClass R] {nll : X × R → ℝ} (q_x : Measure X) [SFinite q_x] (r : R)
    (hi : Integrable nll (meanFieldJoint q_x (Measure.dirac r))) (negLogPriorPos : R → ℝ) :
    meanFieldF1 nll q_x (Measure.dirac r) + negLogPriorPos r =
      emParamObj nll negLogPriorPos q_x r := by
  rw [meanFieldF1_def, meanFieldJoint_def, integral_prod _ hi]; simp [emParamObj]
/-- **Dirac mean-field equivalence with `emStep`**: restricting the position marginal to point
masses `Measure.dirac r` identifies the mean-field alternating step with `emStep`. -/
theorem emStep_iff_dirac_meanField {X R : Type*} [MeasurableSpace X] [MeasurableSpace R]
    [MeasurableSingletonClass R] {nll : X × R → ℝ} {surrPrior : X → ℝ}
    {negLogPriorPos : R → ℝ} {m_x : Measure X} {Q_x : Set (Measure X)} {Rset : Set R}
    {q_x' : Measure X} [SFinite q_x'] {r r' : R}
    (hi : ∀ r₀ ∈ Rset, Integrable nll (meanFieldJoint q_x' (Measure.dirac r₀)))
    (hi' : Integrable nll (meanFieldJoint q_x' (Measure.dirac r'))) :
    emStep nll surrPrior negLogPriorPos m_x Q_x Rset q_x' r r' ↔
      IsMinOn (fun q ↦ emImageObj nll surrPrior m_x q r) Q_x q_x' ∧
        IsMinOn (fun r₀ ↦ meanFieldF1 nll q_x' (Measure.dirac r₀) + negLogPriorPos r₀) Rset r' := by
  refine and_congr Iff.rfl ⟨fun h r₀ hr₀ ↦ ?_, fun h r₀ hr₀ ↦ ?_⟩
  · change meanFieldF1 nll q_x' (Measure.dirac r') + negLogPriorPos r' ≤
      meanFieldF1 nll q_x' (Measure.dirac r₀) + negLogPriorPos r₀
    rw [meanField_dirac_param_eq_em q_x' r' hi', meanField_dirac_param_eq_em q_x' r₀ (hi r₀ hr₀)]
    exact h hr₀
  · change emParamObj nll negLogPriorPos q_x' r' ≤ emParamObj nll negLogPriorPos q_x' r₀
    rw [← meanField_dirac_param_eq_em q_x' r' hi',
      ← meanField_dirac_param_eq_em q_x' r₀ (hi r₀ hr₀)]
    exact h hr₀
theorem meanField_dirac_both_eq_map {X R : Type*} [MeasurableSpace X] [MeasurableSpace R]
    [MeasurableSingletonClass X] [MeasurableSingletonClass R] {nll : X × R → ℝ}
    (x : X) (r : R) (hi : Integrable nll (meanFieldJoint (Measure.dirac x) (Measure.dirac r)))
    (negLogPriorImg : X → ℝ) (negLogPriorPos : R → ℝ) :
    meanFieldF1 nll (Measure.dirac x) (Measure.dirac r) + negLogPriorImg x + negLogPriorPos r =
      mapObj nll negLogPriorImg negLogPriorPos x r := by
  rw [meanFieldF1_def, meanFieldJoint_def, integral_prod _ hi]; simp [mapObj]
/-- Adam optimizer configuration with PyTorch default moments and step size `lr`. -/
noncomputable def viAdamParams (lr : ℝ) : Optimization.AdamParams :=
  { Optimization.adamDefaultParams with lr := lr }
theorem viAdamParams_isAdmissible {lr : ℝ} (hlr : 0 < lr) : (viAdamParams lr).IsAdmissible := by
  rw [viAdamParams, Optimization.AdamParams.isAdmissible_iff]
  exact ⟨hlr, by simpa using Optimization.adamDefaultParams_isAdmissible.2⟩

/-- Clamped cosine learning-rate decay schedule from `lrMax` to `lrMin` on `[tStart, tEnd]`,
guarded at `tStart < tEnd`. -/
noncomputable def cosineSchedule (tStart tEnd lrMax lrMin : ℝ) (k : ℕ) : ℝ :=
  if tStart < tEnd then
    let u := max 0 (min 1 (((k : ℝ) - tStart) / (tEnd - tStart)))
    lrMin + (1 / 2) * (lrMax - lrMin) * (1 + Real.cos (Real.pi * u))
  else lrMin

theorem cosineSchedule_def {tStart tEnd : ℝ} (ht : tStart < tEnd) (lrMax lrMin : ℝ) (k : ℕ) :
    cosineSchedule tStart tEnd lrMax lrMin k =
      lrMin + (1 / 2) * (lrMax - lrMin) *
        (1 + Real.cos (Real.pi * max 0 (min 1 (((k : ℝ) - tStart) / (tEnd - tStart))))) := by
  rw [cosineSchedule, ite_eq_left_iff]; exact fun hn ↦ absurd ht hn

/-- Section 4 image variational learning-rate schedule decaying from `0.1` to `0.001` over
steps `4000` to `6000` (`sections/4experiments.tex`, L105). -/
noncomputable def viCosineSchedule (k : ℕ) : ℝ := cosineSchedule 4000 6000 (1 / 10) (1 / 1000) k

theorem cosineSchedule_bounds {tStart tEnd lrMax lrMin : ℝ} (ht : tStart < tEnd)
    (hle : lrMin ≤ lrMax) (k : ℕ) :
    lrMin ≤ cosineSchedule tStart tEnd lrMax lrMin k ∧
      cosineSchedule tStart tEnd lrMax lrMin k ≤ lrMax := by
  rw [cosineSchedule_def ht]
  have hc1 := Real.neg_one_le_cos (Real.pi * max 0 (min 1 (((k : ℝ) - tStart) / (tEnd - tStart))))
  have hc2 := Real.cos_le_one (Real.pi * max 0 (min 1 (((k : ℝ) - tStart) / (tEnd - tStart))))
  have hdiff := sub_nonneg.mpr hle; constructor <;> nlinarith

theorem cosineSchedule_antitone {tStart tEnd lrMax lrMin : ℝ} (ht : tStart < tEnd)
    (hle : lrMin ≤ lrMax) : Antitone (cosineSchedule tStart tEnd lrMax lrMin) := by
  intro k₁ k₂ hk; rw [cosineSchedule_def ht, cosineSchedule_def ht]
  let u := fun k : ℕ ↦ max (0 : ℝ) (min 1 (((k : ℝ) - tStart) / (tEnd - tStart)))
  have hu_mem (k) : Real.pi * u k ∈ Icc 0 Real.pi := ⟨mul_nonneg Real.pi_pos.le (le_max_left _ _),
    mul_le_of_le_one_right Real.pi_pos.le (max_le zero_le_one (min_le_left _ _))⟩
  have hcos := Real.strictAntiOn_cos.antitoneOn (hu_mem k₁) (hu_mem k₂)
    (mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right
      (sub_le_sub_right (Nat.cast_le.mpr hk) tStart) (sub_pos.mpr ht).le))) Real.pi_pos.le)
  nlinarith [sub_nonneg.mpr hle, hcos]

theorem viCosineSchedule_pos (k : ℕ) : 0 < viCosineSchedule k :=
  lt_of_lt_of_le (by norm_num) (cosineSchedule_bounds (by norm_num : (4000 : ℝ) < 6000)
    (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 10) k).1

theorem viCosineSchedule_endpoints : viCosineSchedule 4000 = 1 / 10 ∧ viCosineSchedule 6000 =
    1 / 1000 ∧ viCosineSchedule 5000 = (1 / 10 + 1 / 1000) / 2 := by
  have ht : (4000 : ℝ) < 6000 := by norm_num
  simp only [viCosineSchedule, cosineSchedule_def ht, Nat.cast_ofNat]
  norm_num [Real.cos_zero, Real.cos_pi,
    show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]

/-- Scheduled image Adam hyperparameters using `viCosineSchedule outerStep`
(`sections/4experiments.tex`, L105). -/
noncomputable def viImageAdamParams (outerStep : ℕ) : Optimization.AdamParams :=
  viAdamParams (viCosineSchedule outerStep)

theorem viImageAdamParams_isAdmissible (outerStep : ℕ) :
    (viImageAdamParams outerStep).IsAdmissible :=
  viAdamParams_isAdmissible (viCosineSchedule_pos outerStep)

/-- Single inner Adam update on image variational parameters. -/
noncomputable def varBayesImageInnerStep {ιImg : Type*} (cfg : Optimization.AdamParams)
    (gradImg : (ιImg → ℝ) → (ιImg → ℝ)) (st : Optimization.AdamState ιImg) :
    Optimization.AdamState ιImg := Optimization.adamStep cfg st (gradImg st.params)
/-- Single inner Adam update on scan-position variational parameters. -/
noncomputable def varBayesPosInnerStep {ιPos : Type*} (cfg : Optimization.AdamParams)
    (gradPos : (ιPos → ℝ) → (ιPos → ℝ)) (st : Optimization.AdamState ιPos) :
    Optimization.AdamState ιPos := Optimization.adamStep cfg st (gradPos st.params)
/-- Iterated `n`-step inner Adam rollout built from `varBayesImageInnerStep`. -/
noncomputable def varBayesImageRollout {ιImg : Type*} (cfg : Optimization.AdamParams)
    (gradImg : ℕ → (ιImg → ℝ) → (ιImg → ℝ)) :
    ℕ → Optimization.AdamState ιImg → Optimization.AdamState ιImg
  | 0, st => st
  | n + 1, st =>
    let s := varBayesImageRollout cfg gradImg n st
    varBayesImageInnerStep cfg (gradImg s.step) s
/-- Iterated `n`-step inner Adam rollout built from `varBayesPosInnerStep`. -/
noncomputable def varBayesPosRollout {ιPos : Type*} (cfg : Optimization.AdamParams)
    (gradPos : ℕ → (ιPos → ℝ) → (ιPos → ℝ)) :
    ℕ → Optimization.AdamState ιPos → Optimization.AdamState ιPos
  | 0, st => st
  | n + 1, st =>
    let s := varBayesPosRollout cfg gradPos n st
    varBayesPosInnerStep cfg (gradPos s.step) s
theorem varBayesImageRollout_eq_adamRollout {ιImg : Type*} (cfg : Optimization.AdamParams)
    (gradImg : ℕ → (ιImg → ℝ) → (ιImg → ℝ)) (n : ℕ) (st : Optimization.AdamState ιImg) :
    varBayesImageRollout cfg gradImg n st = Optimization.adamRollout cfg gradImg n st := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [varBayesImageRollout, varBayesImageInnerStep,
      Optimization.adamRollout_succ, ih]
theorem varBayesPosRollout_eq_adamRollout {ιPos : Type*} (cfg : Optimization.AdamParams)
    (gradPos : ℕ → (ιPos → ℝ) → (ιPos → ℝ)) (n : ℕ) (st : Optimization.AdamState ιPos) :
    varBayesPosRollout cfg gradPos n st = Optimization.adamRollout cfg gradPos n st := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [varBayesPosRollout, varBayesPosInnerStep,
      Optimization.adamRollout_succ, ih]
/-- One outer blind variational Bayes step (`algo:var-bayes-principled-prior`,
`sections/4experiments.tex` L105): runs `nImg` inner image Adam updates at the scheduled learning
rate `viImageAdamParams outerStep` followed by `nPos` inner position Adam updates under `cfgPos`. -/
noncomputable def varBayesOuterStep {ιImg ιPos : Type*} (outerStep : ℕ)
    (cfgPos : Optimization.AdamParams) (nImg nPos : ℕ)
    (gradImg : ℕ → (ιImg → ℝ) → (ιPos → ℝ) → (ιImg → ℝ))
    (gradPos : ℕ → (ιImg → ℝ) → (ιPos → ℝ) → (ιPos → ℝ))
    (stImg : Optimization.AdamState ιImg) (stPos : Optimization.AdamState ιPos) :
    Optimization.AdamState ιImg × Optimization.AdamState ιPos :=
  let stImg' := varBayesImageRollout (viImageAdamParams outerStep)
    (fun k χ ↦ gradImg k χ stPos.params) nImg stImg
  (stImg', varBayesPosRollout cfgPos (fun k ρ ↦ gradPos k stImg'.params ρ) nPos stPos)
theorem varBayesOuterStep_secondMoment_nonneg {ιImg ιPos : Type*} (outerStep : ℕ)
    {cfgPos : Optimization.AdamParams} (hPos : cfgPos.IsAdmissible)
    (nImg nPos : ℕ) (gradImg : ℕ → (ιImg → ℝ) → (ιPos → ℝ) → (ιImg → ℝ))
    (gradPos : ℕ → (ιImg → ℝ) → (ιPos → ℝ) → (ιPos → ℝ))
    {stImg : Optimization.AdamState ιImg} {stPos : Optimization.AdamState ιPos}
    (hvImg : ∀ i, 0 ≤ stImg.secondMoment i) (hvPos : ∀ j, 0 ≤ stPos.secondMoment j) :
    let out := varBayesOuterStep outerStep cfgPos nImg nPos gradImg gradPos stImg stPos
    (∀ i, 0 ≤ out.1.secondMoment i) ∧ (∀ j, 0 ≤ out.2.secondMoment j) := by
  have hImg := viImageAdamParams_isAdmissible outerStep
  dsimp only [varBayesOuterStep]
  rw [varBayesImageRollout_eq_adamRollout, varBayesPosRollout_eq_adamRollout]
  exact ⟨fun i ↦ Optimization.adamRollout_secondMoment_nonneg _ _ _ _ i hImg.beta2_nonneg
      hImg.beta2_lt_one.le (hvImg i), fun j ↦ Optimization.adamRollout_secondMoment_nonneg
      _ _ _ _ j hPos.beta2_nonneg hPos.beta2_lt_one.le (hvPos j)⟩
theorem varBayesOuterStep_step_eq {ιImg ιPos : Type*} (outerStep : ℕ)
    (cfgPos : Optimization.AdamParams) (nImg nPos : ℕ)
    (gradImg : ℕ → (ιImg → ℝ) → (ιPos → ℝ) → (ιImg → ℝ))
    (gradPos : ℕ → (ιImg → ℝ) → (ιPos → ℝ) → (ιPos → ℝ))
    (stImg : Optimization.AdamState ιImg) (stPos : Optimization.AdamState ιPos) :
    let out := varBayesOuterStep outerStep cfgPos nImg nPos gradImg gradPos stImg stPos
    out.1.step = stImg.step + nImg ∧ out.2.step = stPos.step + nPos := by
  dsimp only [varBayesOuterStep]
  rw [varBayesImageRollout_eq_adamRollout, varBayesPosRollout_eq_adamRollout]
  exact ⟨Optimization.adamRollout_step _ _ _ _, Optimization.adamRollout_step _ _ _ _⟩
private lemma adamRollout_fixed_of_zero_grad {ι : Type*} (cfg : Optimization.AdamParams)
    (g : ℕ → (ι → ℝ) → (ι → ℝ)) (n : ℕ) (st : Optimization.AdamState ι)
    (hm : st.firstMoment = 0) (hg : ∀ k, g k st.params = 0) :
    (Optimization.adamRollout cfg g n st).params = st.params ∧
      (Optimization.adamRollout cfg g n st).firstMoment = 0 := by
  induction n with
  | zero => exact ⟨rfl, hm⟩
  | succ n ih =>
    rw [Optimization.adamRollout_succ]
    have hg0 : g (Optimization.adamRollout cfg g n st).step
        (Optimization.adamRollout cfg g n st).params = 0 := by rw [ih.1]; exact hg _
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · rw [Optimization.adamStep_params_of_zero _ _ _ i (congrFun ih.2 i) (congrFun hg0 i), ih.1]
    · exact Optimization.adamStep_firstMoment_of_zero _ _ _ i (congrFun ih.2 i) (congrFun hg0 i)
theorem varBayesOuterStep_fixed_of_zero_grad {ιImg ιPos : Type*} (outerStep : ℕ)
    (cfgPos : Optimization.AdamParams) (nImg nPos : ℕ)
    (gradImg : ℕ → (ιImg → ℝ) → (ιPos → ℝ) → (ιImg → ℝ))
    (gradPos : ℕ → (ιImg → ℝ) → (ιPos → ℝ) → (ιPos → ℝ))
    {stImg : Optimization.AdamState ιImg} {stPos : Optimization.AdamState ιPos}
    (hmImg : stImg.firstMoment = 0) (hmPos : stPos.firstMoment = 0)
    (hgImg : ∀ k, gradImg k stImg.params stPos.params = 0)
    (hgPos : ∀ k, gradPos k stImg.params stPos.params = 0) :
    let out := varBayesOuterStep outerStep cfgPos nImg nPos gradImg gradPos stImg stPos
    out.1.params = stImg.params ∧ out.2.params = stPos.params := by
  dsimp only [varBayesOuterStep]
  rw [varBayesImageRollout_eq_adamRollout, varBayesPosRollout_eq_adamRollout]
  have h1 := adamRollout_fixed_of_zero_grad (viImageAdamParams outerStep)
    (fun k χ ↦ gradImg k χ stPos.params) nImg stImg hmImg hgImg
  have h2 := adamRollout_fixed_of_zero_grad cfgPos (fun k ρ ↦ gradPos k (Optimization.adamRollout
      (viImageAdamParams outerStep) (fun k χ ↦ gradImg k χ stPos.params) nImg stImg).params ρ)
    nPos stPos hmPos (fun k ↦ by rw [h1.1]; exact hgPos k)
  exact ⟨h1.1, h2.1⟩

/-- First-step descent direction property of `varBayesOuterStep` initialized from zero moments
(`nImg = 1, nPos = 1`): every nonzero coordinate of the image and updated position gradients moves
strictly opposite to the gradient sign, scaled by `viCosineSchedule outerStep` and `cfgPos.lr`. -/
theorem varBayesOuterStep_one_one_init_descent_direction {ιImg ιPos : Type*} (outerStep : ℕ)
    {cfgPos : Optimization.AdamParams} (hPos : cfgPos.IsAdmissible)
    (gradImg : ℕ → (ιImg → ℝ) → (ιPos → ℝ) → (ιImg → ℝ))
    (gradPos : ℕ → (ιImg → ℝ) → (ιPos → ℝ) → (ιPos → ℝ))
    (χ₀ : ιImg → ℝ) (ρ₀ : ιPos → ℝ) :
    let out := varBayesOuterStep outerStep cfgPos 1 1 gradImg gradPos
      (Optimization.AdamState.init χ₀) (Optimization.AdamState.init ρ₀)
    (∀ i, gradImg 0 χ₀ ρ₀ i ≠ 0 →
      (out.1.params i - χ₀ i) * gradImg 0 χ₀ ρ₀ i < 0) ∧
    (∀ j, gradPos 0 out.1.params ρ₀ j ≠ 0 →
      (out.2.params j - ρ₀ j) * gradPos 0 out.1.params ρ₀ j < 0) := by
  have hImg := viImageAdamParams_isAdmissible outerStep
  dsimp only [varBayesOuterStep]
  rw [varBayesImageRollout_eq_adamRollout, varBayesPosRollout_eq_adamRollout]
  simp only [Optimization.adamRollout_succ, Optimization.adamRollout_zero,
    Optimization.AdamState.init_step, Optimization.AdamState.init_params]
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [Optimization.adamStep_init_params _ _ _ i hImg.beta1_lt_one.ne hImg.beta2_lt_one.ne]
    have hden : 0 < |gradImg 0 χ₀ ρ₀ i| + (viImageAdamParams outerStep).eps :=
      add_pos_of_nonneg_of_pos (abs_nonneg _) hImg.eps_pos
    have hsq : 0 < gradImg 0 χ₀ ρ₀ i ^ 2 := sq_pos_of_ne_zero hi
    have hval : (χ₀ i - (viImageAdamParams outerStep).lr *
        (gradImg 0 χ₀ ρ₀ i / (|gradImg 0 χ₀ ρ₀ i| + (viImageAdamParams outerStep).eps)) - χ₀ i) *
        gradImg 0 χ₀ ρ₀ i = -((viImageAdamParams outerStep).lr * gradImg 0 χ₀ ρ₀ i ^ 2 /
          (|gradImg 0 χ₀ ρ₀ i| + (viImageAdamParams outerStep).eps)) := by ring
    rw [hval, neg_lt_zero]; exact div_pos (mul_pos hImg.lr_pos hsq) hden
  · rw [Optimization.adamStep_init_params _ _ _ j hPos.beta1_lt_one.ne hPos.beta2_lt_one.ne]
    set g := gradPos 0 (Optimization.adamStep (viImageAdamParams outerStep)
      (Optimization.AdamState.init χ₀) (gradImg 0 χ₀ ρ₀)).params ρ₀ j
    have hden : 0 < |g| + cfgPos.eps := add_pos_of_nonneg_of_pos (abs_nonneg _) hPos.eps_pos
    have hsq : 0 < g ^ 2 := sq_pos_of_ne_zero hj
    have hval : (ρ₀ j - cfgPos.lr * (g / (|g| + cfgPos.eps)) - ρ₀ j) * g =
        -(cfgPos.lr * g ^ 2 / (|g| + cfgPos.eps)) := by ring
    rw [hval, neg_lt_zero]; exact div_pos (mul_pos hPos.lr_pos hsq) hden

/-- Inner gradient-descent step on the image block in blind RED-Diff. -/
def blindRedDiffImageInnerStep {ιImg : Type*} (τ : ℝ) (gradImg : (ιImg → ℝ) → (ιImg → ℝ))
    (x : ιImg → ℝ) : ιImg → ℝ := fun i ↦ x i - τ * gradImg x i

/-- Inner gradient-descent step on the position block in blind RED-Diff. -/
def blindRedDiffPosInnerStep {ιPos : Type*} (η : ℝ) (gradPos : (ιPos → ℝ) → (ιPos → ℝ))
    (r : ιPos → ℝ) : ιPos → ℝ := fun j ↦ r j - η * gradPos r j

/-- One outer alternating blind RED-Diff step consisting of `nImg` image steps and `nPos`
position steps (`algo:blind-red-diff`, `sections/95appendix.tex` L29–50). -/
def blindRedDiffStep {ιImg ιPos : Type*} (nImg nPos : ℕ) (τ η : ℝ) (gradImg : (ιImg → ℝ) →
    (ιPos → ℝ) → (ιImg → ℝ)) (gradPos : (ιImg → ℝ) → (ιPos → ℝ) → (ιPos → ℝ))
    (x : ιImg → ℝ) (r : ιPos → ℝ) : (ιImg → ℝ) × (ιPos → ℝ) :=
  let x' := (blindRedDiffImageInnerStep τ fun z ↦ gradImg z r)^[nImg] x
  (x', (blindRedDiffPosInnerStep η (gradPos x'))^[nPos] r)

theorem blindRedDiffStep_fixed_of_grad_zero {ιImg ιPos : Type*} (nImg nPos : ℕ) (τ η : ℝ)
    (gradImg : (ιImg → ℝ) → (ιPos → ℝ) → (ιImg → ℝ)) (gradPos : (ιImg → ℝ) → (ιPos → ℝ) →
    (ιPos → ℝ)) {x : ιImg → ℝ} {r : ιPos → ℝ} (hx : gradImg x r = 0) (hr : gradPos x r = 0) :
    blindRedDiffStep nImg nPos τ η gradImg gradPos x r = (x, r) := by
  rw [blindRedDiffStep, Function.iterate_fixed (by ext i; simp [blindRedDiffImageInnerStep, hx]),
    Function.iterate_fixed (by ext j; simp [blindRedDiffPosInnerStep, hr])]

/-- Exact fixed-point characterization of a `(1, 1)` blind RED-Diff step with nonzero step sizes. -/
theorem blindRedDiffStep_eq_self_iff {ιImg ιPos : Type*} {τ η : ℝ} (hτ : τ ≠ 0) (hη : η ≠ 0)
    (gradImg : (ιImg → ℝ) → (ιPos → ℝ) → (ιImg → ℝ))
    (gradPos : (ιImg → ℝ) → (ιPos → ℝ) → (ιPos → ℝ)) (x : ιImg → ℝ) (r : ιPos → ℝ) :
    blindRedDiffStep 1 1 τ η gradImg gradPos x r = (x, r) ↔
      gradImg x r = 0 ∧ gradPos x r = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hr⟩ ↦ blindRedDiffStep_fixed_of_grad_zero 1 1 τ η gradImg gradPos
    hx hr⟩
  simp only [blindRedDiffStep, Function.iterate_one, Prod.mk.injEq] at h
  have hx : gradImg x r = 0 := funext fun i ↦ by
    have hi := congrFun h.1 i
    simp only [blindRedDiffImageInnerStep, sub_eq_self, mul_eq_zero] at hi
    exact hi.resolve_left hτ
  have hr : gradPos x r = 0 := funext fun j ↦ by
    have hj := congrFun h.2 j; rw [h.1] at hj
    simp only [blindRedDiffPosInnerStep, sub_eq_self, mul_eq_zero] at hj
    exact hj.resolve_left hη
  exact ⟨hx, hr⟩

/-- Sufficient descent for one blind RED-Diff image inner gradient step on an $L$-smooth
Euclidean objective (`L > 0`, `0 < τ ≤ 1 / L`). -/
theorem blindRedDiffImageInnerStep_descent_of_hasLipschitzGrad {ιImg : Type*} [Fintype ιImg]
    {L τ : ℝ} (hL : 0 < L) (hτ0 : 0 < τ) (hτL : τ ≤ 1 / L)
    {f : EuclideanSpace ℝ ιImg → ℝ} {g : EuclideanSpace ℝ ιImg → EuclideanSpace ℝ ιImg}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x : EuclideanSpace ℝ ιImg) :
    let xNext : EuclideanSpace ℝ ιImg :=
      WithLp.toLp 2 (blindRedDiffImageInnerStep τ (fun z ↦ (g (WithLp.toLp 2 z)).ofLp) x.ofLp)
    f xNext ≤ f x - (τ / 2) * ‖g x‖ ^ 2 := by
  intro xNext
  have hdiff : xNext - x = (-τ) • g x := by
    apply PiLp.ext; intro i; simp [xNext, blindRedDiffImageInnerStep]
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x xNext
  rw [hdiff, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos hτ0, mul_pow] at hdesc
  have hτL' : τ * L ≤ 1 := (le_div_iff₀ hL).mp hτL
  have hquad : L / 2 * (τ ^ 2 * ‖g x‖ ^ 2) ≤ (τ / 2) * ‖g x‖ ^ 2 := by
    have hcoeff : L * τ ^ 2 ≤ τ := by nlinarith
    nlinarith [sq_nonneg ‖g x‖]
  linarith

end RedDiffEmMapAndAlgorithms

end Papers.arxiv_2509_25269
