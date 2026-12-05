module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "Solution Theory of
   Hamilton-Jacobi-Bellman Equations in Spectral Barron Spaces", arXiv:2503.18656,
   https://arxiv.org/abs/2503.18656. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18656.SpectralBarronOps
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Regularity, Differential Calculus, and Screened Poisson PDE in Spectral Barron Spaces

This module establishes pointwise regularity, Fréchet differentiability, Lipschitz bounds,
higher-order `C^k` regularity, Laplacian formulas, and the classical screened Poisson PDE
identities for functions in the real spectral Barron spaces `𝓑ˢ(ℝᵈ)` of Ye Feng and Jianfeng Lu,
*Solution Theory of Hamilton-Jacobi-Bellman Equations in Spectral Barron Spaces*
(`arXiv:2503.18656`).

All proofs use standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_18656.BarronSpace.continuous_eval` and
  `Papers.arxiv_2503_18656.BarronSpace.tendsto_eval_cocompact`: continuity and
  Riemann-Lebesgue decay at infinity (`s ≥ 0`).
* `Papers.arxiv_2503_18656.BarronSpace.hasFDerivAt_eval`, `fderiv_eval_apply`,
  `fderiv_eval_single`, `norm_fderiv_eval_le`, `lipschitzWith_eval`, and
  `lipschitzWith_vecEval`: first Fréchet derivative and sharp Lipschitz bounds.
* `Papers.arxiv_2503_18656.BarronSpace.contDiff_eval_nat`, `iterPartialDeriv`,
  `hat_iterPartialDeriv_ae`, `iteratedFDeriv_eval_single`, `norm_iterPartialDeriv_le`:
  higher-order `C^k` regularity and multi-index partial derivatives.
* `Papers.arxiv_2503_18656.laplacian`, `BarronSpace.fderiv_fderiv_eval_single`,
  `BarronSpace.norm_fderiv_fderiv_eval_le`, `BarronSpace.laplacian_eval`,
  `BarronSpace.laplacian_eval_integral`: second derivatives and classical Laplacian.
* `Papers.arxiv_2503_18656.BarronSpace.resolventTwoCLM_pde`, `resolventOneCLM_pde`, and
  `resolventTwoCLM_apply_screenedLaplacian`: classical screened Poisson PDE identities.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_18656

open MeasureTheory Filter Topology Real Complex
open scoped ENNReal NNReal RealInnerProductSpace BigOperators FourierTransform

/-- Classical Laplacian `Δf(x) = ∑ᵢ ∂ᵢ² f(x)` on `ℝᵈ`. -/
def laplacian {d : ℕ} (f : Euc d → ℝ) (x : Euc d) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)

/-- Definitional unfolding of `laplacian`. -/
theorem laplacian_def {d : ℕ} (f : Euc d → ℝ) (x : Euc d) :
    laplacian f x =
      ∑ i : Fin d,
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  unfold laplacian; rfl

namespace BarronSpace

variable {d : ℕ}

/-! ### Continuity and Riemann-Lebesgue Decay -/

/-- Pointwise evaluation `u.eval : ℝᵈ → ℝ` is continuous for every `u ∈ 𝓑ˢ(ℝᵈ)` with `s ≥ 0`. -/
theorem continuous_eval {s : ℝ} (hs : 0 ≤ s) (u : BarronSpace d s) : Continuous u.eval := by
  have hF : Continuous fun x : Euc d ↦
      ∫ ξ : Euc d, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun ξ : Euc d ↦ ‖u.hat ξ‖) ?_ ?_ (integrable_hat hs u).norm ?_
    · intro x
      exact (integrable_exp_mul_hat hs u x).aestronglyMeasurable
    · intro x
      refine Filter.Eventually.of_forall fun ξ ↦ ?_
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    · refine Filter.Eventually.of_forall fun ξ ↦ ?_
      exact (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
        continuous_const
  have heq : u.eval = fun x : Euc d ↦
      (∫ ξ : Euc d, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ).re :=
    funext fun x ↦ eval_def u x
  rw [heq]
  exact Complex.continuous_re.comp hF

/-- Riemann-Lebesgue lemma for spectral Barron functions (`s ≥ 0`): `u.eval x → 0` as
`‖x‖ → ∞`. -/
theorem tendsto_eval_cocompact {s : ℝ} (hs : 0 ≤ s) (u : BarronSpace d s) :
    Filter.Tendsto u.eval (Filter.cocompact (Euc d)) (𝓝 0) := by
  have hc : -(2 * Real.pi)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  let e : Euc d ≃ₜ Euc d := Homeomorph.smulOfNeZero (-(2 * Real.pi)⁻¹) hc
  have hrl := (tendsto_integral_exp_inner_smul_cocompact u.hat).comp
    e.isClosedEmbedding.tendsto_cocompact
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hrl
  rw [Complex.zero_re] at hre
  refine hre.congr fun x ↦ ?_
  change (∫ ξ : Euc d, Real.fourierChar (-⟪ξ, e x⟫) • u.hat ξ).re = u.eval x
  rw [← Complex.ofReal_re (u.eval x), ofReal_eval hs u x]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [e]
  rw [Circle.smul_def, Real.fourierChar_apply]
  congr 1
  rw [Homeomorph.smulOfNeZero_apply, inner_smul_right, neg_mul, neg_neg, real_inner_comm]
  congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  push_cast
  field_simp [hpi]

/-! ### First Fréchet Derivative and Sharp Lipschitz Bounds -/

/-- Auxiliary Fréchet derivative of the oscillatory integrand `x ↦ e^{i ⟨x, ξ⟩} u.hat ξ`. -/
private theorem hasFDerivAt_exp_inner_mul {s : ℝ} (u : BarronSpace d s) (x ξ : Euc d) :
    HasFDerivAt (fun y : Euc d ↦ Complex.exp (Complex.I * (⟪y, ξ⟫ : ℂ)) * u.hat ξ)
      ((innerSL ℝ ξ).smulRight
        (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * Complex.I * u.hat ξ)) x := by
  have hlin : HasFDerivAt (fun y : Euc d ↦ ⟪y, ξ⟫) (innerSL ℝ ξ) x := by
    have h := (innerSL ℝ ξ).hasFDerivAt (x := x)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    exact real_inner_comm ξ y
  have hofR : HasFDerivAt (fun y : Euc d ↦ (⟪y, ξ⟫ : ℂ))
      (Complex.ofRealCLM.comp (innerSL ℝ ξ)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hlin
  have hI := (hasFDerivAt_const Complex.I x).mul hofR
  have hexp := ((Complex.hasDerivAt_exp (Complex.I * (⟪x, ξ⟫ : ℂ))).hasFDerivAt.restrictScalars
    ℝ).comp x hI
  have hmul := hexp.mul_const (u.hat ξ)
  have hder : u.hat ξ •
      ((ContinuousLinearMap.toSpanSingleton ℂ
        (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)))).restrictScalars ℝ).comp
        (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ ξ)) + (⟪x, ξ⟫ : ℂ) • 0) =
      (innerSL ℝ ξ).smulRight
        (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * Complex.I * u.hat ξ) := by
    ext v
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, smul_zero, add_zero, Complex.real_smul,
      smul_eq_mul]
    ring
  rw [← hder]
  exact hmul

/-- Auxiliary integrable bound `‖ξ‖ * ‖u.hat ξ‖ ≤ ‖u.hat ξ‖ * (1 + ‖ξ‖)^(s+1)` for `s ≥ 0`. -/
private theorem norm_mul_norm_hat_le_weight {s : ℝ} (hs : 0 ≤ s) (u : BarronSpace d (s + 1))
    (ξ : Euc d) : ‖ξ‖ * ‖u.hat ξ‖ ≤ ‖u.hat ξ‖ * (1 + ‖ξ‖) ^ (s + 1) := by
  have hw : 1 + ‖ξ‖ ≤ (1 + ‖ξ‖) ^ (s + 1) := by
    calc 1 + ‖ξ‖ = (1 + ‖ξ‖) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 + ‖ξ‖) ^ (s + 1) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm ξ) (by linarith)
  have hξ : ‖ξ‖ ≤ (1 + ‖ξ‖) ^ (s + 1) := le_trans (by linarith) hw
  calc ‖ξ‖ * ‖u.hat ξ‖ = ‖u.hat ξ‖ * ‖ξ‖ := mul_comm _ _
    _ ≤ ‖u.hat ξ‖ * (1 + ‖ξ‖) ^ (s + 1) :=
        mul_le_mul_of_nonneg_left hξ (norm_nonneg _)

/-- Auxiliary measurability of `ξ ↦ (innerSL ℝ ξ).smulRight (e^{i⟨x,ξ⟩} i u.hat ξ)`. -/
private theorem aestronglyMeasurable_fderiv_integrand {s : ℝ} (u : BarronSpace d s) (x : Euc d) :
    AEStronglyMeasurable (fun ξ : Euc d ↦ (innerSL ℝ ξ).smulRight
      (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * Complex.I * u.hat ξ)) volume := by
  have h1 : Continuous fun ξ : Euc d ↦ Complex.ofRealCLM.comp (innerSL ℝ ξ) :=
    (ContinuousLinearMap.compL ℝ (Euc d) ℝ ℂ Complex.ofRealCLM).continuous.comp
      (innerSL ℝ : Euc d →L[ℝ] _).continuous
  have h2 : AEStronglyMeasurable
      (fun ξ : Euc d ↦ Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * Complex.I * u.hat ξ) volume :=
    ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).mul continuous_const).aestronglyMeasurable.mul
      (aestronglyMeasurable_hat u)
  refine (h2.smul h1.aestronglyMeasurable).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  ext v
  change (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * Complex.I * u.hat ξ) * (⟪ξ, v⟫ : ℂ) = _
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Complex.real_smul]
  ring

/-- Auxiliary complex Fréchet derivative of `x ↦ (u.eval x : ℂ)` under the integral sign. -/
private theorem hasFDerivAt_ofReal_eval {s : ℝ} (hs : 0 ≤ s) (u : BarronSpace d (s + 1))
    (x : Euc d) :
    HasFDerivAt (fun y : Euc d ↦ (u.eval y : ℂ))
      (∫ ξ : Euc d, (innerSL ℝ ξ).smulRight
        (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * Complex.I * u.hat ξ)) x := by
  let F : Euc d → Euc d → ℂ := fun y ξ ↦ Complex.exp (Complex.I * (⟪y, ξ⟫ : ℂ)) * u.hat ξ
  let F' : Euc d → Euc d → (Euc d →L[ℝ] ℂ) := fun y ξ ↦
    (innerSL ℝ ξ).smulRight (Complex.exp (Complex.I * (⟪y, ξ⟫ : ℂ)) * Complex.I * u.hat ξ)
  have hheq : (fun y : Euc d ↦ (u.eval y : ℂ)) = fun y ↦ ∫ ξ : Euc d, F y ξ :=
    funext fun y ↦ ofReal_eval (by linarith : 0 ≤ s + 1) u y
  rw [hheq]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (F := F) (F' := F')
    (s := Set.univ) Filter.univ_mem ?_ ?_ (aestronglyMeasurable_fderiv_integrand u x) ?_
    (integrable_norm_hat_mul_weight u) ?_
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    exact (integrable_exp_mul_hat (by linarith : 0 ≤ s + 1) u y).aestronglyMeasurable
  · exact integrable_exp_mul_hat (by linarith : 0 ≤ s + 1) u x
  · refine Filter.Eventually.of_forall fun ξ y _ ↦ ?_
    calc ‖F' y ξ‖
        = ‖innerSL ℝ ξ‖ * ‖Complex.exp (Complex.I * (⟪y, ξ⟫ : ℂ)) * Complex.I * u.hat ξ‖ :=
          ContinuousLinearMap.norm_smulRight_apply _ _
      _ ≤ ‖ξ‖ * ‖u.hat ξ‖ := by
          rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
            Complex.norm_I, one_mul]
          exact mul_le_mul_of_nonneg_right (innerSL_apply_norm (𝕜 := ℝ) ξ).le (norm_nonneg _)
      _ ≤ ‖u.hat ξ‖ * (1 + ‖ξ‖) ^ (s + 1) := norm_mul_norm_hat_le_weight hs u ξ
  · refine Filter.Eventually.of_forall fun ξ y _ ↦ ?_
    exact hasFDerivAt_exp_inner_mul u y ξ

/-- Auxiliary integrability of the derivative integrand `ξ ↦ F' x ξ`. -/
private theorem integrable_fderiv_integrand {s : ℝ} (hs : 0 ≤ s) (u : BarronSpace d (s + 1))
    (x : Euc d) :
    Integrable (fun ξ : Euc d ↦ (innerSL ℝ ξ).smulRight
      (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * Complex.I * u.hat ξ)) := by
  refine (integrable_norm_hat_mul_weight u).mono' (aestronglyMeasurable_fderiv_integrand u x)
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  calc ‖(innerSL ℝ ξ).smulRight
          (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * Complex.I * u.hat ξ)‖
      = ‖innerSL ℝ ξ‖ * ‖Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * Complex.I * u.hat ξ‖ :=
        ContinuousLinearMap.norm_smulRight_apply _ _
    _ ≤ ‖ξ‖ * ‖u.hat ξ‖ := by
        rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
          Complex.norm_I, one_mul]
        exact mul_le_mul_of_nonneg_right (innerSL_apply_norm (𝕜 := ℝ) ξ).le (norm_nonneg _)
    _ ≤ ‖u.hat ξ‖ * (1 + ‖ξ‖) ^ (s + 1) := norm_mul_norm_hat_le_weight hs u ξ

/-- Auxiliary integral formula for the directional derivative `(fderiv ℝ u.eval x v : ℂ)`. -/
private theorem integral_fderiv_apply {s : ℝ} (hs : 0 ≤ s) (u : BarronSpace d (s + 1))
    (x v : Euc d) :
    (∫ ξ : Euc d, (innerSL ℝ ξ).smulRight
      (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * Complex.I * u.hat ξ)) v =
      ∑ i : Fin d, (v.ofLp i : ℂ) * ((partialDerivCLM (s := s) i u).eval x : ℂ) := by
  have hint := integrable_fderiv_integrand hs u x
  rw [ContinuousLinearMap.integral_apply hint v]
  have hcoord : ∀ ξ : Euc d,
      ((innerSL ℝ ξ).smulRight
        (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * Complex.I * u.hat ξ)) v =
      ∑ i : Fin d, (v.ofLp i : ℂ) *
        (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * (Complex.I * (ξ.ofLp i : ℂ) * u.hat ξ)) := by
    intro ξ
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Complex.real_smul,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [hcoord]
  have hint_term : ∀ i : Fin d, Integrable (fun ξ : Euc d ↦
      (v.ofLp i : ℂ) * (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) *
        (Complex.I * (ξ.ofLp i : ℂ) * u.hat ξ))) := by
    intro i
    have hpd := integrable_exp_mul_hat hs (partialDerivCLM (s := s) i u) x
    refine (hpd.const_mul (v.ofLp i : ℂ)).congr ?_
    filter_upwards [hat_partialDerivCLM_ae i u] with ξ hξ
    rw [hξ]
  rw [integral_finsetSum _ fun i _ ↦ hint_term i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, ofReal_eval hs]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hat_partialDerivCLM_ae i u] with ξ hξ
  rw [hξ]

/-- Fréchet differentiability of `u.eval` for `u ∈ 𝓑^{s+1}(ℝᵈ)` (`s ≥ 0`), with gradient given
by the spectral partial derivatives `partialDerivCLM i u`. -/
theorem hasFDerivAt_eval {s : ℝ} (hs : 0 ≤ s) (u : BarronSpace d (s + 1)) (x : Euc d) :
    HasFDerivAt u.eval
      (∑ i : Fin d, ((partialDerivCLM (s := s) i u).eval x) • (EuclideanSpace.proj (𝕜 := ℝ) i))
      x := by
  have hcomp := Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_ofReal_eval hs u x)
  have heq : (⇑Complex.reCLM ∘ fun y : Euc d ↦ (u.eval y : ℂ)) = u.eval :=
    funext fun y ↦ Complex.ofReal_re (u.eval y)
  rw [heq] at hcomp
  have hder : Complex.reCLM.comp
      (∫ ξ : Euc d, (innerSL ℝ ξ).smulRight
        (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * Complex.I * u.hat ξ)) =
      ∑ i : Fin d, ((partialDerivCLM (s := s) i u).eval x) •
        (EuclideanSpace.proj (𝕜 := ℝ) i) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, sum_apply, smul_apply,
      EuclideanSpace.coe_proj, smul_eq_mul]
    rw [integral_fderiv_apply hs u x v, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  rw [← hder]
  exact hcomp

/-- Explicit directional derivative formula for `u.eval` (`u ∈ 𝓑^{s+1}(ℝᵈ)`, `s ≥ 0`). -/
theorem fderiv_eval_apply {s : ℝ} (hs : 0 ≤ s) (u : BarronSpace d (s + 1)) (x v : Euc d) :
    fderiv ℝ u.eval x v = ∑ i : Fin d, v.ofLp i * (partialDerivCLM (s := s) i u).eval x := by
  rw [(hasFDerivAt_eval hs u x).fderiv]
  simp only [sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Coordinate partial derivative `∂ᵢ(u.eval)(x) = (partialDerivCLM i u).eval x`. -/
theorem fderiv_eval_single {s : ℝ} (hs : 0 ≤ s) (u : BarronSpace d (s + 1)) (x : Euc d)
    (i : Fin d) :
    fderiv ℝ u.eval x (EuclideanSpace.single i 1) = (partialDerivCLM (s := s) i u).eval x := by
  rw [fderiv_eval_apply hs u x (EuclideanSpace.single i 1)]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Sharp gradient norm bound `‖∇(u.eval)(x)‖ ≤ ‖u‖_{𝓑^{s+1}}` for `s ≥ 0`. -/
theorem norm_fderiv_eval_le {s : ℝ} (hs : 0 ≤ s) (u : BarronSpace d (s + 1)) (x : Euc d) :
    ‖fderiv ℝ u.eval x‖ ≤ ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v ↦ ?_
  have hre : (fderiv ℝ u.eval x v : ℂ) =
      (∫ ξ : Euc d, (innerSL ℝ ξ).smulRight
        (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * Complex.I * u.hat ξ)) v := by
    rw [fderiv_eval_apply hs u x v, integral_fderiv_apply hs u x v]
    push_cast
    rfl
  rw [← Complex.norm_real, hre,
    ContinuousLinearMap.integral_apply (integrable_fderiv_integrand hs u x) v]
  calc ‖∫ ξ : Euc d, ((innerSL ℝ ξ).smulRight
          (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * Complex.I * u.hat ξ)) v‖
      ≤ ∫ ξ : Euc d, ‖((innerSL ℝ ξ).smulRight
          (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * Complex.I * u.hat ξ)) v‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : Euc d, ‖v‖ * (‖u.hat ξ‖ * (1 + ‖ξ‖) ^ (s + 1)) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((integrable_norm_hat_mul_weight u).const_mul ‖v‖)
          (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [ContinuousLinearMap.smulRight_apply, norm_smul, innerSL_apply_apply,
          Real.norm_eq_abs, norm_mul, norm_mul, mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_I, one_mul]
        calc |⟪ξ, v⟫| * ‖u.hat ξ‖
            ≤ (‖ξ‖ * ‖v‖) * ‖u.hat ξ‖ :=
              mul_le_mul_of_nonneg_right (abs_real_inner_le_norm ξ v) (norm_nonneg _)
          _ = ‖v‖ * (‖ξ‖ * ‖u.hat ξ‖) := by ring
          _ ≤ ‖v‖ * (‖u.hat ξ‖ * (1 + ‖ξ‖) ^ (s + 1)) :=
              mul_le_mul_of_nonneg_left (norm_mul_norm_hat_le_weight hs u ξ) (norm_nonneg v)
    _ = ‖u‖ * ‖v‖ := by
        rw [integral_const_mul, ← norm_eq_integral, mul_comm]

/-- Gradient norm bound `‖∇(u.eval)(x)‖ ≤ ‖u‖_{𝓑ˢ}` for `s ≥ 1`. -/
theorem norm_fderiv_eval_le_of_one_le {s : ℝ} (hs : 1 ≤ s) (u : BarronSpace d s) (x : Euc d) :
    ‖fderiv ℝ u.eval x‖ ≤ ‖u‖ := by
  let u' : BarronSpace d (0 + 1) := embedCLM (by linarith : (0 : ℝ) + 1 ≤ s) u
  have heq : u.eval = u'.eval :=
    funext fun y ↦ (eval_embedCLM (zero_le_one.trans hs) _ u y).symm
  rw [heq]
  exact (norm_fderiv_eval_le le_rfl u' x).trans (norm_embedCLM_le _ u)

/-- Sharp global Lipschitz bound for `u.eval` with constant `‖u‖` (`u ∈ 𝓑^{s+1}(ℝᵈ)`, `s ≥ 0`). -/
theorem lipschitzWith_eval {s : ℝ} (hs : 0 ≤ s) (u : BarronSpace d (s + 1)) :
    LipschitzWith ⟨‖u‖, norm_nonneg u⟩ u.eval := by
  refine lipschitzWith_of_nnNorm_fderiv_le (fun x ↦ (hasFDerivAt_eval hs u x).differentiableAt)
    fun x ↦ ?_
  exact NNReal.coe_le_coe.mp (norm_fderiv_eval_le hs u x)

/-- Global Lipschitz bound for `u.eval` with constant `‖u‖` for `s ≥ 1`. -/
theorem lipschitzWith_eval_of_one_le {s : ℝ} (hs : 1 ≤ s) (u : BarronSpace d s) :
    LipschitzWith ⟨‖u‖, norm_nonneg u⟩ u.eval := by
  let u' : BarronSpace d (0 + 1) := embedCLM (by linarith : (0 : ℝ) + 1 ≤ s) u
  have heq : u.eval = u'.eval :=
    funext fun y ↦ (eval_embedCLM (zero_le_one.trans hs) _ u y).symm
  rw [heq]
  exact (lipschitzWith_eval le_rfl u').weaken (by
    change ‖u'‖ ≤ ‖u‖
    exact norm_embedCLM_le _ u)

/-- Global Lipschitz bound for vector-valued spectral Barron functions `vecEval b` (`s ≥ 1`)
with constant `vecNorm b`. -/
theorem lipschitzWith_vecEval {d m : ℕ} {s : ℝ} (hs : 1 ≤ s) (b : Fin m → BarronSpace d s) :
    LipschitzWith ⟨vecNorm b, vecNorm_nonneg b⟩ (vecEval b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  change dist (vecEval b x) (vecEval b y) ≤ vecNorm b * dist x y
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin m, ‖(vecEval b x - vecEval b y).ofLp i‖ ^ 2 ≤
      (∑ i : Fin m, ‖(vecEval b x - vecEval b y).ofLp i‖) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
  have hsqrt : Real.sqrt (∑ i : Fin m, ‖(vecEval b x - vecEval b y).ofLp i‖ ^ 2) ≤
      ∑ i : Fin m, ‖(vecEval b x - vecEval b y).ofLp i‖ := by
    calc Real.sqrt (∑ i : Fin m, ‖(vecEval b x - vecEval b y).ofLp i‖ ^ 2)
        ≤ Real.sqrt ((∑ i : Fin m, ‖(vecEval b x - vecEval b y).ofLp i‖) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = ∑ i : Fin m, ‖(vecEval b x - vecEval b y).ofLp i‖ :=
          Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  calc Real.sqrt (∑ i : Fin m, ‖(vecEval b x - vecEval b y).ofLp i‖ ^ 2)
      ≤ ∑ i : Fin m, ‖(vecEval b x - vecEval b y).ofLp i‖ := hsqrt
    _ = ∑ i : Fin m, dist ((b i).eval x) ((b i).eval y) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PiLp.sub_apply, vecEval_ofLp, vecEval_ofLp, dist_eq_norm]
    _ ≤ ∑ i : Fin m, ‖b i‖ * dist x y :=
        Finset.sum_le_sum fun i _ ↦ (lipschitzWith_eval_of_one_le hs (b i)).dist_le_mul x y
    _ = vecNorm b * dist x y := by rw [← Finset.sum_mul, vecNorm_def]

/-! ### Higher `C^k` Regularity and Multi-Index Partial Derivatives -/

/-- Every spectral Barron function `u ∈ 𝓑ˢ(ℝᵈ)` with `k ≤ s` is `C^k`-smooth (`ContDiff ℝ k`). -/
theorem contDiff_eval_nat (k : ℕ) {s : ℝ} (hs : (k : ℝ) ≤ s) (u : BarronSpace d s) :
    ContDiff ℝ k u.eval := by
  induction k generalizing s with
  | zero =>
      exact contDiff_zero.mpr (continuous_eval (by simpa using hs) u)
  | succ k ih =>
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hs' : (k : ℝ) ≤ s - 1 := by
        push_cast at hs
        linarith
      let u' : BarronSpace d ((s - 1) + 1) := embedCLM (by linarith : (s - 1) + 1 ≤ s) u
      have heq : u.eval = u'.eval :=
        funext fun x ↦ (eval_embedCLM (by linarith : 0 ≤ s) _ u x).symm
      rw [heq]
      have hsucc : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by
        norm_cast
      rw [hsucc, contDiff_succ_iff_fderiv_apply]
      refine ⟨fun x ↦ (hasFDerivAt_eval (hk_nonneg.trans hs') u' x).differentiableAt,
        by simp, fun v ↦ ?_⟩
      have hf : (fun x : Euc d ↦ fderiv ℝ u'.eval x v) =
          fun x ↦ ∑ i : Fin d, v.ofLp i * (partialDerivCLM (s := s - 1) i u').eval x :=
        funext fun x ↦ fderiv_eval_apply (hk_nonneg.trans hs') u' x v
      rw [hf]
      exact ContDiff.sum fun i _ ↦ contDiff_const.mul (ih hs' (partialDerivCLM (s := s - 1) i u'))

/-- Iterated spectral partial derivative `∂_{α(0)} ⋯ ∂_{α(r-1)} : 𝓑^{s+r}(ℝᵈ) → 𝓑ˢ(ℝᵈ)`. -/
def iterPartialDeriv {s : ℝ} : ∀ {r : ℕ}, (Fin r → Fin d) →
    BarronSpace d (s + r) → BarronSpace d s
  | 0, _, u => embedCLM (by simp : s ≤ s + (0 : ℕ)) u
  | r + 1, α, u =>
      partialDerivCLM (s := s) (α 0)
        (iterPartialDeriv (s := s + 1) (Fin.tail α)
          (embedCLM (by push_cast; linarith : (s + 1) + (r : ℝ) ≤ s + ((r + 1 : ℕ) : ℝ)) u))

/-- Fourier transform of `iterPartialDeriv α u` is `(∏ j, i ξ_{α j}) * u.hat ξ` a.e. -/
theorem hat_iterPartialDeriv_ae {s : ℝ} : ∀ {r : ℕ} (α : Fin r → Fin d) (u : BarronSpace d (s + r)),
    (iterPartialDeriv (s := s) α u).hat =ᵐ[volume]
      fun ξ : Euc d ↦ (∏ j : Fin r, (Complex.I * (ξ.ofLp (α j) : ℂ))) * u.hat ξ
  | 0, α, u => by
      simp only [iterPartialDeriv, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      exact hat_embedCLM_ae _ u
  | r + 1, α, u => by
      simp only [iterPartialDeriv]
      let u' := embedCLM (by push_cast; linarith : (s + 1) + (r : ℝ) ≤ s + ((r + 1 : ℕ) : ℝ)) u
      have h1 := hat_partialDerivCLM_ae (s := s) (α 0)
        (iterPartialDeriv (s := s + 1) (Fin.tail α) u')
      have h2 := hat_iterPartialDeriv_ae (s := s + 1) (Fin.tail α) u'
      have h3 := hat_embedCLM_ae
        (by push_cast; linarith : (s + 1) + (r : ℝ) ≤ s + ((r + 1 : ℕ) : ℝ)) u
      filter_upwards [h1, h2, h3] with ξ hξ1 hξ2 hξ3
      rw [hξ1, hξ2, hξ3, Fin.prod_univ_succ]
      simp only [Fin.tail]
      ring

/-- Norm contraction `‖iterPartialDeriv α u‖ ≤ ‖u‖`. -/
theorem norm_iterPartialDeriv_le {s : ℝ} : ∀ {r : ℕ} (α : Fin r → Fin d)
    (u : BarronSpace d (s + r)), ‖iterPartialDeriv (s := s) α u‖ ≤ ‖u‖
  | 0, _, u => by
      simp only [iterPartialDeriv]
      exact norm_embedCLM_le _ u
  | r + 1, α, u => by
      simp only [iterPartialDeriv]
      calc ‖partialDerivCLM (s := s) (α 0)
              (iterPartialDeriv (s := s + 1) (Fin.tail α)
                (embedCLM (by push_cast; linarith) u))‖
          ≤ ‖iterPartialDeriv (s := s + 1) (Fin.tail α)
              (embedCLM (by push_cast; linarith) u)‖ := norm_partialDerivCLM_le _ _
        _ ≤ ‖embedCLM (by push_cast; linarith : (s + 1) + (r : ℝ) ≤ s + ((r + 1 : ℕ) : ℝ)) u‖ :=
            norm_iterPartialDeriv_le (s := s + 1) (Fin.tail α) _
        _ ≤ ‖u‖ := norm_embedCLM_le _ u

/-- Iterated Fréchet derivative of `u.eval` along standard basis vectors equals evaluation of
`iterPartialDeriv`. -/
theorem iteratedFDeriv_eval_single {s : ℝ} (hs : 0 ≤ s) :
    ∀ {r : ℕ} (α : Fin r → Fin d) (u : BarronSpace d (s + r)) (x : Euc d),
      iteratedFDeriv ℝ r u.eval x (fun j ↦ EuclideanSpace.single (α j) 1) =
        (iterPartialDeriv (s := s) α u).eval x
  | 0, _, u, x => by
      simp only [iteratedFDeriv_zero_apply, iterPartialDeriv]
      rw [eval_embedCLM (add_nonneg hs (Nat.cast_nonneg 0))]
  | r + 1, α, u, x => by
      let u' : BarronSpace d ((s + 1) + r) :=
        embedCLM (by push_cast; linarith : (s + 1) + (r : ℝ) ≤ s + ((r + 1 : ℕ) : ℝ)) u
      have heq : u.eval = u'.eval :=
        funext fun y ↦ (eval_embedCLM (add_nonneg hs (Nat.cast_nonneg (r + 1))) _ u y).symm
      have hcd : ContDiff ℝ (r + 1) u'.eval :=
        contDiff_eval_nat (r + 1) (by push_cast; linarith) u'
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ r u'.eval) x :=
        (hcd.differentiable_iteratedFDeriv (by norm_cast; exact Nat.lt_succ_self r)) x
      rw [heq, hdiff.iteratedFDeriv_succ_apply_left']
      have htail : (fun y : Euc d ↦
          iteratedFDeriv ℝ r u'.eval y (Fin.tail fun j ↦ EuclideanSpace.single (α j) 1)) =
          (iterPartialDeriv (s := s + 1) (Fin.tail α) u').eval := by
        ext y
        exact iteratedFDeriv_eval_single (by linarith : 0 ≤ s + 1) (Fin.tail α) u' y
      rw [htail, fderiv_eval_single hs]
      rfl

/-! ### Second Fréchet Derivative and Classical Laplacian -/

/-- Second Fréchet derivative of `u.eval` for `u ∈ 𝓑^{s+2}(ℝᵈ)` (`s ≥ 0`), evaluated on
directions `v, w ∈ ℝᵈ`. -/
theorem fderiv_fderiv_eval_apply {s : ℝ} (hs : 0 ≤ s) (u : BarronSpace d (s + 2))
    (x v w : Euc d) :
    fderiv ℝ (fderiv ℝ u.eval) x v w =
      ∑ i : Fin d, ∑ j : Fin d, v.ofLp i * w.ofLp j *
        (partialDerivCLM (s := s) i
          (partialDerivCLM (s := s + 1) j (embedCLM (by linarith) u))).eval x := by
  let u' : BarronSpace d ((s + 1) + 1) := embedCLM (by linarith : (s + 1) + 1 ≤ s + 2) u
  have heq : u.eval = u'.eval :=
    funext fun y ↦ (eval_embedCLM (by linarith : 0 ≤ s + 2) _ u y).symm
  have hfd : fderiv ℝ u.eval = fun y ↦
      ∑ j : Fin d,
        ((partialDerivCLM (s := s + 1) j u').eval y) • (EuclideanSpace.proj (𝕜 := ℝ) j) := by
    ext y z
    rw [heq, (hasFDerivAt_eval (by linarith : 0 ≤ s + 1) u' y).fderiv]
  have hderiv : HasFDerivAt (fderiv ℝ u.eval)
      (∑ j : Fin d,
        (∑ i : Fin d,
          ((partialDerivCLM (s := s) i (partialDerivCLM (s := s + 1) j u')).eval x) •
            (EuclideanSpace.proj (𝕜 := ℝ) i)).smulRight (EuclideanSpace.proj (𝕜 := ℝ) j)) x := by
    rw [hfd]
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    exact (hasFDerivAt_eval hs (partialDerivCLM (s := s + 1) j u') x).smul_const
      (EuclideanSpace.proj (𝕜 := ℝ) j)
  rw [hderiv.fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, EuclideanSpace.coe_proj,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Second coordinate partial derivative of `u.eval` (`u ∈ 𝓑^{s+2}(ℝᵈ)`, `s ≥ 0`). -/
theorem fderiv_fderiv_eval_single {s : ℝ} (hs : 0 ≤ s) (u : BarronSpace d (s + 2)) (x : Euc d)
    (i j : Fin d) :
    fderiv ℝ (fderiv ℝ u.eval) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      (partialDerivCLM (s := s) i
        (partialDerivCLM (s := s + 1) j (embedCLM (by linarith) u))).eval x := by
  rw [fderiv_fderiv_eval_apply hs u x]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro k _ hki
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [hki]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Auxiliary integral formula for the second directional derivative `(D²(u.eval)(x)(v, w) : ℂ)`. -/
private theorem ofReal_fderiv_fderiv_eval_apply {s : ℝ} (hs : 0 ≤ s) (u : BarronSpace d (s + 2))
    (x v w : Euc d) :
    ((fderiv ℝ (fderiv ℝ u.eval) x v w : ℝ) : ℂ) =
      ∫ ξ : Euc d, -((⟪v, ξ⟫ : ℂ) * (⟪w, ξ⟫ : ℂ)) *
        Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ := by
  let u' : BarronSpace d ((s + 1) + 1) := embedCLM (by linarith : (s + 1) + 1 ≤ s + 2) u
  rw [fderiv_fderiv_eval_apply hs u x v w]
  push_cast
  have hterm : ∀ i j : Fin d,
      (v.ofLp i : ℂ) * (w.ofLp j : ℂ) *
        ((partialDerivCLM (s := s) i (partialDerivCLM (s := s + 1) j u')).eval x : ℂ) =
      ∫ ξ : Euc d, (v.ofLp i : ℂ) * (w.ofLp j : ℂ) *
        (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) *
          (Complex.I * (ξ.ofLp i : ℂ) * (Complex.I * (ξ.ofLp j : ℂ) * u.hat ξ))) := by
    intro i j
    rw [ofReal_eval hs, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hat_partialDerivCLM_ae i (partialDerivCLM (s := s + 1) j u'),
      hat_partialDerivCLM_ae j u', hat_embedCLM_ae (by linarith : (s + 1) + 1 ≤ s + 2) u] with
      ξ h1 h2 h3
    rw [h1, h2, h3]
  have hint_ij : ∀ i j : Fin d, Integrable (fun ξ : Euc d ↦
      (v.ofLp i : ℂ) * (w.ofLp j : ℂ) *
        (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) *
          (Complex.I * (ξ.ofLp i : ℂ) * (Complex.I * (ξ.ofLp j : ℂ) * u.hat ξ)))) := by
    intro i j
    have hpd := integrable_exp_mul_hat hs
      (partialDerivCLM (s := s) i (partialDerivCLM (s := s + 1) j u')) x
    refine (hpd.const_mul ((v.ofLp i : ℂ) * (w.ofLp j : ℂ))).congr ?_
    filter_upwards [hat_partialDerivCLM_ae i (partialDerivCLM (s := s + 1) j u'),
      hat_partialDerivCLM_ae j u', hat_embedCLM_ae (by linarith : (s + 1) + 1 ≤ s + 2) u] with
      ξ h1 h2 h3
    rw [h1, h2, h3]
  have hrew : ∑ i : Fin d, ∑ j : Fin d, (v.ofLp i : ℂ) * (w.ofLp j : ℂ) *
        ((partialDerivCLM (s := s) i (partialDerivCLM (s := s + 1) j u')).eval x : ℂ) =
      ∑ i : Fin d, ∫ ξ : Euc d, ∑ j : Fin d, (v.ofLp i : ℂ) * (w.ofLp j : ℂ) *
        (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) *
          (Complex.I * (ξ.ofLp i : ℂ) * (Complex.I * (ξ.ofLp j : ℂ) * u.hat ξ))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    exact Finset.sum_congr rfl fun j _ ↦ hterm i j
  change ∑ i : Fin d, ∑ j : Fin d, (v.ofLp i : ℂ) * (w.ofLp j : ℂ) *
      ((partialDerivCLM (s := s) i (partialDerivCLM (s := s + 1) j u')).eval x : ℂ) = _
  rw [hrew, ← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have hv : (⟪v, ξ⟫ : ℂ) = ∑ i : Fin d, (v.ofLp i : ℂ) * (ξ.ofLp i : ℂ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    push_cast
    rfl
  have hw : (⟪w, ξ⟫ : ℂ) = ∑ j : Fin d, (w.ofLp j : ℂ) * (ξ.ofLp j : ℂ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    push_cast
    rfl
  rw [hv, hw]
  simp only [Finset.sum_mul, Finset.mul_sum, neg_mul]
  rw [← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc (v.ofLp i : ℂ) * (w.ofLp j : ℂ) *
          (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) *
            (Complex.I * (ξ.ofLp i : ℂ) * (Complex.I * (ξ.ofLp j : ℂ) * u.hat ξ)))
      = (Complex.I * Complex.I) * ((v.ofLp i : ℂ) * (ξ.ofLp i : ℂ) *
          ((w.ofLp j : ℂ) * (ξ.ofLp j : ℂ)) *
            Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ) := by ring
    _ = -((v.ofLp i : ℂ) * (ξ.ofLp i : ℂ) * ((w.ofLp j : ℂ) * (ξ.ofLp j : ℂ)) *
          Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ) := by rw [hI2]; ring

/-- Sharp Hessian operator norm bound `‖D²(u.eval)(x)‖ ≤ ‖u‖_{𝓑^{s+2}}` for `s ≥ 0`. -/
theorem norm_fderiv_fderiv_eval_le {s : ℝ} (hs : 0 ≤ s) (u : BarronSpace d (s + 2)) (x : Euc d) :
    ‖fderiv ℝ (fderiv ℝ u.eval) x‖ ≤ ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    fun w ↦ ?_
  rw [← Complex.norm_real, ofReal_fderiv_fderiv_eval_apply hs u x v w]
  calc ‖∫ ξ : Euc d, -((⟪v, ξ⟫ : ℂ) * (⟪w, ξ⟫ : ℂ)) *
          Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ‖
      ≤ ∫ ξ : Euc d, ‖-((⟪v, ξ⟫ : ℂ) * (⟪w, ξ⟫ : ℂ)) *
          Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : Euc d, (‖v‖ * ‖w‖) * (‖u.hat ξ‖ * (1 + ‖ξ‖) ^ (s + 2)) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((integrable_norm_hat_mul_weight u).const_mul (‖v‖ * ‖w‖))
          (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
          mul_one]
        have hcs1 : |⟪v, ξ⟫| ≤ ‖v‖ * ‖ξ‖ := abs_real_inner_le_norm v ξ
        have hcs2 : |⟪w, ξ⟫| ≤ ‖w‖ * ‖ξ‖ := abs_real_inner_le_norm w ξ
        have hsq : ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ (s + 2) := by
          calc ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg ξ) (by linarith) 2
            _ = (1 + ‖ξ‖) ^ (2 : ℝ) := (Real.rpow_two _).symm
            _ ≤ (1 + ‖ξ‖) ^ (s + 2) :=
                Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm ξ) (by linarith)
        calc |⟪v, ξ⟫| * |⟪w, ξ⟫| * ‖u.hat ξ‖
            ≤ (‖v‖ * ‖ξ‖) * (‖w‖ * ‖ξ‖) * ‖u.hat ξ‖ := by gcongr
          _ = (‖v‖ * ‖w‖) * (‖u.hat ξ‖ * ‖ξ‖ ^ 2) := by ring
          _ ≤ (‖v‖ * ‖w‖) * (‖u.hat ξ‖ * (1 + ‖ξ‖) ^ (s + 2)) := by gcongr
    _ = ‖u‖ * ‖v‖ * ‖w‖ := by
        rw [integral_const_mul, ← norm_eq_integral]
        ring

/-- Hessian operator norm bound `‖D²(u.eval)(x)‖ ≤ ‖u‖_{𝓑ˢ}` for `s ≥ 2`. -/
theorem norm_fderiv_fderiv_eval_le_of_two_le {s : ℝ} (hs : 2 ≤ s) (u : BarronSpace d s)
    (x : Euc d) : ‖fderiv ℝ (fderiv ℝ u.eval) x‖ ≤ ‖u‖ := by
  let u' : BarronSpace d (0 + 2) := embedCLM (by linarith : (0 : ℝ) + 2 ≤ s) u
  have heq : u.eval = u'.eval :=
    funext fun y ↦ (eval_embedCLM (by linarith : 0 ≤ s) _ u y).symm
  rw [heq]
  exact (norm_fderiv_fderiv_eval_le le_rfl u' x).trans (norm_embedCLM_le _ u)

/-- Classical Laplacian of `u.eval` expressed via iterated spectral partial derivatives. -/
theorem laplacian_eval {s : ℝ} (hs : 0 ≤ s) (u : BarronSpace d (s + 2)) (x : Euc d) :
    laplacian u.eval x =
      ∑ i : Fin d, (partialDerivCLM (s := s) i
        (partialDerivCLM (s := s + 1) i (embedCLM (by linarith) u))).eval x := by
  rw [laplacian_def]
  exact Finset.sum_congr rfl fun i _ ↦ fderiv_fderiv_eval_single hs u x i i

/-- Fourier integral representation of the classical Laplacian `Δ(u.eval)(x)` for
`u ∈ 𝓑^{s+2}(ℝᵈ)` (`s ≥ 0`). -/
theorem laplacian_eval_integral {s : ℝ} (hs : 0 ≤ s) (u : BarronSpace d (s + 2)) (x : Euc d) :
    ((laplacian u.eval x : ℝ) : ℂ) =
      ∫ ξ : Euc d, -((‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ := by
  let u' : BarronSpace d ((s + 1) + 1) := embedCLM (by linarith : (s + 1) + 1 ≤ s + 2) u
  rw [laplacian_eval hs u x]
  push_cast
  have hterm : ∀ i : Fin d,
      ((partialDerivCLM (s := s) i (partialDerivCLM (s := s + 1) i u')).eval x : ℂ) =
      ∫ ξ : Euc d, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) *
        (Complex.I * (ξ.ofLp i : ℂ) * (Complex.I * (ξ.ofLp i : ℂ) * u.hat ξ)) := by
    intro i
    rw [ofReal_eval hs]
    refine integral_congr_ae ?_
    filter_upwards [hat_partialDerivCLM_ae i (partialDerivCLM (s := s + 1) i u'),
      hat_partialDerivCLM_ae i u', hat_embedCLM_ae (by linarith : (s + 1) + 1 ≤ s + 2) u] with
      ξ h1 h2 h3
    rw [h1, h2, h3]
  have hint : ∀ i : Fin d, Integrable (fun ξ : Euc d ↦
      Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) *
        (Complex.I * (ξ.ofLp i : ℂ) * (Complex.I * (ξ.ofLp i : ℂ) * u.hat ξ))) := by
    intro i
    have hpd := integrable_exp_mul_hat hs
      (partialDerivCLM (s := s) i (partialDerivCLM (s := s + 1) i u')) x
    refine hpd.congr ?_
    filter_upwards [hat_partialDerivCLM_ae i (partialDerivCLM (s := s + 1) i u'),
      hat_partialDerivCLM_ae i u', hat_embedCLM_ae (by linarith : (s + 1) + 1 ≤ s + 2) u] with
      ξ h1 h2 h3
    rw [h1, h2, h3]
  have hrew : ∑ i : Fin d,
        ((partialDerivCLM (s := s) i (partialDerivCLM (s := s + 1) i u')).eval x : ℂ) =
      ∑ i : Fin d, ∫ ξ : Euc d, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) *
        (Complex.I * (ξ.ofLp i : ℂ) * (Complex.I * (ξ.ofLp i : ℂ) * u.hat ξ)) :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  change ∑ i : Fin d,
      ((partialDerivCLM (s := s) i (partialDerivCLM (s := s + 1) i u')).eval x : ℂ) = _
  rw [hrew, ← integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have hnorm : ‖ξ‖ ^ 2 = ∑ i : Fin d, (ξ.ofLp i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [← Complex.ofReal_pow, hnorm]
  push_cast
  rw [neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) *
          (Complex.I * (ξ.ofLp i : ℂ) * (Complex.I * (ξ.ofLp i : ℂ) * u.hat ξ))
      = (Complex.I * Complex.I) * ((ξ.ofLp i : ℂ) ^ 2 *
          Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ) := by ring
    _ = -((ξ.ofLp i : ℂ) ^ 2 * Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ) := by
        rw [hI2]; ring

/-! ### Classical Screened Poisson Resolvent PDE Identities -/

/-- Auxiliary finite-sum linearity of `BarronSpace.hat` a.e. -/
private theorem hat_sum_ae {s : ℝ} {ι : Type*} (S : Finset ι) (F : ι → BarronSpace d s) :
    (∑ i ∈ S, F i).hat =ᵐ[volume] fun ξ : Euc d ↦ ∑ i ∈ S, (F i).hat ξ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      filter_upwards [hat_zero_ae (d := d) (s := s)] with ξ hξ
      simp [hξ]
  | insert a t ha ih =>
      filter_upwards [hat_add_ae (F a) (∑ i ∈ t, F i), ih] with ξ hadd hih
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, hih]

/-- Classical screened Poisson PDE identity `(γI - Δ)((γI - Δ)⁻¹ f) = f` for
`resolventTwoCLM` (`s ≥ 0`, `γ > 0`). -/
theorem resolventTwoCLM_pde {s : ℝ} (hs : 0 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (f : BarronSpace d s) (x : Euc d) :
    γ * (resolventTwoCLM (s := s) γ hγ f).eval x -
      laplacian (resolventTwoCLM (s := s) γ hγ f).eval x = f.eval x := by
  apply Complex.ofReal_injective
  push_cast
  set u := resolventTwoCLM (s := s) γ hγ f
  rw [ofReal_eval (by linarith : 0 ≤ s + 2) u x, laplacian_eval_integral hs u x,
    ofReal_eval hs f x, ← integral_const_mul]
  have hint1 : Integrable (fun ξ : Euc d ↦
      (γ : ℂ) * (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ)) :=
    (integrable_exp_mul_hat (by linarith : 0 ≤ s + 2) u x).const_mul (γ : ℂ)
  have hint2 : Integrable (fun ξ : Euc d ↦
      -((‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ) := by
    have hmeas : AEStronglyMeasurable (fun ξ : Euc d ↦
        -((‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ) volume :=
      ((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).neg.mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp
            (continuous_const.inner continuous_id))))).aestronglyMeasurable.mul
        (aestronglyMeasurable_hat u)
    refine (integrable_norm_hat_mul_weight u).mono' hmeas (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg ‖ξ‖), mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]
    have hsq : ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ (s + 2) := by
      calc ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg ξ) (by linarith) 2
        _ = (1 + ‖ξ‖) ^ (2 : ℝ) := (Real.rpow_two _).symm
        _ ≤ (1 + ‖ξ‖) ^ (s + 2) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm ξ) (by linarith)
    exact mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
  rw [← integral_sub hint1 hint2]
  refine integral_congr_ae ?_
  filter_upwards [hat_resolventTwoCLM_ae γ hγ f] with ξ hξ
  change (γ : ℂ) * (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ) -
      -((‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * u.hat ξ = _
  rw [hξ]
  have hden : ((γ + ‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : 0 < γ + ‖ξ‖ ^ 2).ne'
  calc (γ : ℂ) * (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) *
          ((((γ + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * f.hat ξ)) -
        -((‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) *
          ((((γ + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * f.hat ξ)
      = (((γ + ‖ξ‖ ^ 2 : ℝ) : ℂ) * (((γ + ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹)) *
          (Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * f.hat ξ) := by
          push_cast; ring
    _ = Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * f.hat ξ := by
          rw [mul_inv_cancel₀ hden, one_mul]

/-- Classical screened Poisson PDE identity `(γI - Δ)((γI - Δ)⁻¹ f) = f` for
`resolventOneCLM` (`s ≥ 1`, `γ > 0`). -/
theorem resolventOneCLM_pde {s : ℝ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ)
    (f : BarronSpace d s) (x : Euc d) :
    γ * (resolventOneCLM (s := s) γ hγ f).eval x -
      laplacian (resolventOneCLM (s := s) γ hγ f).eval x = f.eval x := by
  have heq : (resolventOneCLM (s := s) γ hγ f).eval =
      (resolventTwoCLM (s := s) γ hγ f).eval := by
    ext y
    rw [← embedCLM_resolventTwoCLM γ hγ f, eval_embedCLM (by linarith : 0 ≤ s + 2)]
  rw [heq]
  exact resolventTwoCLM_pde (by linarith) hγ f x

/-- Left-inverse identity in spectral Barron space:
`(γI - Δ)⁻¹ (γ u - ∑ᵢ ∂ᵢ² u) = u` for every `u ∈ 𝓑^{s+2}(ℝᵈ)` and `γ > 0`. -/
theorem resolventTwoCLM_apply_screenedLaplacian {s : ℝ} {γ : ℝ} (hγ : 0 < γ)
    (u : BarronSpace d (s + 2)) :
    resolventTwoCLM (s := s) γ hγ
      (γ • embedCLM (by linarith : s ≤ s + 2) u -
        ∑ i : Fin d, partialDerivCLM (s := s) i
          (partialDerivCLM (s := s + 1) i (embedCLM (by linarith : (s + 1) + 1 ≤ s + 2) u))) =
      u := by
  let u' : BarronSpace d ((s + 1) + 1) := embedCLM (by linarith : (s + 1) + 1 ≤ s + 2) u
  let F : Fin d → BarronSpace d s := fun i ↦
    partialDerivCLM (s := s) i (partialDerivCLM (s := s + 1) i u')
  apply ext_hat
  have hF_all : ∀ᵐ ξ ∂(volume : Measure (Euc d)), ∀ i : Fin d,
      (F i).hat ξ = Complex.I * (ξ.ofLp i : ℂ) * (Complex.I * (ξ.ofLp i : ℂ) * u.hat ξ) := by
    rw [ae_all_iff]
    intro i
    filter_upwards [hat_partialDerivCLM_ae i (partialDerivCLM (s := s + 1) i u'),
      hat_partialDerivCLM_ae i u', hat_embedCLM_ae (by linarith : (s + 1) + 1 ≤ s + 2) u] with
      ξ h1 h2 h3
    change (partialDerivCLM (s := s) i (partialDerivCLM (s := s + 1) i u')).hat ξ = _
    rw [h1, h2, h3]
  filter_upwards [hat_resolventTwoCLM_ae γ hγ _,
    hat_sub_ae (γ • embedCLM (by linarith : s ≤ s + 2) u) (∑ i : Fin d, F i),
    hat_smul_ae γ (embedCLM (by linarith : s ≤ s + 2) u),
    hat_embedCLM_ae (by linarith : s ≤ s + 2) u,
    hat_sum_ae Finset.univ F, hF_all] with ξ hres hsub hsmul hemb hsum hFi
  rw [hres, hsub, hsmul, hemb, hsum]
  have hlap : ∑ i : Fin d, (F i).hat ξ = -((‖ξ‖ ^ 2 : ℝ) : ℂ) * u.hat ξ := by
    have hnorm : ‖ξ‖ ^ 2 = ∑ i : Fin d, (ξ.ofLp i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    push_cast
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hFi i]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc Complex.I * (ξ.ofLp i : ℂ) * (Complex.I * (ξ.ofLp i : ℂ) * u.hat ξ)
        = (Complex.I * Complex.I) * ((ξ.ofLp i : ℂ) ^ 2 * u.hat ξ) := by ring
      _ = -((ξ.ofLp i : ℂ) ^ 2 * u.hat ξ) := by rw [hI2]; ring
  rw [hlap]
  have hden : ((γ + ‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : 0 < γ + ‖ξ‖ ^ 2).ne'
  calc (((γ + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * ((γ : ℂ) * u.hat ξ - -((‖ξ‖ ^ 2 : ℝ) : ℂ) * u.hat ξ)
      = (((γ + ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((γ + ‖ξ‖ ^ 2 : ℝ) : ℂ)) * u.hat ξ := by
          push_cast; ring
    _ = u.hat ξ := by rw [inv_mul_cancel₀ hden, one_mul]

end BarronSpace

end Papers.arxiv_2503_18656

end
end
