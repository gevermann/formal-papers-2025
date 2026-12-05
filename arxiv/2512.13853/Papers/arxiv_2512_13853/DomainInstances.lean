module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Finley Devlin, Jaron Sanders, "Dropout
   Neural Network Training Viewed from a Percolation Perspective", arXiv:2512.13853 (v3),
   https://arxiv.org/abs/2512.13853v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13853.DropoutBreakdown
public import Papers.arxiv_2512_13853.BiasFreeDropout
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Probability.Independence.InfinitePi

/-!
# Intended-Domain Non-Vacuity Witnesses for `arXiv:2512.13853v3`

This module constructs concrete, non-degenerate neural network, probability-space, and percolation
witnesses establishing joint satisfiability of the hypotheses in `Papers.arxiv_2512_13853`
under standard Lean axioms:

1. **SGD Process Witness**: A nonlinear feedforward neural network
   `sgdArch` with activation $\sigma(t) = \arctan t$, differentiable objective `sgdObj`, true
   mini-batch empirical gradient estimator `sgdGradEst`, i.i.d. uniform product noise space
   `(ℕ → Bool, sgdMu)`, and harmonic learning rate `sgdStepSize t = 1 / (t + 1)`, proving
   `IsSGDProcess sgdMu sgdStepSize sgdGradEst sgdNoise sgdObj` with `sgdGradEst 0 false ≠ 0`.
2. **Deep Bias-Free Dropconnect Breakdown Witness**: A family of width-$2$ deep bias-free
networks `linearDeepArch n 2`
   (`IsDeep n` for $n \ge 2$) on a joint product probability space `dropMu` of i.i.d.
   `dropconnectPMF (1 / 2)` filters and uniform binary data noise, trained with clipped empirical
   gradients `dropGrad` from a nonzero identity initialization `dropInitWeight n`, jointly
   satisfying `HasUniformSecondMomentBound`, `HasZeroUpdatesOnNoPath`, `HasZeroUpdatesOnNoPathAE`,
   mutual step independence `iIndepFun`, Theorem 4.3, and Corollary 4.4(ii) convergence at
   $T(n) = n$.
3. **Deep Biased Nonlinear Modified Dropout Witness**: A depth-$2$, width-$2$ biased nonlinear
network `modArch`
   ($\sigma(t) = \arctan t + 1$, so $\sigma(0) \neq 0$) with nonzero weights and biases
   `modParams`, proving $0 < \theta < 1$, `HasZeroUpdatesOnNoPath` for `modifiedFilter`, and both
   the unmodified and modified dropout risk decompositions.
4. **Percolation Scaling and Proposition 3.5 Lower-Bound Witnesses**: Concrete width sequences
for Propositions 3.2, 3.3
   (discrete and real-valued), 3.6, and 3.7, plus non-vacuity of the literal Proposition 3.5
   Chernoff lower bound at $p = 1/2$, $W = 5$, $L = 2$.

## Source correspondence

- `background.tex`: `\label{def:2:SGD}`, `\label{ass:2:SO:learning_rates}`.
- `percolation_theory.tex`: `\label{prop:3:site:2:trivial}`,
  `\label{prop:3:bond:2:critical}`.
- `breakdown_dropout.tex`: `\label{ass:4:second_moment}`, `\label{eq:4:mod}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_13853

open scoped BigOperators ENNReal
open MeasureTheory Filter ProbabilityTheory NeuralNetwork Asymptotics

/-- Uniform probability mass function on `Bool` assigning probability `1 / 2` to each outcome. -/
noncomputable def fairCoinPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞))
    (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

instance instIsProbabilityMeasureFairCoin :
    IsProbabilityMeasure fairCoinPMF.toMeasure :=
  PMF.toMeasure.isProbabilityMeasure fairCoinPMF

private lemma fairCoinPMF_toMeasure_real_singleton (b : Bool) :
    fairCoinPMF.toMeasure.real {b} = (1 / 2 : ℝ) := by
  rw [Measure.real_def, PMF.toMeasure_apply_singleton fairCoinPMF b (measurableSet_singleton b),
    fairCoinPMF, PMF.ofFintype_apply]
  norm_num [ENNReal.toReal_inv]

private lemma integral_fairCoinPMF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : Bool → E) :
    ∫ b : Bool, φ b ∂fairCoinPMF.toMeasure =
      (1 / 2 : ℝ) • φ false + (1 / 2 : ℝ) • φ true := by
  have hInt : Integrable φ fairCoinPMF.toMeasure :=
    Integrable.of_finite
  rw [integral_fintype hInt, Fintype.sum_bool, add_comm]
  simp [fairCoinPMF_toMeasure_real_singleton]

/-! ### Witness 1: Nonlinear Feedforward Neural Network Satisfying `IsSGDProcess` -/

/-- Nonlinear $2$-dimensional feedforward architecture with activation $\sigma(t) = \arctan t$
and $L = 0$ hidden layers. -/
noncomputable abbrev sgdArch : Architecture 0 :=
  constWidthArch 0 2 (fun _ ↦ Real.arctan)

/-- Infinite product sample space $\Omega = \mathbb{N} \to \mathrm{Bool}$ for i.i.d. mini-batch
noise variables in Witness 1. -/
abbrev SgdOmega : Type :=
  ℕ → Bool

/-- Product probability measure on `SgdOmega` with uniform `Bool` marginals. -/
noncomputable def sgdMu : Measure SgdOmega :=
  Measure.infinitePi (fun _ : ℕ ↦ fairCoinPMF.toMeasure)

instance instIsProbabilityMeasureSgdMu : IsProbabilityMeasure sgdMu := by
  rw [sgdMu]
  infer_instance

/-- Data noise coordinate projection $\xi_t(\omega) = \omega_t$. -/
def sgdNoise (t : ℕ) (ω : SgdOmega) : Bool :=
  ω t

/-- Two-point feature inputs for Witness 1: `false ↦ ![1, 0]` and `true ↦ ![0, 1]`. -/
def sgdInput : Bool → Fin 2 → ℝ
  | false => ![1, 0]
  | true => ![0, 1]

/-- Two-point target vectors for Witness 1: `false ↦ ![1, 0]` and `true ↦ ![0, 1]`. -/
def sgdTarget : Bool → Fin 2 → ℝ
  | false => ![1, 0]
  | true => ![0, 1]

/-- Single-element batch selector `{0}` for mini-batch size $m = 1$. -/
def sgdBatch : Bool → Finset (Fin 1) :=
  fun _ ↦ {0}

/-- Mini-batch empirical squared-error gradient estimator for `sgdArch`. -/
noncomputable def sgdGradEst : NetworkParams sgdArch → Bool → NetworkParams sgdArch :=
  empiricalGradEst sgdArch sqLoss (fun _ b ↦ sgdInput b) (fun _ b ↦ sgdTarget b) sgdBatch

/-- Exact expected squared-error objective $R(w) = \frac{1}{2} \sum_{b \in \mathrm{Bool}}
\ell_{\mathrm{sq}}(F(X_b, w), Y_b)$ over the two-point data distribution. -/
noncomputable def sgdObj (w : NetworkParams sgdArch) : ℝ :=
  (1 / 2 : ℝ) *
    (sqLoss (eval sgdArch w (sgdInput false)) (sgdTarget false) +
      sqLoss (eval sgdArch w (sgdInput true)) (sgdTarget true))

/-- Harmonic stochastic approximation step size $\alpha_t = 1 / (t + 1)$. -/
noncomputable def sgdStepSize (t : ℕ) : ℝ :=
  1 / ((t : ℝ) + 1)

theorem sgdObj_eq_integral (w : NetworkParams sgdArch) :
    sgdObj w = ∫ b : Bool, sqLoss (eval sgdArch w (sgdInput b)) (sgdTarget b)
      ∂fairCoinPMF.toMeasure := by
  rw [integral_fairCoinPMF, smul_eq_mul, smul_eq_mul, sgdObj]
  ring

private noncomputable def sgdCoordCLM (idx : ParamIndex sgdArch) :
    EuclideanSpace ℝ (ParamIndex sgdArch) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj idx).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ParamIndex sgdArch ↦ ℝ)).toContinuousLinearMap

private lemma sgdCoordCLM_apply (idx : ParamIndex sgdArch)
    (u : EuclideanSpace ℝ (ParamIndex sgdArch)) :
    sgdCoordCLM idx u = u.ofLp idx := by
  rfl

private lemma norm_sgdCoordCLM_le (idx : ParamIndex sgdArch) :
    ‖sgdCoordCLM idx‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul, sgdCoordCLM_apply]
  exact PiLp.norm_apply_le u idx

private noncomputable def sgdPreActCLM (j : Fin 2) (x : Fin 2 → ℝ) :
    EuclideanSpace ℝ (ParamIndex sgdArch) →L[ℝ] ℝ :=
  (∑ i : Fin 2, x i • sgdCoordCLM ⟨(0 : Fin 1), Sum.inl (j, i)⟩) +
    sgdCoordCLM ⟨(0 : Fin 1), Sum.inr j⟩

private lemma sgdPreActCLM_eq (j : Fin 2) (x : Fin 2 → ℝ)
    (u : EuclideanSpace ℝ (ParamIndex sgdArch)) :
    eval sgdArch ((toEuclideanCLM sgdArch).symm u) x j = Real.arctan (sgdPreActCLM j x u) := by
  have hLast : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
  have hCS : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
  rw [eval_def, hLast, evalUpTo_succ, hCS, evalUpTo_zero, layerMap_apply]
  have hAct : sgdArch.activation (0 : Fin 1) = Real.arctan := rfl
  rw [hAct, coe_toEuclideanCLM_symm]
  have hW : ∀ i : Fin 2,
      ((toEuclidean sgdArch).symm u 0).weight j i = u.ofLp ⟨(0 : Fin 1), Sum.inl (j, i)⟩ :=
    fun i ↦ by
      rw [← toEuclidean_ofLp_inl sgdArch ((toEuclidean sgdArch).symm u) 0 j i,
        LinearEquiv.apply_symm_apply]
  have hB : ((toEuclidean sgdArch).symm u 0).bias j = u.ofLp ⟨(0 : Fin 1), Sum.inr j⟩ := by
    rw [← toEuclidean_ofLp_inr sgdArch ((toEuclidean sgdArch).symm u) 0 j,
      LinearEquiv.apply_symm_apply]
  congr 1
  simp only [sgdPreActCLM, add_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, sgdCoordCLM_apply, hW, hB]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)

private noncomputable def sgdLossDeriv (x y : Fin 2 → ℝ)
    (u : EuclideanSpace ℝ (ParamIndex sgdArch)) :
    EuclideanSpace ℝ (ParamIndex sgdArch) →L[ℝ] ℝ :=
  ∑ j : Fin 2,
    ((Real.arctan (sgdPreActCLM j x u) - y j) / (1 + sgdPreActCLM j x u ^ 2)) •
      sgdPreActCLM j x

private lemma hasFDerivAt_sgdSampleLoss (x y : Fin 2 → ℝ)
    (u : EuclideanSpace ℝ (ParamIndex sgdArch)) :
    HasFDerivAt (fun v ↦ sqLoss (eval sgdArch ((toEuclideanCLM sgdArch).symm v) x) y)
      (sgdLossDeriv x y u) u := by
  have hTerm : ∀ j : Fin 2,
      HasFDerivAt
        (fun v ↦ (1 / 2 : ℝ) * (eval sgdArch ((toEuclideanCLM sgdArch).symm v) x j - y j) ^ 2)
        (((Real.arctan (sgdPreActCLM j x u) - y j) / (1 + sgdPreActCLM j x u ^ 2)) •
          sgdPreActCLM j x) u := by
    intro j
    have hPre : HasFDerivAt (sgdPreActCLM j x) (sgdPreActCLM j x) u :=
      (sgdPreActCLM j x).hasFDerivAt
    have hAtan : HasFDerivAt (fun v ↦ Real.arctan (sgdPreActCLM j x v))
        ((1 / (1 + sgdPreActCLM j x u ^ 2)) • sgdPreActCLM j x) u :=
      (Real.hasDerivAt_arctan (sgdPreActCLM j x u)).comp_hasFDerivAt u hPre
    have hSub : HasFDerivAt (fun v ↦ Real.arctan (sgdPreActCLM j x v) - y j)
        ((1 / (1 + sgdPreActCLM j x u ^ 2)) • sgdPreActCLM j x) u :=
      hAtan.sub_const (y j)
    have hSq : HasFDerivAt (fun v ↦ (Real.arctan (sgdPreActCLM j x v) - y j) ^ 2)
        (((2 : ℝ) * (Real.arctan (sgdPreActCLM j x u) - y j)) •
          ((1 / (1 + sgdPreActCLM j x u ^ 2)) • sgdPreActCLM j x)) u := by
      simpa only [nsmul_eq_mul, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide, pow_one] using
        hSub.pow 2
    have hScaled :
        HasFDerivAt (fun v ↦ (1 / 2 : ℝ) * (Real.arctan (sgdPreActCLM j x v) - y j) ^ 2)
          ((1 / 2 : ℝ) • (((2 : ℝ) * (Real.arctan (sgdPreActCLM j x u) - y j)) •
            ((1 / (1 + sgdPreActCLM j x u ^ 2)) • sgdPreActCLM j x))) u :=
      hSq.const_mul (1 / 2 : ℝ)
    have hEqFun :
        (fun v ↦ (1 / 2 : ℝ) * (Real.arctan (sgdPreActCLM j x v) - y j) ^ 2) =
          (fun v ↦ (1 / 2 : ℝ) * (eval sgdArch ((toEuclideanCLM sgdArch).symm v) x j - y j) ^ 2) :=
      funext fun v ↦ by rw [sgdPreActCLM_eq]
    have hEqDeriv :
        (1 / 2 : ℝ) • (((2 : ℝ) * (Real.arctan (sgdPreActCLM j x u) - y j)) •
          ((1 / (1 + sgdPreActCLM j x u ^ 2)) • sgdPreActCLM j x)) =
          ((Real.arctan (sgdPreActCLM j x u) - y j) / (1 + sgdPreActCLM j x u ^ 2)) •
            sgdPreActCLM j x := by
      rw [smul_smul, smul_smul]
      congr 1
      ring
    rw [hEqFun, hEqDeriv] at hScaled
    exact hScaled
  have hSum := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hTerm j
  have hEqObj :
      (∑ j : Fin 2, fun v ↦
        (1 / 2 : ℝ) * (eval sgdArch ((toEuclideanCLM sgdArch).symm v) x j - y j) ^ 2) =
        (fun v ↦ sqLoss (eval sgdArch ((toEuclideanCLM sgdArch).symm v) x) y) := by
    funext v
    rw [Finset.sum_apply, sqLoss_def, Finset.mul_sum]
  simpa only [hEqObj, sgdLossDeriv] using hSum

private lemma sgdGradEst_eq_paramGrad (w : NetworkParams sgdArch) (b : Bool) :
    sgdGradEst w b =
      paramGrad sgdArch (fun v ↦ sqLoss (eval sgdArch v (sgdInput b)) (sgdTarget b)) w := by
  rw [sgdGradEst, empiricalGradEst_def, sgdBatch]
  simp

private lemma norm_sgdPreActCLM_le (j : Fin 2) (b : Bool) :
    ‖sgdPreActCLM j (sgdInput b)‖ ≤ 2 := by
  have hSum : ‖∑ i : Fin 2, (sgdInput b i) • sgdCoordCLM ⟨(0 : Fin 1), Sum.inl (j, i)⟩‖ ≤ 1 := by
    cases b <;> simp [sgdInput, Fin.sum_univ_two, norm_sgdCoordCLM_le]
  calc
    ‖sgdPreActCLM j (sgdInput b)‖
      ≤ ‖∑ i : Fin 2, (sgdInput b i) • sgdCoordCLM ⟨(0 : Fin 1), Sum.inl (j, i)⟩‖ +
          ‖sgdCoordCLM ⟨(0 : Fin 1), Sum.inr j⟩‖ := norm_add_le _ _
    _ ≤ 1 + 1 := add_le_add hSum (norm_sgdCoordCLM_le _)
    _ = 2 := by norm_num

private lemma paramNorm_sgdGradEst_le (w : NetworkParams sgdArch) (b : Bool) :
    paramNorm (sgdGradEst w b) ≤ 2 * (Real.pi + 2) := by
  rw [sgdGradEst_eq_paramGrad, paramNorm_def, paramGrad_def, LinearEquiv.apply_symm_apply,
    LinearIsometryEquiv.norm_map]
  have hFDeriv :
      fderiv ℝ
          ((fun v ↦ sqLoss (eval sgdArch v (sgdInput b)) (sgdTarget b)) ∘
            (toEuclideanCLM sgdArch).symm)
          (toEuclidean sgdArch w) =
        sgdLossDeriv (sgdInput b) (sgdTarget b) (toEuclidean sgdArch w) :=
    (hasFDerivAt_sgdSampleLoss (sgdInput b) (sgdTarget b) (toEuclidean sgdArch w)).fderiv
  rw [hFDeriv, sgdLossDeriv]
  refine (norm_sum_le _ _).trans ?_
  have hTermLe : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      ‖((Real.arctan (sgdPreActCLM j (sgdInput b) (toEuclidean sgdArch w)) - sgdTarget b j) /
          (1 + sgdPreActCLM j (sgdInput b) (toEuclidean sgdArch w) ^ 2)) •
        sgdPreActCLM j (sgdInput b)‖ ≤ Real.pi + 2 := by
    intro j _
    set t : ℝ := sgdPreActCLM j (sgdInput b) (toEuclidean sgdArch w)
    have hDen : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
    have hAtan : |Real.arctan t| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan t).le, (Real.arctan_lt_pi_div_two t).le⟩
    have hTarget : |sgdTarget b j| ≤ 1 := by
      cases b <;> fin_cases j <;> norm_num [sgdTarget]
    have hNum : |Real.arctan t - sgdTarget b j| ≤ Real.pi / 2 + 1 :=
      (abs_sub _ _).trans (add_le_add hAtan hTarget)
    have hDiv : |Real.arctan t - sgdTarget b j| / |1 + t ^ 2| ≤ Real.pi / 2 + 1 := by
      have hAbsDen : |1 + t ^ 2| = 1 + t ^ 2 := abs_of_pos (by positivity)
      rw [hAbsDen]
      exact (div_le_self (abs_nonneg _) hDen).trans hNum
    rw [norm_smul, Real.norm_eq_abs, abs_div]
    calc
      (|Real.arctan t - sgdTarget b j| / |1 + t ^ 2|) * ‖sgdPreActCLM j (sgdInput b)‖
        ≤ (Real.pi / 2 + 1) * 2 :=
          mul_le_mul hDiv (norm_sgdPreActCLM_le j b) (norm_nonneg _) (by positivity)
      _ = Real.pi + 2 := by ring
  exact (Finset.sum_le_sum hTermLe).trans_eq (by simp; ring)

/-- Witness 1 learning rate `sgdStepSize t = 1 / (t + 1)` satisfies `IsSGDStepSize`. -/
theorem isSGDStepSize_sgdStepSize : IsSGDStepSize sgdStepSize where
  nonneg t := by
    rw [sgdStepSize]
    positivity
  not_summable := by
    intro hSum
    have hShift : Summable (fun t : ℕ ↦ (1 : ℝ) / (t : ℝ)) :=
      (summable_nat_add_iff 1).mp (by
        have hEq : (fun t : ℕ ↦ (1 : ℝ) / ((t + 1 : ℕ) : ℝ)) = sgdStepSize := by
          funext t
          simp [sgdStepSize, Nat.cast_add, Nat.cast_one]
        rwa [hEq])
    exact Real.not_summable_one_div_natCast hShift
  tendsto_zero := by
    have hEq : (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 1)) = sgdStepSize := rfl
    simpa [← hEq] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Witness 1 gradient estimator `sgdGradEst` satisfies `HasBoundedSecondMoment` on `sgdMu`. -/
theorem hasBoundedSecondMoment_sgdGradEst :
    HasBoundedSecondMoment sgdMu sgdGradEst sgdNoise := by
  rw [hasBoundedSecondMoment_iff]
  refine ⟨(2 * (Real.pi + 2)) ^ 2, sq_nonneg _, fun t w ↦ ?_⟩
  have hMeas : Measurable (fun ω : SgdOmega ↦ paramNorm (sgdGradEst w (sgdNoise t ω)) ^ 2) :=
    (Measurable.of_discrete (f := fun b : Bool ↦ paramNorm (sgdGradEst w b) ^ 2)).comp
      (measurable_pi_apply t)
  have hLe : ∀ᵐ ω ∂sgdMu, paramNorm (sgdGradEst w (sgdNoise t ω)) ^ 2 ≤
      (2 * (Real.pi + 2)) ^ 2 :=
    Filter.Eventually.of_forall fun ω ↦
      pow_le_pow_left₀ (paramNorm_nonneg _) (paramNorm_sgdGradEst_le w (sgdNoise t ω)) 2
  have hBound : ∀ᵐ ω ∂sgdMu, ‖paramNorm (sgdGradEst w (sgdNoise t ω)) ^ 2‖ ≤
      (2 * (Real.pi + 2)) ^ 2 :=
    hLe.mono fun ω h ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hInt : Integrable (fun ω : SgdOmega ↦ paramNorm (sgdGradEst w (sgdNoise t ω)) ^ 2) sgdMu :=
    Integrable.of_bound hMeas.aestronglyMeasurable _ hBound
  refine ⟨hInt, ?_⟩
  calc
    ∫ ω : SgdOmega, paramNorm (sgdGradEst w (sgdNoise t ω)) ^ 2 ∂sgdMu
      ≤ ∫ _ : SgdOmega, (2 * (Real.pi + 2)) ^ 2 ∂sgdMu :=
        integral_mono_ae hInt (integrable_const _) hLe
    _ = (2 * (Real.pi + 2)) ^ 2 := by
        rw [integral_const, probReal_univ, one_smul]

private lemma hasFDerivAt_sgdObj (u : EuclideanSpace ℝ (ParamIndex sgdArch)) :
    HasFDerivAt (sgdObj ∘ (toEuclideanCLM sgdArch).symm)
      ((1 / 2 : ℝ) • sgdLossDeriv (sgdInput false) (sgdTarget false) u +
        (1 / 2 : ℝ) • sgdLossDeriv (sgdInput true) (sgdTarget true) u) u := by
  have hSum :=
    (hasFDerivAt_sgdSampleLoss (sgdInput false) (sgdTarget false) u).add
      (hasFDerivAt_sgdSampleLoss (sgdInput true) (sgdTarget true) u)
  have hHalf := hSum.const_mul (1 / 2 : ℝ)
  have hEqFun :
      (fun v ↦ (1 / 2 : ℝ) *
          ((fun y ↦ sqLoss (eval sgdArch ((toEuclideanCLM sgdArch).symm y) (sgdInput false))
              (sgdTarget false)) +
            (fun y ↦ sqLoss (eval sgdArch ((toEuclideanCLM sgdArch).symm y) (sgdInput true))
              (sgdTarget true))) v) =
        sgdObj ∘ (toEuclideanCLM sgdArch).symm := by
    funext v
    simp [sgdObj]
  have hEqDeriv :
      (1 / 2 : ℝ) •
          (sgdLossDeriv (sgdInput false) (sgdTarget false) u +
            sgdLossDeriv (sgdInput true) (sgdTarget true) u) =
        (1 / 2 : ℝ) • sgdLossDeriv (sgdInput false) (sgdTarget false) u +
          (1 / 2 : ℝ) • sgdLossDeriv (sgdInput true) (sgdTarget true) u :=
    smul_add _ _ _
  rwa [hEqFun, hEqDeriv] at hHalf

/-- Witness 1 gradient estimator `sgdGradEst` is unbiased for `sgdObj` on `sgdMu`. -/
theorem isUnbiasedGradientEstimator_sgdGradEst :
    IsUnbiasedGradientEstimator sgdMu sgdGradEst sgdNoise sgdObj := by
  rw [isUnbiasedGradientEstimator_iff]
  intro t w
  let φ : Bool → EuclideanSpace ℝ (ParamIndex sgdArch) :=
    fun b ↦ toEuclidean sgdArch (sgdGradEst w b)
  have hLaw : HasLaw (sgdNoise t) fairCoinPMF.toMeasure sgdMu :=
    ⟨(measurable_pi_apply t).aemeasurable, Measure.infinitePi_map_eval _ t⟩
  have hAE : AEStronglyMeasurable φ fairCoinPMF.toMeasure :=
    continuous_of_discreteTopology.aestronglyMeasurable
  have hIntBool : Integrable φ fairCoinPMF.toMeasure := Integrable.of_finite
  have hInt : Integrable (fun ω ↦ φ (sgdNoise t ω)) sgdMu := hLaw.integrable_comp hIntBool
  refine ⟨hInt, ?_⟩
  have hIntEq :
      ∫ ω : SgdOmega, φ (sgdNoise t ω) ∂sgdMu = ∫ b : Bool, φ b ∂fairCoinPMF.toMeasure :=
    hLaw.integral_comp hAE
  rw [hIntEq, integral_fairCoinPMF]
  have hDerivObj := hasFDerivAt_sgdObj (toEuclidean sgdArch w)
  have hFDerivF :
      fderiv ℝ
          ((fun v ↦ sqLoss (eval sgdArch v (sgdInput false)) (sgdTarget false)) ∘
            (toEuclideanCLM sgdArch).symm)
          (toEuclidean sgdArch w) =
        sgdLossDeriv (sgdInput false) (sgdTarget false) (toEuclidean sgdArch w) :=
    (hasFDerivAt_sgdSampleLoss (sgdInput false) (sgdTarget false) (toEuclidean sgdArch w)).fderiv
  have hFDerivT :
      fderiv ℝ
          ((fun v ↦ sqLoss (eval sgdArch v (sgdInput true)) (sgdTarget true)) ∘
            (toEuclideanCLM sgdArch).symm)
          (toEuclidean sgdArch w) =
        sgdLossDeriv (sgdInput true) (sgdTarget true) (toEuclidean sgdArch w) :=
    (hasFDerivAt_sgdSampleLoss (sgdInput true) (sgdTarget true) (toEuclidean sgdArch w)).fderiv
  simp only [φ, sgdGradEst_eq_paramGrad, paramGrad_def, LinearEquiv.apply_symm_apply]
  rw [hDerivObj.fderiv, hFDerivF, hFDerivT, map_add, map_smul, map_smul]

/-- Complete `IsSGDProcess` witness on a concrete nonlinear feedforward neural network. -/
theorem isSGDProcess_sgdGradEst :
    IsSGDProcess sgdMu sgdStepSize sgdGradEst sgdNoise sgdObj where
  differentiable := fun u ↦ (hasFDerivAt_sgdObj u).differentiableAt
  bounded_second_moment := hasBoundedSecondMoment_sgdGradEst
  unbiased := isUnbiasedGradientEstimator_sgdGradEst
  step_size := isSGDStepSize_sgdStepSize

/-- Non-degeneracy of Witness 1: the stochastic gradient estimator is nonzero at `w = 0`. -/
theorem sgdGradEst_zero_false_ne_zero :
    sgdGradEst 0 false ≠ 0 := by
  intro hZero
  have hEuc : toEuclidean sgdArch (sgdGradEst 0 false) = 0 := by
    rw [hZero, map_zero]
  rw [sgdGradEst_eq_paramGrad, paramGrad_def, LinearEquiv.apply_symm_apply] at hEuc
  have hDual :
      fderiv ℝ
          ((fun v ↦ sqLoss (eval sgdArch v (sgdInput false)) (sgdTarget false)) ∘
            (toEuclideanCLM sgdArch).symm)
          (toEuclidean sgdArch 0) = 0 := by
    simpa using congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (ParamIndex sgdArch))) hEuc
  have hFDeriv :=
    (hasFDerivAt_sgdSampleLoss (sgdInput false) (sgdTarget false) (toEuclidean sgdArch 0)).fderiv
  dsimp only [Function.comp_def] at hDual
  rw [hFDeriv] at hDual
  let e : EuclideanSpace ℝ (ParamIndex sgdArch) :=
    EuclideanSpace.single ⟨(0 : Fin 1), Sum.inr (0 : Fin 2)⟩ 1
  have hEval := DFunLike.congr_fun hDual e
  have hPre0 : ∀ j, sgdPreActCLM j (sgdInput false) (toEuclidean sgdArch 0) = 0 := fun j ↦ by
    simp [map_zero]
  have hE0 : sgdPreActCLM 0 (sgdInput false) e = 1 := by
    simp [sgdPreActCLM, sgdCoordCLM_apply, e]
  have hE1 : sgdPreActCLM 1 (sgdInput false) e = 0 := by
    simp [sgdPreActCLM, sgdCoordCLM_apply, e]
  simp only [sgdLossDeriv, Fin.sum_univ_two, add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, zero_apply] at hEval
  rw [hPre0 0, hPre0 1, hE0, hE1] at hEval
  simp [sgdTarget] at hEval

/-! ### Witness 2: Deep Bias-Free Dropconnect SGD Breakdown -/

/-- Index type for the joint product space across network scale $n$, step $t$, and component
type (`false` for dropconnect filters, `true` for data noise). -/
abbrev DropCoord : Type :=
  Σ _ : ℕ, ℕ × Bool

/-- Coordinate space on `DropCoord`. -/
abbrev DropCoordSpace : DropCoord → Type
  | ⟨n, _, false⟩ => NetworkParams (linearDeepArch n 2)
  | ⟨_, _, true⟩ => Bool

/-- Measurable space instance on each `DropCoordSpace` fiber. -/
instance instMeasurableSpaceDropCoordSpace (i : DropCoord) :
    MeasurableSpace (DropCoordSpace i) :=
  match i with
  | ⟨n, _, false⟩ => inferInstanceAs (MeasurableSpace (NetworkParams (linearDeepArch n 2)))
  | ⟨_, _, true⟩ => inferInstanceAs (MeasurableSpace Bool)

/-- Marginal probability measure on each coordinate of `DropCoord`. -/
noncomputable def dropFactorMeasure : ∀ i : DropCoord, Measure (DropCoordSpace i)
  | ⟨n, _, false⟩ =>
      (dropconnectPMF (1 / 2) (by norm_num) (by norm_num) 2 n (fun _ x ↦ x)).toMeasure
  | ⟨_, _, true⟩ => fairCoinPMF.toMeasure

/-- Every marginal `dropFactorMeasure i` is a probability measure. -/
instance instIsProbabilityMeasureDropFactorMeasure (i : DropCoord) :
    IsProbabilityMeasure (dropFactorMeasure i) := by
  rcases i with ⟨n, _, false | true⟩
  · dsimp [dropFactorMeasure]
    infer_instance
  · dsimp [dropFactorMeasure]
    infer_instance

/-- Joint product probability space $\Omega_{\mathrm{drop}}$ across all network scales $n$, steps
$t$, dropconnect filters, and mini-batch noise outcomes. -/
abbrev DropOmega : Type :=
  ∀ i : DropCoord, DropCoordSpace i

/-- Joint infinite product probability measure $\mu_{\mathrm{drop}}$ on `DropOmega`. -/
noncomputable def dropMu : Measure DropOmega :=
  Measure.infinitePi dropFactorMeasure

instance instIsProbabilityMeasureDropMu : IsProbabilityMeasure dropMu := by
  rw [dropMu]
  infer_instance

/-- Dropconnect filter realization $f_t^{(n)}(\omega)$ extracted from `DropOmega`. -/
def dropFilter (n t : ℕ) (ω : DropOmega) : NetworkParams (linearDeepArch n 2) :=
  ω ⟨n, (t, false)⟩

/-- Data noise realization $\xi_t^{(n)}(\omega)$ extracted from `DropOmega`. -/
def dropNoise (n t : ℕ) (ω : DropOmega) : Bool :=
  ω ⟨n, (t, true)⟩

/-- Concrete two-point input features for Witness 2. -/
def dropInput : Bool → Fin 2 → ℝ
  | false => ![0, 1]
  | true => ![1, 0]

/-- Concrete target vectors for Witness 2. -/
def dropTarget : Bool → Fin 2 → ℝ :=
  fun _ _ ↦ 0

/-- Single-element batch `{0}` for Witness 2. -/
def dropBatch : Bool → Finset (Fin 1) :=
  fun _ ↦ {0}

/-- Nonzero bias-free identity-weight initialization $w_0^{(n)}$ for `linearDeepArch n 2`. -/
noncomputable def dropInitWeight (n : ℕ) : NetworkParams (linearDeepArch n 2) :=
  fun _ ↦
    { weight := Matrix.of fun j i ↦ if j = i then (1 : ℝ) else 0
      bias := 0 }

/-- Unclipped bias-free empirical squared-error gradient estimator for `linearDeepArch n 2`. -/
noncomputable def dropRawGrad (n : ℕ) :
    NetworkParams (linearDeepArch n 2) → Bool → NetworkParams (linearDeepArch n 2) :=
  biasFreeEmpiricalGradEst (linearDeepArch n 2) sqLoss
    (fun _ b ↦ dropInput b) (fun _ b ↦ dropTarget b) dropBatch

/-- Uniformly norm-bounded clipped empirical gradient estimator
$g^{(n)}(w, b) = (1 + \lVert g_{\mathrm{raw}}^{(n)}(w, b) \rVert)^{-1} g_{\mathrm{raw}}^{(n)}(w, b)$
for `linearDeepArch n 2`. -/
noncomputable def dropGrad (n : ℕ) (w : NetworkParams (linearDeepArch n 2)) (b : Bool) :
    NetworkParams (linearDeepArch n 2) :=
  (1 / (1 + paramNorm (dropRawGrad n w b))) • dropRawGrad n w b

/-- Harmonic step-size schedule $\alpha_t^{(n)} = 1 / (t + 1)$ for Witness 2. -/
noncomputable def dropStepSize (_ t : ℕ) : ℝ :=
  1 / ((t : ℝ) + 1)

theorem isDeep_linearDeepArch {n : ℕ} (hn : 2 ≤ n) :
    IsDeep n := by
  rw [isDeep_iff]
  omega

theorem isBiasFreeParams_dropInitWeight (n : ℕ) :
    IsBiasFreeParams (dropInitWeight n) := by
  rw [isBiasFreeParams_iff]
  exact fun _ ↦ rfl

theorem dropInitWeight_ne_zero (n : ℕ) :
    dropInitWeight n ≠ 0 := by
  intro h
  have hW : (dropInitWeight n 0).weight 0 0 =
      ((0 : NetworkParams (linearDeepArch n 2)) 0).weight 0 0 :=
    congrArg (fun p ↦ (p 0).weight 0 0) h
  simp [dropInitWeight] at hW

theorem measurable_dropFilter (n t : ℕ) :
    Measurable (dropFilter n t) :=
  measurable_pi_apply (⟨n, (t, false)⟩ : DropCoord)

theorem hasLaw_dropFilter (n t : ℕ) :
    HasLaw (dropFilter n t)
      (dropconnectPMF (1 / 2) (by norm_num) (by norm_num) 2 n (fun _ x ↦ x)).toMeasure dropMu :=
  ⟨(measurable_dropFilter n t).aemeasurable,
    Measure.infinitePi_map_eval _ (⟨n, (t, false)⟩ : DropCoord)⟩

theorem measurable_dropNoise (n t : ℕ) :
    Measurable (dropNoise n t) :=
  measurable_pi_apply (⟨n, (t, true)⟩ : DropCoord)

private abbrev DropLiftSpace : DropCoord → Type
  | ⟨n, _, b⟩ => StepVar (linearDeepArch n 2) Bool b

private instance instMeasurableSpaceDropLiftSpace (i : DropCoord) :
    MeasurableSpace (DropLiftSpace i) :=
  match i with
  | ⟨n, _, b⟩ => instMeasurableSpaceStepVar (linearDeepArch n 2) Bool b

private def dropStepProj : ∀ i : DropCoord, DropCoordSpace i → DropLiftSpace i
  | ⟨_, _, false⟩ => ULift.up
  | ⟨_, _, true⟩ => id

private lemma measurable_dropStepProj (i : DropCoord) :
    Measurable (dropStepProj i) := by
  rcases i with ⟨n, _, false | true⟩
  · exact fun _ hs ↦ hs
  · exact measurable_id

theorem iIndepFun_dropStepFamily (n : ℕ) :
    iIndepFun (stepFamily (dropFilter n) (dropNoise n)) dropMu := by
  have hAll : iIndepFun (fun (i : DropCoord) (ω : DropOmega) ↦ dropStepProj i (ω i)) dropMu :=
    iIndepFun_infinitePi measurable_dropStepProj
  have hInj : Function.Injective (fun p : ℕ × Bool ↦ (⟨n, p⟩ : DropCoord)) := by
    intro p₁ p₂ h
    exact (Sigma.ext_iff.mp h).2 |> eq_of_heq
  have hPre := hAll.precomp hInj
  have hEq :
      (fun (p : ℕ × Bool) (ω : DropOmega) ↦ dropStepProj ⟨n, p⟩ (ω ⟨n, p⟩)) =
        stepFamily (dropFilter n) (dropNoise n) := by
    funext p ω
    rcases p with ⟨t, false | true⟩
    · simp [stepFamily_false, dropStepProj, dropFilter]
    · simp [stepFamily_true, dropStepProj, dropNoise]
  rwa [← hEq]

private lemma contDiff_ofLp_coord {ι : Type*} [Fintype ι] (idx : ι) :
    ContDiff ℝ 1 (fun u : EuclideanSpace ℝ ι ↦ u.ofLp idx) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj idx).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap
  exact L.contDiff

private lemma contDiff_evalUpTo_zeroBias_linear (n : ℕ) (x : Fin 2 → ℝ) :
    ∀ ℓ : Fin (n + 2),
      ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (ParamIndex (linearDeepArch n 2)) ↦
        evalUpTo (linearDeepArch n 2) (zeroBiasParams ((toEuclideanCLM _).symm u)) ℓ x) := by
  refine Fin.induction ?_ ?_
  · simpa only [evalUpTo_zero] using contDiff_const
  · intro ℓ ih
    rw [contDiff_pi]
    intro j
    have hPrev : ∀ i : Fin 2, ContDiff ℝ 1 (fun u ↦
        evalUpTo (linearDeepArch n 2)
          (zeroBiasParams ((toEuclideanCLM _).symm u)) ℓ.castSucc x i) :=
      contDiff_pi.mp ih
    have hW : ∀ i : Fin 2,
        ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (ParamIndex (linearDeepArch n 2)) ↦
          (zeroBiasParams ((toEuclideanCLM _).symm u) ℓ).weight j i) := by
      intro i
      have hEq : (fun u : EuclideanSpace ℝ (ParamIndex (linearDeepArch n 2)) ↦
          (zeroBiasParams ((toEuclideanCLM _).symm u) ℓ).weight j i) =
          fun u ↦ u.ofLp ⟨ℓ, Sum.inl (j, i)⟩ := by
        funext u
        rw [zeroBiasParams_weight,
          ← toEuclidean_ofLp_inl (linearDeepArch n 2) ((toEuclideanCLM _).symm u) ℓ j i,
          coe_toEuclideanCLM_symm, LinearEquiv.apply_symm_apply]
      rw [hEq]
      exact contDiff_ofLp_coord _
    have hEqLayer :
        (fun u : EuclideanSpace ℝ (ParamIndex (linearDeepArch n 2)) ↦
          evalUpTo (linearDeepArch n 2)
            (zeroBiasParams ((toEuclideanCLM _).symm u)) ℓ.succ x j) =
          fun u ↦ ∑ i : Fin 2,
            (zeroBiasParams ((toEuclideanCLM _).symm u) ℓ).weight j i *
              evalUpTo (linearDeepArch n 2) (zeroBiasParams ((toEuclideanCLM _).symm u))
                ℓ.castSucc x i := by
      funext u
      have hAct : (linearDeepArch n 2).activation ℓ = id := rfl
      rw [evalUpTo_succ, layerMap_apply, hAct]
      simp [zeroBiasParams_bias]
    rw [hEqLayer]
    exact ContDiff.sum fun i _ ↦ (hW i).mul (hPrev i)

private lemma continuous_dropRawGrad (n : ℕ) (b : Bool) :
    Continuous (fun w : NetworkParams (linearDeepArch n 2) ↦ dropRawGrad n w b) := by
  have hRawEq : (fun w : NetworkParams (linearDeepArch n 2) ↦ dropRawGrad n w b) =
      fun w ↦ paramGrad (linearDeepArch n 2)
        (fun v ↦ sqLoss (evalBiasFree (linearDeepArch n 2) v (dropInput b)) (dropTarget b)) w := by
    funext w
    rw [dropRawGrad, biasFreeEmpiricalGradEst_def, dropBatch]
    simp
  rw [hRawEq]
  have hContDiff :
      ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (ParamIndex (linearDeepArch n 2)) ↦
        sqLoss (evalBiasFree (linearDeepArch n 2) ((toEuclideanCLM _).symm u) (dropInput b))
          (dropTarget b)) := by
    have hEval := contDiff_evalUpTo_zeroBias_linear n (dropInput b) (Fin.last (n + 1))
    have hEqLoss :
        (fun u : EuclideanSpace ℝ (ParamIndex (linearDeepArch n 2)) ↦
          sqLoss (evalBiasFree (linearDeepArch n 2) ((toEuclideanCLM _).symm u) (dropInput b))
            (dropTarget b)) =
          fun u ↦ (1 / 2 : ℝ) * ∑ j : Fin 2,
            (evalUpTo (linearDeepArch n 2) (zeroBiasParams ((toEuclideanCLM _).symm u))
              (Fin.last (n + 1)) (dropInput b) j - dropTarget b j) ^ 2 := by
      funext u
      rw [sqLoss_def, evalBiasFree_def, eval_def]
    rw [hEqLoss]
    refine contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_)
    exact (((contDiff_pi.mp hEval) j).sub contDiff_const).pow 2
  have hContFDeriv : Continuous (fun w : NetworkParams (linearDeepArch n 2) ↦
      fderiv ℝ ((fun v ↦ sqLoss (evalBiasFree (linearDeepArch n 2) v (dropInput b))
        (dropTarget b)) ∘ (toEuclideanCLM _).symm)
        (toEuclideanCLM (linearDeepArch n 2) w)) :=
    (hContDiff.continuous_fderiv (by simp)).comp (toEuclideanCLM _).continuous
  have hEqGrad : (fun w : NetworkParams (linearDeepArch n 2) ↦
      paramGrad (linearDeepArch n 2)
        (fun v ↦ sqLoss (evalBiasFree (linearDeepArch n 2) v (dropInput b)) (dropTarget b)) w) =
      fun w ↦ (toEuclideanCLM (linearDeepArch n 2)).symm
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (ParamIndex (linearDeepArch n 2)))).symm
          (fderiv ℝ ((fun v ↦ sqLoss (evalBiasFree (linearDeepArch n 2) v (dropInput b))
            (dropTarget b)) ∘ (toEuclideanCLM _).symm)
            (toEuclideanCLM (linearDeepArch n 2) w))) := by
    funext w
    rw [paramGrad_def, coe_toEuclideanCLM_symm, coe_toEuclideanCLM]
  rw [hEqGrad]
  exact (toEuclideanCLM _).symm.continuous.comp
    ((InnerProductSpace.toDual ℝ _).symm.continuous.comp hContFDeriv)

theorem measurable_uncurry_dropGrad (n : ℕ) :
    Measurable (Function.uncurry (dropGrad n)) := by
  have hCont : ∀ b : Bool,
      Continuous (fun w : NetworkParams (linearDeepArch n 2) ↦ dropGrad n w b) := fun b ↦ by
    have hRaw := continuous_dropRawGrad n b
    have hDen : Continuous (fun w : NetworkParams (linearDeepArch n 2) ↦
        (1 : ℝ) / (1 + paramNorm (dropRawGrad n w b))) :=
      continuous_const.div (continuous_const.add (continuous_paramNorm.comp hRaw))
        fun w ↦ ne_of_gt (by linarith [paramNorm_nonneg (dropRawGrad n w b)])
    exact hDen.smul hRaw
  have hEq : Function.uncurry (dropGrad n) =
      fun p : NetworkParams (linearDeepArch n 2) × Bool ↦
        if p.2 = true then dropGrad n p.1 true else dropGrad n p.1 false := by
    funext ⟨w, b⟩
    cases b <;> rfl
  rw [hEq]
  refine Measurable.ite (measurable_snd (measurableSet_singleton true))
    ((hCont true).measurable.comp measurable_fst)
    ((hCont false).measurable.comp measurable_fst)

theorem hasZeroUpdatesOnNoPath_dropGrad (n t : ℕ) :
    HasZeroUpdatesOnNoPath (linearDeepArch n 2) (dropFilter n t) (dropGrad n) := by
  have hRaw := hasZeroUpdatesOnNoPath_linearDeepArch_sqLoss (Ω := DropOmega) n 2 1
    (fun _ b ↦ dropInput b) (fun _ b ↦ dropTarget b) dropBatch (dropFilter n t)
  rw [hasZeroUpdatesOnNoPath_iff] at hRaw ⊢
  intro ω hEmpty w b
  have hZeroRaw := hRaw ω hEmpty w b
  have hEq : dropRawGrad n (hadamard (dropFilter n t ω) w) b =
      biasFreeEmpiricalGradEst (linearDeepArch n 2) sqLoss
        (fun _ b ↦ dropInput b) (fun _ b ↦ dropTarget b) dropBatch
        (hadamard (dropFilter n t ω) w) b := rfl
  rw [dropGrad, hadamard_smul_right, hEq, hZeroRaw, smul_zero]

/-- Almost-sure zero-update witness (`\label{ass:4:zero_updates}` in `arXiv:2512.13853v3`) on
Witness 2. -/
theorem hasZeroUpdatesOnNoPathAE_dropGrad (n t : ℕ) :
    HasZeroUpdatesOnNoPathAE dropMu (linearDeepArch n 2) (dropFilter n t) (dropGrad n)
      (dropNoise n t) :=
  (hasZeroUpdatesOnNoPath_dropGrad n t).ae dropMu (dropNoise n t)

private lemma paramNorm_dropGrad_le_one (n : ℕ) (w : NetworkParams (linearDeepArch n 2))
    (b : Bool) :
    paramNorm (dropGrad n w b) ≤ 1 := by
  rw [dropGrad, paramNorm_smul]
  have hPos : 0 < 1 + paramNorm (dropRawGrad n w b) := by
    linarith [paramNorm_nonneg (dropRawGrad n w b)]
  rw [abs_of_nonneg (div_nonneg zero_le_one hPos.le), one_div, inv_mul_le_iff₀ hPos]
  linarith [paramNorm_nonneg (dropRawGrad n w b)]

theorem hasUniformSecondMomentBound_dropGrad :
    HasUniformSecondMomentBound dropMu (fun n ↦ linearDeepArch n 2) dropGrad dropNoise := by
  rw [hasUniformSecondMomentBound_iff]
  refine ⟨1, zero_le_one, fun n t w ↦ ?_⟩
  have hMeas : Measurable (fun ω : DropOmega ↦ paramNorm (dropGrad n w (dropNoise n t ω)) ^ 2) :=
    (measurable_paramNorm.comp
      ((measurable_uncurry_dropGrad n).comp
        (measurable_const.prodMk (measurable_dropNoise n t)))).pow_const 2
  have hLe : ∀ᵐ ω ∂dropMu, paramNorm (dropGrad n w (dropNoise n t ω)) ^ 2 ≤ 1 := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have h1 := paramNorm_dropGrad_le_one n w (dropNoise n t ω)
    nlinarith [paramNorm_nonneg (dropGrad n w (dropNoise n t ω))]
  have hBound : ∀ᵐ ω ∂dropMu, ‖paramNorm (dropGrad n w (dropNoise n t ω)) ^ 2‖ ≤ 1 :=
    hLe.mono fun ω h ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hInt :
      Integrable (fun ω : DropOmega ↦ paramNorm (dropGrad n w (dropNoise n t ω)) ^ 2) dropMu :=
    Integrable.of_bound hMeas.aestronglyMeasurable 1 hBound
  refine ⟨hInt, ?_⟩
  calc
    ∫ ω : DropOmega, paramNorm (dropGrad n w (dropNoise n t ω)) ^ 2 ∂dropMu
      ≤ ∫ _ : DropOmega, (1 : ℝ) ∂dropMu :=
        integral_mono_ae hInt (integrable_const _) hLe
    _ = 1 := by
        rw [integral_const, probReal_univ, one_smul]

theorem hasUniformGradientMomentBound_dropGrad :
    HasUniformGradientMomentBound dropMu (fun n ↦ linearDeepArch n 2) dropGrad dropNoise :=
  hasUniformGradientMomentBound_of_secondMoment hasUniformSecondMomentBound_dropGrad

/-- Non-degeneracy of Witness 2: the clipped gradient estimator on `dropInitWeight 0` is nonzero.
-/
theorem dropGrad_zero_initWeight_true_ne_zero :
    dropGrad 0 (dropInitWeight 0) true ≠ 0 := by
  intro hZero
  have hScaled : dropRawGrad 0 (dropInitWeight 0) true = 0 := by
    have hDenPos : 0 < 1 + paramNorm (dropRawGrad 0 (dropInitWeight 0) true) := by
      linarith [paramNorm_nonneg (dropRawGrad 0 (dropInitWeight 0) true)]
    have hPos : (1 / (1 + paramNorm (dropRawGrad 0 (dropInitWeight 0) true))) ≠ 0 :=
      div_ne_zero one_ne_zero hDenPos.ne'
    exact (smul_eq_zero.mp hZero).resolve_left hPos
  have hRaw :
      paramGrad (linearDeepArch 0 2)
        (fun v ↦ sqLoss (evalBiasFree (linearDeepArch 0 2) v (dropInput true)) (dropTarget true))
        (dropInitWeight 0) = 0 := by
    simpa [dropRawGrad, biasFreeEmpiricalGradEst_def, dropBatch] using hScaled
  have hFDerivZero :
      fderiv ℝ
          ((fun v ↦ sqLoss (evalBiasFree (linearDeepArch 0 2) v (dropInput true))
            (dropTarget true)) ∘ (toEuclideanCLM (linearDeepArch 0 2)).symm)
          (toEuclidean (linearDeepArch 0 2) (dropInitWeight 0)) = 0 := by
    have hEuc := congrArg (toEuclidean (linearDeepArch 0 2)) hRaw
    rw [paramGrad_def, LinearEquiv.apply_symm_apply, map_zero] at hEuc
    simpa using congrArg
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (ParamIndex (linearDeepArch 0 2)))) hEuc
  let u0 : EuclideanSpace ℝ (ParamIndex (linearDeepArch 0 2)) :=
    toEuclidean (linearDeepArch 0 2) (dropInitWeight 0)
  have hDiff :
      DifferentiableAt ℝ
        ((fun v ↦ sqLoss (evalBiasFree (linearDeepArch 0 2) v (dropInput true))
          (dropTarget true)) ∘ (toEuclideanCLM (linearDeepArch 0 2)).symm)
        u0 :=
    differentiable_sqLoss_evalBiasFree (linearDeepArch 0 2)
      (differentiable_activation_linearDeepArch 0 2) (dropInput true) (dropTarget true) u0
  have hLine : HasDerivAt (fun s : ℝ ↦ (1 + s) • u0) u0 0 := by
    have hId : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) + s) 1 0 := (hasDerivAt_id 0).const_add 1
    simpa using hId.smul_const u0
  have hComp := hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)
  have hConstFun :
      (fun s : ℝ ↦
        ((fun v ↦ sqLoss (evalBiasFree (linearDeepArch 0 2) v (dropInput true))
          (dropTarget true)) ∘ (toEuclideanCLM (linearDeepArch 0 2)).symm) ((1 + s) • u0)) =
        fun s : ℝ ↦ (1 / 2 : ℝ) * (1 + s) ^ 2 := by
    funext s
    have hSymm : (toEuclideanCLM (linearDeepArch 0 2)).symm ((1 + s) • u0) =
        (1 + s) • dropInitWeight 0 := by
      simp [u0, coe_toEuclideanCLM_symm]
    have hEval : evalBiasFree (linearDeepArch 0 2) ((1 + s) • dropInitWeight 0) (dropInput true) =
        ![1 + s, 0] := by
      ext j
      have hLast : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
      have hCS : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
      rw [evalBiasFree_def, eval_def, hLast, evalUpTo_succ, hCS, evalUpTo_zero, layerMap_apply]
      have hAct : (linearDeepArch 0 2).activation (0 : Fin 1) = id := rfl
      rw [hAct]
      fin_cases j <;> simp [dropInitWeight, dropInput]
    simp only [Function.comp_apply, hSymm, hEval, sqLoss_def, dropTarget, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hZeroDeriv : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 + s) ^ 2) 0 0 := by
    have hDeriv0 :
        (fderiv ℝ
            ((fun v ↦ sqLoss (evalBiasFree (linearDeepArch 0 2) v (dropInput true))
              (dropTarget true)) ∘ (toEuclideanCLM (linearDeepArch 0 2)).symm)
            u0) u0 = 0 := by
      change (fderiv ℝ _ (toEuclidean (linearDeepArch 0 2) (dropInitWeight 0))) u0 = 0
      rw [hFDerivZero, zero_apply]
    rw [hDeriv0] at hComp
    dsimp only [Function.comp_def] at hComp hConstFun
    rwa [hConstFun] at hComp
  have hOneDeriv : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 + s) ^ 2) 1 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) + s) 1 0 := (hasDerivAt_id 0).const_add 1
    convert (h1.mul h1).const_mul (1 / 2 : ℝ) using 1
    · funext s
      simp only [Pi.mul_apply]
      ring
    · norm_num
  have hZeroOne : (0 : ℝ) = 1 := hZeroDeriv.unique hOneDeriv
  norm_num at hZeroOne

/-- Concrete Theorem 4.3 instantiation on the deep bias-free dropconnect
witness `dropMu` / `dropGrad`. -/
theorem dropconnect_sub_le_concrete (T : ℕ → ℕ) :
    (∀ n : ℕ, Integrable (fun ω ↦
        paramNorm (dropoutSgdIter (dropInitWeight n) (dropStepSize n) (dropFilter n) (dropGrad n)
          (dropNoise n) (T n) ω - dropInitWeight n)) dropMu) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
        ∫ ω, paramNorm (dropoutSgdIter (dropInitWeight n) (dropStepSize n) (dropFilter n)
            (dropGrad n) (dropNoise n) (T n) ω - dropInitWeight n) ∂dropMu ≤
          M * thetaLaw (linearDeepArch n 2)
            (dropconnectPMF (1 / 2) (by norm_num) (by norm_num) 2 n (fun _ x ↦ x)).toMeasure *
            ∑ t ∈ Finset.range (T n), dropStepSize n t :=
  exists_pos_integral_paramNorm_dropoutSgdIter_sub_le_of_iIndepFun dropMu
    (fun n ↦ linearDeepArch n 2) dropInitWeight dropStepSize
    (fun _ _ ↦ by rw [dropStepSize]; positivity)
    (fun n ↦ (dropconnectPMF (1 / 2) (by norm_num) (by norm_num) 2 n (fun _ x ↦ x)).toMeasure)
    measurable_dropFilter hasLaw_dropFilter
    (fun n t ↦ hasLaw_dropconnectPMF_ae_isBinaryFilter (hasLaw_dropFilter n t))
    measurable_uncurry_dropGrad measurable_dropNoise iIndepFun_dropStepFamily
    hasUniformSecondMomentBound_dropGrad hasZeroUpdatesOnNoPath_dropGrad T

/-- Concrete Theorem 4.3 instantiation via `HasZeroUpdatesOnNoPathAE` on
`dropMu` / `dropGrad`. -/
theorem dropconnect_sub_le_ae_concrete (T : ℕ → ℕ) :
    (∀ n : ℕ, Integrable (fun ω ↦
        paramNorm (dropoutSgdIter (dropInitWeight n) (dropStepSize n) (dropFilter n) (dropGrad n)
          (dropNoise n) (T n) ω - dropInitWeight n)) dropMu) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
        ∫ ω, paramNorm (dropoutSgdIter (dropInitWeight n) (dropStepSize n) (dropFilter n)
            (dropGrad n) (dropNoise n) (T n) ω - dropInitWeight n) ∂dropMu ≤
          M * thetaLaw (linearDeepArch n 2)
            (dropconnectPMF (1 / 2) (by norm_num) (by norm_num) 2 n (fun _ x ↦ x)).toMeasure *
            ∑ t ∈ Finset.range (T n), dropStepSize n t :=
  exists_pos_integral_paramNorm_dropoutSgdIter_sub_le_of_iIndepFun_ae dropMu
    (fun n ↦ linearDeepArch n 2) dropInitWeight dropStepSize
    (fun _ _ ↦ by rw [dropStepSize]; positivity)
    (fun n ↦ (dropconnectPMF (1 / 2) (by norm_num) (by norm_num) 2 n (fun _ x ↦ x)).toMeasure)
    measurable_dropFilter hasLaw_dropFilter
    (fun n t ↦ hasLaw_dropconnectPMF_ae_isBinaryFilter (hasLaw_dropFilter n t))
    measurable_uncurry_dropGrad measurable_dropNoise iIndepFun_dropStepFamily
    hasUniformSecondMomentBound_dropGrad hasZeroUpdatesOnNoPathAE_dropGrad T

/-- Concrete Corollary 4.4(ii) breakdown theorem on deep bias-free
dropconnect (`W = 2`, `p = 1 / 2`, `α_t = 1 / (t + 1)`, `T(n) = n`): the expected parameter
displacement vanishes as depth $n \to \infty$. -/
theorem tendsto_integral_paramNorm_dropconnect_concrete :
    Tendsto (fun n : ℕ ↦
      ∫ ω, paramNorm (dropoutSgdIter (dropInitWeight n) (dropStepSize n) (dropFilter n)
        (dropGrad n) (dropNoise n) n ω - dropInitWeight n) ∂dropMu)
      atTop (nhds 0) := by
  have hp₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hp₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hT : (fun n : ℕ ↦ (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.exp (Real.exp ((1 / 2 : ℝ) * (n : ℝ) * (1 / 2 : ℝ) ^ (2 ^ 2)))) := by
    refine Asymptotics.IsBigO.of_bound 32 (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hExp1 : (n : ℝ) / 32 ≤ Real.exp ((n : ℝ) / 32) := by
      linarith [Real.add_one_le_exp ((n : ℝ) / 32)]
    have hExp2 : Real.exp ((n : ℝ) / 32) ≤ Real.exp (Real.exp ((n : ℝ) / 32)) := by
      linarith [Real.add_one_le_exp (Real.exp ((n : ℝ) / 32))]
    have hDiv : (1 / 2 : ℝ) * (n : ℝ) * (1 / 2 : ℝ) ^ (2 ^ 2) = (n : ℝ) / 32 := by ring
    rw [hDiv]
    linarith
  have hDivg : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ (2 ^ 2)) atTop atTop := by
    have hC : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 ^ 2) := by norm_num
    exact tendsto_natCast_atTop_atTop.atTop_mul_const hC
  exact tendsto_integral_paramNorm_dropconnect_sub_zero_of_harmonic dropMu
    (fun _ ↦ 2) (fun _ _ x ↦ x) dropInitWeight (α := dropStepSize)
    (c := 1 / 2) (α₀ := 1) (p := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ ↦ rfl) hp₀ hp₁ measurable_dropFilter hasLaw_dropFilter measurable_uncurry_dropGrad
    measurable_dropNoise
    (fun n t ↦ indepFun_dropoutSgdIter_of_iIndepFun (dropInitWeight n) (dropStepSize n)
      (measurable_dropFilter n) (measurable_dropNoise n) (measurable_uncurry_dropGrad n)
      (iIndepFun_dropStepFamily n) t)
    hasUniformGradientMomentBound_dropGrad hasZeroUpdatesOnNoPath_dropGrad hT hDivg

/-! ### Witness 3: Deep Biased Nonlinear Modified Dropout Risk Decomposition -/

/-- Depth-$2$, width-$2$ nonlinear architecture with nonzero-at-origin activation
$\sigma(t) = \arctan t + 1$. -/
noncomputable abbrev modArch : Architecture 2 :=
  constWidthArch 2 2 (fun _ t ↦ Real.arctan t + 1)

/-- Concrete parameter vector for `modArch` with all weights and biases equal to `1`. -/
noncomputable def modParams : NetworkParams modArch :=
  fun _ ↦
    { weight := Matrix.of fun _ _ ↦ (1 : ℝ)
      bias := fun _ ↦ 1 }

/-- Joint probability space for Witness 3 pairing dropconnect filters with binary data samples. -/
abbrev ModOmega : Type :=
  NetworkParams modArch × Bool

/-- Product probability measure
`(dropconnectPMF (1 / 2) ...).toMeasure.prod fairCoinPMF.toMeasure`. -/
noncomputable def modMu : Measure ModOmega :=
  (dropconnectPMF (1 / 2) (by norm_num) (by norm_num) 2 2
      (fun _ t ↦ Real.arctan t + 1)).toMeasure.prod
    fairCoinPMF.toMeasure

instance instIsProbabilityMeasureModMu : IsProbabilityMeasure modMu := by
  rw [modMu]
  infer_instance

/-- Dropconnect filter coordinate projection on `ModOmega`. -/
def modFilter : ModOmega → NetworkParams modArch :=
  Prod.fst

/-- Data feature coordinate map on `ModOmega`. -/
def modInput : ModOmega → Fin 2 → ℝ
  | (_, false) => ![1, 0]
  | (_, true) => ![0, 1]

/-- Data label coordinate map on `ModOmega`. -/
def modTarget : ModOmega → Fin 2 → ℝ
  | (_, false) => ![1, 0]
  | (_, true) => ![0, 1]

theorem isDeep_modArch : IsDeep 2 := by
  rw [isDeep_iff]
  omega

theorem not_hasZeroAtOriginActivations_modArch :
    ¬ HasZeroAtOriginActivations modArch := by
  rw [hasZeroAtOriginActivations_iff]
  intro h
  have h0 := h 0
  have hAct : modArch.activation 0 = fun t ↦ Real.arctan t + 1 := rfl
  rw [hAct] at h0
  simp at h0

theorem not_isBiasFreeParams_modParams :
    ¬ IsBiasFreeParams modParams := by
  rw [isBiasFreeParams_iff]
  intro h
  have h0 := congrFun (h 0) 0
  simp [modParams] at h0

theorem hasLaw_modFilter :
    HasLaw modFilter
      (dropconnectPMF (1 / 2) (by norm_num) (by norm_num) 2 2
        (fun _ t ↦ Real.arctan t + 1)).toMeasure
      modMu := by
  refine ⟨measurable_fst.aemeasurable, ?_⟩
  rw [modFilter, modMu, Measure.map_fst_prod, measure_univ, one_smul]

theorem mod_pathEvent_prob_bounds :
    0 < modMu.real (pathEvent modArch modFilter) ∧
      modMu.real (pathEvent modArch modFilter) < 1 := by
  rw [hasLaw_dropconnectPMF_real_pathEvent hasLaw_modFilter]
  have hLow : (1 - (1 / 2 : ℝ) ^ 2) ^ (2 + 1) ≤ thetaBond (1 / 2 : ℝ) 2 2 :=
    one_sub_pow_le_thetaBond (by norm_num) (by norm_num) 2 2
  have hHigh : thetaBond (1 / 2 : ℝ) 2 2 ≤ (1 - (1 / 2 : ℝ) ^ (2 ^ 2)) ^ (2 + 1) :=
    thetaBond_le_one_sub_pow_sq (by norm_num) (by norm_num) 2 2
  exact ⟨lt_of_lt_of_le (by norm_num) hLow, lt_of_le_of_lt hHigh (by norm_num)⟩

theorem hasZeroUpdatesOnNoPath_modifiedFilter_concrete
    {Ξ : Type*} (g : NetworkParams modArch → Ξ → NetworkParams modArch) :
    HasZeroUpdatesOnNoPath modArch (modifiedFilter modArch modFilter) g :=
  hasZeroUpdatesOnNoPath_modifiedFilter modArch modFilter g

private lemma mod_integrable_risk (w : NetworkParams modArch) :
    Integrable (fun ω : ModOmega ↦ sqLoss (eval modArch w (modInput ω)) (modTarget ω)) modMu := by
  have hMeas : Measurable (fun ω : ModOmega ↦
      sqLoss (eval modArch w (modInput ω)) (modTarget ω)) := by
    have hEq : (fun ω : ModOmega ↦ sqLoss (eval modArch w (modInput ω)) (modTarget ω)) =
        fun ω ↦ if ω.2 = true then
          sqLoss (eval modArch w ![0, 1]) ![0, 1]
        else
          sqLoss (eval modArch w ![1, 0]) ![1, 0] := by
      funext ⟨_, b⟩
      cases b <;> rfl
    rw [hEq]
    exact Measurable.ite (measurable_snd (measurableSet_singleton true))
      measurable_const measurable_const
  have hBound : ∀ᵐ ω ∂modMu, ‖sqLoss (eval modArch w (modInput ω)) (modTarget ω)‖ ≤
      (Real.pi / 2 + 2) ^ 2 := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hEvalNonneg : 0 ≤ sqLoss (eval modArch w (modInput ω)) (modTarget ω) := by
      rw [sqLoss_def]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Real.norm_of_nonneg hEvalNonneg, sqLoss_def]
    have hTerm : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
        (eval modArch w (modInput ω) j - modTarget ω j) ^ 2 ≤ (Real.pi / 2 + 2) ^ 2 := by
      intro j _
      have hLast : (Fin.last 3 : Fin 4) = (2 : Fin 3).succ := rfl
      have hAct : modArch.activation (2 : Fin 3) = fun t ↦ Real.arctan t + 1 := rfl
      have hForm : ∃ t : ℝ, eval modArch w (modInput ω) j = Real.arctan t + 1 := by
        refine ⟨(∑ i : Fin 2, (w 2).weight j i *
            evalUpTo modArch w (2 : Fin 3).castSucc (modInput ω) i) + (w 2).bias j, ?_⟩
        rw [eval_def, hLast, evalUpTo_succ, layerMap_apply, hAct]
      rcases hForm with ⟨t, ht⟩
      have hAtan : |Real.arctan t| ≤ Real.pi / 2 :=
        abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan t).le, (Real.arctan_lt_pi_div_two t).le⟩
      have hTgt : |modTarget ω j| ≤ 1 := by
        rcases ω with ⟨_, false | true⟩ <;> fin_cases j <;> norm_num [modTarget]
      have hAbs : |eval modArch w (modInput ω) j - modTarget ω j| ≤ Real.pi / 2 + 2 := by
        rw [ht]
        have h1 : |Real.arctan t + 1 - modTarget ω j| ≤
            |Real.arctan t| + |1 - modTarget ω j| := by
          simpa [add_sub_assoc] using abs_add_le (Real.arctan t) (1 - modTarget ω j)
        have h2 : |1 - modTarget ω j| ≤ 2 := by
          calc
            |1 - modTarget ω j| ≤ |1| + |modTarget ω j| := abs_sub _ _
            _ ≤ 1 + 1 := by rw [abs_one]; linarith [hTgt]
            _ = 2 := by norm_num
        linarith
      calc
        (eval modArch w (modInput ω) j - modTarget ω j) ^ 2
          = |eval modArch w (modInput ω) j - modTarget ω j| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.pi / 2 + 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ hTerm j hj)
      (by norm_num)).trans_eq (by simp)
  exact Integrable.of_bound hMeas.aestronglyMeasurable _ hBound

private lemma mod_integrable_filtered_risk :
    Integrable
      (fun ω : ModOmega ↦
        sqLoss (eval modArch (hadamard (modFilter ω) modParams) (modInput ω)) (modTarget ω))
      modMu := by
  have hContF : ∀ b : Bool,
      Continuous (fun f : NetworkParams modArch ↦
        sqLoss (eval modArch (hadamard f modParams) (modInput (f, b))) (modTarget (f, b))) := by
    intro b
    have hComp : ∀ ℓ : Fin 4, Continuous (fun f : NetworkParams modArch ↦
        evalUpTo modArch (hadamard f modParams) ℓ (modInput (f, b))) := by
      refine Fin.induction ?_ ?_
      · have hEq : (fun f : NetworkParams modArch ↦
            evalUpTo modArch (hadamard f modParams) 0 (modInput (f, b))) =
            fun _ ↦ match b with | false => ![1, 0] | true => ![0, 1] := by
          funext f
          ext j
          rw [evalUpTo_zero]
          cases b <;> rfl
        rw [hEq]
        exact continuous_const
      · intro ℓ ih
        refine continuous_pi fun j ↦ ?_
        have hEq : (fun f : NetworkParams modArch ↦
            evalUpTo modArch (hadamard f modParams) ℓ.succ (modInput (f, b)) j) =
            fun f ↦ Real.arctan
              ((∑ i : Fin 2, (hadamard f modParams ℓ).weight j i *
                  evalUpTo modArch (hadamard f modParams) ℓ.castSucc (modInput (f, b)) i) +
                (hadamard f modParams ℓ).bias j) + 1 := by
          funext f
          have hAct : modArch.activation ℓ = fun t ↦ Real.arctan t + 1 := rfl
          rw [evalUpTo_succ, layerMap_apply, hAct]
        rw [hEq]
        have hW : ∀ i : Fin 2, Continuous (fun f : NetworkParams modArch ↦
            (hadamard f modParams ℓ).weight j i) := fun i ↦ by
          have hHad : Continuous (fun f : NetworkParams modArch ↦ hadamard f modParams) :=
            continuous_hadamard.comp (continuous_id.prodMk continuous_const)
          exact (continuous_apply i).comp ((continuous_apply j).comp
            (AffineLayer.continuous_weight.comp ((continuous_apply ℓ).comp hHad)))
        have hB : Continuous (fun f : NetworkParams modArch ↦
            (hadamard f modParams ℓ).bias j) := by
          have hHad : Continuous (fun f : NetworkParams modArch ↦ hadamard f modParams) :=
            continuous_hadamard.comp (continuous_id.prodMk continuous_const)
          exact (continuous_apply j).comp
            (AffineLayer.continuous_bias.comp ((continuous_apply ℓ).comp hHad))
        have hSum : Continuous (fun f : NetworkParams modArch ↦
            (∑ i : Fin 2, (hadamard f modParams ℓ).weight j i *
                evalUpTo modArch (hadamard f modParams) ℓ.castSucc (modInput (f, b)) i) +
              (hadamard f modParams ℓ).bias j) := by
          simp only [Fin.sum_univ_two]
          exact (((hW 0).mul ((continuous_apply 0).comp ih)).add
            ((hW 1).mul ((continuous_apply 1).comp ih))).add hB
        exact (Real.continuous_arctan.comp hSum).add continuous_const
    have hLossEq : (fun f : NetworkParams modArch ↦
        sqLoss (eval modArch (hadamard f modParams) (modInput (f, b))) (modTarget (f, b))) =
        fun f ↦ (1 / 2 : ℝ) * ∑ j : Fin 2,
          (evalUpTo modArch (hadamard f modParams) (Fin.last 3) (modInput (f, b)) j -
            modTarget (f, b) j) ^ 2 := by
      funext f
      rw [sqLoss_def, eval_def]
    rw [hLossEq]
    simp only [Fin.sum_univ_two]
    have hCoord : ∀ j : Fin 2, Continuous (fun f : NetworkParams modArch ↦
        (evalUpTo modArch (hadamard f modParams) (Fin.last 3) (modInput (f, b)) j -
          modTarget (f, b) j) ^ 2) := fun j ↦ by
      have hSub := ((continuous_apply j).comp (hComp (Fin.last 3))).sub
        (continuous_const : Continuous fun _ : NetworkParams modArch ↦ modTarget (0, b) j)
      have hSubEq : (fun f : NetworkParams modArch ↦
          (evalUpTo modArch (hadamard f modParams) (Fin.last 3) (modInput (f, b)) j -
            modTarget (f, b) j) ^ 2) =
          fun f ↦ (evalUpTo modArch (hadamard f modParams) (Fin.last 3) (modInput (f, b)) j -
            modTarget (0, b) j) ^ 2 := by
        funext f
        cases b <;> rfl
      rw [hSubEq]
      exact hSub.pow 2
    exact continuous_const.mul ((hCoord 0).add (hCoord 1))
  have hMeas : Measurable (fun ω : ModOmega ↦
      sqLoss (eval modArch (hadamard (modFilter ω) modParams) (modInput ω)) (modTarget ω)) := by
    have hEq : (fun ω : ModOmega ↦
        sqLoss (eval modArch (hadamard (modFilter ω) modParams) (modInput ω)) (modTarget ω)) =
        fun ω ↦ if ω.2 = true then
          sqLoss (eval modArch (hadamard ω.1 modParams) (modInput (ω.1, true)))
            (modTarget (ω.1, true))
        else
          sqLoss (eval modArch (hadamard ω.1 modParams) (modInput (ω.1, false)))
            (modTarget (ω.1, false)) := by
      funext ⟨f, b⟩
      cases b <;> rfl
    rw [hEq]
    exact Measurable.ite (measurable_snd (measurableSet_singleton true))
      ((hContF true).measurable.comp measurable_fst)
      ((hContF false).measurable.comp measurable_fst)
  have hBound : ∀ᵐ ω ∂modMu,
      ‖sqLoss (eval modArch (hadamard (modFilter ω) modParams) (modInput ω)) (modTarget ω)‖ ≤
        (Real.pi / 2 + 2) ^ 2 := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hEvalNonneg :
        0 ≤ sqLoss (eval modArch (hadamard (modFilter ω) modParams) (modInput ω))
            (modTarget ω) := by
      rw [sqLoss_def]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Real.norm_of_nonneg hEvalNonneg, sqLoss_def]
    have hTerm : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
        (eval modArch (hadamard (modFilter ω) modParams) (modInput ω) j - modTarget ω j) ^ 2 ≤
          (Real.pi / 2 + 2) ^ 2 := by
      intro j _
      have hLast : (Fin.last 3 : Fin 4) = (2 : Fin 3).succ := rfl
      have hAct : modArch.activation (2 : Fin 3) = fun t ↦ Real.arctan t + 1 := rfl
      have hForm : ∃ t : ℝ,
          eval modArch (hadamard (modFilter ω) modParams) (modInput ω) j = Real.arctan t + 1 := by
        refine ⟨(∑ i : Fin 2, ((hadamard (modFilter ω) modParams 2).weight j i) *
            evalUpTo modArch (hadamard (modFilter ω) modParams) (2 : Fin 3).castSucc
              (modInput ω) i) + (hadamard (modFilter ω) modParams 2).bias j, ?_⟩
        rw [eval_def, hLast, evalUpTo_succ, layerMap_apply, hAct]
      rcases hForm with ⟨t, ht⟩
      have hAtan : |Real.arctan t| ≤ Real.pi / 2 :=
        abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan t).le, (Real.arctan_lt_pi_div_two t).le⟩
      have hTgt : |modTarget ω j| ≤ 1 := by
        rcases ω with ⟨_, false | true⟩ <;> fin_cases j <;> norm_num [modTarget]
      have hAbs : |eval modArch (hadamard (modFilter ω) modParams) (modInput ω) j - modTarget ω j| ≤
          Real.pi / 2 + 2 := by
        rw [ht]
        have h1 : |Real.arctan t + 1 - modTarget ω j| ≤
            |Real.arctan t| + |1 - modTarget ω j| := by
          simpa [add_sub_assoc] using abs_add_le (Real.arctan t) (1 - modTarget ω j)
        have h2 : |1 - modTarget ω j| ≤ 2 := by
          calc
            |1 - modTarget ω j| ≤ |1| + |modTarget ω j| := abs_sub _ _
            _ ≤ 1 + 1 := by rw [abs_one]; linarith [hTgt]
            _ = 2 := by norm_num
        linarith
      calc
        (eval modArch (hadamard (modFilter ω) modParams) (modInput ω) j - modTarget ω j) ^ 2
          = |eval modArch (hadamard (modFilter ω) modParams) (modInput ω) j -
              modTarget ω j| ^ 2 := (sq_abs _).symm
        _ ≤ (Real.pi / 2 + 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ hTerm j hj)
      (by norm_num)).trans_eq (by simp)
  exact Integrable.of_bound hMeas.aestronglyMeasurable _ hBound

/-- Concrete dropout risk decomposition on the deep biased nonlinear
network `modArch` with `0 < θ < 1`. -/
theorem mod_dropoutRisk_eq_decomp :
    dropoutRisk modArch modFilter sqLoss modInput modTarget modMu modParams =
      modMu.real (pathEvent modArch modFilter) *
          dropoutPathRisk modArch modFilter sqLoss modInput modTarget modMu modParams +
        (1 - modMu.real (pathEvent modArch modFilter)) *
          dropoutNoPathRisk modArch modFilter sqLoss modInput modTarget modMu modParams :=
  dropoutRisk_eq_decomp modArch sqLoss modInput modTarget modMu modParams measurable_fst
    mod_integrable_filtered_risk

/-- Concrete no-path conditional risk input independence on `modArch`. -/
theorem mod_dropoutNoPathRisk_eq_zero_input :
    dropoutNoPathRisk modArch modFilter sqLoss modInput modTarget modMu modParams =
      ⨍ ω in (pathEvent modArch modFilter)ᶜ,
        sqLoss (eval modArch (hadamard (modFilter ω) modParams) 0) (modTarget ω) ∂modMu :=
  dropoutNoPathRisk_eq_zero_input modArch sqLoss modInput modTarget modMu modParams measurable_fst

/-- Concrete modified dropout risk decomposition on the deep biased nonlinear
network `modArch` with `0 < θ < 1`. -/
theorem mod_modifiedDropoutRisk_eq_decomp :
    modifiedDropoutRisk modArch modFilter sqLoss modInput modTarget modMu modParams =
      modMu.real (pathEvent modArch modFilter) *
          dropoutPathRisk modArch modFilter sqLoss modInput modTarget modMu modParams +
        (1 - modMu.real (pathEvent modArch modFilter)) *
          ∫ ω, sqLoss (eval modArch 0 (modInput ω)) (modTarget ω) ∂modMu := by
  have hLawSnd : HasLaw (Prod.snd : ModOmega → Bool) fairCoinPMF.toMeasure modMu := by
    refine ⟨measurable_snd.aemeasurable, ?_⟩
    rw [modMu, Measure.map_snd_prod, measure_univ, one_smul]
  have hIndepFstSnd : IndepFun (Prod.fst : ModOmega → NetworkParams modArch) Prod.snd modMu :=
    (indepFun_iff_hasLaw_prodMk_prod hasLaw_modFilter hLawSnd).mpr HasLaw.id
  have hXYMeas : Measurable (fun b : Bool ↦ (modInput (0, b), modTarget (0, b))) :=
    Measurable.of_discrete
  have hIndep : IndepFun modFilter (fun ω : ModOmega ↦ (modInput ω, modTarget ω)) modMu := by
    have hComp := hIndepFstSnd.comp measurable_id hXYMeas
    have hEqXY : ((fun b : Bool ↦ (modInput (0, b), modTarget (0, b))) ∘ Prod.snd) =
        fun ω : ModOmega ↦ (modInput ω, modTarget ω) := by
      funext ⟨_, b⟩
      cases b <;> rfl
    rwa [hEqXY] at hComp
  exact modifiedDropoutRisk_eq_decomp modArch sqLoss modInput modTarget modMu modParams
    measurable_fst hIndep measurable_sqLoss_uncurry mod_integrable_filtered_risk
    (mod_integrable_risk 0)

/-! ### Witness 4: Percolation Scaling Sequences and Proposition 3.5 Lower Bound -/

private lemma tendsto_log_natCast_atTop' : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_sqrt_log_natCast_atTop' :
    Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_log_natCast_atTop'

private lemma isLittleO_sqrt_log_log :
    (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) =o[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop 1,
    tendsto_sqrt_log_natCast_atTop'.eventually_ge_atTop ε⁻¹] with n hn1 hSqrt
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  have hBound : Real.sqrt (Real.log (n : ℝ)) ≤ ε * Real.log (n : ℝ) := calc
    Real.sqrt (Real.log (n : ℝ)) = 1 * Real.sqrt (Real.log (n : ℝ)) := (one_mul _).symm
    _ ≤ (ε * Real.sqrt (Real.log (n : ℝ))) * Real.sqrt (Real.log (n : ℝ)) := by
        gcongr; exact (inv_le_iff_one_le_mul₀' hε).mp hSqrt
    _ = ε * Real.log (n : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hLogPos.le]
  simpa [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hLogPos.le] using hBound

private lemma tendsto_floor_mul_div_atTop {c : ℝ} (hc : 0 ≤ c) {g : ℕ → ℝ}
    (hg : Tendsto g atTop atTop) :
    Tendsto (fun n : ℕ ↦ (Nat.floor (c * g n) : ℝ) / g n) atTop (nhds c) := by
  have hLow : Tendsto (fun n : ℕ ↦ c - 1 / g n) atTop (nhds c) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := c)).sub (tendsto_const_nhds.div_atTop hg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [hg.eventually_gt_atTop 0] with n hgn
  · rw [le_div_iff₀ hgn, sub_mul, div_mul_cancel₀ _ hgn.ne']
    exact (Nat.sub_one_lt_floor (c * g n)).le
  · rw [div_le_iff₀ hgn]
    exact Nat.floor_le (mul_nonneg hc hgn.le)

/-- Concrete Proposition 3.2(i) width $W_{\mathrm{super}}(n) = \lfloor (\log n)^2 \rfloor$. -/
noncomputable abbrev siteSuperWidth (n : ℕ) : ℕ := Nat.floor ((Real.log (n : ℝ)) ^ 2)

/-- Concrete Proposition 3.2(ii) width $W_{\mathrm{sub}}(n) = \lfloor \sqrt{\log n} \rfloor$. -/
noncomputable abbrev siteSubWidth (n : ℕ) : ℕ := Nat.floor (Real.sqrt (Real.log (n : ℝ)))

/-- Concrete Proposition 3.3 discrete critical width $W_c(n) = \lfloor c \log n \rfloor$. -/
noncomputable abbrev siteCritWidth (c : ℝ) (n : ℕ) : ℕ := Nat.floor (c * Real.log (n : ℝ))

/-- Concrete Proposition 3.3(iii) real critical width $w_c(n) = c \log n$. -/
noncomputable abbrev siteCritRealWidth (c : ℝ) (n : ℕ) : ℝ := c * Real.log (n : ℝ)

/-- Concrete Proposition 3.6(i) width $W_{\mathrm{bond,super}}(n) = \lfloor \log n \rfloor$. -/
noncomputable abbrev bondSuperWidth (n : ℕ) : ℕ := Nat.floor (Real.log (n : ℝ))

/-- Concrete Proposition 3.6(ii) width $W_{\mathrm{bond,sub}}(n) = 1$. -/
abbrev bondSubWidth (_ : ℕ) : ℕ := 1

/-- Concrete Prop 3.7 width $W_{\mathrm{bond,crit}}(n) = \lfloor \sqrt{c \log n} \rfloor$. -/
noncomputable abbrev bondCritWidth (c : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (Real.sqrt (c * Real.log (n : ℝ)))

/-- Prop 3.2(i) witness: $\log n = o(\lfloor (\log n)^2 \rfloor)$. -/
theorem isLittleO_log_siteSuperWidth :
    (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (siteSuperWidth n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop 1, tendsto_log_natCast_atTop'.eventually_ge_atTop 2,
    tendsto_log_natCast_atTop'.eventually_ge_atTop (2 / ε)] with n hn1 hGe2 hGeEps
  have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  have hFloor : (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (siteSuperWidth n : ℝ) := by
    nlinarith [Nat.lt_floor_add_one ((Real.log (n : ℝ)) ^ 2)]
  have hMul : 2 * Real.log (n : ℝ) ≤ (ε * Real.log (n : ℝ)) * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_right ((div_le_iff₀' hε).mp hGeEps) hLogPos.le
  have hProd : Real.log (n : ℝ) ≤ ε * (siteSuperWidth n : ℝ) :=
    (by linarith : Real.log (n : ℝ) ≤ ε * ((1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2)).trans
      (mul_le_mul_of_nonneg_left hFloor hε.le)
  simpa [Real.norm_of_nonneg hLogPos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)] using hProd

/-- Concrete Prop 3.2(i) threshold instantiation on `siteSuperWidth`. -/
theorem siteCritThreshold_siteSuperWidth : siteCritThreshold siteSuperWidth id = 1 :=
  siteCritThreshold_eq_one_of_omega_log isLittleO_log_siteSuperWidth

/-- Prop 3.2(ii) witness: $\lfloor \sqrt{\log n} \rfloor = o(\log n)$. -/
theorem isLittleO_siteSubWidth_log :
    (fun n : ℕ ↦ (siteSubWidth n : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) :=
  (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ by
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Nat.floor_le (Real.sqrt_nonneg _))).trans_isLittleO isLittleO_sqrt_log_log

/-- Concrete Prop 3.2(ii) threshold instantiation on `siteSubWidth`. -/
theorem siteCritThreshold_siteSubWidth : siteCritThreshold siteSubWidth id = 0 :=
  siteCritThreshold_eq_zero_of_isLittleO_log isLittleO_siteSubWidth_log

/-- Prop 3.3 discrete witness: $\lfloor c \log n \rfloor / \log n \to c$. -/
theorem tendsto_siteCritWidth_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (siteCritWidth c n : ℝ) / Real.log (n : ℝ)) atTop (nhds c) :=
  tendsto_floor_mul_div_atTop hc.le tendsto_log_natCast_atTop'

/-- Concrete Prop 3.3 threshold instantiation on `siteCritWidth c`. -/
theorem siteCritThreshold_siteCritWidth {c : ℝ} (hc : 0 < c) :
    siteCritThreshold (siteCritWidth c) id = Real.exp (-1 / c) :=
  siteCritThreshold_eq_exp_neg_inv_of_tendsto_div_log hc (tendsto_siteCritWidth_div_log hc)

/-- Prop 3.3(iii) real-width witness: $w_c(n) - c \log n \to 0$. -/
theorem tendsto_siteCritRealWidth_sub_mul_log (c : ℝ) :
    Tendsto (fun n : ℕ ↦ siteCritRealWidth c n - c * Real.log (n : ℝ)) atTop (nhds 0) := by simp

/-- Concrete Prop 3.3(iii) boundary limit on `siteCritRealWidth c`. -/
theorem tendsto_theta_siteCritRealWidth {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (1 - (Real.exp (-1 / c)) ^ siteCritRealWidth c n) ^ n)
      atTop (nhds (Real.exp (-1))) :=
  tendsto_one_sub_rpow_pow_exp_neg_one_of_sub_mul_log_tendsto_zero hc
    (tendsto_siteCritRealWidth_sub_mul_log c)

/-- Prop 3.5 literal lower-bound witness at $p = 1/2, W = 5, L = 2$. -/
theorem prop3_5_literal_lower_bound_witness :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧
      0 ≤ 1 - (1 / 2 : ℝ) ^ ((5 : ℝ) ^ 2 / 4 + (5 : ℝ) * Real.log 2 / Real.log (1 / 2)) ∧
      (1 - (1 / 2 : ℝ) ^ ((5 : ℝ) ^ 2 / 4 + (5 : ℝ) * Real.log 2 / Real.log (1 / 2))) ^ (2 + 1) ≤
        thetaBond (1 / 2 : ℝ) 5 2 ∧
      0 < thetaBond (1 / 2 : ℝ) 5 2 := by
  have hp₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hp₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hRpowLe : (1 / 2 : ℝ) ^ ((5 : ℝ) ^ 2 / 4) ≤ (1 / 2 : ℝ) ^ (6 : ℕ) := by
    rw [← Real.rpow_natCast (1 / 2 : ℝ) 6]
    exact Real.rpow_le_rpow_of_exponent_ge hp₀ hp₁.le (by norm_num)
  have hProdLt : (2 : ℝ) ^ 5 * (1 / 2 : ℝ) ^ ((5 : ℝ) ^ 2 / 4) < 1 :=
    (mul_le_mul_of_nonneg_left hRpowLe (by norm_num)).trans_lt (by norm_num)
  have hEq : (1 / 2 : ℝ) ^ ((5 : ℝ) ^ 2 / 4 + (5 : ℝ) * Real.log 2 / Real.log (1 / 2)) =
      (2 : ℝ) ^ 5 * (1 / 2 : ℝ) ^ ((5 : ℝ) ^ 2 / 4) := by
    simpa using rpow_bondChernoffExponent_eq hp₀ hp₁.ne 5
  have hBasePos :
      0 < 1 - (1 / 2 : ℝ) ^ ((5 : ℝ) ^ 2 / 4 + (5 : ℝ) * Real.log 2 / Real.log (1 / 2)) := by
    linarith
  have hLow := one_sub_chernoff_pow_le_thetaBond hp₀ hp₁ (W := 5) 2 (by simpa using hBasePos.le)
  exact ⟨hp₀, hp₁, hBasePos.le, hLow, lt_of_lt_of_le (pow_pos hBasePos 3) hLow⟩

/-- Prop 3.6(i) witness: $\sqrt{\log n} = o(\lfloor \log n \rfloor)$. -/
theorem isLittleO_sqrt_log_bondSuperWidth :
    (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) =o[atTop] (fun n : ℕ ↦ (bondSuperWidth n : ℝ)) :=
  isLittleO_sqrt_log_log.trans_isBigO (Asymptotics.IsBigO.of_bound 2 (by
    filter_upwards [tendsto_log_natCast_atTop'.eventually_ge_atTop 2] with n hn2
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith [Nat.lt_floor_add_one (Real.log (n : ℝ))]))

/-- Concrete Prop 3.6(i) threshold instantiation on `bondSuperWidth`. -/
theorem bondCritThreshold_bondSuperWidth : bondCritThreshold bondSuperWidth id = 1 :=
  bondCritThreshold_eq_one_of_omega_sqrt_log isLittleO_sqrt_log_bondSuperWidth

/-- Prop 3.6(ii) witness: $1 = o(\sqrt{\log n})$. -/
theorem isLittleO_bondSubWidth_sqrt_log :
    (fun n : ℕ ↦ (bondSubWidth n : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) := by
  have hConst : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) :=
    Asymptotics.isLittleO_const_left.mpr
      (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_sqrt_log_natCast_atTop'))
  simpa only [Nat.cast_one] using hConst

/-- Concrete Prop 3.6(ii) threshold instantiation on `bondSubWidth`. -/
theorem bondCritThreshold_bondSubWidth : bondCritThreshold bondSubWidth id = 0 :=
  bondCritThreshold_eq_zero_of_isLittleO_sqrt_log isLittleO_bondSubWidth_sqrt_log

/-- Prop 3.7 witness: $\lfloor \sqrt{c \log n} \rfloor / \sqrt{\log n} \to \sqrt{c}$. -/
theorem tendsto_bondCritWidth_div_sqrt_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (bondCritWidth c n : ℝ) / Real.sqrt (Real.log (n : ℝ)))
      atTop (nhds (Real.sqrt c)) :=
  (tendsto_floor_mul_div_atTop (Real.sqrt_nonneg c) tendsto_sqrt_log_natCast_atTop').congr
    fun _ ↦ by rw [← Real.sqrt_mul hc.le]

/-- Concrete Prop 3.7 threshold-interval instantiation on `bondCritWidth c`. -/
theorem bondCritThreshold_bondCritWidth {c : ℝ} (hc : 0 < c) :
    bondCritThreshold (bondCritWidth c) id ∈ Set.Icc (Real.exp (-4 / c)) (Real.exp (-1 / c)) :=
  bondCritThreshold_mem_Icc_of_tendsto_div_sqrt_log hc (tendsto_bondCritWidth_div_sqrt_log hc)

end Papers.arxiv_2512_13853
