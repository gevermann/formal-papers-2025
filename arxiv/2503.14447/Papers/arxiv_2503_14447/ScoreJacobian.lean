module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2503_14447.Identifiability
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Analysis.Matrix.EntrywiseOpNorm

/-!
# Log-Logistic Population DPD Score, Pointwise Score Jacobian, and Smoothness of $\xi_\tau$

This module defines the population DPD score map `llPopScore`, proves that it vanishes at the true
parameter $(\alpha_0, \beta_0)$, computes the exact Fréchet derivative `llRawScoreDerivMat` of the
pointwise raw score vector, and proves $C^2$ smoothness of $\xi_\tau(\alpha, \beta)$ to obtain
compact-ball Lipschitz bounds on $\nabla \xi_\tau$.

## Main declarations

- **Population score**: `llPopScoreAlpha`, `llPopScoreBeta`, `llPopScore`, `llPopScore_self`.
- **Pointwise & population score Jacobians**: `llRawScoreDerivMat`, `llScoreDerivMat`,
  `llScoreDeriv`, `llPopScoreDerivMat`, `llPopScoreDeriv`, `hasFDerivAt_llRawScoreVec`.
- **$C^2$ regularity of $\xi_\tau$**: `exists_bound_lip_xiDeriv`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section `\label{sec:2}`,
  lines 189–328): DPD estimating equations and smooth dependence of $\xi_\tau$ and the score
  Jacobian on $(\alpha, \beta)$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology Matrix

/-! ### 3. Population score, pointwise Jacobian, and `C²` regularity of `ξ_τ` -/

/-- First coordinate of the population DPD score map at true parameter `(α₀, β₀)`. -/
def llPopScoreAlpha (τ α₀ β₀ α β : ℝ) : ℝ :=
  ∫ x, (llRawScoreAlpha τ α β x - xiAlpha τ α β)
    ∂(TauCeti.Probability.logLogisticMeasure α₀ β₀)

/-- Definitional unfolding of `llPopScoreAlpha`. -/
theorem llPopScoreAlpha_def (τ α₀ β₀ α β : ℝ) :
    llPopScoreAlpha τ α₀ β₀ α β =
      ∫ x, (llRawScoreAlpha τ α β x - xiAlpha τ α β)
        ∂(TauCeti.Probability.logLogisticMeasure α₀ β₀) := by rfl

/-- Second coordinate of the population DPD score map at true parameter `(α₀, β₀)`. -/
def llPopScoreBeta (τ α₀ β₀ α β : ℝ) : ℝ :=
  ∫ x, (llRawScoreBeta τ α β x - xiBeta τ α β)
    ∂(TauCeti.Probability.logLogisticMeasure α₀ β₀)

/-- Definitional unfolding of `llPopScoreBeta`. -/
theorem llPopScoreBeta_def (τ α₀ β₀ α β : ℝ) :
    llPopScoreBeta τ α₀ β₀ α β =
      ∫ x, (llRawScoreBeta τ α β x - xiBeta τ α β)
        ∂(TauCeti.Probability.logLogisticMeasure α₀ β₀) := by rfl

/-- Population DPD score map `θ ↦ E_{θ₀}[u_τ(θ; X) - ξ_τ(θ)]` in `EuclideanSpace ℝ (Fin 2)`. -/
def llPopScore (τ α₀ β₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[llPopScoreAlpha τ α₀ β₀ (θ 0) (θ 1), llPopScoreBeta τ α₀ β₀ (θ 0) (θ 1)]

/-- Definitional unfolding of `llPopScore`. -/
theorem llPopScore_def (τ α₀ β₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    llPopScore τ α₀ β₀ θ =
      !₂[llPopScoreAlpha τ α₀ β₀ (θ 0) (θ 1), llPopScoreBeta τ α₀ β₀ (θ 0) (θ 1)] := by rfl

@[simp]
theorem llPopScore_zero_apply (τ α₀ β₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    llPopScore τ α₀ β₀ θ 0 = llPopScoreAlpha τ α₀ β₀ (θ 0) (θ 1) := by rfl

@[simp]
theorem llPopScore_one_apply (τ α₀ β₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    llPopScore τ α₀ β₀ θ 1 = llPopScoreBeta τ α₀ β₀ (θ 0) (θ 1) := by rfl

/-- The population DPD score vanishes at the true parameter `θ₀ = (α₀, β₀)`. -/
theorem llPopScore_self {τ α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ)
    (hmom : dpdMomentCondition β₀ τ) :
    llPopScore τ α₀ β₀ !₂[α₀, β₀] = 0 := by
  have := TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure hα₀ hβ₀
  have hpow : ∀ x ∈ Set.Ioi (0 : ℝ),
      (TauCeti.Probability.logLogisticPDFReal α₀ β₀ x) ^ τ *
          TauCeti.Probability.logLogisticPDFReal α₀ β₀ x =
        (TauCeti.Probability.logLogisticPDFReal α₀ β₀ x) ^ (1 + τ) := fun x hx ↦ by
    rw [Real.rpow_add (TauCeti.Probability.logLogisticPDFReal_pos hα₀ hβ₀ hx), Real.rpow_one,
      mul_comm]
  ext i; fin_cases i
  · have hintA : Integrable (llRawScoreAlpha τ α₀ β₀)
        (TauCeti.Probability.logLogisticMeasure α₀ β₀) :=
      (integrable_logLogisticMeasure_iff _).mpr
        ((integrableOn_logPdfDerivAlpha_mul_rpow hα₀ hβ₀ hτ hmom).congr_fun
          (fun x hx ↦ by rw [llRawScoreAlpha_def, mul_assoc, hpow x hx]) measurableSet_Ioi)
    change llPopScoreAlpha τ α₀ β₀ α₀ β₀ = 0
    rw [llPopScoreAlpha_def, integral_sub hintA (integrable_const _), integral_const, probReal_univ,
      one_smul, integral_logLogisticMeasure_eq_setIntegral,
      setIntegral_congr_fun measurableSet_Ioi
        (fun x hx ↦ by rw [llRawScoreAlpha_def, mul_assoc, hpow x hx]),
      integral_logPdfDerivAlpha_mul_rpow hα₀ hβ₀ hτ hmom, sub_self]
  · have hintB : Integrable (llRawScoreBeta τ α₀ β₀)
        (TauCeti.Probability.logLogisticMeasure α₀ β₀) :=
      (integrable_logLogisticMeasure_iff _).mpr
        ((integrableOn_logPdfDerivBeta_mul_rpow hα₀ hβ₀ hτ hmom).congr_fun
          (fun x hx ↦ by rw [llRawScoreBeta_def, mul_assoc, hpow x hx]) measurableSet_Ioi)
    change llPopScoreBeta τ α₀ β₀ α₀ β₀ = 0
    rw [llPopScoreBeta_def, integral_sub hintB (integrable_const _), integral_const, probReal_univ,
      one_smul, integral_logLogisticMeasure_eq_setIntegral,
      setIntegral_congr_fun measurableSet_Ioi
        (fun x hx ↦ by rw [llRawScoreBeta_def, mul_assoc, hpow x hx]),
      integral_logPdfDerivBeta_mul_rpow hα₀ hβ₀ hτ hmom, sub_self]

/-- Explicit Jacobian matrix of the raw DPD score `θ ↦ (u_{τ,α}(θ; x), u_{τ,β}(θ; x))` on
`x > 0`, expressed via `t = Real.sigmoid (β * Real.log (x / α))`. -/
def llRawScoreDerivMat (τ α β x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let L : ℝ := Real.log (x / α)
  let t : ℝ := Real.sigmoid (β * L)
  let u₁ : ℝ := (β / α) * (2 * t - 1)
  let u₂ : ℝ := 1 / β + L * (1 - 2 * t)
  let fτ : ℝ := (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ
  let h11 : ℝ := -(β / α ^ 2) * (2 * t - 1) - 2 * (β / α) ^ 2 * t * (1 - t) + τ * u₁ ^ 2
  let h12 : ℝ := (1 / α) * (2 * t - 1) + 2 * (β / α) * L * t * (1 - t) + τ * u₁ * u₂
  let h22 : ℝ := -(1 / β ^ 2) - 2 * L ^ 2 * t * (1 - t) + τ * u₂ ^ 2
  Matrix.of ![![h11 * fτ, h12 * fτ], ![h12 * fτ, h22 * fτ]]

/-- Definitional unfolding of `llRawScoreDerivMat`. -/
theorem llRawScoreDerivMat_def (τ α β x : ℝ) :
    llRawScoreDerivMat τ α β x =
      let L : ℝ := Real.log (x / α); let t : ℝ := Real.sigmoid (β * L)
      let u₁ : ℝ := (β / α) * (2 * t - 1); let u₂ : ℝ := 1 / β + L * (1 - 2 * t)
      let fτ : ℝ := (TauCeti.Probability.logLogisticPDFReal α β x) ^ τ
      let h11 : ℝ := -(β / α ^ 2) * (2 * t - 1) - 2 * (β / α) ^ 2 * t * (1 - t) + τ * u₁ ^ 2
      let h12 : ℝ := (1 / α) * (2 * t - 1) + 2 * (β / α) * L * t * (1 - t) + τ * u₁ * u₂
      let h22 : ℝ := -(1 / β ^ 2) - 2 * L ^ 2 * t * (1 - t) + τ * u₂ ^ 2
      Matrix.of ![![h11 * fτ, h12 * fτ], ![h12 * fτ, h22 * fτ]] := by rfl

/-- Jacobian matrix of the centered DPD score `p ↦ llScoreVec τ p x` (zeroed on `x ≤ 0`). -/
def llScoreDerivMat (τ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if 0 < x then
    llRawScoreDerivMat τ (θ 0) (θ 1) x -
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ xiVec τ (p 0) (p 1)) θ)
  else 0

/-- Definitional unfolding of `llScoreDerivMat`. -/
theorem llScoreDerivMat_def (τ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    llScoreDerivMat τ θ x =
      if 0 < x then
        llRawScoreDerivMat τ (θ 0) (θ 1) x -
          (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
            (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ xiVec τ (p 0) (p 1)) θ)
      else 0 := by rfl

/-- Continuous linear map induced by `llScoreDerivMat τ θ x`. -/
def llScoreDeriv (τ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (llScoreDerivMat τ θ x)

/-- Definitional unfolding of `llScoreDeriv`. -/
theorem llScoreDeriv_def (τ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    llScoreDeriv τ θ x = Matrix.toEuclideanCLM (𝕜 := ℝ) (llScoreDerivMat τ θ x) := by rfl

/-- Entrywise population expectation of `llScoreDerivMat τ θ` under `logLogisticMeasure α₀ β₀`. -/
def llPopScoreDerivMat (τ α₀ β₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ ∫ x, llScoreDerivMat τ θ x i j ∂(TauCeti.Probability.logLogisticMeasure α₀ β₀)

/-- Definitional unfolding of `llPopScoreDerivMat`. -/
theorem llPopScoreDerivMat_def (τ α₀ β₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    llPopScoreDerivMat τ α₀ β₀ θ =
      fun i j ↦ ∫ x, llScoreDerivMat τ θ x i j
        ∂(TauCeti.Probability.logLogisticMeasure α₀ β₀) := by rfl

/-- Continuous linear map induced by `llPopScoreDerivMat τ α₀ β₀ θ`. -/
def llPopScoreDeriv (τ α₀ β₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (llPopScoreDerivMat τ α₀ β₀ θ)

/-- Definitional unfolding of `llPopScoreDeriv`. -/
theorem llPopScoreDeriv_def (τ α₀ β₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    llPopScoreDeriv τ α₀ β₀ θ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (llPopScoreDerivMat τ α₀ β₀ θ) := by rfl

/-- Coordinate projection `EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ`. -/
abbrev llEProj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i

/-- Operator-norm bound on `a • llEProj 0 + b • llEProj 1`. -/
theorem norm_smul_llEProj_add_le (a b : ℝ) : ‖a • llEProj 0 + b • llEProj 1‖ ≤ |a| + |b| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have h1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    PiLp.proj_apply, Real.norm_eq_abs]
  calc |a * v 0 + b * v 1| ≤ |a| * |v 0| + |b| * |v 1| := by
        simpa [abs_mul] using abs_add_le (a * v 0) (b * v 1)
    _ ≤ (|a| + |b|) * ‖v‖ := by nlinarith [abs_nonneg a, abs_nonneg b]

/-- Each matrix entry is bounded in absolute value by the Euclidean operator norm. -/
theorem abs_entry_le_norm_toEuclideanCLM (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    |A i j| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single j 1
  have happly : Matrix.toEuclideanCLM (𝕜 := ℝ) A e i = A i j := by
    rw [Matrix.toEuclideanCLM_apply_apply]; simp [e, EuclideanSpace.single]
  calc |A i j| = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A e i‖ := by rw [happly, Real.norm_eq_abs]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A e‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ e
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by simp [e]

/-- Euclidean operator norm of a `2 × 2` matrix bounded entrywise by `M` is at most `2 * M`. -/
theorem norm_toEuclideanCLM_le_two_mul {A : Matrix (Fin 2) (Fin 2) ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i j, |A i j| ≤ M) : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ 2 * M :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
    rw [Matrix.toEuclideanCLM_apply]
    simpa [Fintype.card_fin] using Matrix.norm_toEuclideanLin_le_of_entry_le_square (A := A)
      (ε := M) (fun i j ↦ by simpa [Real.norm_eq_abs] using h i j) v

private lemma hasFDerivAt_vec2_toEuclideanCLM {F₀ F₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} {a00 a01 a10 a11 : ℝ}
    (h0 : HasFDerivAt F₀ (a00 • llEProj 0 + a01 • llEProj 1) θ)
    (h1 : HasFDerivAt F₁ (a10 • llEProj 0 + a11 • llEProj 1) θ) :
    HasFDerivAt (fun p ↦ !₂[F₀ p, F₁ p])
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of ![![a00, a01], ![a10, a11]])) θ := by
  have hpi : HasFDerivAt (fun p (i : Fin 2) ↦ ![F₀ p, F₁ p] i)
      (ContinuousLinearMap.pi
        ![a00 • llEProj 0 + a01 • llEProj 1, a10 • llEProj 0 + a11 • llEProj 1]) θ :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i; exacts [h0, h1]
  refine (((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv
    : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp θ hpi).congr_fderiv ?_
  ext v i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]

private lemma sigmoid_beta_mul_log_div {α β x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    Real.sigmoid (β * Real.log (x / α)) = x ^ β / (x ^ β + α ^ β) := by
  have hxβ := Real.rpow_pos_of_pos hx β; have hαβ := Real.rpow_pos_of_pos hα β
  have hexp : Real.exp (-(β * Real.log (x / α))) = α ^ β / x ^ β := by
    rw [Real.exp_neg, mul_comm β, ← Real.rpow_def_of_pos (div_pos hx hα) β,
      Real.div_rpow hx.le hα.le, inv_div]
  rw [Real.sigmoid_def, hexp]; field_simp [hxβ.ne', (add_pos hxβ hαβ).ne']

/-- Sigmoid representation of `logPdfDerivAlpha α β x` for `α > 0, x > 0`. -/
theorem logPdfDerivAlpha_eq_sigmoid {α β x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    logPdfDerivAlpha α β x = (β / α) * (2 * Real.sigmoid (β * Real.log (x / α)) - 1) := by
  rw [logPdfDerivAlpha_def, sigmoid_beta_mul_log_div hα hx]
  have hden := (add_pos (Real.rpow_pos_of_pos hx β) (Real.rpow_pos_of_pos hα β)).ne'
  field_simp [hα.ne', hden]; ring

/-- Sigmoid representation of `logPdfDerivBeta α β x` for `α > 0, x > 0`. -/
theorem logPdfDerivBeta_eq_sigmoid {α β x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    logPdfDerivBeta α β x =
      1 / β + Real.log (x / α) * (1 - 2 * Real.sigmoid (β * Real.log (x / α))) := by
  rw [logPdfDerivBeta_def, sigmoid_beta_mul_log_div hα hx]
  have hden := (add_pos (Real.rpow_pos_of_pos hx β) (Real.rpow_pos_of_pos hα β)).ne'
  have hden' : α ^ β + x ^ β ≠ 0 := by rwa [add_comm]
  field_simp [hden, hden']; ring

private lemma hasFDerivAt_log_div_eProj {θ : EuclideanSpace ℝ (Fin 2)} {x : ℝ} (hα : 0 < θ 0)
    (hx : 0 < x) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (x / p 0))
      (-(θ 0)⁻¹ • llEProj 0) θ := by
  have hev : (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.log (x / p 0)) =ᶠ[𝓝 θ]
      fun p ↦ Real.log x - Real.log (p 0) := by
    filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds hα]
      with p (hp : 0 < p 0)
    exact Real.log_div hx.ne' hp.ne'
  refine (((hasFDerivAt_const (Real.log x) θ).fun_sub ((llEProj 0).hasFDerivAt.log hα.ne'))
    |>.congr_of_eventuallyEq hev).congr_fderiv (by ext v; simp [inv_mul_eq_div])

private lemma hasFDerivAt_sigmoid_ll {θ : EuclideanSpace ℝ (Fin 2)} {x : ℝ} (hα : 0 < θ 0)
    (hx : 0 < x) :
    let t := Real.sigmoid (θ 1 * Real.log (x / θ 0))
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.sigmoid (p 1 * Real.log (x / p 0)))
      ((-(θ 1 / θ 0) * t * (1 - t)) • llEProj 0 +
        (Real.log (x / θ 0) * t * (1 - t)) • llEProj 1) θ := by
  intro t
  have hw := (llEProj 1).hasFDerivAt.fun_mul (hasFDerivAt_log_div_eProj hα hx)
  refine ((Real.hasDerivAt_sigmoid (θ 1 * Real.log (x / θ 0))).comp_hasFDerivAt θ hw).congr_fderiv
    ?_
  ext v; simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    PiLp.proj_apply, smul_eq_mul]; dsimp only [t]; ring

/-- Fréchet derivative of `(α, β) ↦ log f_{α,β}(x)` at positive parameters and `x > 0`. -/
theorem hasFDerivAt_log_logLogisticPDFReal {θ : EuclideanSpace ℝ (Fin 2)} {x : ℝ}
    (hα : 0 < θ 0) (hβ : 0 < θ 1) (hx : 0 < x) :
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        Real.log (TauCeti.Probability.logLogisticPDFReal (p 0) (p 1) x))
      (logPdfDerivAlpha (θ 0) (θ 1) x • llEProj 0 +
        logPdfDerivBeta (θ 0) (θ 1) x • llEProj 1) θ := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    Real.log (p 1) - Real.log (p 0) + (p 1 - 1) * Real.log (x / p 0) -
      2 * Real.log (1 + Real.exp (p 1 * Real.log (x / p 0)))
  have hev : (fun p : EuclideanSpace ℝ (Fin 2) ↦
      Real.log (TauCeti.Probability.logLogisticPDFReal (p 0) (p 1) x)) =ᶠ[𝓝 θ] g := by
    filter_upwards [isOpen_logLogisticParamSpaceE.mem_nhds
      ((mem_logLogisticParamSpaceE_iff _).mpr ⟨hα, hβ⟩)] with p hp
    obtain ⟨hp0, hp1⟩ := (mem_logLogisticParamSpaceE_iff p).mp hp
    have hxa := div_pos hx hp0; have hpow := Real.rpow_pos_of_pos hxa (p 1 - 1)
    have hexp : Real.exp (p 1 * Real.log (x / p 0)) = (x / p 0) ^ (p 1) := by
      rw [mul_comm (p 1), ← Real.rpow_def_of_pos hxa (p 1)]
    have hden : 0 < (1 + (x / p 0) ^ (p 1)) ^ 2 := sq_pos_of_pos (by positivity)
    rw [TauCeti.Probability.logLogisticPDFReal_of_pos hp0 hp1 hx,
      Real.log_div (mul_pos (div_pos hp1 hp0) hpow).ne' hden.ne',
      Real.log_mul (div_pos hp1 hp0).ne' hpow.ne', Real.log_div hp1.ne' hp0.ne',
      Real.log_rpow hxa, Real.log_pow]
    dsimp only [g]; rw [hexp]; push_cast; ring
  have hw := (llEProj 1).hasFDerivAt.fun_mul (hasFDerivAt_log_div_eProj hα hx)
  have h1e_pos : 0 < 1 + Real.exp (θ 1 * Real.log (x / θ 0)) := by positivity
  have hd_g := ((((llEProj 1).hasFDerivAt.log hβ.ne').fun_sub
    ((llEProj 0).hasFDerivAt.log hα.ne')).fun_add
    (((llEProj 1).hasFDerivAt.sub_const 1).fun_mul (hasFDerivAt_log_div_eProj hα hx))).fun_sub
    (((hw.exp.const_add 1).log h1e_pos.ne').const_mul 2)
  refine (hd_g.congr_of_eventuallyEq hev).congr_fderiv ?_
  have ht_eq : Real.exp (θ 1 * Real.log (x / θ 0)) / (1 + Real.exp (θ 1 * Real.log (x / θ 0))) =
      Real.sigmoid (θ 1 * Real.log (x / θ 0)) := by
    rw [Real.sigmoid_def, Real.exp_neg]
    field_simp [(Real.exp_pos _).ne', h1e_pos.ne']; ring
  ext v
  simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, PiLp.proj_apply, smul_eq_mul]
  rw [logPdfDerivAlpha_eq_sigmoid hα hx, logPdfDerivBeta_eq_sigmoid hα hx, ← ht_eq]
  have := hα.ne'; have := hβ.ne'; have := h1e_pos.ne'; field_simp; ring

/-- Fréchet derivative of `(α, β) ↦ f_{α,β}(x) ^ τ` at positive parameters and `x > 0`. -/
theorem hasFDerivAt_logLogisticPDFReal_rpow {τ : ℝ} {θ : EuclideanSpace ℝ (Fin 2)} {x : ℝ}
    (hα : 0 < θ 0) (hβ : 0 < θ 1) (hx : 0 < x) :
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (TauCeti.Probability.logLogisticPDFReal (p 0) (p 1) x) ^ τ)
      ((τ * llRawScoreAlpha τ (θ 0) (θ 1) x) • llEProj 0 +
        (τ * llRawScoreBeta τ (θ 0) (θ 1) x) • llEProj 1) θ := by
  have hev : (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (TauCeti.Probability.logLogisticPDFReal (p 0) (p 1) x) ^ τ) =ᶠ[𝓝 θ]
      fun p ↦ Real.exp (Real.log (TauCeti.Probability.logLogisticPDFReal (p 0) (p 1) x) * τ) := by
    filter_upwards [isOpen_logLogisticParamSpaceE.mem_nhds
      ((mem_logLogisticParamSpaceE_iff _).mpr ⟨hα, hβ⟩)] with p hp
    obtain ⟨hp0, hp1⟩ := (mem_logLogisticParamSpaceE_iff p).mp hp
    exact Real.rpow_def_of_pos (TauCeti.Probability.logLogisticPDFReal_pos hp0 hp1 hx) τ
  refine ((((hasFDerivAt_log_logLogisticPDFReal hα hβ hx).mul_const τ).exp).congr_of_eventuallyEq
    hev).congr_fderiv ?_
  ext v; simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    PiLp.proj_apply, smul_eq_mul]
  rw [← Real.rpow_def_of_pos (TauCeti.Probability.logLogisticPDFReal_pos hα hβ hx) τ,
    llRawScoreAlpha_def, llRawScoreBeta_def]; ring

/-- Fréchet derivative of the raw bivariate DPD score vector at positive parameters and `x > 0`. -/
theorem hasFDerivAt_llRawScoreVec {τ : ℝ} {θ : EuclideanSpace ℝ (Fin 2)} {x : ℝ}
    (hα : 0 < θ 0) (hβ : 0 < θ 1) (hx : 0 < x) :
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        !₂[llRawScoreAlpha τ (p 0) (p 1) x, llRawScoreBeta τ (p 0) (p 1) x])
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (llRawScoreDerivMat τ (θ 0) (θ 1) x)) θ := by
  have ht := hasFDerivAt_sigmoid_ll (θ := θ) hα hx
  have hL := hasFDerivAt_log_div_eProj (θ := θ) hα hx
  have hf := hasFDerivAt_logLogisticPDFReal_rpow (τ := τ) (θ := θ) hα hβ hx
  have hnhds := isOpen_logLogisticParamSpaceE.mem_nhds
    ((mem_logLogisticParamSpaceE_iff _).mpr ⟨hα, hβ⟩)
  have hev_u1 : (fun p : EuclideanSpace ℝ (Fin 2) ↦ logPdfDerivAlpha (p 0) (p 1) x) =ᶠ[𝓝 θ]
      fun p ↦ (p 1 * (p 0)⁻¹) * (2 * Real.sigmoid (p 1 * Real.log (x / p 0)) - 1) := by
    filter_upwards [hnhds] with p hp
    rw [logPdfDerivAlpha_eq_sigmoid ((mem_logLogisticParamSpaceE_iff p).mp hp).1 hx,
      div_eq_mul_inv]
  have hev_u2 : (fun p : EuclideanSpace ℝ (Fin 2) ↦ logPdfDerivBeta (p 0) (p 1) x) =ᶠ[𝓝 θ]
      fun p ↦ (p 1)⁻¹ + Real.log (x / p 0) * (1 - 2 * Real.sigmoid (p 1 * Real.log (x / p 0))) := by
    filter_upwards [hnhds] with p hp
    rw [logPdfDerivBeta_eq_sigmoid ((mem_logLogisticParamSpaceE_iff p).mp hp).1 hx, one_div]
  have hu1 := (((llEProj 1).hasFDerivAt.fun_mul
    ((hasDerivAt_inv hα.ne').comp_hasFDerivAt θ (llEProj 0).hasFDerivAt)).fun_mul
    ((ht.const_mul 2).sub_const 1)).congr_of_eventuallyEq hev_u1
  have hu2 := (((hasDerivAt_inv hβ.ne').comp_hasFDerivAt θ (llEProj 1).hasFDerivAt).fun_add
    (hL.fun_mul ((hasFDerivAt_const (1 : ℝ) θ).fun_sub (ht.const_mul 2)))).congr_of_eventuallyEq
      hev_u2
  let L := Real.log (x / θ 0); let t := Real.sigmoid (θ 1 * L)
  let u₁ := (θ 1 / θ 0) * (2 * t - 1); let u₂ := 1 / θ 1 + L * (1 - 2 * t)
  let fτ := (TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x) ^ τ
  let h11 := -(θ 1 / θ 0 ^ 2) * (2 * t - 1) - 2 * (θ 1 / θ 0) ^ 2 * t * (1 - t) + τ * u₁ ^ 2
  let h12 := (1 / θ 0) * (2 * t - 1) + 2 * (θ 1 / θ 0) * L * t * (1 - t) + τ * u₁ * u₂
  let h22 := -(1 / θ 1 ^ 2) - 2 * L ^ 2 * t * (1 - t) + τ * u₂ ^ 2
  have hs1' : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ llRawScoreAlpha τ (p 0) (p 1) x)
      ((h11 * fτ) • llEProj 0 + (h12 * fτ) • llEProj 1) θ := by
    simp only [llRawScoreAlpha_def]
    refine (hu1.fun_mul hf).congr_fderiv ?_
    ext v; simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Function.comp_apply, PiLp.proj_apply, smul_eq_mul]
    rw [llRawScoreAlpha_def, llRawScoreBeta_def, logPdfDerivAlpha_eq_sigmoid hα hx,
      logPdfDerivBeta_eq_sigmoid hα hx]
    have := hα.ne'; have := hβ.ne'; dsimp only [h11, h12, u₁, u₂, fτ, t, L]; field_simp; ring
  have hs2' : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ llRawScoreBeta τ (p 0) (p 1) x)
      ((h12 * fτ) • llEProj 0 + (h22 * fτ) • llEProj 1) θ := by
    simp only [llRawScoreBeta_def]
    refine (hu2.fun_mul hf).congr_fderiv ?_
    ext v; simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, zero_apply, PiLp.proj_apply, smul_eq_mul]
    rw [llRawScoreAlpha_def, llRawScoreBeta_def, logPdfDerivAlpha_eq_sigmoid hα hx,
      logPdfDerivBeta_eq_sigmoid hα hx]
    have := hα.ne'; have := hβ.ne'; dsimp only [h12, h22, u₁, u₂, fτ, t, L]; field_simp; ring
  simpa [llRawScoreDerivMat_def, h11, h12, h22, u₁, u₂, fτ, t, L] using
    hasFDerivAt_vec2_toEuclideanCLM hs1' hs2'

private lemma contDiffOn_gamma_two_Ioi : ContDiffOn ℝ 2 Real.Gamma (Set.Ioi 0) := by
  have hdiff : DifferentiableOn ℝ Real.Gamma (Set.Ioi 0) := fun x hx ↦
    (Real.differentiableAt_Gamma fun m ↦ by
      linarith [Set.mem_Ioi.mp hx, Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
  have hderiv_eq : Set.EqOn (deriv Real.Gamma) (fun x ↦ Real.Gamma x * Real.digamma x)
      (Set.Ioi 0) := fun x hx ↦ by
    have hΓ := (Real.Gamma_pos_of_pos hx).ne'
    have hdig : Real.digamma x = deriv Real.Gamma x / Real.Gamma x := by
      rw [Real.digamma_def, logDeriv_apply]
    field_simp [hΓ] at hdig ⊢; linarith
  have hdig1 : ContDiffOn ℝ 1 Real.digamma (Set.Ioi 0) := by
    simpa [funext Real.polygamma_zero] using
      (Real.contDiffOn_polygamma_Ioi 0).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have hG1 : ContDiffOn ℝ 1 Real.Gamma (Set.Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨hdiff, by simp, contDiffOn_zero.mpr
      ((hdiff.continuousOn.mul hdig1.continuousOn).congr hderiv_eq)⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨hdiff, by simp, (hG1.mul hdig1).congr hderiv_eq⟩

private lemma isOpen_llDomain (τ : ℝ) :
    IsOpen {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ 0 < p 1 ∧ dpdMomentCondition (p 1) τ} := by
  have heq : {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ 0 < p 1 ∧ dpdMomentCondition (p 1) τ} =
      {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ 0 < p 1 ∧ 0 < p 1 + τ * (p 1 - 1)} := by
    ext p; simp only [Set.mem_ofPred_eq, dpdMomentCondition_iff]
    refine ⟨fun ⟨h0, h1, hm⟩ ↦ ⟨h0, h1, ?_⟩, fun ⟨h0, h1, hm⟩ ↦ ⟨h0, h1, ?_⟩⟩
    · have : p 1 * (1 + τ - τ / p 1) = p 1 + τ * (p 1 - 1) := by field_simp [h1.ne']; ring
      linarith [mul_pos h1 hm]
    · have : (p 1 + τ * (p 1 - 1)) / p 1 = 1 + τ - τ / p 1 := by field_simp [h1.ne']; ring
      linarith [div_pos hm h1]
  rw [heq]
  exact (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).inter
      (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 1).add
        (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).sub continuous_const)))))

private lemma contDiffOn_xiVec_two {τ : ℝ} (hτ : 0 ≤ τ) :
    ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ xiVec τ (p 0) (p 1))
      {p | 0 < p 0 ∧ 0 < p 1 ∧ dpdMomentCondition (p 1) τ} := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 < p 0 ∧ 0 < p 1 ∧ dpdMomentCondition (p 1) τ}
  have hp0 : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) U :=
    (llEProj 0).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) U :=
    (llEProj 1).contDiff.contDiffOn
  have hP : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ llBetaP (p 1) τ) U :=
    ((((hp1.mul (contDiffOn_const (c := τ))).add (contDiffOn_const (c := τ))).add hp1).div hp1
      fun p hp ↦ hp.2.1.ne').congr fun p _ ↦ by simp [llBetaP_def]
  have hQ : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ llBetaQ (p 1) τ) U :=
    ((((hp1.mul (contDiffOn_const (c := τ))).sub (contDiffOn_const (c := τ))).add hp1).div hp1
      fun p hp ↦ hp.2.1.ne').congr fun p _ ↦ by simp [llBetaQ_def]
  have hbeta : ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ProbabilityTheory.beta (llBetaP (p 1) τ) (llBetaQ (p 1) τ)) U :=
    (((contDiffOn_gamma_two_Ioi.comp hP fun _ hp ↦ llBetaP_pos hp.2.1 hτ).mul
      (contDiffOn_gamma_two_Ioi.comp hQ fun _ hp ↦ llBetaQ_pos hp.2.1 hp.2.2)).div
      (contDiffOn_gamma_two_Ioi.comp (hP.add hQ) fun _ hp ↦
        add_pos (llBetaP_pos hp.2.1 hτ) (llBetaQ_pos hp.2.1 hp.2.2)) fun _ hp ↦
          (Real.Gamma_pos_of_pos
            (add_pos (llBetaP_pos hp.2.1 hτ) (llBetaQ_pos hp.2.1 hp.2.2))).ne').congr
      fun _ _ ↦ by simp [ProbabilityTheory.beta]
  have hdig2 : ContDiffOn ℝ 2 Real.digamma (Set.Ioi 0) := by
    simpa [funext Real.polygamma_zero] using
      (Real.contDiffOn_polygamma_Ioi 0).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hdP := hdig2.comp hP fun _ hp ↦ llBetaP_pos hp.2.1 hτ
  have hdQ := hdig2.comp hQ fun _ hp ↦ llBetaQ_pos hp.2.1 hp.2.2
  have hdiv_ba : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 / p 0) U :=
    (hp1.div hp0 fun _ hq ↦ hq.1.ne').congr fun _ _ ↦ rfl
  have hpow_ba : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 1 / p 0) ^ (τ + 1)) U :=
    fun p hp ↦ by
      simpa only [Function.comp_def] using (Real.contDiffAt_rpow_const_of_ne (p := τ + 1)
        (div_pos hp.2.1 hp.1).ne').comp_contDiffWithinAt p (hdiv_ba p hp)
  have hpow_b : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 1) ^ (τ - 1)) U :=
    fun p hp ↦ by
      simpa only [Function.comp_def] using (Real.contDiffAt_rpow_const_of_ne (p := τ - 1)
        hp.2.1.ne').comp_contDiffWithinAt p (hp1 p hp)
  have hpow_a : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0) ^ τ) U :=
    fun p hp ↦ by
      simpa only [Function.comp_def] using (Real.contDiffAt_rpow_const_of_ne (p := τ)
        hp.1.ne').comp_contDiffWithinAt p (hp0 p hp)
  have hxa : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ xiAlpha τ (p 0) (p 1)) U :=
    ((hpow_ba.mul hbeta).mul ((contDiffOn_const (c := -τ)).div
      (hp1.add ((contDiffOn_const (c := τ)).mul hp1)) fun _ hp ↦ by nlinarith [hp.2.1])).congr
      fun _ _ ↦ by simp [xiAlpha_def]
  have hxb : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ xiBeta τ (p 0) (p 1)) U :=
    ((((hpow_b.div hpow_a fun _ hp ↦ (Real.rpow_pos_of_pos hp.1 τ).ne').mul hbeta).mul
      (contDiffOn_const (c := τ / (1 + τ)))).mul ((contDiffOn_const (c := (1 : ℝ))).add
      ((hdQ.sub hdP).div hp1 fun _ hp ↦ hp.2.1.ne'))).congr fun _ _ ↦ by simp [xiBeta_def]
  have hpi : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦
      ![xiAlpha τ (p 0) (p 1), xiBeta τ (p 0) (p 1)]) U :=
    contDiffOn_pi.mpr fun i ↦ by fin_cases i; exacts [hxa, hxb]
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    hpi).congr fun _ _ ↦ by ext i; fin_cases i <;> simp [xiVec_def]

/-- Uniform bound and Lipschitz constant on a closed ball for the derivative of `ξ_τ`. -/
theorem exists_bound_lip_xiDeriv {τ : ℝ} (hτ : 0 ≤ τ) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    {r₁ : ℝ} (hsub : Metric.closedBall θ₀ r₁ ⊆
      {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ 0 < p 1 ∧ dpdMomentCondition (p 1) τ}) :
    (∀ θ ∈ Metric.closedBall θ₀ r₁,
      HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ xiVec τ (p 0) (p 1))
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ xiVec τ (p 0) (p 1)) θ) θ) ∧
      ∃ C ≥ 0,
        (∀ θ ∈ Metric.closedBall θ₀ r₁,
          ‖fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ xiVec τ (p 0) (p 1)) θ‖ ≤ C) ∧
        (∀ θ₁ ∈ Metric.closedBall θ₀ r₁, ∀ θ₂ ∈ Metric.closedBall θ₀ r₁,
          ‖fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ xiVec τ (p 0) (p 1)) θ₁ -
            fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ xiVec τ (p 0) (p 1)) θ₂‖ ≤
              C * dist θ₁ θ₂) := by
  let U := {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ 0 < p 1 ∧ dpdMomentCondition (p 1) τ}
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦ xiVec τ (p 0) (p 1)
  have hU : IsOpen U := isOpen_llDomain τ
  have hC2 : ContDiffOn ℝ 2 F U := contDiffOn_xiVec_two hτ
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen hU] at hC2
  have hC1 : ContDiffOn ℝ 1 (fderiv ℝ F) U := hC2.2.2
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen hU] at hC1
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall θ₀ r₁).exists_bound_of_continuousOn
    (hC1.1.continuousOn.mono hsub)
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall θ₀ r₁).exists_bound_of_continuousOn
    ((contDiffOn_zero.mp hC1.2.2).mono hsub)
  let C : ℝ := max 0 (max M₁ M₂)
  refine ⟨fun θ hθ ↦ (hC2.1.differentiableAt (hU.mem_nhds (hsub hθ))).hasFDerivAt,
    C, le_max_left _ _, fun θ hθ ↦ (hM₁ θ hθ).trans ((le_max_left M₁ M₂).trans (le_max_right 0 _)),
    fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
  simpa only [dist_eq_norm] using
    (convex_closedBall θ₀ r₁).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun θ hθ ↦ (hC1.1.differentiableAt (hU.mem_nhds (hsub hθ))).hasFDerivAt.hasFDerivWithinAt)
      (fun θ hθ ↦ (hM₂ θ hθ).trans ((le_max_right M₁ M₂).trans (le_max_right 0 _))) hθ₂ hθ₁


end Papers.arxiv_2503_14447

end
