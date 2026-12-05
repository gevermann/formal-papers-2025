module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Michal Yemini, and
   Hoi-To Wai, "Asynchronous and Stochastic Distributed Resource Allocation",
   arXiv:2509.01172 (v1), https://arxiv.org/abs/2509.01172. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2509_01172.GradientMap
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Sampled Lagrangian, Asyn-PD Algorithm, Delay/Window Assumptions A4–A6, and Measurability

This module formalizes the sampled Lagrangian `(def:lagrange_stoc)`, the buffered asynchronous
stochastic primal-dual (`Asyn-PD`) algorithm `(eq:asyn_pd)` (Algorithms 1–2), Assumptions A4–A6
(`assu:var`, `assu:delay`, `assu:exec`), gradient and step-size bounds under Assumption A1,
differentiation-under-the-integral unbiasedness from `(eq:stoc_loss)`, and $\mathcal{F}_k$-
measurability of the `Asyn-PD` iterates in `arXiv:2509.01172v1`, Sections 2–3.

## Main declarations

* `stocLagrangian`, `hasGradientAt_stocLagrangian_primal`,
  `hasGradientAt_stocLagrangian_dual`: sampled Lagrangian `(def:lagrange_stoc)` and
  its partial Fréchet gradients.
* `integral_grad_eq_of_stocLoss`: unbiasedness
  $\int \nabla \ell_i(x, z)\,\mathrm{d}\mathcal{D}_i(z) = \nabla f_i(x)$ derived from
  `(eq:stoc_loss)` via dominated differentiation under the integral sign.
* `serverBuf`, `serverBufAvg`, `delayedPrimalGrad`,
  `stocDelayedPrimalGrad`, `delayedDualGrad`,
  `asynPDState`, `asynPDPrimal`, `asynPDDual`: delayed server
  buffer $\overline{\bm b}^k$, delayed gradients $\bm{\mathcal{G}}_{i,\theta}^k$, $G_{i,\theta}^k$,
  $G_\lambda^k$, and the `Asyn-PD` trajectory `(eq:asyn_pd)`.
* `asynPDPrimal_mem_productSet`, `asynPDDual_mem`: feasibility
  invariance of the `Asyn-PD` iterates on $\prod_i \mathcal{C}_i \times \Lambda$.
* `primalGradBound`, `norm_gradPrimalL_le`,
  `norm_gradDualL_le`, `norm_stocDelayedPrimalGrad_le`,
  `norm_delayedPrimalGrad_le`, `norm_delayedDualGrad_le`: gradient and
  one-step displacement bounds under A1 and dual norm bound `‖λ‖ ≤ D_Λ` on `Λ`.
* `IsBoundedStocGradVar`, `maxVarSq`,
  `IsBoundedAsynDelay`, `IsBoundedExecWindow`,
  `IsAsynPDFiltration`: Assumptions A4 (`assu:var`), A5 (`assu:delay`), A6
  (`assu:exec`), and adapted independent stochastic sampling.
* `measurable_asynPDPrimal`, `measurable_asynPDDual`,
  `measurable_serverBufAvg`: $\mathcal{F}_k$-measurability of the `Asyn-PD` iterates
  and delayed buffer.

## Source correspondence

* `\label{def:lagrange_stoc}` (`main_cdc.tex` l. 293): `stocLagrangian`.
* `\label{eq:asyn_pd}` & Algorithms `\label{algo:pd-server}`, `\label{algo:pd-worker}`
  (ll. 285–352): `serverBuf`, `serverBufAvg`,
  `delayedPrimalGrad`, `stocDelayedPrimalGrad`,
  `delayedDualGrad`, `asynPDPrimal`, `asynPDDual`.
* `\label{assu:var}`, `\label{assu:delay}`, `\label{assu:exec}` (ll. 557–576):
  `IsBoundedStocGradVar`, `maxVarSq`,
  `IsBoundedAsynDelay`, `IsBoundedExecWindow`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2509_01172

open Optimization

/-! ### Sampled Lagrangian (`def:lagrange_stoc`) and Unbiasedness (`eq:stoc_loss`) -/

section SampledLagrangian

variable {n d m : ℕ} {ZSpace : Fin n → Type*}

/-- Sampled Lagrangian `L(θ, λ; z) = ∑ᵢ ℓᵢ(θᵢ; zᵢ) + λᵀ g(\bar{θ}) - (υ/2)‖λ‖²`
from `(def:lagrange_stoc)`. -/
noncomputable def stocLagrangian (υ : ℝ)
    (ℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : PrimalVec n d) (lam : DualVec m) (z : ∀ i, ZSpace i) : ℝ :=
  (∑ i : Fin n, ℓ i (θ i) (z i)) + ⟪lam, gVec g (avgPrimal θ)⟫_ℝ - (υ / 2) * ‖lam‖ ^ 2

/-- Definitional unfolding of `stocLagrangian`. -/
theorem stocLagrangian_def (υ : ℝ)
    (ℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : PrimalVec n d) (lam : DualVec m) (z : ∀ i, ZSpace i) :
    stocLagrangian υ ℓ g θ lam z =
      (∑ i : Fin n, ℓ i (θ i) (z i)) + ⟪lam, gVec g (avgPrimal θ)⟫_ℝ - (υ / 2) * ‖lam‖ ^ 2 := rfl

/-- Fréchet gradient of `y ↦ stocLagrangian υ ℓ g (update θ i y) lam z` at `θ i`. -/
theorem hasGradientAt_stocLagrangian_primal {υ : ℝ}
    {ℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : PrimalVec n d} {lam : DualVec m} {z : ∀ i, ZSpace i} {i : Fin n}
    (hℓ : HasGradientAt (fun y ↦ ℓ i y (z i)) (gradℓ i (θ i) (z i)) (θ i))
    (hg : ∀ j, HasGradientAt (g j) (gradg j (avgPrimal θ)) (avgPrimal θ)) :
    HasGradientAt (fun y ↦ stocLagrangian υ ℓ g
        (WithLp.toLp 2 (Function.update (WithLp.ofLp θ) i y)) lam z)
      (gradℓ i (θ i) (z i) + ((n : ℝ)⁻¹) • jacMul gradg (avgPrimal θ) lam) (θ i) := by
  exact hasGradientAt_regLagrangian_primal (υ := υ)
    (f := fun r y ↦ ℓ r y (z r)) (gradf := fun r y ↦ gradℓ r y (z r)) (lam := lam) hℓ hg

/-- Fréchet gradient of `λ ↦ stocLagrangian υ ℓ g θ λ z` at `λ`. -/
theorem hasGradientAt_stocLagrangian_dual (υ : ℝ)
    (ℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : PrimalVec n d) (lam : DualVec m) (z : ∀ i, ZSpace i) :
    HasGradientAt (fun μ ↦ stocLagrangian υ ℓ g θ μ z) (gradDualL υ g θ lam) lam :=
  hasGradientAt_regLagrangian_dual υ (fun r y ↦ ℓ r y (z r)) g θ lam

/-- Under dominated differentiation under the integral sign, if `f = stocLoss ℓ 𝒟` and
`HasGradientAt f gradf x`, then `∫ z, gradℓ x z ∂𝒟 = gradf`. -/
theorem integral_grad_eq_of_stocLoss {ZSp : Type*} [MeasurableSpace ZSp]
    {𝒟 : Measure ZSp} {ℓ : EuclideanSpace ℝ (Fin d) → ZSp → ℝ}
    {gradℓ : EuclideanSpace ℝ (Fin d) → ZSp → EuclideanSpace ℝ (Fin d)}
    {gradf : EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) (bound : ZSp → ℝ)
    (hℓ_meas : ∀ᶠ y in nhds x, AEStronglyMeasurable (fun z ↦ ℓ y z) 𝒟)
    (hℓ_int : Integrable (fun z ↦ ℓ x z) 𝒟)
    (hgrad_meas : AEStronglyMeasurable (gradℓ x) 𝒟)
    (hbound_int : Integrable bound 𝒟)
    (h_bound : ∀ᵐ z ∂𝒟, ∀ y ∈ Metric.ball x r, ‖gradℓ y z‖ ≤ bound z)
    (h_diff : ∀ᵐ z ∂𝒟, ∀ y ∈ Metric.ball x r, HasGradientAt (fun u ↦ ℓ u z) (gradℓ y z) y)
    (hf : HasGradientAt (stocLoss ℓ 𝒟) gradf x) :
    ∫ z, gradℓ x z ∂𝒟 = gradf := by
  let F' : EuclideanSpace ℝ (Fin d) → ZSp → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun y z ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradℓ y z)
  have hF'_meas : AEStronglyMeasurable (F' x) 𝒟 :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp_aestronglyMeasurable
      hgrad_meas
  have h_bound' : ∀ᵐ z ∂𝒟, ∀ y ∈ Metric.ball x r, ‖F' y z‖ ≤ bound z := by
    filter_upwards [h_bound] with z hz y hy
    simpa [F', LinearIsometryEquiv.norm_map] using hz y hy
  have h_diff' : ∀ᵐ z ∂𝒟, ∀ y ∈ Metric.ball x r, HasFDerivAt (fun u ↦ ℓ u z) (F' y z) y := by
    filter_upwards [h_diff] with z hz y hy
    exact (hz y hy).hasFDerivAt
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x hr)
    hℓ_meas hℓ_int hF'_meas h_bound' hbound_int h_diff'
  have hgrad_int : Integrable (gradℓ x) 𝒟 := by
    refine Integrable.mono' hbound_int hgrad_meas ?_
    filter_upwards [h_bound] with z hz
    exact hz x (Metric.mem_ball_self hr)
  have hcomm : ∫ z, F' x z ∂𝒟 =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (∫ z, gradℓ x z ∂𝒟) := by
    let T : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toLinearIsometry.toContinuousLinearMap
    exact T.integral_comp_comm hgrad_int
  have hstoc : HasGradientAt (stocLoss ℓ 𝒟) (∫ z, gradℓ x z ∂𝒟) x := by
    rw [hasGradientAt_iff_hasFDerivAt, ← hcomm]
    exact hfd
  exact hstoc.unique hf

end SampledLagrangian

/-! ### Delayed Server Buffer, Gradients, and Asyn-PD Algorithm (`eq:asyn_pd`) -/

section AsynPDDefinitions

variable {n d m : ℕ} {ZSpace : Fin n → Type*}

/-- Server buffer `b^k` storing delayed local iterates `b_i^k = θ_i^{k - τ_i^k}` (`algo:pd-server`
line 5). -/
def serverBuf (θ : ℕ → PrimalVec n d) (τP : ℕ → Fin n → ℕ) (k : ℕ) : PrimalVec n d :=
  WithLp.toLp 2 (fun i ↦ (θ (k - τP k i)) i)

/-- Definitional unfolding of `serverBuf`. -/
theorem serverBuf_def (θ : ℕ → PrimalVec n d) (τP : ℕ → Fin n → ℕ) (k : ℕ) :
    serverBuf θ τP k = WithLp.toLp 2 (fun i ↦ (θ (k - τP k i)) i) := rfl

/-- Coordinatewise evaluation of `serverBuf`. -/
@[simp, grind =]
theorem serverBuf_apply (θ : ℕ → PrimalVec n d) (τP : ℕ → Fin n → ℕ) (k : ℕ) (i : Fin n) :
    serverBuf θ τP k i = (θ (k - τP k i)) i := rfl

/-- Aggregated delayed decision vector `\bar{b}^k = (1/n) ∑ᵢ θᵢ^{k - τᵢ^k}` (`l. 285`). -/
noncomputable def serverBufAvg (θ : ℕ → PrimalVec n d) (τP : ℕ → Fin n → ℕ) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  avgPrimal (serverBuf θ τP k)

/-- Definitional unfolding of `serverBufAvg`. -/
theorem serverBufAvg_def (θ : ℕ → PrimalVec n d) (τP : ℕ → Fin n → ℕ) (k : ℕ) :
    serverBufAvg θ τP k = avgPrimal (serverBuf θ τP k) := rfl

/-- Delayed deterministic primal gradient `\mathcal{G}_{i,θ}^k` (`l. 611`). -/
noncomputable def delayedPrimalGrad
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → PrimalVec n d) (lam : ℕ → DualVec m)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (k : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  gradf i ((θ k) i) +
    ((n : ℝ)⁻¹) • jacMul gradg (serverBufAvg θ τP (k - τS k)) (lam (k - τS k))

/-- Definitional unfolding of `delayedPrimalGrad`. -/
theorem delayedPrimalGrad_def
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → PrimalVec n d) (lam : ℕ → DualVec m)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (k : ℕ) (i : Fin n) :
    delayedPrimalGrad gradf gradg θ lam τP τS k i =
      gradf i ((θ k) i) +
        ((n : ℝ)⁻¹) • jacMul gradg (serverBufAvg θ τP (k - τS k)) (lam (k - τS k)) := rfl

/-- Delayed stochastic primal gradient `G_{i,θ}^k(θᵢ^k, Zᵢ^{k+1})` (`l. 308`). -/
noncomputable def stocDelayedPrimalGrad
    (gradℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → PrimalVec n d) (lam : ℕ → DualVec m)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (k : ℕ) (i : Fin n) (z : ZSpace i) :
    EuclideanSpace ℝ (Fin d) :=
  gradℓ i ((θ k) i) z +
    ((n : ℝ)⁻¹) • jacMul gradg (serverBufAvg θ τP (k - τS k)) (lam (k - τS k))

/-- Definitional unfolding of `stocDelayedPrimalGrad`. -/
theorem stocDelayedPrimalGrad_def
    (gradℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → PrimalVec n d) (lam : ℕ → DualVec m)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (k : ℕ) (i : Fin n) (z : ZSpace i) :
    stocDelayedPrimalGrad gradℓ gradg θ lam τP τS k i z =
      gradℓ i ((θ k) i) z +
        ((n : ℝ)⁻¹) • jacMul gradg (serverBufAvg θ τP (k - τS k)) (lam (k - τS k)) := rfl

/-- Delayed dual gradient `G_λ^k(λ^k) = g(\bar{b}^k) - υ λ^k` (`l. 310`). -/
noncomputable def delayedDualGrad (υ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℕ → PrimalVec n d) (lam : ℕ → DualVec m)
    (τP : ℕ → Fin n → ℕ) (k : ℕ) : DualVec m :=
  gVec g (serverBufAvg θ τP k) - υ • (lam k)

/-- Definitional unfolding of `delayedDualGrad`. -/
theorem delayedDualGrad_def (υ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℕ → PrimalVec n d) (lam : ℕ → DualVec m)
    (τP : ℕ → Fin n → ℕ) (k : ℕ) :
    delayedDualGrad υ g θ lam τP k = gVec g (serverBufAvg θ τP k) - υ • (lam k) := rfl

/-- Joint primal-dual state `(θ^k, λ^k)` generated by the `Asyn-PD` algorithm `(eq:asyn_pd)` on a
sample path `(activePrimal, activeDual, τP, τS, Z)`. -/
noncomputable def asynPDState
    (C : Fin n → Set (EuclideanSpace ℝ (Fin d))) (Λ : Set (DualVec m)) (υ : ℝ)
    (gradℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℕ → ℝ) (activePrimal : ℕ → Fin n → Prop) (activeDual : ℕ → Prop)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (Z : ℕ → ∀ i : Fin n, ZSpace i)
    (θ₀ : PrimalVec n d) (lam₀ : DualVec m) : ℕ → PrimalVec n d × DualVec m
  | 0 => (θ₀, lam₀)
  | k + 1 =>
    let histθ : ℕ → PrimalVec n d := fun t ↦
      if _h : t ≤ k then (asynPDState C Λ υ gradℓ gradg g γ activePrimal activeDual
        τP τS Z θ₀ lam₀ t).1 else θ₀
    let histLam : ℕ → DualVec m := fun t ↦
      if _h : t ≤ k then (asynPDState C Λ υ gradℓ gradg g γ activePrimal activeDual
        τP τS Z θ₀ lam₀ t).2 else lam₀
    let θNext : PrimalVec n d := WithLp.toLp 2 fun i ↦ metricProj (C i)
      ((histθ k) i -
        (@ite ℝ (activePrimal k i) (Classical.propDecidable _) (γ (k + 1)) 0) •
          stocDelayedPrimalGrad gradℓ gradg histθ histLam τP τS k i (Z k i))
    let lamNext : DualVec m := metricProj Λ
      (histLam k + (@ite ℝ (activeDual k) (Classical.propDecidable _) (γ (k + 1)) 0) •
        delayedDualGrad υ g histθ histLam τP k)
    (θNext, lamNext)
decreasing_by all_goals omega

/-- Primal iterate sequence `θ^k` generated by `Asyn-PD` `(eq:asyn_pd)`. -/
noncomputable def asynPDPrimal
    (C : Fin n → Set (EuclideanSpace ℝ (Fin d))) (Λ : Set (DualVec m)) (υ : ℝ)
    (gradℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℕ → ℝ) (activePrimal : ℕ → Fin n → Prop) (activeDual : ℕ → Prop)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (Z : ℕ → ∀ i : Fin n, ZSpace i)
    (θ₀ : PrimalVec n d) (lam₀ : DualVec m) (k : ℕ) : PrimalVec n d :=
  (asynPDState C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ k).1

/-- Dual iterate sequence `λ^k` generated by `Asyn-PD` `(eq:asyn_pd)`. -/
noncomputable def asynPDDual
    (C : Fin n → Set (EuclideanSpace ℝ (Fin d))) (Λ : Set (DualVec m)) (υ : ℝ)
    (gradℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℕ → ℝ) (activePrimal : ℕ → Fin n → Prop) (activeDual : ℕ → Prop)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (Z : ℕ → ∀ i : Fin n, ZSpace i)
    (θ₀ : PrimalVec n d) (lam₀ : DualVec m) (k : ℕ) : DualVec m :=
  (asynPDState C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ k).2

/-- Definitional unfolding of `asynPDPrimal`. -/
theorem asynPDPrimal_def
    (C : Fin n → Set (EuclideanSpace ℝ (Fin d))) (Λ : Set (DualVec m)) (υ : ℝ)
    (gradℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℕ → ℝ) (activePrimal : ℕ → Fin n → Prop) (activeDual : ℕ → Prop)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (Z : ℕ → ∀ i : Fin n, ZSpace i)
    (θ₀ : PrimalVec n d) (lam₀ : DualVec m) (k : ℕ) :
    asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ k =
      (asynPDState C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ k).1 := rfl

/-- Definitional unfolding of `asynPDDual`. -/
theorem asynPDDual_def
    (C : Fin n → Set (EuclideanSpace ℝ (Fin d))) (Λ : Set (DualVec m)) (υ : ℝ)
    (gradℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℕ → ℝ) (activePrimal : ℕ → Fin n → Prop) (activeDual : ℕ → Prop)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (Z : ℕ → ∀ i : Fin n, ZSpace i)
    (θ₀ : PrimalVec n d) (lam₀ : DualVec m) (k : ℕ) :
    asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ k =
      (asynPDState C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ k).2 := rfl

/-- Initial primal value `θ^0 = θ₀`. -/
@[simp, grind =]
theorem asynPDPrimal_zero
    (C : Fin n → Set (EuclideanSpace ℝ (Fin d))) (Λ : Set (DualVec m)) (υ : ℝ)
    (gradℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℕ → ℝ) (activePrimal : ℕ → Fin n → Prop) (activeDual : ℕ → Prop)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (Z : ℕ → ∀ i : Fin n, ZSpace i)
    (θ₀ : PrimalVec n d) (lam₀ : DualVec m) :
    asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ 0 = θ₀ := by
  rw [asynPDPrimal_def, asynPDState]

/-- Initial dual value `λ^0 = lam₀`. -/
@[simp, grind =]
theorem asynPDDual_zero
    (C : Fin n → Set (EuclideanSpace ℝ (Fin d))) (Λ : Set (DualVec m)) (υ : ℝ)
    (gradℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℕ → ℝ) (activePrimal : ℕ → Fin n → Prop) (activeDual : ℕ → Prop)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (Z : ℕ → ∀ i : Fin n, ZSpace i)
    (θ₀ : PrimalVec n d) (lam₀ : DualVec m) :
    asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ 0 = lam₀ := by
  rw [asynPDDual_def, asynPDState]

private lemma serverBufAvg_hist_eq (θ₀ : PrimalVec n d) (θ : ℕ → PrimalVec n d)
    (τP : ℕ → Fin n → ℕ) {t k : ℕ} (htk : t ≤ k) :
    serverBufAvg (fun s ↦ if _ : s ≤ k then θ s else θ₀) τP t = serverBufAvg θ τP t := by
  rw [serverBufAvg_def, serverBufAvg_def]
  congr 1
  apply PiLp.ext
  intro i
  change (if _ : t - τP t i ≤ k then θ (t - τP t i) else θ₀) i = (θ (t - τP t i)) i
  rw [dite_eq_left (Nat.le_trans (Nat.sub_le t (τP t i)) htk)]

/-- Recursive primal coordinate step `(eq:asyn_pd)` for `asynPDPrimal`. -/
theorem asynPDPrimal_succ
    (C : Fin n → Set (EuclideanSpace ℝ (Fin d))) (Λ : Set (DualVec m)) (υ : ℝ)
    (gradℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℕ → ℝ) (activePrimal : ℕ → Fin n → Prop) (activeDual : ℕ → Prop)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (Z : ℕ → ∀ i : Fin n, ZSpace i)
    (θ₀ : PrimalVec n d) (lam₀ : DualVec m) (k : ℕ) (i : Fin n) :
    let θ := asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
    let lam := asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
    (θ (k + 1)) i = metricProj (C i) ((θ k) i -
      (@ite ℝ (activePrimal k i) (Classical.propDecidable _) (γ (k + 1)) 0) •
        stocDelayedPrimalGrad gradℓ gradg θ lam τP τS k i (Z k i)) := by
  dsimp only
  rw [asynPDPrimal_def, asynPDState]
  dsimp only [PiLp.toLp_apply]
  have hk : k ≤ k := le_rfl
  have hks : k - τS k ≤ k := Nat.sub_le k (τS k)
  rw [dite_eq_left hk, stocDelayedPrimalGrad_def, stocDelayedPrimalGrad_def,
    dite_eq_left hk, dite_eq_left hks, serverBufAvg_hist_eq θ₀ _ τP hks]
  rfl

/-- Recursive dual step `(eq:asyn_pd)` for `asynPDDual`. -/
theorem asynPDDual_succ
    (C : Fin n → Set (EuclideanSpace ℝ (Fin d))) (Λ : Set (DualVec m)) (υ : ℝ)
    (gradℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d))
    (gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℕ → ℝ) (activePrimal : ℕ → Fin n → Prop) (activeDual : ℕ → Prop)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (Z : ℕ → ∀ i : Fin n, ZSpace i)
    (θ₀ : PrimalVec n d) (lam₀ : DualVec m) (k : ℕ) :
    let θ := asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
    let lam := asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
    lam (k + 1) = metricProj Λ (lam k +
      (@ite ℝ (activeDual k) (Classical.propDecidable _) (γ (k + 1)) 0) •
        delayedDualGrad υ g θ lam τP k) := by
  dsimp only
  rw [asynPDDual_def, asynPDState]
  dsimp only
  have hk : k ≤ k := le_rfl
  rw [dite_eq_left hk, delayedDualGrad_def, delayedDualGrad_def, dite_eq_left hk,
    serverBufAvg_hist_eq θ₀ _ τP hk]
  rfl

/-- Feasibility invariant `θ^k ∈ ∏ᵢ Cᵢ` for `asynPDPrimal`. -/
theorem asynPDPrimal_mem_productSet
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {Λ : Set (DualVec m)} {υ : ℝ}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {gradℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℕ → ℝ}
    {activePrimal : ℕ → Fin n → Prop} {activeDual : ℕ → Prop}
    {τP : ℕ → Fin n → ℕ} {τS : ℕ → ℕ} {Z : ℕ → ∀ i : Fin n, ZSpace i}
    {θ₀ : PrimalVec n d} {lam₀ : DualVec m} (hθ₀ : θ₀ ∈ productSet C) :
    ∀ k, asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ k ∈
      productSet C := by
  intro k
  induction k with
  | zero => simpa only [asynPDPrimal_zero] using hθ₀
  | succ k _ =>
    intro i
    rw [asynPDPrimal_succ]
    exact metricProj_mem (hC_ne i) (hC_cl i) (hC_cv i) _

/-- Feasibility invariant `λ^k ∈ Λ` for `asynPDDual`. -/
theorem asynPDDual_mem
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {Λ : Set (DualVec m)} {υ : ℝ}
    (hΛ_ne : Λ.Nonempty) (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    {gradℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℕ → ℝ}
    {activePrimal : ℕ → Fin n → Prop} {activeDual : ℕ → Prop}
    {τP : ℕ → Fin n → ℕ} {τS : ℕ → ℕ} {Z : ℕ → ∀ i : Fin n, ZSpace i}
    {θ₀ : PrimalVec n d} {lam₀ : DualVec m} (hlam₀ : lam₀ ∈ Λ) :
    ∀ k, asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ k ∈ Λ := by
  intro k
  induction k with
  | zero => simpa only [asynPDDual_zero] using hlam₀
  | succ k _ =>
    rw [asynPDDual_succ]
    exact metricProj_mem hΛ_ne hΛ_cl hΛ_cv _

/-- When worker `i` is active at step `k`, `θᵢ^{k+1}` performs the projected gradient step. -/
theorem asynPDPrimal_succ_of_active
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {Λ : Set (DualVec m)} {υ : ℝ}
    {gradℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℕ → ℝ}
    {activePrimal : ℕ → Fin n → Prop} {activeDual : ℕ → Prop}
    {τP : ℕ → Fin n → ℕ} {τS : ℕ → ℕ} {Z : ℕ → ∀ i : Fin n, ZSpace i}
    {θ₀ : PrimalVec n d} {lam₀ : DualVec m} {k : ℕ} {i : Fin n} (hact : activePrimal k i) :
    let θ := asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
    let lam := asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
    (θ (k + 1)) i = metricProj (C i) ((θ k) i -
      γ (k + 1) • stocDelayedPrimalGrad gradℓ gradg θ lam τP τS k i (Z k i)) := by
  dsimp only
  rw [asynPDPrimal_succ, ite_eq_left hact]

/-- When worker `i` is inactive at step `k` and `θ₀ ∈ ∏ᵢ Cᵢ`, `θᵢ^{k+1} = θᵢ^k`. -/
theorem asynPDPrimal_succ_of_not_active
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {Λ : Set (DualVec m)} {υ : ℝ}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {gradℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℕ → ℝ}
    {activePrimal : ℕ → Fin n → Prop} {activeDual : ℕ → Prop}
    {τP : ℕ → Fin n → ℕ} {τS : ℕ → ℕ} {Z : ℕ → ∀ i : Fin n, ZSpace i}
    {θ₀ : PrimalVec n d} {lam₀ : DualVec m} (hθ₀ : θ₀ ∈ productSet C)
    {k : ℕ} {i : Fin n} (hnot : ¬ activePrimal k i) :
    asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ (k + 1) i =
      asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ k i := by
  rw [asynPDPrimal_succ, ite_eq_right hnot, zero_smul, sub_zero]
  exact metricProj_eq_self (asynPDPrimal_mem_productSet hC_ne hC_cl hC_cv hθ₀ k i)

/-- When the server updates at step `k`, `λ^{k+1}` performs the projected gradient step. -/
theorem asynPDDual_succ_of_active
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {Λ : Set (DualVec m)} {υ : ℝ}
    {gradℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℕ → ℝ}
    {activePrimal : ℕ → Fin n → Prop} {activeDual : ℕ → Prop}
    {τP : ℕ → Fin n → ℕ} {τS : ℕ → ℕ} {Z : ℕ → ∀ i : Fin n, ZSpace i}
    {θ₀ : PrimalVec n d} {lam₀ : DualVec m} {k : ℕ} (hact : activeDual k) :
    let θ := asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
    let lam := asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
    lam (k + 1) = metricProj Λ (lam k + γ (k + 1) • delayedDualGrad υ g θ lam τP k) := by
  dsimp only
  rw [asynPDDual_succ, ite_eq_left hact]

/-- When the server does not update at step `k` and `lam₀ ∈ Λ`, `λ^{k+1} = λ^k`. -/
theorem asynPDDual_succ_of_not_active
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {Λ : Set (DualVec m)} {υ : ℝ}
    (hΛ_ne : Λ.Nonempty) (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    {gradℓ : ∀ i : Fin n, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℕ → ℝ}
    {activePrimal : ℕ → Fin n → Prop} {activeDual : ℕ → Prop}
    {τP : ℕ → Fin n → ℕ} {τS : ℕ → ℕ} {Z : ℕ → ∀ i : Fin n, ZSpace i}
    {θ₀ : PrimalVec n d} {lam₀ : DualVec m} (hlam₀ : lam₀ ∈ Λ)
    {k : ℕ} (hnot : ¬ activeDual k) :
    asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ (k + 1) =
      asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ k := by
  rw [asynPDDual_succ, ite_eq_right hnot, zero_smul, add_zero]
  exact metricProj_eq_self (asynPDDual_mem hΛ_ne hΛ_cl hΛ_cv hlam₀ k)

/-- If `∀ k, θ k ∈ ∏ᵢ Cᵢ`, then `serverBuf θ τP k ∈ ∏ᵢ Cᵢ`. -/
theorem serverBuf_mem_productSet
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {θ : ℕ → PrimalVec n d}
    (hθ : ∀ k, θ k ∈ productSet C) (τP : ℕ → Fin n → ℕ) (k : ℕ) :
    serverBuf θ τP k ∈ productSet C := fun i ↦ by
  rw [serverBuf_apply]; exact hθ (k - τP k i) i

/-- If `0 < n` and `∀ k, θ k ∈ ∏ᵢ Cᵢ`, then `serverBufAvg θ τP k ∈ conv(⋃ᵢ Cᵢ)`. -/
theorem serverBufAvg_mem_convexHull (hn : 0 < n)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {θ : ℕ → PrimalVec n d}
    (hθ : ∀ k, θ k ∈ productSet C) (τP : ℕ → Fin n → ℕ) (k : ℕ) :
    serverBufAvg θ τP k ∈ convexHull ℝ (⋃ i : Fin n, C i) :=
  avgPrimal_mem_convexHull hn (serverBuf_mem_productSet hθ τP k)

end AsynPDDefinitions

/-! ### Gradient and Displacement Bounds Under Assumption A1 -/

section GradientBounds

variable {n d m : ℕ} {ZSpace : Fin n → Type*}

/-- Uniform upper bound `M_P = M + 2 * √m * M * D_Λ / n` on the delayed stochastic primal gradient
`G_{i,θ}^k` when `Λ` is nonempty and `‖λ‖ ≤ D_Λ` on `Λ`. -/
noncomputable def primalGradBound (m n : ℕ) (M D_Λ : ℝ) : ℝ :=
  M + 2 * Real.sqrt m * M * D_Λ / n

/-- Definitional unfolding of `primalGradBound`. -/
theorem primalGradBound_def (m n : ℕ) (M D_Λ : ℝ) :
    primalGradBound m n M D_Λ = M + 2 * Real.sqrt m * M * D_Λ / n := rfl

/-- Nonnegativity of `primalGradBound` for `0 ≤ M`, `0 ≤ D_Λ`. -/
theorem primalGradBound_nonneg (m n : ℕ) {M D_Λ : ℝ} (hM : 0 ≤ M) (hD_Λ : 0 ≤ D_Λ) :
    0 ≤ primalGradBound m n M D_Λ := by
  rw [primalGradBound_def]; positivity

/-- Monotonicity lower bound `M ≤ primalGradBound m n M D_Λ` for `0 ≤ M`, `0 ≤ D_Λ`. -/
theorem le_primalGradBound (m n : ℕ) {M D_Λ : ℝ} (hM : 0 ≤ M) (hD_Λ : 0 ≤ D_Λ) :
    M ≤ primalGradBound m n M D_Λ := by
  rw [primalGradBound_def]
  have h : 0 ≤ 2 * Real.sqrt m * M * D_Λ / n := by positivity
  linarith

private lemma support_nonempty_of_prob {ZSp : Type*} [MeasurableSpace ZSp] [TopologicalSpace ZSp]
    [HereditarilyLindelofSpace ZSp] (μ : Measure ZSp) [IsProbabilityMeasure μ] :
    μ.support.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have h1 : μ Set.univ = 1 := measure_univ
  have h2 : μ μ.supportᶜ = 0 := Measure.measure_compl_support
  rw [hemp, Set.compl_empty, h1] at h2
  exact one_ne_zero h2

/-- Under A1, `C i` nonempty, probability measures `𝒟 r` on hereditarily Lindelöf spaces, and
unbiasedness `∫ z, gradℓ i x z ∂(𝒟 i) = gradf i x`, the exact primal Lagrangian gradient satisfies
`‖gradPrimalL gradf gradg θ lam i‖ ≤ M`. -/
theorem norm_gradPrimalL_le [∀ i, MeasurableSpace (ZSpace i)] [∀ i, TopologicalSpace (ZSpace i)]
    [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {Λ : Set (DualVec m)}
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (h_unbiased : ∀ i, ∀ x ∈ C i,
      Integrable (gradℓ i x) (𝒟 i) ∧ ∫ z, gradℓ i x z ∂(𝒟 i) = gradf i x)
    {θ : PrimalVec n d} (hθ : θ ∈ productSet C) {lam : DualVec m} (hlam : lam ∈ Λ) (i : Fin n) :
    ‖gradPrimalL gradf gradg θ lam i‖ ≤ M := by
  classical
  have hsupp_ne : ∀ r : Fin n, (𝒟 r).support.Nonempty :=
    fun r ↦ support_nonempty_of_prob (𝒟 r)
  let z₀ : ∀ r, ZSpace r := fun r ↦ (hsupp_ne r).some
  let c : EuclideanSpace ℝ (Fin d) := ((n : ℝ)⁻¹) • jacMul gradg (avgPrimal θ) lam
  have hint_g : Integrable (fun z_i ↦ gradℓ i (θ i) z_i + c) (𝒟 i) :=
    (h_unbiased i (θ i) (hθ i)).1.add (integrable_const c)
  have heq_int : gradPrimalL gradf gradg θ lam i =
      ∫ z_i, (gradℓ i (θ i) z_i + c) ∂(𝒟 i) := by
    rw [integral_add (h_unbiased i (θ i) (hθ i)).1 (integrable_const c),
      (h_unbiased i (θ i) (hθ i)).2, integral_const, probReal_univ, one_smul, gradPrimalL_def]
  have hpt_ae : ∀ᵐ z_i ∂(𝒟 i), ‖gradℓ i (θ i) z_i + c‖ ≤ M := by
    filter_upwards [Measure.support_mem_ae (μ := 𝒟 i)] with z_i hz_i
    let z : ∀ r, ZSpace r := Function.update z₀ i z_i
    have hz_supp : ∀ r, z r ∈ (𝒟 r).support := fun r ↦ by
      by_cases hri : r = i
      · subst hri; simp only [z, Function.update_self]; exact hz_i
      · simp only [z, Function.update_of_ne hri]; exact (hsupp_ne r).some_mem
    have hbd := (hA1.2.2.2.2.2 θ hθ lam hlam z hz_supp).1 i
    simpa only [z, Function.update_self] using hbd
  rw [heq_int]
  calc ‖∫ z_i, (gradℓ i (θ i) z_i + c) ∂(𝒟 i)‖
      ≤ ∫ z_i, ‖gradℓ i (θ i) z_i + c‖ ∂(𝒟 i) := norm_integral_le_integral_norm _
    _ ≤ ∫ _z_i, M ∂(𝒟 i) :=
        integral_mono_ae hint_g.norm (integrable_const M) hpt_ae
    _ = M := by simp

/-- Under A1 and probability measures `𝒟 r` on hereditarily Lindelöf spaces,
`‖gradDualL υ g θ lam‖ ≤ M` for all `θ ∈ ∏ᵢ Cᵢ` and `lam ∈ Λ`. -/
theorem norm_gradDualL_le [∀ i, MeasurableSpace (ZSpace i)] [∀ i, TopologicalSpace (ZSpace i)]
    [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {Λ : Set (DualVec m)}
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    {θ : PrimalVec n d} (hθ : θ ∈ productSet C) {lam : DualVec m} (hlam : lam ∈ Λ) :
    ‖gradDualL υ g θ lam‖ ≤ M := by
  have hsupp_ne : ∀ r : Fin n, (𝒟 r).support.Nonempty :=
    fun r ↦ support_nonempty_of_prob (𝒟 r)
  let z₀ : ∀ r, ZSpace r := fun r ↦ (hsupp_ne r).some
  rw [gradDualL_def]
  exact (hA1.2.2.2.2.2 θ hθ lam hlam z₀ fun r ↦ (hsupp_ne r).some_mem).2

/-- Under A1, nonempty `C r`, nonempty `Λ` with `∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ`, and probability measures
`𝒟 r`, any stochastic gradient evaluated at `x ∈ C i` and `z_i ∈ supp(𝒟 i)` satisfies
`‖gradℓ i x z_i‖ ≤ M + √m * M * D_Λ / n`. -/
theorem norm_gradℓ_le [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hC_ne : ∀ r, (C r).Nonempty)
    {Λ : Set (DualVec m)} (hΛ_ne : Λ.Nonempty) {D_Λ : ℝ} (hΛ_bd : ∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    {i : Fin n} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ C i)
    {z_i : ZSpace i} (hz : z_i ∈ (𝒟 i).support) :
    ‖gradℓ i x z_i‖ ≤ M + Real.sqrt m * M * D_Λ / n := by
  classical
  have hsupp_ne : ∀ r : Fin n, (𝒟 r).support.Nonempty :=
    fun r ↦ support_nonempty_of_prob (𝒟 r)
  let θ : PrimalVec n d := WithLp.toLp 2 (Function.update (fun r ↦ (hC_ne r).some) i x)
  have hθ : θ ∈ productSet C := fun r ↦ by
    change Function.update (fun r ↦ (hC_ne r).some) i x r ∈ C r
    by_cases hri : r = i
    · subst hri; rw [Function.update_self]; exact hx
    · rw [Function.update_of_ne hri]; exact (hC_ne r).some_mem
  let z : ∀ r, ZSpace r := Function.update (fun r ↦ (hsupp_ne r).some) i z_i
  have hz_supp : ∀ r, z r ∈ (𝒟 r).support := fun r ↦ by
    by_cases hri : r = i
    · subst hri; simp only [z, Function.update_self]; exact hz
    · simp only [z, Function.update_of_ne hri]; exact (hsupp_ne r).some_mem
  let lam₁ := hΛ_ne.some
  have hlam₁ : lam₁ ∈ Λ := hΛ_ne.some_mem
  have hbd := (hA1.2.2.2.2.2 θ hθ lam₁ hlam₁ z hz_supp).1 i
  have hθi : θ i = x := by
    change Function.update (fun r ↦ (hC_ne r).some) i x i = x
    exact Function.update_self _ _ _
  have hzi : z i = z_i := Function.update_self _ _ _
  rw [hθi, hzi] at hbd
  set c := ((n : ℝ)⁻¹) • jacMul gradg (avgPrimal θ) lam₁
  have hc_bd : ‖c‖ ≤ Real.sqrt m * M * D_Λ / n := by
    have hj := norm_jacMul_le (hA1.2.2.2.2.1 θ hθ) lam₁
    have hlam_norm : ‖lam₁‖ ≤ D_Λ := hΛ_bd lam₁ hlam₁
    have hmM : 0 ≤ Real.sqrt m * M := mul_nonneg (Real.sqrt_nonneg m) hA1.2.1.le
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    calc (n : ℝ)⁻¹ * ‖jacMul gradg (avgPrimal θ) lam₁‖
        ≤ (n : ℝ)⁻¹ * (Real.sqrt m * M * ‖lam₁‖) := by gcongr
      _ ≤ (n : ℝ)⁻¹ * (Real.sqrt m * M * D_Λ) := by gcongr
      _ = Real.sqrt m * M * D_Λ / n := by ring
  have hsub : gradℓ i x z_i = (gradℓ i x z_i + c) - c := by abel
  rw [hsub]
  exact (norm_sub_le _ _).trans (add_le_add hbd hc_bd)

/-- Under A1, nonempty `C r`, nonempty `Λ` with `∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ`, and unbiasedness,
`‖gradf i x‖ ≤ M + √m * M * D_Λ / n` for all `x ∈ C i`. -/
theorem norm_gradf_le [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hC_ne : ∀ r, (C r).Nonempty)
    {Λ : Set (DualVec m)} (hΛ_ne : Λ.Nonempty) {D_Λ : ℝ} (hΛ_bd : ∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (h_unbiased : ∀ i, ∀ x ∈ C i,
      Integrable (gradℓ i x) (𝒟 i) ∧ ∫ z, gradℓ i x z ∂(𝒟 i) = gradf i x)
    {i : Fin n} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ C i) :
    ‖gradf i x‖ ≤ M + Real.sqrt m * M * D_Λ / n := by
  rw [← (h_unbiased i x hx).2]
  have hpt : ∀ᵐ z_i ∂(𝒟 i), ‖gradℓ i x z_i‖ ≤ M + Real.sqrt m * M * D_Λ / n := by
    filter_upwards [Measure.support_mem_ae (μ := 𝒟 i)] with z_i hz_i
    exact norm_gradℓ_le hC_ne hΛ_ne hΛ_bd hA1 hx hz_i
  calc ‖∫ z_i, gradℓ i x z_i ∂(𝒟 i)‖
      ≤ ∫ z_i, ‖gradℓ i x z_i‖ ∂(𝒟 i) := norm_integral_le_integral_norm _
    _ ≤ ∫ _z_i, (M + Real.sqrt m * M * D_Λ / n) ∂(𝒟 i) :=
        integral_mono_ae (h_unbiased i x hx).1.norm (integrable_const _) hpt
    _ = M + Real.sqrt m * M * D_Λ / n := by simp

private lemma norm_inv_smul_jacMul_le {n d m : ℕ} {ZSpace : Fin n → Type*}
    [∀ i, MeasurableSpace (ZSpace i)] [∀ i, TopologicalSpace (ZSpace i)]
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {Λ : Set (DualVec m)}
    {D_Λ : ℝ} (hΛ_bd : ∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    {θ : ℕ → PrimalVec n d} (hθ : ∀ t, θ t ∈ productSet C)
    {lam : ℕ → DualVec m} (hlam : ∀ t, lam t ∈ Λ)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (k : ℕ) :
    ‖((n : ℝ)⁻¹) • jacMul gradg (serverBufAvg θ τP (k - τS k)) (lam (k - τS k))‖ ≤
      Real.sqrt m * M * D_Λ / n := by
  have hbuf := serverBuf_mem_productSet hθ τP (k - τS k)
  have hbd_g : ∀ j, ‖gradg j (serverBufAvg θ τP (k - τS k))‖ ≤ M :=
    hA1.2.2.2.2.1 (serverBuf θ τP (k - τS k)) hbuf
  have hjac := norm_jacMul_le hbd_g (lam (k - τS k))
  have hlam_bd : ‖lam (k - τS k)‖ ≤ D_Λ := hΛ_bd (lam (k - τS k)) (hlam (k - τS k))
  have hmM : 0 ≤ Real.sqrt m * M := mul_nonneg (Real.sqrt_nonneg m) hA1.2.1.le
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  calc (n : ℝ)⁻¹ * ‖jacMul gradg (serverBufAvg θ τP (k - τS k)) (lam (k - τS k))‖
      ≤ (n : ℝ)⁻¹ * (Real.sqrt m * M * ‖lam (k - τS k)‖) := by gcongr
    _ ≤ (n : ℝ)⁻¹ * (Real.sqrt m * M * D_Λ) := by gcongr
    _ = Real.sqrt m * M * D_Λ / n := by ring

/-- Under A1 and `∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ`, the delayed stochastic primal gradient
`G_{i,θ}^k(θᵢ^k, z)` is bounded by `primalGradBound m n M D_Λ` whenever `z ∈ supp(𝒟 i)`. -/
theorem norm_stocDelayedPrimalGrad_le [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hC_ne : ∀ r, (C r).Nonempty)
    {Λ : Set (DualVec m)} {D_Λ : ℝ} (hΛ_bd : ∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    {θ : ℕ → PrimalVec n d} (hθ : ∀ t, θ t ∈ productSet C)
    {lam : ℕ → DualVec m} (hlam : ∀ t, lam t ∈ Λ)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (k : ℕ) (i : Fin n)
    {z : ZSpace i} (hz : z ∈ (𝒟 i).support) :
    ‖stocDelayedPrimalGrad gradℓ gradg θ lam τP τS k i z‖ ≤ primalGradBound m n M D_Λ := by
  rw [stocDelayedPrimalGrad_def, primalGradBound_def]
  have h1 := norm_gradℓ_le hC_ne ⟨lam 0, hlam 0⟩ hΛ_bd hA1 (hθ k i) hz
  have h2 := norm_inv_smul_jacMul_le hΛ_bd hA1 hθ hlam τP τS k
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Under A1, `∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ`, and unbiasedness, the delayed deterministic primal gradient
`G_{i,θ}^k` is bounded by `primalGradBound m n M D_Λ`. -/
theorem norm_delayedPrimalGrad_le [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hC_ne : ∀ r, (C r).Nonempty)
    {Λ : Set (DualVec m)} {D_Λ : ℝ} (hΛ_bd : ∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (h_unbiased : ∀ i, ∀ x ∈ C i,
      Integrable (gradℓ i x) (𝒟 i) ∧ ∫ z, gradℓ i x z ∂(𝒟 i) = gradf i x)
    {θ : ℕ → PrimalVec n d} (hθ : ∀ t, θ t ∈ productSet C)
    {lam : ℕ → DualVec m} (hlam : ∀ t, lam t ∈ Λ)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (k : ℕ) (i : Fin n) :
    ‖delayedPrimalGrad gradf gradg θ lam τP τS k i‖ ≤ primalGradBound m n M D_Λ := by
  rw [delayedPrimalGrad_def, primalGradBound_def]
  have h1 := norm_gradf_le hC_ne ⟨lam 0, hlam 0⟩ hΛ_bd hA1 h_unbiased (hθ k i)
  have h2 := norm_inv_smul_jacMul_le hΛ_bd hA1 hθ hlam τP τS k
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Under A1, the delayed dual gradient `G_λ^k` satisfies `‖delayedDualGrad υ g θ lam τP k‖ ≤ M`. -/
theorem norm_delayedDualGrad_le [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))} {Λ : Set (DualVec m)}
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    {θ : ℕ → PrimalVec n d} (hθ : ∀ t, θ t ∈ productSet C)
    {lam : ℕ → DualVec m} (hlam : ∀ t, lam t ∈ Λ)
    (τP : ℕ → Fin n → ℕ) (k : ℕ) :
    ‖delayedDualGrad υ g θ lam τP k‖ ≤ M := by
  rw [delayedDualGrad_def]
  exact norm_gradDualL_le hA1 (serverBuf_mem_productSet hθ τP k) (hlam k)

/-- One-step primal iterate displacement bound `‖θᵢ^{k+1} - θᵢ^k‖ ≤ γ_{k+1} * M_P`. -/
theorem norm_asynPDPrimal_succ_sub_le [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ r, (C r).Nonempty) (hC_cl : ∀ r, IsClosed (C r)) (hC_cv : ∀ r, Convex ℝ (C r))
    {Λ : Set (DualVec m)} (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    {D_Λ : ℝ} (hΛ_bd : ∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    {γ : ℕ → ℝ} (activePrimal : ℕ → Fin n → Prop) (activeDual : ℕ → Prop)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (Z : ℕ → ∀ i : Fin n, ZSpace i)
    {θ₀ : PrimalVec n d} (hθ₀ : θ₀ ∈ productSet C)
    {lam₀ : DualVec m} (hlam₀ : lam₀ ∈ Λ)
    {k : ℕ} (hγ : 0 ≤ γ (k + 1)) (i : Fin n) (hz : Z k i ∈ (𝒟 i).support) :
    ‖asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ (k + 1) i -
        asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ k i‖ ≤
      γ (k + 1) * primalGradBound m n M D_Λ := by
  classical
  set θ := asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
  set lam := asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
  have hθ_mem := asynPDPrimal_mem_productSet (Λ := Λ) (υ := υ) (gradℓ := gradℓ) (gradg := gradg)
    (g := g) (γ := γ) (activePrimal := activePrimal) (activeDual := activeDual)
    (τP := τP) (τS := τS) (Z := Z) (lam₀ := lam₀) hC_ne hC_cl hC_cv hθ₀
  have hlam_mem := asynPDDual_mem (C := C) (υ := υ) (gradℓ := gradℓ) (gradg := gradg)
    (g := g) (γ := γ) (activePrimal := activePrimal) (activeDual := activeDual)
    (τP := τP) (τS := τS) (Z := Z) (θ₀ := θ₀) ⟨lam₀, hlam₀⟩ hΛ_cl hΛ_cv hlam₀
  by_cases hact : activePrimal k i
  · rw [asynPDPrimal_succ_of_active hact]
    nth_rw 2 [← metricProj_eq_self (hθ_mem k i)]
    have hnonexp := (lipschitzWith_one_metricProj (C i)).norm_sub_le
      ((θ k) i - γ (k + 1) • stocDelayedPrimalGrad gradℓ gradg θ lam τP τS k i (Z k i)) ((θ k) i)
    have hsub : ((θ k) i - γ (k + 1) • stocDelayedPrimalGrad gradℓ gradg θ lam τP τS k i (Z k i)) -
        (θ k) i = -(γ (k + 1) • stocDelayedPrimalGrad gradℓ gradg θ lam τP τS k i (Z k i)) := by
      abel
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hγ, NNReal.coe_one, one_mul] at hnonexp
    have hbd := norm_stocDelayedPrimalGrad_le hC_ne hΛ_bd hA1 hθ_mem hlam_mem τP τS k i hz
    exact hnonexp.trans (mul_le_mul_of_nonneg_left hbd hγ)
  · rw [asynPDPrimal_succ_of_not_active hC_ne hC_cl hC_cv hθ₀ hact, sub_self, norm_zero]
    have hD_Λ : 0 ≤ D_Λ := (norm_nonneg lam₀).trans (hΛ_bd lam₀ hlam₀)
    exact mul_nonneg hγ (primalGradBound_nonneg m n hA1.2.1.le hD_Λ)

/-- One-step dual iterate displacement bound `‖λ^{k+1} - λ^k‖ ≤ γ_{k+1} * M`. -/
theorem norm_asynPDDual_succ_sub_le [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ r, (C r).Nonempty) (hC_cl : ∀ r, IsClosed (C r)) (hC_cv : ∀ r, Convex ℝ (C r))
    {Λ : Set (DualVec m)} (hΛ_ne : Λ.Nonempty) (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    {γ : ℕ → ℝ} (activePrimal : ℕ → Fin n → Prop) (activeDual : ℕ → Prop)
    (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (Z : ℕ → ∀ i : Fin n, ZSpace i)
    {θ₀ : PrimalVec n d} (hθ₀ : θ₀ ∈ productSet C)
    {lam₀ : DualVec m} (hlam₀ : lam₀ ∈ Λ)
    {k : ℕ} (hγ : 0 ≤ γ (k + 1)) :
    ‖asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ (k + 1) -
        asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀ k‖ ≤
      γ (k + 1) * M := by
  classical
  set θ := asynPDPrimal C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
  set lam := asynPDDual C Λ υ gradℓ gradg g γ activePrimal activeDual τP τS Z θ₀ lam₀
  have hθ_mem := asynPDPrimal_mem_productSet (Λ := Λ) (υ := υ) (gradℓ := gradℓ) (gradg := gradg)
    (g := g) (γ := γ) (activePrimal := activePrimal) (activeDual := activeDual)
    (τP := τP) (τS := τS) (Z := Z) (lam₀ := lam₀) hC_ne hC_cl hC_cv hθ₀
  have hlam_mem := asynPDDual_mem (C := C) (υ := υ) (gradℓ := gradℓ) (gradg := gradg)
    (g := g) (γ := γ) (activePrimal := activePrimal) (activeDual := activeDual)
    (τP := τP) (τS := τS) (Z := Z) (θ₀ := θ₀) hΛ_ne hΛ_cl hΛ_cv hlam₀
  by_cases hact : activeDual k
  · dsimp only [lam]
    rw [asynPDDual_succ_of_active hact]
    nth_rw 2 [← metricProj_eq_self (hlam_mem k)]
    have hnonexp := (lipschitzWith_one_metricProj Λ).norm_sub_le
      (lam k + γ (k + 1) • delayedDualGrad υ g θ lam τP k) (lam k)
    have hadd : (lam k + γ (k + 1) • delayedDualGrad υ g θ lam τP k) - lam k =
        γ (k + 1) • delayedDualGrad υ g θ lam τP k := by abel
    rw [hadd, norm_smul, Real.norm_of_nonneg hγ, NNReal.coe_one, one_mul] at hnonexp
    have hbd := norm_delayedDualGrad_le hA1 hθ_mem hlam_mem τP k
    exact hnonexp.trans (mul_le_mul_of_nonneg_left hbd hγ)
  · dsimp only [lam]
    rw [asynPDDual_succ_of_not_active hΛ_ne hΛ_cl hΛ_cv hlam₀ hact, sub_self, norm_zero]
    exact mul_nonneg hγ hA1.2.1.le

end GradientBounds

/-! ### Assumptions A4–A6 (`assu:var`, `assu:delay`, `assu:exec`) and Adapted Filtration -/

section AssumptionsA4ToA6

/-- Assumption A4 (`\label{assu:var}`): stochastic gradient variance bound
`∫ z, ‖∇ℓᵢ(x; z) - ∇fᵢ(x)‖² d𝒟ᵢ(z) ≤ σᵢ² (1 + ‖x - θᵢ⋆‖²)` with explicit integrability
guard against Mathlib integral totalization. -/
def IsBoundedStocGradVar {n d : ℕ} {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    (𝒟 : ∀ i, Measure (ZSpace i))
    (gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d))
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θStar : PrimalVec n d) (σ : Fin n → ℝ) : Prop :=
  ∀ i, 0 ≤ σ i ∧ ∀ x : EuclideanSpace ℝ (Fin d),
    Integrable (fun z ↦ ‖gradℓ i x z - gradf i x‖ ^ 2) (𝒟 i) ∧
    ∫ z, ‖gradℓ i x z - gradf i x‖ ^ 2 ∂(𝒟 i) ≤ σ i ^ 2 * (1 + ‖x - θStar i‖ ^ 2)

/-- Maximum squared noise parameter `σ_max² = maxᵢ σᵢ²` (totalized to `0` if `n = 0`). -/
def maxVarSq {n : ℕ} (σ : Fin n → ℝ) : ℝ :=
  if h : 0 < n then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ σ i ^ 2) else 0

/-- Definitional unfolding of `maxVarSq`. -/
theorem maxVarSq_def {n : ℕ} (σ : Fin n → ℝ) :
    maxVarSq σ =
      if h : 0 < n then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ σ i ^ 2) else 0 :=
  rfl

/-- Upper bound `σ i ^ 2 ≤ maxVarSq σ` when `0 < n`. -/
theorem sq_le_maxVarSq {n : ℕ} (hn : 0 < n) (σ : Fin n → ℝ) (i : Fin n) :
    σ i ^ 2 ≤ maxVarSq σ := by
  rw [maxVarSq_def, dite_eq_left hn]
  exact Finset.le_sup' (fun r ↦ σ r ^ 2) (Finset.mem_univ i)

/-- Nonnegativity of `maxVarSq`. -/
theorem maxVarSq_nonneg {n : ℕ} (σ : Fin n → ℝ) : 0 ≤ maxVarSq σ := by
  by_cases hn : 0 < n
  · exact (sq_nonneg _).trans (sq_le_maxVarSq hn σ ⟨0, hn⟩)
  · rw [maxVarSq_def, dite_eq_right hn]

/-- Assumption A5 (`\label{assu:delay}`): uniform positive upper bound `tauBar` on worker upload
delays `τP k i` and server broadcast delays `τS k`. -/
def IsBoundedAsynDelay {n : ℕ} (τP : ℕ → Fin n → ℕ) (τS : ℕ → ℕ) (tauBar : ℕ) : Prop :=
  0 < tauBar ∧ ∀ k, (∀ i, τP k i ≤ tauBar) ∧ τS k ≤ tauBar

/-- Assumption A6 (`\label{assu:exec}`): within every length-`B` execution window `[k, k + B)`
(`k ≥ 0`), each worker `i` activates exactly `p` times and the server updates exactly `p` times,
with `1 ≤ p ≤ B`. -/
def IsBoundedExecWindow {n : ℕ} (activePrimal : ℕ → Fin n → Prop) (activeDual : ℕ → Prop)
    (p B : ℕ) : Prop :=
  0 < p ∧ p ≤ B ∧ ∀ k : ℕ,
    (∀ i : Fin n,
      (∑ s ∈ Finset.Ico k (k + B), @ite ℕ (activePrimal s i) (Classical.propDecidable _) 1 0) =
        p) ∧
    (∑ s ∈ Finset.Ico k (k + B), @ite ℕ (activeDual s) (Classical.propDecidable _) 1 0) = p

/-- Adaptedness, distribution law, step-`k` filtration independence of `Z_i^{k+1}`, joint
measurability of `∇ℓᵢ`, and unbiasedness of `∇ℓᵢ` on `Cᵢ`. -/
def IsAsynPDFiltration {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (C : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (𝒟 : ∀ i, Measure (ZSpace i))
    (gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d))
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : Ω → PrimalVec n d) (lam₀ : Ω → DualVec m)
    (activePrimal : Ω → ℕ → Fin n → Prop) (activeDual : Ω → ℕ → Prop)
    (τP : Ω → ℕ → Fin n → ℕ) (τS : Ω → ℕ → ℕ)
    (Z : Ω → ℕ → ∀ i : Fin n, ZSpace i) : Prop :=
  Measurable[ℱ 0] θ₀ ∧
  Measurable[ℱ 0] lam₀ ∧
  (∀ k i, MeasurableSet[ℱ k] {ω | activePrimal ω k i}) ∧
  (∀ k, MeasurableSet[ℱ k] {ω | activeDual ω k}) ∧
  (∀ k i, Measurable[ℱ k] (fun ω ↦ τP ω k i)) ∧
  (∀ k, Measurable[ℱ k] (fun ω ↦ τS ω k)) ∧
  (∀ k i, Measurable[ℱ (k + 1)] (fun ω ↦ Z ω k i)) ∧
  (∀ k i, HasLaw (fun ω ↦ Z ω k i) (𝒟 i) P) ∧
  (∀ k i, Indep (MeasurableSpace.comap (fun ω ↦ Z ω k i) inferInstance) (ℱ k) P) ∧
  (∀ i, Measurable (Function.uncurry (gradℓ i))) ∧
  (∀ i, ∀ x ∈ C i, Integrable (gradℓ i x) (𝒟 i) ∧ ∫ z, gradℓ i x z ∂(𝒟 i) = gradf i x)

end AssumptionsA4ToA6

/-! ### $\mathcal{F}_k$-Measurability of Asyn-PD Iterates and Delayed Buffer -/

section Measurability

private lemma continuous_avgPrimal (n d : ℕ) :
    Continuous (avgPrimal (n := n) (d := d)) := by
  by_cases hn : 0 < n
  · exact LipschitzWith.continuous (K := 1) fun x y ↦ by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.coe_one, one_mul]
      exact ENNReal.ofReal_le_ofReal (norm_avgPrimal_sub_le_norm hn x y)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    have heq : (avgPrimal (n := 0) (d := d)) = fun _ ↦ 0 := funext fun θ ↦ by
      simp [avgPrimal_def]
    rw [heq]
    exact continuous_const

private lemma isCompact_avgProductSet {n d : ℕ}
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i))
    {D : ℝ} (hC_bd : ∀ θ ∈ productSet C, ∀ θ' ∈ productSet C, ‖θ - θ'‖ ≤ D) :
    IsCompact (avgPrimal '' productSet C) := by
  let θ₁ : PrimalVec n d := WithLp.toLp 2 (fun i ↦ (hC_ne i).some)
  have hθ₁ : θ₁ ∈ productSet C := fun i ↦ (hC_ne i).some_mem
  have hsub : productSet C ⊆ Metric.closedBall θ₁ D := fun θ hθ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hC_bd θ hθ θ₁ hθ₁
  have hcomp : IsCompact (productSet C) :=
    (isCompact_closedBall θ₁ D).of_isClosed_subset (isClosed_productSet hC_cl) hsub
  exact hcomp.image (continuous_avgPrimal n d)

private lemma measurable_indexed_sum {Ω : Type*} {m : MeasurableSpace Ω}
    {E : Type*} [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (idx : Ω → ℕ) (f : ℕ → Ω → E) (k : ℕ)
    (hidx_le : ∀ ω, idx ω ≤ k)
    (hidx_meas : Measurable[m] idx)
    (hf_meas : ∀ s ≤ k, Measurable[m] (f s)) :
    Measurable[m] (fun ω ↦ f (idx ω) ω) := by
  have heq : (fun ω ↦ f (idx ω) ω) =
      fun ω ↦ ∑ s ∈ Finset.range (k + 1), if idx ω = s then f s ω else 0 := by
    funext ω
    symm
    have hmem : idx ω ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (hidx_le ω))
    have hsum := Finset.sum_ite_eq' (Finset.range (k + 1)) (idx ω) (fun s ↦ f s ω)
    simpa only [eq_comm, hmem, ite_true] using hsum
  rw [heq]
  refine Finset.measurable_sum (m := m) (Finset.range (k + 1)) fun s hs ↦ ?_
  have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hset : MeasurableSet[m] {ω | idx ω = s} :=
    hidx_meas (MeasurableSet.singleton s)
  exact Measurable.ite (m := m) hset (hf_meas s hs_le) measurable_const

private lemma measurable_asynPDState_aux {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)]
    (hn : 0 < n)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)}
    {𝒟 : ∀ i, Measure (ZSpace i)}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C)
    (γ : ℕ → ℝ) (k : ℕ) :
    (∀ t ≤ k, Measurable[ℱ t] (fun ω ↦
        asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
          (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t)) ∧
    (∀ t ≤ k, Measurable[ℱ t] (fun ω ↦
        asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
          (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t)) := by
  classical
  set S : Set (EuclideanSpace ℝ (Fin d)) := avgPrimal '' productSet C
  have hS_comp : IsCompact S := isCompact_avgProductSet hC_ne hC_cl hA1.2.2.1
  have hS_meas : MeasurableSet S := hS_comp.isClosed.measurableSet
  have hS_sub : S ⊆ convexHull ℝ (⋃ i : Fin n, C i) := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact avgPrimal_mem_convexHull hn hθ
  let gExt : Fin m → EuclideanSpace ℝ (Fin d) → ℝ := fun j ↦ S.piecewise (g j) (fun _ ↦ 0)
  let gradgExt : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun j ↦
    S.piecewise (gradg j) (fun _ ↦ 0)
  have hgExt_meas : ∀ j, Measurable (gExt j) := fun j ↦ by
    have hcont : ContinuousOn (g j) S := fun x hx ↦
      ((hA3 j).2.2.1 x (hS_sub hx)).continuousAt.continuousWithinAt
    exact hcont.measurable_piecewise continuousOn_const hS_meas
  have hgradgExt_meas : ∀ j, Measurable (gradgExt j) := fun j ↦ by
    have hlip : LipschitzOnWith (Real.toNNReal (L_g j)) (gradg j) S := fun x hx y hy ↦ by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
      refine (ENNReal.ofReal_le_ofReal ((hA3 j).2.2.2 x (hS_sub hx) y (hS_sub hy))).trans_eq ?_
      rw [ENNReal.ofReal_mul (hA3 j).1]
      rfl
    exact hlip.continuousOn.measurable_piecewise continuousOn_const hS_meas
  let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  have hθ_mem : ∀ ω t, θ ω t ∈ productSet C := fun ω ↦
    asynPDPrimal_mem_productSet hC_ne hC_cl hC_cv (hθ₀ ω)
  have hbuf_mem : ∀ ω t, serverBuf (θ ω) (τP ω) t ∈ productSet C := fun ω t ↦
    serverBuf_mem_productSet (hθ_mem ω) (τP ω) t
  have havg_mem : ∀ ω t, serverBufAvg (θ ω) (τP ω) t ∈ S := fun ω t ↦
    ⟨serverBuf (θ ω) (τP ω) t, hbuf_mem ω t, rfl⟩
  induction k with
  | zero =>
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · obtain rfl : t = 0 := Nat.le_zero.mp ht
      simpa only [θ, asynPDPrimal_zero] using h_filt.1
    · obtain rfl : t = 0 := Nat.le_zero.mp ht
      simpa only [lam, asynPDDual_zero] using h_filt.2.1
  | succ k ih =>
    have hθ_le : ∀ t ≤ k, Measurable[ℱ k] (fun ω ↦ θ ω t) := fun t ht ↦
      (ih.1 t ht).mono (ℱ.mono ht) le_rfl
    have hlam_le : ∀ t ≤ k, Measurable[ℱ k] (fun ω ↦ lam ω t) := fun t ht ↦
      (ih.2 t ht).mono (ℱ.mono ht) le_rfl
    have hbuf_le : ∀ t ≤ k, Measurable[ℱ k] (fun ω ↦ serverBufAvg (θ ω) (τP ω) t) := fun t ht ↦ by
      refine (continuous_avgPrimal n d).measurable.comp ?_
      refine (WithLp.measurable_toLp 2 (Fin n → EuclideanSpace ℝ (Fin d))).comp ?_
      refine @Measurable.of_eval _ _ _ (ℱ k) _ _ fun i ↦ ?_
      exact measurable_indexed_sum (fun ω ↦ t - τP ω t i) (fun s ω ↦ (θ ω s) i) t
        (fun ω ↦ Nat.sub_le t (τP ω t i))
        ((measurable_const.sub (h_filt.2.2.2.2.1 t i)).mono (ℱ.mono ht) le_rfl)
        fun s hs ↦ (PiLp.continuous_apply 2 _ i).measurable.comp (hθ_le s (hs.trans ht))
    have hlam_k_meas : Measurable[ℱ k] (fun ω ↦ lam ω (k + 1)) := by
      have heq : (fun ω ↦ lam ω (k + 1)) = fun ω ↦ metricProj Λ (lam ω k +
          (@ite ℝ (activeDual ω k) (Classical.propDecidable _) (γ (k + 1)) 0) •
            (WithLp.toLp 2 (fun j ↦ gExt j (serverBufAvg (θ ω) (τP ω) k)) -
              υ • lam ω k)) := by
        funext ω
        dsimp only [lam, θ]
        rw [asynPDDual_succ, delayedDualGrad_def]
        have hg_eq : gVec g (serverBufAvg (θ ω) (τP ω) k) =
            WithLp.toLp 2 (fun j ↦ gExt j (serverBufAvg (θ ω) (τP ω) k)) := by
          rw [gVec_def]
          congr 1
          funext j
          dsimp only [gExt]
          exact (Set.piecewise_eq_of_mem _ _ _ (havg_mem ω k)).symm
        rw [hg_eq]
      rw [heq]
      refine (continuous_metricProj Λ).measurable.comp ?_
      refine (hlam_le k le_rfl).add ?_
      have hact : Measurable[ℱ k] (fun ω ↦
          @ite ℝ (activeDual ω k) (Classical.propDecidable _) (γ (k + 1)) 0) :=
        Measurable.ite (m := ℱ k) (h_filt.2.2.2.1 k) measurable_const measurable_const
      refine hact.smul ?_
      refine Measurable.sub ?_ ((continuous_const_smul υ).measurable.comp (hlam_le k le_rfl))
      refine (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp ?_
      exact @Measurable.of_eval _ _ _ (ℱ k) _ _ fun j ↦
        (hgExt_meas j).comp (hbuf_le k le_rfl)
    have hθ_k_meas : Measurable[ℱ (k + 1)] (fun ω ↦ θ ω (k + 1)) := by
      have hbuf_del : Measurable[ℱ k] (fun ω ↦ serverBufAvg (θ ω) (τP ω) (k - τS ω k)) :=
        measurable_indexed_sum (fun ω ↦ k - τS ω k)
          (fun s ω ↦ serverBufAvg (θ ω) (τP ω) s) k
          (fun ω ↦ Nat.sub_le k (τS ω k)) (measurable_const.sub (h_filt.2.2.2.2.2.1 k)) hbuf_le
      have hlam_del : Measurable[ℱ k] (fun ω ↦ lam ω (k - τS ω k)) :=
        measurable_indexed_sum (fun ω ↦ k - τS ω k) (fun s ω ↦ lam ω s) k
          (fun ω ↦ Nat.sub_le k (τS ω k)) (measurable_const.sub (h_filt.2.2.2.2.2.1 k)) hlam_le
      have hjac_meas : Measurable[ℱ k] (fun ω ↦ ((n : ℝ)⁻¹) •
          jacMul gradg (serverBufAvg (θ ω) (τP ω) (k - τS ω k)) (lam ω (k - τS ω k))) := by
        have heq_jac : (fun ω ↦ ((n : ℝ)⁻¹) •
            jacMul gradg (serverBufAvg (θ ω) (τP ω) (k - τS ω k)) (lam ω (k - τS ω k))) =
            fun ω ↦ ((n : ℝ)⁻¹) • ∑ j : Fin m, (lam ω (k - τS ω k)) j •
              gradgExt j (serverBufAvg (θ ω) (τP ω) (k - τS ω k)) := by
          funext ω
          congr 1
          rw [jacMul_def]
          exact Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [gradgExt]
            rw [Set.piecewise_eq_of_mem _ _ _ (havg_mem ω (k - τS ω k))]
        rw [heq_jac]
        refine (continuous_const_smul ((n : ℝ)⁻¹)).measurable.comp
          (Finset.measurable_sum (m := ℱ k) Finset.univ fun j _ ↦ ?_)
        exact ((PiLp.continuous_apply 2 _ j).measurable.comp hlam_del).smul
          ((hgradgExt_meas j).comp hbuf_del)
      have heq_θ : (fun ω ↦ θ ω (k + 1)) = fun ω ↦ WithLp.toLp 2 fun i ↦ metricProj (C i)
          ((θ ω k) i - (@ite ℝ (activePrimal ω k i) (Classical.propDecidable _) (γ (k + 1)) 0) •
            (gradℓ i ((θ ω k) i) (Z ω k i) +
              ((n : ℝ)⁻¹) • jacMul gradg (serverBufAvg (θ ω) (τP ω) (k - τS ω k))
                (lam ω (k - τS ω k)))) := by
        funext ω
        apply PiLp.ext
        intro i
        change (θ ω (k + 1)) i = _
        dsimp only [θ, lam]
        rw [asynPDPrimal_succ, stocDelayedPrimalGrad_def]
      rw [heq_θ]
      refine (WithLp.measurable_toLp 2 (Fin n → EuclideanSpace ℝ (Fin d))).comp ?_
      refine @Measurable.of_eval _ _ _ (ℱ (k + 1)) _ _ fun i ↦ ?_
      refine (continuous_metricProj (C i)).measurable.comp ?_
      have hθ_k1 : Measurable[ℱ (k + 1)] (fun ω ↦ (θ ω k) i) :=
        ((PiLp.continuous_apply 2 _ i).measurable.comp (hθ_le k le_rfl)).mono
          (ℱ.mono (Nat.le_succ k)) le_rfl
      have hact_k1 : Measurable[ℱ (k + 1)] (fun ω ↦
          @ite ℝ (activePrimal ω k i) (Classical.propDecidable _) (γ (k + 1)) 0) :=
        (Measurable.ite (m := ℱ k) (h_filt.2.2.1 k i)
          measurable_const measurable_const).mono (ℱ.mono (Nat.le_succ k)) le_rfl
      have hgradℓ_k1 : Measurable[ℱ (k + 1)] (fun ω ↦ gradℓ i ((θ ω k) i) (Z ω k i)) :=
        (h_filt.2.2.2.2.2.2.2.2.2.1 i).comp (hθ_k1.prodMk (h_filt.2.2.2.2.2.2.1 k i))
      exact hθ_k1.sub
        (hact_k1.smul (hgradℓ_k1.add (hjac_meas.mono (ℱ.mono (Nat.le_succ k)) le_rfl)))
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rcases Nat.eq_or_lt_of_le ht with rfl | hlt
      · exact hθ_k_meas
      · exact ih.1 t (Nat.lt_succ_iff.mp hlt)
    · rcases Nat.eq_or_lt_of_le ht with rfl | hlt
      · exact hlam_k_meas.mono (ℱ.mono (Nat.le_succ k)) le_rfl
      · exact ih.2 t (Nat.lt_succ_iff.mp hlt)

/-- Under `IsAsynPDFiltration`, `A1`, `A3`, and initial feasibility, `θ^k` is `ℱ_k`-measurable. -/
theorem measurable_asynPDPrimal {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)]
    (hn : 0 < n)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)}
    {𝒟 : ∀ i, Measure (ZSpace i)}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C)
    (γ : ℕ → ℝ) (k : ℕ) :
    Measurable[ℱ k] (fun ω ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) k) :=
  (measurable_asynPDState_aux hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k).1 k le_rfl

/-- Under `IsAsynPDFiltration`, `A1`, `A3`, and initial feasibility, `λ^k` is `ℱ_k`-measurable. -/
theorem measurable_asynPDDual {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)]
    (hn : 0 < n)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)}
    {𝒟 : ∀ i, Measure (ZSpace i)}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C)
    (γ : ℕ → ℝ) (k : ℕ) :
    Measurable[ℱ k] (fun ω ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) k) :=
  (measurable_asynPDState_aux hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k).2 k le_rfl

/-- Under `IsAsynPDFiltration`, `A1`, `A3`, and initial feasibility, the delayed server buffer
average `\bar{b}^k` is `ℱ_k`-measurable. -/
theorem measurable_serverBufAvg {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)]
    (hn : 0 < n)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ i, (C i).Nonempty) (hC_cl : ∀ i, IsClosed (C i)) (hC_cv : ∀ i, Convex ℝ (C i))
    {Λ : Set (DualVec m)}
    {𝒟 : ∀ i, Measure (ZSpace i)}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ} {υ D M : ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C)
    (γ : ℕ → ℝ) (k : ℕ) :
    Measurable[ℱ k] (fun ω ↦ serverBufAvg (fun t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ
      (activePrimal ω) (activeDual ω) (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t) (τP ω) k) := by
  classical
  have haux := measurable_asynPDState_aux hn hC_ne hC_cl hC_cv hA1 hA3 h_filt hθ₀ γ k
  refine (continuous_avgPrimal n d).measurable.comp ?_
  refine (WithLp.measurable_toLp 2 (Fin n → EuclideanSpace ℝ (Fin d))).comp ?_
  refine @Measurable.of_eval _ _ _ (ℱ k) _ _ fun i ↦ ?_
  exact measurable_indexed_sum (fun ω ↦ k - τP ω k i)
    (fun s ω ↦ (asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) s) i) k
    (fun ω ↦ Nat.sub_le k (τP ω k i)) (measurable_const.sub (h_filt.2.2.2.2.1 k i))
    fun s hs ↦ ((PiLp.continuous_apply 2 _ i).measurable.comp (haux.1 s hs)).mono
      (ℱ.mono hs) le_rfl

end Measurability

end Papers.arxiv_2509_01172
