module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Biffis, Cristina Di Girolami,
   Salvatore Federico, Fausto Gozzi, "High risk aversion Merton's problem without transversality
   conditions", arXiv:2508.02596, https://arxiv.org/abs/2508.02596. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02596.ProportionalStrategy
public import Papers.arxiv_2508_02596.HJBVerification
public import PaperLib.Probability.FunctionalLimit.Donsker
public import TauCeti.Probability.BrownianMotion.UsualFiltration

import TauCeti.Probability.Process.Filtration.NullAugmentation
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Half-Verification and Optimal Feedback Strategy (`arXiv:2508.02596`, Subsection 3.4)

Formalizes Subsection 3.4 (`\label{sub:ver}`, `"The 'half-verification' and the optimal feedback
strategy"`):
1. Candidate optimal feedback map
   $G(x) = (G^c(x), G^\pi(x)) = (a^{-1/\gamma} x, \frac{\lambda}{\sigma \gamma} x)$
   and agreement with the Hamiltonian maximizers $(c_{\max}, \pi_{\max})$ evaluated at
   $(V'(x), V''(x))$ (`optimalFeedbackMap`, `optimalFeedbackMap_eq_hamiltonianMaximizers`).
2. Closed-loop wealth SDE `\eqref{eqCLE}` and its explicit geometric Brownian motion solution
   $\widehat{X}_t = x \exp[(\frac{r - \rho}{\gamma} + \frac{\lambda^2}{2\gamma}) t +
   \frac{\lambda}{\gamma} W_t]$ (`\eqref{solCLE}`, `optimalWealthProcess`,
   `optimalWealthProcess_eq_closedForm`, `optimalWealthProcess_isWealthProcess`).
3. Candidate feedback control $(\widehat{c}_t, \widehat{\pi}_t)$ (`\eqref{optimalStr}`,
   `optimalConsumptionRate`, `optimalPortfolioRate`).
4. Finite-horizon discounted Itô identity `\eqref{eq322}`–`\eqref{eq324}` along
   $(\widehat{X}, \widehat{c}, \widehat{\pi})$ eliminating the terminal value term
   $\mathbb{E}[e^{-\rho t} V(\widehat{X}_t)] \le 0$ without requiring transversality conditions,
   and monotone convergence as $t \to \infty$ (`optimalStrategy_finiteHorizon_ito`,
   `optimalStrategy_finiteHorizon_expectation_ineq`,
   `optimalStrategy_finiteHorizon_tendsto_objective`).
5. Main **Theorem** of Subsection 3.4: admissibility
   $(\widehat{c}, \widehat{\pi}) \in \mathcal{A}(x)$ and global optimality `IsOptimalStrategy` for
   all $x > 0$ (`optimalStrategy_isAdmissible`, `optimalStrategy_objectiveDisutility_eq`,
   `optimalStrategy_isOptimal`), plus joint non-vacuity on canonical Wiener space
   (`optimalStrategy_wienerSpace_isOptimal`, `optimalStrategy_concrete_witness`).

## Main declarations

* `Papers.«arxiv-2508.02596».optimalFeedbackMap`
* `Papers.«arxiv-2508.02596».optimalFeedbackMap_eq_hamiltonianMaximizers`
* `Papers.«arxiv-2508.02596».optimalWealthProcess`
* `Papers.«arxiv-2508.02596».optimalWealthProcess_eq_closedForm`
* `Papers.«arxiv-2508.02596».optimalWealthProcess_isWealthProcess`
* `Papers.«arxiv-2508.02596».optimalConsumptionRate`
* `Papers.«arxiv-2508.02596».optimalPortfolioRate`
* `Papers.«arxiv-2508.02596».optimalStrategy_finiteHorizon_ito`
* `Papers.«arxiv-2508.02596».optimalStrategy_finiteHorizon_expectation_ineq`
* `Papers.«arxiv-2508.02596».optimalStrategy_finiteHorizon_tendsto_objective`
* `Papers.«arxiv-2508.02596».optimalStrategy_isAdmissible`
* `Papers.«arxiv-2508.02596».optimalStrategy_objectiveDisutility_eq`
* `Papers.«arxiv-2508.02596».optimalStrategy_isOptimal`
* `Papers.«arxiv-2508.02596».optimalStrategy_wienerSpace_isOptimal`
* `Papers.«arxiv-2508.02596».optimalStrategy_concrete_witness`
* `Papers.«arxiv-2508.02596».valueReal_transversality_fails`

## Source correspondence

* `2025-07-31_FINAL2.tex` (`arXiv:2508.02596`, Subsection 3.4
  `\label{sub:ver}`):
  * Feedback map $G(x)$: `optimalFeedbackMap`, `optimalFeedbackMap_eq_hamiltonianMaximizers`.
  * Closed-loop SDE `\eqref{eqCLE}` and solution `\eqref{solCLE}`: `optimalWealthProcess`,
    `optimalWealthProcess_eq_closedForm`, `optimalWealthProcess_isWealthProcess`.
  * Optimal feedback strategy `\eqref{optimalStr}`: `optimalConsumptionRate`,
    `optimalPortfolioRate`.
  * Finite-horizon Itô identity `\eqref{eq322}`–`\eqref{eq324}` & monotone convergence:
    `optimalStrategy_finiteHorizon_ito`, `optimalStrategy_finiteHorizon_expectation_ineq`,
    `optimalStrategy_finiteHorizon_tendsto_objective`.
  * Theorem (Subsection 3.4, optimality without transversality conditions):
    `optimalStrategy_isAdmissible`, `optimalStrategy_objectiveDisutility_eq`,
    `optimalStrategy_isOptimal`, `optimalStrategy_wienerSpace_isOptimal`,
    `optimalStrategy_concrete_witness`.
* `2025-07-31_FINAL2.tex` (`arXiv:2508.02596`, Subsection 3.5
  `\label{remTrCon}`, `\eqref{stra}`): `valueReal_transversality_fails`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2508_02596

/-! ### Candidate optimal feedback map and closed-loop wealth dynamics -/

section FeedbackAndClosedLoop

/-- Candidate optimal feedback map `G(x) = (G^c(x), G^π(x)) = (a^{-1 / γ} x, (λ / (σ γ)) x)`
(`arXiv:2508.02596`, Subsection 3.4, `\label{sub:ver}`). -/
def optimalFeedbackMap (p : MertonParams) (x : ℝ) : ℝ × ℝ :=
  (optimalConsumptionProp p * x, optimalPortfolioProp p * x)

/-- Definitional unfolding of `optimalFeedbackMap`. -/
theorem optimalFeedbackMap_def (p : MertonParams) (x : ℝ) :
    optimalFeedbackMap p x = (optimalConsumptionProp p * x, optimalPortfolioProp p * x) := by
  dsimp only [optimalFeedbackMap]

/-- The candidate feedback map `G(x)` coincides with the Hamiltonian maximizers
`(c_max(V'(x)), π_max(V'(x), V''(x)))` for all `x > 0` (Subsection 3.4). -/
theorem optimalFeedbackMap_eq_hamiltonianMaximizers {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [ℱ.IsComplete P]
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (p : MertonParams) {x : ℝ} (hx : 0 < x) :
    optimalFeedbackMap p x =
      (optimalConsumptionFeedback p.γ (deriv (valueReal ℱ W P p) x),
       optimalPortfolioFeedback p.σ p.lam (deriv (valueReal ℱ W P p) x)
         (deriv (deriv (valueReal ℱ W P p)) x)) := by
  have hγ0 : 0 < p.γ := by linarith [p.hγ]
  have ha_eq : valueConstant ℱ W P p = optimalValueConstant p :=
    valueConstant_eq hW hcW hWp p
  have ha_pos : 0 < optimalValueConstant p := optimalValueConstant_pos p
  have hd1 : deriv (valueReal ℱ W P p) x = optimalValueConstant p * x ^ (-p.γ) := by
    change deriv (powerValueReal p.γ (valueConstant ℱ W P p)) x = _
    rw [deriv_powerValueReal p.hγ hx, ha_eq]
  have hd2 : deriv (deriv (valueReal ℱ W P p)) x =
      -(optimalValueConstant p * p.γ * x ^ (-p.γ - 1)) := by
    change deriv (deriv (powerValueReal p.γ (valueConstant ℱ W P p))) x = _
    rw [deriv_deriv_powerValueReal p.hγ hx, ha_eq]
  ext
  · simp only [optimalFeedbackMap_def, optimalConsumptionFeedback_def, optimalConsumptionProp_def,
      hd1]
    rw [Real.mul_rpow ha_pos.le (Real.rpow_pos_of_pos hx _).le, ← Real.rpow_mul hx.le]
    congr 1
    have hexp : -p.γ * -(1 / p.γ) = 1 := by field_simp [hγ0.ne']
    rw [hexp, Real.rpow_one]
  · simp only [optimalFeedbackMap_def, optimalPortfolioFeedback_def, optimalPortfolioProp_def,
      hd1, hd2]
    have hpow : x ^ (-p.γ) / x ^ (-p.γ - 1) = x := by
      rw [← Real.rpow_sub hx]
      have hexp : -p.γ - (-p.γ - 1) = 1 := by ring
      rw [hexp, Real.rpow_one]
    calc p.lam / (p.σ * p.γ) * x
        = p.lam / (p.σ * p.γ) * (x ^ (-p.γ) / x ^ (-p.γ - 1)) := by rw [hpow]
      _ = -(p.lam * (optimalValueConstant p * x ^ (-p.γ)) /
            (p.σ * -(optimalValueConstant p * p.γ * x ^ (-p.γ - 1)))) := by
          field_simp [ha_pos.ne', p.hσ.ne', hγ0.ne']

/-- Explicit solution `\widehat{X}_t` of the closed-loop SDE `\eqref{eqCLE}` (`\eqref{solCLE}`). -/
def optimalWealthProcess {Ω : Type*} (p : MertonParams) (x : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    ℝ≥0 → Ω → ℝ :=
  proportionalWealth p.r p.σ p.lam x (optimalConsumptionProp p) (optimalPortfolioProp p) W

/-- Definitional unfolding of `optimalWealthProcess`. -/
theorem optimalWealthProcess_def {Ω : Type*} (p : MertonParams) (x : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    optimalWealthProcess p x W =
      proportionalWealth p.r p.σ p.lam x (optimalConsumptionProp p) (optimalPortfolioProp p) W := by
  dsimp only [optimalWealthProcess]

/-- Closed-form representation `\eqref{solCLE}`:
`\widehat{X}_t = x \exp(((r - \rho)/\gamma + \lambda^2/(2\gamma)) t + (\lambda/\gamma) W_t)`. -/
theorem optimalWealthProcess_eq_closedForm {Ω : Type*} (p : MertonParams) (x : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    optimalWealthProcess p x W t ω =
      x * Real.exp (((p.r - p.ρ) / p.γ + p.lam ^ 2 / (2 * p.γ)) * (t : ℝ) +
        (p.lam / p.γ) * W t ω) := by
  have hγ0 : p.γ ≠ 0 := by linarith [p.hγ]
  have hσ0 : p.σ ≠ 0 := p.hσ.ne'
  rw [optimalWealthProcess_def, proportionalWealth_def, geometricBrownianMotion_def]
  congr 2
  have hdrift : p.r + p.σ * p.lam * optimalPortfolioProp p - optimalConsumptionProp p -
      (p.σ * optimalPortfolioProp p) ^ 2 / 2 =
      (p.r - p.ρ) / p.γ + p.lam ^ 2 / (2 * p.γ) := by
    rw [optimalPortfolioProp_def, optimalConsumptionProp_eq]
    field_simp [hγ0, hσ0]
    ring
  have hdiff : p.σ * optimalPortfolioProp p = p.lam / p.γ := by
    rw [optimalPortfolioProp_def]
    field_simp [hγ0, hσ0]
  rw [hdrift, hdiff]

/-- Candidate optimal consumption rate `\widehat{c}_t = a^{-1/\gamma} \widehat{X}_t`
(`\eqref{optimalStr}`). -/
def optimalConsumptionRate {Ω : Type*} (p : MertonParams) (x : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  optimalConsumptionProp p * optimalWealthProcess p x W t ω

/-- Candidate optimal risky-asset allocation
`\widehat{\pi}_t = (\lambda / (\sigma \gamma)) \widehat{X}_t` (`\eqref{optimalStr}`). -/
def optimalPortfolioRate {Ω : Type*} (p : MertonParams) (x : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  optimalPortfolioProp p * optimalWealthProcess p x W t ω

/-- `\widehat{X}` solves the closed-loop wealth SDE `\eqref{eqCLE}` for
`(\widehat{c}, \widehat{\pi})`. -/
theorem optimalWealthProcess_isWealthProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (p : MertonParams) (x : ℝ) :
    IsWealthProcess ℱ W P p.r p.σ p.lam x
      (optimalConsumptionRate p x W) (optimalPortfolioRate p x W) (optimalWealthProcess p x W) :=
  proportionalWealth_isWealthProcess hW hcW hWp p.r p.σ p.lam x
    (optimalConsumptionProp p) (optimalPortfolioProp p)

end FeedbackAndClosedLoop

/-! ### Finite-horizon Itô identity (`\eqref{eq322}`–`\eqref{eq324}`) and Theorem (Subsec. 3.4) -/

section HalfVerificationTheorem

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma lintegral_Ioc_exp_lt_top (R : ℝ≥0) (c : ℝ) :
    (∫⁻ t in Ioc 0 R, ENNReal.ofReal (Real.exp (c * (t : ℝ))) ∂nnvolume) < ⊤ := by
  have hle : ∀ t ∈ Ioc (0 : ℝ≥0) R,
      ENNReal.ofReal (Real.exp (c * (t : ℝ))) ≤ ENNReal.ofReal (Real.exp (|c| * (R : ℝ))) := by
    intro t ht
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    calc c * (t : ℝ) ≤ |c| * (t : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self _) t.coe_nonneg
      _ ≤ |c| * (R : ℝ) :=
          mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht.2) (abs_nonneg _)
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc hle) ?_
  rw [setLIntegral_const, nnvolume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- **Equation `\eqref{eq322}`** in Subsection 3.4: because `V` solves `\eqref{HJB3}` classically
and `(\widehat{c}, \widehat{\pi})` achieves the Hamiltonian maximum along `\widehat{X}`, the
drift integral in Itô's formula for `e^{-\rho t} V(\widehat{X}_t)` reduces purely to the
instantaneous utility integral, yielding
`V(x) = e^{-\rho t} V(\widehat{X}_t) + \int_0^t e^{-\rho s} \widehat{c}_s^{1-\gamma}/(1-\gamma) ds`
`- \int_0^t e^{-\rho s} V'(\widehat{X}_s) \sigma \widehat{\pi}_s dW_s`. -/
theorem optimalStrategy_finiteHorizon_ito {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P) [ℱ.IsComplete P]
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    (p : MertonParams) {x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    ∃ H : ℝ≥0 → Ω → ℝ, BrownianIntegrable ℱ P H ∧
      ∀ᵐ ω ∂P,
        valueReal ℱ W P p x =
          Real.exp (-p.ρ * (t : ℝ)) * valueReal ℱ W P p (optimalWealthProcess p x W t ω) +
            (∫ s in Ioc 0 t,
              Real.exp (-p.ρ * (s : ℝ)) *
                ((optimalConsumptionRate p x W s ω) ^ (1 - p.γ) / (1 - p.γ)) ∂nnvolume) -
            hW.localItoIntegral H t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hγ0 : 0 < p.γ := by linarith [p.hγ]
  let V : ℝ → ℝ := valueReal ℱ W P p
  let Xhat : ℝ≥0 → Ω → ℝ := optimalWealthProcess p x W
  let chat : ℝ≥0 → Ω → ℝ := optimalConsumptionRate p x W
  let πhat : ℝ≥0 → Ω → ℝ := optimalPortfolioRate p x W
  have hXhat := optimalWealthProcess_isWealthProcess hW hcW hWp p x
  have hXhat_pos : ∀ s ω, 0 < Xhat s ω :=
    proportionalWealth_pos hx p.r p.σ p.lam (optimalConsumptionProp p) (optimalPortfolioProp p) W
  have hV_c2 : ContDiffOn ℝ 2 V (Ioi 0) := contDiffOn_powerValueReal p.hγ
  have hV_meas : Measurable V :=
    (measurable_const.mul (measurable_id.pow_const (1 - p.γ))).div_const (1 - p.γ)
  have hcomp := hXhat.2.comp_contDiffOn isOpen_Ioi hV_c2 hV_meas
    (.of_forall fun ω s ↦ hXhat_pos s ω)
  have hdisc := itoProcess_exp_mul hcomp (-p.ρ)
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦
    Real.exp (-p.ρ * (s : ℝ)) * (deriv V (Xhat s ω) * (p.σ * πhat s ω))
  let a : ℝ := valueConstant ℱ W P p
  have ha_pos : 0 < a := valueConstant_pos hW hcW hWp p
  let μhat : ℝ :=
    p.r + p.σ * p.lam * optimalPortfolioProp p - optimalConsumptionProp p
  let σhat : ℝ := p.σ * optimalPortfolioProp p
  have hH_expr : ∀ s ω,
      H s ω = Real.exp (-p.ρ * (s : ℝ)) * (a * (p.lam / p.γ)) * (Xhat s ω) ^ (1 - p.γ) := by
    intro s ω
    have hXs : 0 < Xhat s ω := hXhat_pos s ω
    have hd1 : deriv V (Xhat s ω) = a * (Xhat s ω) ^ (-p.γ) :=
      deriv_powerValueReal p.hγ hXs
    have hpow : (Xhat s ω) ^ (-p.γ) * Xhat s ω = (Xhat s ω) ^ (1 - p.γ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (Xhat s ω)]
      rw [← Real.rpow_add hXs]
      congr 1
      ring
    have hσπ : p.σ * optimalPortfolioProp p = p.lam / p.γ := by
      rw [optimalPortfolioProp_def]
      field_simp [p.hσ.ne', hγ0.ne']
    dsimp only [H, πhat, optimalPortfolioRate]
    rw [hd1]
    calc Real.exp (-p.ρ * (s : ℝ)) *
          (a * (Xhat s ω) ^ (-p.γ) * (p.σ * (optimalPortfolioProp p * Xhat s ω)))
        = Real.exp (-p.ρ * (s : ℝ)) *
            (a * (p.σ * optimalPortfolioProp p) * ((Xhat s ω) ^ (-p.γ) * Xhat s ω)) := by ring
      _ = Real.exp (-p.ρ * (s : ℝ)) * (a * (p.lam / p.γ)) * (Xhat s ω) ^ (1 - p.γ) := by
          rw [hσπ, hpow]
          ring
  have hH_bi : BrownianIntegrable ℱ P H := by
    refine ⟨hdisc.locallyBrownianIntegrable_diff.isStronglyPredictable, fun R ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def,
      memLp_two_iff_integrable_sq (f := Function.uncurry H)
        ((hdisc.locallyBrownianIntegrable_diff.isStronglyPredictable.mono
          ℱ.predictable_le_prod).measurable.aestronglyMeasurable)]
    have hmeas_X : Measurable (Function.uncurry Xhat) :=
      (hXhat.2.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable
    let C₀ : ℝ := (a * (p.lam / p.γ)) ^ 2
    have hC₀_nn : 0 ≤ C₀ := sq_nonneg _
    have hsq_eq : ∀ s ω,
        H s ω ^ 2 =
          Real.exp (-2 * p.ρ * (s : ℝ)) * C₀ * (Xhat s ω) ^ (2 * (1 - p.γ)) := by
      intro s ω
      have hXs : 0 < Xhat s ω := hXhat_pos s ω
      rw [hH_expr s ω]
      have hpow2 : ((Xhat s ω) ^ (1 - p.γ)) ^ (2 : ℕ) = (Xhat s ω) ^ (2 * (1 - p.γ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXs.le]
        congr 1
        push_cast
        ring
      have hexp2 : (Real.exp (-p.ρ * (s : ℝ))) ^ (2 : ℕ) = Real.exp (-2 * p.ρ * (s : ℝ)) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      calc (Real.exp (-p.ρ * (s : ℝ)) * (a * (p.lam / p.γ)) * (Xhat s ω) ^ (1 - p.γ)) ^ 2
          = (Real.exp (-p.ρ * (s : ℝ))) ^ (2 : ℕ) * (a * (p.lam / p.γ)) ^ 2 *
              ((Xhat s ω) ^ (1 - p.γ)) ^ (2 : ℕ) := by ring
        _ = Real.exp (-2 * p.ρ * (s : ℝ)) * C₀ * (Xhat s ω) ^ (2 * (1 - p.γ)) := by
            rw [hexp2, hpow2]
    have hmeas_sq : Measurable (fun q : ℝ≥0 × Ω ↦ (Function.uncurry H q) ^ 2) := by
      have heq_fn : (fun q : ℝ≥0 × Ω ↦ (Function.uncurry H q) ^ 2) =
          fun q ↦ Real.exp (-2 * p.ρ * (q.1 : ℝ)) * C₀ * (Xhat q.1 q.2) ^ (2 * (1 - p.γ)) := by
        ext q
        exact hsq_eq q.1 q.2
      rw [heq_fn]
      exact ((Real.measurable_exp.comp (measurable_const.mul
        (NNReal.continuous_coe.measurable.comp measurable_fst))).mul_const C₀).mul
        (hmeas_X.pow_const (2 * (1 - p.γ)))
    refine ⟨hmeas_sq.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm,
      lintegral_prod _ hmeas_sq.eNorm.aemeasurable]
    let μ₂ : ℝ :=
      -2 * p.ρ + (2 * (1 - p.γ) * μhat + 2 * (1 - p.γ) * (2 * (1 - p.γ) - 1) * σhat ^ 2 / 2)
    have hslice (s : ℝ≥0) :
        (∫⁻ ω, ‖Function.uncurry H (s, ω) ^ 2‖ₑ ∂P) =
          ENNReal.ofReal (C₀ * x ^ (2 * (1 - p.γ)) * Real.exp (μ₂ * (s : ℝ))) := by
      have hnn : ∀ ω, 0 ≤
          Real.exp (-2 * p.ρ * (s : ℝ)) * C₀ * (Xhat s ω) ^ (2 * (1 - p.γ)) := fun ω ↦
        mul_nonneg (mul_nonneg (Real.exp_pos _).le hC₀_nn)
          (Real.rpow_pos_of_pos (hXhat_pos s ω) _).le
      have hint : Integrable
          (fun ω ↦ Real.exp (-2 * p.ρ * (s : ℝ)) * C₀ * (Xhat s ω) ^ (2 * (1 - p.γ))) P :=
        (hW.toIsPreBrownianReal.integrable_rpow_geometricBrownianMotion
          x μhat σhat (2 * (1 - p.γ)) s).const_mul _
      have henorm : (∫⁻ ω, ‖Function.uncurry H (s, ω) ^ 2‖ₑ ∂P) =
          ∫⁻ ω, ENNReal.ofReal
            (Real.exp (-2 * p.ρ * (s : ℝ)) * C₀ * (Xhat s ω) ^ (2 * (1 - p.γ))) ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        simp only [Function.uncurry_apply_pair, hsq_eq s ω, Real.eNorm_eq_ofReal (hnn ω)]
      rw [henorm, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn),
        integral_const_mul]
      dsimp only [Xhat, optimalWealthProcess]
      simp only [proportionalWealth_def]
      rw [hW.toIsPreBrownianReal.integral_rpow_geometricBrownianMotion
        x μhat σhat (2 * (1 - p.γ)) s]
      congr 1
      calc Real.exp (-2 * p.ρ * (s : ℝ)) * C₀ *
            (x ^ (2 * (1 - p.γ)) *
              Real.exp ((2 * (1 - p.γ) * μhat +
                2 * (1 - p.γ) * (2 * (1 - p.γ) - 1) * σhat ^ 2 / 2) * (s : ℝ)))
          = C₀ * x ^ (2 * (1 - p.γ)) *
              (Real.exp (-2 * p.ρ * (s : ℝ)) *
                Real.exp ((2 * (1 - p.γ) * μhat +
                  2 * (1 - p.γ) * (2 * (1 - p.γ) - 1) * σhat ^ 2 / 2) * (s : ℝ))) := by ring
        _ = C₀ * x ^ (2 * (1 - p.γ)) * Real.exp (μ₂ * (s : ℝ)) := by
            rw [← Real.exp_add]
            congr 2
            dsimp only [μ₂]
            ring
    calc (∫⁻ s in Ioc 0 R, ∫⁻ ω, ‖Function.uncurry H (s, ω) ^ 2‖ₑ ∂P ∂nnvolume)
        = ∫⁻ s in Ioc 0 R,
            ENNReal.ofReal (C₀ * x ^ (2 * (1 - p.γ)) * Real.exp (μ₂ * (s : ℝ))) ∂nnvolume :=
          setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hslice s
      _ = ENNReal.ofReal (C₀ * x ^ (2 * (1 - p.γ))) *
            ∫⁻ s in Ioc 0 R, ENNReal.ofReal (Real.exp (μ₂ * (s : ℝ))) ∂nnvolume := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg hC₀_nn (Real.rpow_pos_of_pos hx _).le)]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_Ioc_exp_lt_top R μ₂)
  have hsol := valueFunction_solvesHJB hW hcW hWp p
  have hdrift_eq : ∀ (s : ℝ≥0) (ω : Ω),
      Real.exp (-p.ρ * (s : ℝ)) *
        (-p.ρ * V (Xhat s ω) +
          (deriv V (Xhat s ω) * (p.r * Xhat s ω + p.σ * p.lam * πhat s ω - chat s ω) +
            (1 / 2) * deriv (deriv V) (Xhat s ω) * (p.σ * πhat s ω) ^ 2)) =
        -(Real.exp (-p.ρ * (s : ℝ)) * ((chat s ω) ^ (1 - p.γ) / (1 - p.γ))) := by
    intro s ω
    have hXs : 0 < Xhat s ω := hXhat_pos s ω
    have hd1 : 0 < deriv V (Xhat s ω) := by
      change 0 < deriv (powerValueReal p.γ a) (Xhat s ω)
      rw [deriv_powerValueReal p.hγ hXs]
      exact mul_pos ha_pos (Real.rpow_pos_of_pos hXs _)
    have hd2 : deriv (deriv V) (Xhat s ω) < 0 := by
      change deriv (deriv (powerValueReal p.γ a)) (Xhat s ω) < 0
      rw [deriv_deriv_powerValueReal p.hγ hXs]
      have hpos : 0 < a * p.γ * (Xhat s ω) ^ (-p.γ - 1) :=
        mul_pos (mul_pos ha_pos hγ0) (Real.rpow_pos_of_pos hXs _)
      linarith
    have hfb := optimalFeedbackMap_eq_hamiltonianMaximizers hW hcW hWp p hXs
    have hc_max : chat s ω = optimalConsumptionFeedback p.γ (deriv V (Xhat s ω)) :=
      congrArg Prod.fst hfb
    have hπ_max : πhat s ω =
        optimalPortfolioFeedback p.σ p.lam (deriv V (Xhat s ω)) (deriv (deriv V) (Xhat s ω)) :=
      congrArg Prod.snd hfb
    have hcv_max :
        hamiltonianCV p.r p.σ p.lam p.γ (Xhat s ω) (deriv V (Xhat s ω))
          (deriv (deriv V) (Xhat s ω)) (chat s ω) (πhat s ω) =
        p.ρ * V (Xhat s ω) := by
      rw [hc_max, hπ_max,
        hamiltonianCV_eq_hamiltonianMax_at_feedback p.r p.σ p.lam p.γ (Xhat s ω)
          (deriv V (Xhat s ω)) (deriv (deriv V) (Xhat s ω)) p.hσ p.hγ hd1 hd2,
        (hsol.2 (Xhat s ω) hXs).2.2]
    rw [hamiltonianCV_def] at hcv_max
    have hlin :
        -p.ρ * V (Xhat s ω) +
          (deriv V (Xhat s ω) * (p.r * Xhat s ω + p.σ * p.lam * πhat s ω - chat s ω) +
            (1 / 2) * deriv (deriv V) (Xhat s ω) * (p.σ * πhat s ω) ^ 2) =
        -((chat s ω) ^ (1 - p.γ) / (1 - p.γ)) := by
      linarith
    rw [hlin]
    ring
  refine ⟨H, hH_bi, ?_⟩
  filter_upwards [hdisc.eq_indist, hXhat.1] with ω hω hX0
  have hωt := hω t
  simp only [NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul, hX0] at hωt
  have hint_eq : (∫ s in Ioc 0 t,
        Real.exp (-p.ρ * (s : ℝ)) *
          (-p.ρ * V (Xhat s ω) +
            (deriv V (Xhat s ω) * (p.r * Xhat s ω + p.σ * p.lam * πhat s ω - chat s ω) +
              (1 / 2) * deriv (deriv V) (Xhat s ω) * (p.σ * πhat s ω) ^ 2)) ∂nnvolume) =
      -(∫ s in Ioc 0 t,
        Real.exp (-p.ρ * (s : ℝ)) * ((chat s ω) ^ (1 - p.γ) / (1 - p.γ)) ∂nnvolume) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hdrift_eq s ω
  rw [hint_eq] at hωt
  change V x =
    Real.exp (-p.ρ * (t : ℝ)) * V (Xhat t ω) +
      (∫ s in Ioc 0 t, Real.exp (-p.ρ * (s : ℝ)) * ((chat s ω) ^ (1 - p.γ) / (1 - p.γ)) ∂nnvolume) -
      hW.localItoIntegral H t ω
  linarith

/-- **Equations `\eqref{eq323}` and `\eqref{eq324}`** in Subsection 3.4: taking expectations in
`\eqref{eq322}` eliminates the zero-mean martingale term (`\eqref{eq323}`), and nonpositivity
`V(\widehat{X}_t) \le 0` yields
`V(x) \le \mathbb{E}[\int_0^t e^{-\rho s} \widehat{c}_s^{1-\gamma}/(1-\gamma) ds]` (`\eqref{eq324}`)
without requiring transversality conditions. -/
theorem optimalStrategy_finiteHorizon_expectation_ineq {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P) [ℱ.IsComplete P]
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    (p : MertonParams) {x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    valueReal ℱ W P p x =
      (∫ ω, Real.exp (-p.ρ * (t : ℝ)) *
        valueReal ℱ W P p (optimalWealthProcess p x W t ω) ∂P) +
      (∫ ω, (∫ s in Ioc 0 t,
        Real.exp (-p.ρ * (s : ℝ)) *
          ((optimalConsumptionRate p x W s ω) ^ (1 - p.γ) / (1 - p.γ)) ∂nnvolume) ∂P) ∧
    valueReal ℱ W P p x ≤
      ∫ ω, (∫ s in Ioc 0 t,
        Real.exp (-p.ρ * (s : ℝ)) *
          ((optimalConsumptionRate p x W s ω) ^ (1 - p.γ) / (1 - p.γ)) ∂nnvolume) ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hγ1 : 0 < p.γ - 1 := by linarith [p.hγ]
  have h1γ : 1 - p.γ ≠ 0 := by linarith [p.hγ]
  obtain ⟨H, hH_bi, hito⟩ := optimalStrategy_finiteHorizon_ito hW hcW hWp p hx t
  obtain ⟨hH_int, hH_zero⟩ := integrable_and_integral_localItoIntegral_eq_zero hW hcW hH_bi t
  let V : ℝ → ℝ := valueReal ℱ W P p
  let Xhat : ℝ≥0 → Ω → ℝ := optimalWealthProcess p x W
  let chat : ℝ≥0 → Ω → ℝ := optimalConsumptionRate p x W
  have hXhat := optimalWealthProcess_isWealthProcess hW hcW hWp p x
  have hXhat_pos : ∀ s ω, 0 < Xhat s ω :=
    proportionalWealth_pos hx p.r p.σ p.lam (optimalConsumptionProp p) (optimalPortfolioProp p) W
  let a : ℝ := valueConstant ℱ W P p
  let μhat : ℝ :=
    p.r + p.σ * p.lam * optimalPortfolioProp p - optimalConsumptionProp p
  let σhat : ℝ := p.σ * optimalPortfolioProp p
  let T₁ : Ω → ℝ := fun ω ↦ Real.exp (-p.ρ * (t : ℝ)) * V (Xhat t ω)
  have hT₁_int : Integrable T₁ P := by
    have heq : T₁ = fun ω ↦
        (Real.exp (-p.ρ * (t : ℝ)) * (a / (1 - p.γ))) * (Xhat t ω) ^ (1 - p.γ) := by
      ext ω
      dsimp only [T₁, V]
      rw [valueReal_def, powerValueReal_def]
      ring
    rw [heq]
    exact (hW.toIsPreBrownianReal.integrable_rpow_geometricBrownianMotion
      x μhat σhat (1 - p.γ) t).const_mul _
  let g_pos : ℝ≥0 → Ω → ℝ := fun s ω ↦
    Real.exp (-p.ρ * (s : ℝ)) * ((chat s ω) ^ (1 - p.γ) / (p.γ - 1))
  have hg_pos_nn : ∀ s ω, 0 ≤ g_pos s ω := fun s ω ↦
    mul_nonneg (Real.exp_pos _).le
      (div_nonneg
        (Real.rpow_pos_of_pos (mul_pos (optimalConsumptionProp_pos p) (hXhat_pos s ω)) _).le
        hγ1.le)
  have hmeas_X : Measurable (Function.uncurry Xhat) :=
    (hXhat.2.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable
  have hm_g : Measurable (Function.uncurry g_pos) := by
    have heq : Function.uncurry g_pos = fun q : ℝ≥0 × Ω ↦
        Real.exp (-p.ρ * (q.1 : ℝ)) *
          (((optimalConsumptionProp p * Xhat q.1 q.2) ^ (1 - p.γ)) / (p.γ - 1)) := rfl
    rw [heq]
    exact (Real.measurable_exp.comp (measurable_const.mul
      (NNReal.continuous_coe.measurable.comp measurable_fst))).mul
      (((measurable_const.mul hmeas_X).pow_const (1 - p.γ)).div_const (p.γ - 1))
  have hg_prod_int :
      Integrable (Function.uncurry g_pos) ((nnvolume.restrict (Ioc 0 t)).prod P) := by
    refine ⟨hm_g.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm_g.eNorm.aemeasurable]
    let c₀ : ℝ := optimalConsumptionProp p
    let ν : ℝ := proportionalDecayRate p.r p.σ p.lam p.ρ p.γ c₀ (optimalPortfolioProp p)
    have hslice (s : ℝ≥0) :
        (∫⁻ ω, ‖Function.uncurry g_pos (s, ω)‖ₑ ∂P) =
          ENNReal.ofReal ((c₀ ^ (1 - p.γ) * x ^ (1 - p.γ) / (p.γ - 1)) *
            Real.exp (ν * (s : ℝ))) := by
      have hint : Integrable (fun ω ↦ g_pos s ω) P := by
        have heq : (fun ω ↦ g_pos s ω) = fun ω ↦
            (Real.exp (-p.ρ * (s : ℝ)) * (c₀ ^ (1 - p.γ) / (p.γ - 1))) *
              (Xhat s ω) ^ (1 - p.γ) := by
          ext ω
          dsimp only [g_pos, chat, optimalConsumptionRate, c₀]
          rw [Real.mul_rpow (optimalConsumptionProp_pos p).le (hXhat_pos s ω).le]
          ring
        rw [heq]
        exact (hW.toIsPreBrownianReal.integrable_rpow_geometricBrownianMotion
          x μhat σhat (1 - p.γ) s).const_mul _
      have henorm : (∫⁻ ω, ‖Function.uncurry g_pos (s, ω)‖ₑ ∂P) =
          ∫⁻ ω, ENNReal.ofReal (g_pos s ω) ∂P :=
        lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (hg_pos_nn s ω)
      rw [henorm, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall (hg_pos_nn s))]
      have heq_int : (∫ ω, g_pos s ω ∂P) =
          (Real.exp (-p.ρ * (s : ℝ)) * (c₀ ^ (1 - p.γ) / (p.γ - 1))) *
            ∫ ω, (Xhat s ω) ^ (1 - p.γ) ∂P := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only [g_pos, chat, optimalConsumptionRate, c₀]
        rw [Real.mul_rpow (optimalConsumptionProp_pos p).le (hXhat_pos s ω).le]
        ring
      rw [heq_int]
      dsimp only [Xhat, optimalWealthProcess]
      simp only [proportionalWealth_def]
      rw [hW.toIsPreBrownianReal.integral_rpow_geometricBrownianMotion x μhat σhat (1 - p.γ) s]
      congr 1
      have hexp_alg :
          -p.ρ * (s : ℝ) +
            ((1 - p.γ) * μhat + (1 - p.γ) * (1 - p.γ - 1) * σhat ^ 2 / 2) * (s : ℝ) =
          ν * (s : ℝ) := by
        dsimp only [ν, μhat, σhat, c₀]
        rw [proportionalDecayRate_def]
        ring
      calc Real.exp (-p.ρ * (s : ℝ)) * (c₀ ^ (1 - p.γ) / (p.γ - 1)) *
            (x ^ (1 - p.γ) *
              Real.exp (((1 - p.γ) * μhat + (1 - p.γ) * (1 - p.γ - 1) * σhat ^ 2 / 2) * (s : ℝ)))
          = (c₀ ^ (1 - p.γ) * x ^ (1 - p.γ) / (p.γ - 1)) *
              (Real.exp (-p.ρ * (s : ℝ)) *
                Real.exp (((1 - p.γ) * μhat + (1 - p.γ) * (1 - p.γ - 1) * σhat ^ 2 / 2) *
                  (s : ℝ))) := by ring
        _ = (c₀ ^ (1 - p.γ) * x ^ (1 - p.γ) / (p.γ - 1)) * Real.exp (ν * (s : ℝ)) := by
            rw [← Real.exp_add, hexp_alg]
    calc (∫⁻ s in Ioc 0 t, ∫⁻ ω, ‖Function.uncurry g_pos (s, ω)‖ₑ ∂P ∂nnvolume)
        = ∫⁻ s in Ioc 0 t,
            ENNReal.ofReal ((c₀ ^ (1 - p.γ) * x ^ (1 - p.γ) / (p.γ - 1)) *
              Real.exp (ν * (s : ℝ))) ∂nnvolume :=
          setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hslice s
      _ = ENNReal.ofReal (c₀ ^ (1 - p.γ) * x ^ (1 - p.γ) / (p.γ - 1)) *
            ∫⁻ s in Ioc 0 t, ENNReal.ofReal (Real.exp (ν * (s : ℝ))) ∂nnvolume := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
          rw [← ENNReal.ofReal_mul (div_nonneg
            (mul_nonneg (Real.rpow_pos_of_pos (optimalConsumptionProp_pos p) _).le
              (Real.rpow_pos_of_pos hx _).le) hγ1.le)]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_Ioc_exp_lt_top t ν)
  let T₂ : Ω → ℝ := fun ω ↦
    ∫ s in Ioc 0 t, Real.exp (-p.ρ * (s : ℝ)) * ((chat s ω) ^ (1 - p.γ) / (1 - p.γ)) ∂nnvolume
  have hT₂_int : Integrable T₂ P := by
    have heq : T₂ = fun ω ↦ -(∫ s in Ioc 0 t, g_pos s ω ∂nnvolume) := by
      ext ω
      dsimp only [T₂, g_pos]
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      field_simp [h1γ, hγ1.ne']
      ring
    rw [heq]
    exact hg_prod_int.integral_prod_right.neg
  have h_eq323 : V x = (∫ ω, T₁ ω ∂P) + ∫ ω, T₂ ω ∂P := by
    have hint_rhs :
        (∫ ω, ((T₁ ω + T₂ ω) - hW.localItoIntegral H t ω) ∂P) =
          (∫ ω, T₁ ω ∂P) + (∫ ω, T₂ ω ∂P) := by
      have hsub1 : (∫ ω, ((T₁ ω + T₂ ω) - hW.localItoIntegral H t ω) ∂P) =
          (∫ ω, (T₁ ω + T₂ ω) ∂P) - ∫ ω, hW.localItoIntegral H t ω ∂P :=
        integral_sub (hT₁_int.add hT₂_int) hH_int
      rw [hsub1, integral_add hT₁_int hT₂_int, hH_zero, sub_zero]
    rw [← hint_rhs, ← integral_congr_ae hito, integral_const, probReal_univ, one_smul]
  have hT₁_nonpos : (∫ ω, T₁ ω ∂P) ≤ 0 := by
    refine integral_nonpos fun ω ↦ ?_
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (valueReal_neg hW hcW hWp p (hXhat_pos t ω)).le
  exact ⟨h_eq323, by linarith⟩

/-- Admissibility `(\widehat{c}, \widehat{\pi}) \in \mathcal{A}(x)` of the candidate feedback
strategy (`arXiv:2508.02596`, Subsection 3.4, Theorem, part 1). -/
theorem optimalStrategy_isAdmissible {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (p : MertonParams) {x : ℝ} (hx : 0 < x) :
    IsAdmissible ℱ W P p.r p.σ p.lam x
      (optimalConsumptionRate p x W) (optimalPortfolioRate p x W) :=
  proportionalStrategy_isAdmissible hW hcW hWp p.r p.σ p.lam hx.le
    (optimalConsumptionProp_pos p).le (optimalPortfolioProp p)

/-- The proportional decay rate `ν` of `(\widehat{c}, \widehat{\pi})` equals `-a^{-1 / γ} < 0`. -/
theorem optimalStrategy_decayRate_eq (p : MertonParams) :
    proportionalDecayRate p.r p.σ p.lam p.ρ p.γ
      (optimalConsumptionProp p) (optimalPortfolioProp p) =
      -optimalConsumptionProp p := by
  have hγ0 : p.γ ≠ 0 := by linarith [p.hγ]
  have hσ0 : p.σ ≠ 0 := p.hσ.ne'
  rw [proportionalDecayRate_def, optimalPortfolioProp_def, optimalConsumptionProp_eq]
  field_simp [hγ0, hσ0]
  ring

/-- **Monotone convergence in Subsection 3.4** (`\eqref{eq324}` → `J(\widehat{c})`): the
finite-horizon expected discounted utilities
$\mathbb{E}[\int_0^t e^{-\rho s} \widehat{c}_s^{1-\gamma}/(1-\gamma)\,ds]$ converge to
`objectiveFunctional P p.ρ p.γ (optimalConsumptionRate p x W)` as `t → ∞`. -/
theorem optimalStrategy_finiteHorizon_tendsto_objective {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    (p : MertonParams) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ≥0 ↦
      ((∫ ω, (∫ s in Ioc 0 t,
        Real.exp (-p.ρ * (s : ℝ)) *
          ((optimalConsumptionRate p x W s ω) ^ (1 - p.γ) / (1 - p.γ)) ∂nnvolume) ∂P : ℝ) : EReal))
      atTop (𝓝 (objectiveFunctional P p.ρ p.γ (optimalConsumptionRate p x W))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hγ1 : 0 < p.γ - 1 := by linarith [p.hγ]
  have h1γ : 1 - p.γ ≠ 0 := by linarith [p.hγ]
  let chat : ℝ≥0 → Ω → ℝ := optimalConsumptionRate p x W
  let Xhat : ℝ≥0 → Ω → ℝ := optimalWealthProcess p x W
  have hXhat := optimalWealthProcess_isWealthProcess hW hcW hWp p x
  have hXhat_pos : ∀ s ω, 0 < Xhat s ω :=
    proportionalWealth_pos hx p.r p.σ p.lam (optimalConsumptionProp p) (optimalPortfolioProp p) W
  have hc_pos : ∀ s ω, 0 < chat s ω := fun s ω ↦
    mul_pos (optimalConsumptionProp_pos p) (hXhat_pos s ω)
  have hmeas_X : Measurable (Function.uncurry Xhat) :=
    (hXhat.2.isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable
  let g_pos : ℝ≥0 → Ω → ℝ := fun s ω ↦
    Real.exp (-p.ρ * (s : ℝ)) * ((chat s ω) ^ (1 - p.γ) / (p.γ - 1))
  have hg_pos_nn : ∀ s ω, 0 ≤ g_pos s ω := fun s ω ↦
    mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.rpow_pos_of_pos (hc_pos s ω) _).le hγ1.le)
  have hm_g : Measurable (Function.uncurry g_pos) := by
    have heq : Function.uncurry g_pos = fun q : ℝ≥0 × Ω ↦
        Real.exp (-p.ρ * (q.1 : ℝ)) *
          (((optimalConsumptionProp p * Xhat q.1 q.2) ^ (1 - p.γ)) / (p.γ - 1)) := rfl
    rw [heq]
    exact (Real.measurable_exp.comp (measurable_const.mul
      (NNReal.continuous_coe.measurable.comp measurable_fst))).mul
      (((measurable_const.mul hmeas_X).pow_const (1 - p.γ)).div_const (p.γ - 1))
  let Φ : ℝ≥0 → ℝ≥0∞ := fun t ↦
    ∫⁻ ω, ∫⁻ s in Ioc 0 t, ENNReal.ofReal (g_pos s ω) ∂nnvolume ∂P
  let μhat : ℝ :=
    p.r + p.σ * p.lam * optimalPortfolioProp p - optimalConsumptionProp p
  let σhat : ℝ := p.σ * optimalPortfolioProp p
  let c₀ : ℝ := optimalConsumptionProp p
  let ν : ℝ := proportionalDecayRate p.r p.σ p.lam p.ρ p.γ c₀ (optimalPortfolioProp p)
  have hΦ_eq_neg : ∀ t : ℝ≥0,
      ((∫ ω, (∫ s in Ioc 0 t,
        Real.exp (-p.ρ * (s : ℝ)) * ((chat s ω) ^ (1 - p.γ) / (1 - p.γ)) ∂nnvolume) ∂P : ℝ) :
          EReal) = -(Φ t : EReal) := by
    intro t
    have hslice_int (s : ℝ≥0) : Integrable (fun ω ↦ g_pos s ω) P := by
      have heq : (fun ω ↦ g_pos s ω) = fun ω ↦
          (Real.exp (-p.ρ * (s : ℝ)) * (c₀ ^ (1 - p.γ) / (p.γ - 1))) *
            (Xhat s ω) ^ (1 - p.γ) := by
        ext ω
        dsimp only [g_pos, chat, optimalConsumptionRate, c₀]
        rw [Real.mul_rpow (optimalConsumptionProp_pos p).le (hXhat_pos s ω).le]
        ring
      rw [heq]
      exact (hW.toIsPreBrownianReal.integrable_rpow_geometricBrownianMotion
        x μhat σhat (1 - p.γ) s).const_mul _
    have hg_prod_int :
        Integrable (Function.uncurry g_pos) ((nnvolume.restrict (Ioc 0 t)).prod P) := by
      refine ⟨hm_g.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm_g.eNorm.aemeasurable]
      have hslice_en (s : ℝ≥0) :
          (∫⁻ ω, ‖Function.uncurry g_pos (s, ω)‖ₑ ∂P) =
            ENNReal.ofReal ((c₀ ^ (1 - p.γ) * x ^ (1 - p.γ) / (p.γ - 1)) *
              Real.exp (ν * (s : ℝ))) := by
        have henorm : (∫⁻ ω, ‖Function.uncurry g_pos (s, ω)‖ₑ ∂P) =
            ∫⁻ ω, ENNReal.ofReal (g_pos s ω) ∂P :=
          lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (hg_pos_nn s ω)
        rw [henorm, ← ofReal_integral_eq_lintegral_ofReal (hslice_int s)
          (.of_forall (hg_pos_nn s))]
        have heq_int : (∫ ω, g_pos s ω ∂P) =
            (Real.exp (-p.ρ * (s : ℝ)) * (c₀ ^ (1 - p.γ) / (p.γ - 1))) *
              ∫ ω, (Xhat s ω) ^ (1 - p.γ) ∂P := by
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          dsimp only [g_pos, chat, optimalConsumptionRate, c₀]
          rw [Real.mul_rpow (optimalConsumptionProp_pos p).le (hXhat_pos s ω).le]
          ring
        rw [heq_int]
        dsimp only [Xhat, optimalWealthProcess]
        simp only [proportionalWealth_def]
        rw [hW.toIsPreBrownianReal.integral_rpow_geometricBrownianMotion x μhat σhat (1 - p.γ) s]
        congr 1
        have hexp_alg : -p.ρ * (s : ℝ) +
            ((1 - p.γ) * μhat + (1 - p.γ) * (1 - p.γ - 1) * σhat ^ 2 / 2) * (s : ℝ) =
            ν * (s : ℝ) := by
          dsimp only [ν, μhat, σhat, c₀]
          rw [proportionalDecayRate_def]
          ring
        calc Real.exp (-p.ρ * (s : ℝ)) * (c₀ ^ (1 - p.γ) / (p.γ - 1)) *
              (x ^ (1 - p.γ) *
                Real.exp (((1 - p.γ) * μhat + (1 - p.γ) * (1 - p.γ - 1) * σhat ^ 2 / 2) *
                  (s : ℝ)))
            = (c₀ ^ (1 - p.γ) * x ^ (1 - p.γ) / (p.γ - 1)) *
                (Real.exp (-p.ρ * (s : ℝ)) *
                  Real.exp (((1 - p.γ) * μhat + (1 - p.γ) * (1 - p.γ - 1) * σhat ^ 2 / 2) *
                    (s : ℝ))) := by ring
          _ = (c₀ ^ (1 - p.γ) * x ^ (1 - p.γ) / (p.γ - 1)) * Real.exp (ν * (s : ℝ)) := by
              rw [← Real.exp_add, hexp_alg]
      calc (∫⁻ s in Ioc 0 t, ∫⁻ ω, ‖Function.uncurry g_pos (s, ω)‖ₑ ∂P ∂nnvolume)
          = ∫⁻ s in Ioc 0 t,
              ENNReal.ofReal ((c₀ ^ (1 - p.γ) * x ^ (1 - p.γ) / (p.γ - 1)) *
                Real.exp (ν * (s : ℝ))) ∂nnvolume :=
            setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hslice_en s
        _ = ENNReal.ofReal (c₀ ^ (1 - p.γ) * x ^ (1 - p.γ) / (p.γ - 1)) *
              ∫⁻ s in Ioc 0 t, ENNReal.ofReal (Real.exp (ν * (s : ℝ))) ∂nnvolume := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
            rw [← ENNReal.ofReal_mul (div_nonneg
              (mul_nonneg (Real.rpow_pos_of_pos (optimalConsumptionProp_pos p) _).le
                (Real.rpow_pos_of_pos hx _).le) hγ1.le)]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_Ioc_exp_lt_top t ν)
    let I_pos : Ω → ℝ := fun ω ↦ ∫ s in Ioc 0 t, g_pos s ω ∂nnvolume
    have hI_pos_int : Integrable I_pos P := hg_prod_int.integral_prod_right
    have hI_pos_nn : ∀ ω, 0 ≤ I_pos ω := fun ω ↦ setIntegral_nonneg measurableSet_Ioc
      fun s _ ↦ hg_pos_nn s ω
    have hΦ_real : Φ t = ENNReal.ofReal (∫ ω, I_pos ω ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hI_pos_int (.of_forall hI_pos_nn)]
      dsimp only [Φ]
      refine lintegral_congr_ae (hg_prod_int.prod_left_ae.mono fun ω hω ↦ ?_)
      exact (ofReal_integral_eq_lintegral_ofReal hω (.of_forall fun s ↦ hg_pos_nn s ω)).symm
    have hneg_outer :
        (∫ ω, (∫ s in Ioc 0 t,
          Real.exp (-p.ρ * (s : ℝ)) * ((chat s ω) ^ (1 - p.γ) / (1 - p.γ)) ∂nnvolume) ∂P) =
          -(∫ ω, I_pos ω ∂P) := by
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [I_pos, g_pos]
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      field_simp [h1γ, hγ1.ne']
      ring
    rw [hneg_outer, hΦ_real, EReal.coe_ennreal_ofReal,
      max_eq_left (integral_nonneg hI_pos_nn), EReal.coe_neg]
  have hm_g' : Measurable (fun q : ℝ≥0 × Ω ↦ ENNReal.ofReal (g_pos q.1 q.2)) :=
    hm_g.ennreal_ofReal
  have hΦ_eq_outer : ∀ t : ℝ≥0,
      Φ t = ∫⁻ s in Ioc 0 t, (∫⁻ ω, ENNReal.ofReal (g_pos s ω) ∂P) ∂nnvolume := by
    intro t
    dsimp only [Φ]
    calc (∫⁻ ω, ∫⁻ s in Ioc 0 t, ENNReal.ofReal (g_pos s ω) ∂nnvolume ∂P)
        = ∫⁻ q : ℝ≥0 × Ω, ENNReal.ofReal (g_pos q.1 q.2)
            ∂((nnvolume.restrict (Ioc 0 t)).prod P) :=
          (lintegral_prod_symm (fun q : ℝ≥0 × Ω ↦ ENNReal.ofReal (g_pos q.1 q.2))
            hm_g'.aemeasurable).symm
      _ = ∫⁻ s in Ioc 0 t, (∫⁻ ω, ENNReal.ofReal (g_pos s ω) ∂P) ∂nnvolume :=
          lintegral_prod _ hm_g'.aemeasurable
  have hobj_eq_outer :
      objectiveDisutility P p.ρ p.γ chat =
        ∫⁻ s in Ioi (0 : ℝ≥0), (∫⁻ ω, ENNReal.ofReal (g_pos s ω) ∂P) ∂nnvolume := by
    rw [objectiveDisutility_def]
    have heq_f : (fun q : ℝ≥0 × Ω ↦
        ENNReal.ofReal (Real.exp (-p.ρ * (q.1 : ℝ))) * crraNegDisutility p.γ (chat q.1 q.2)) =
        fun q : ℝ≥0 × Ω ↦ ENNReal.ofReal (g_pos q.1 q.2) := by
      ext q
      rw [crraNegDisutility_of_pos (hc_pos q.1 q.2), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [heq_f, lintegral_prod _ hm_g'.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
    have hpos_ae : ∀ᵐ s : ℝ≥0 ∂nnvolume, (0 : ℝ≥0) < s := by
      rw [ae_iff]
      have hset : {s : ℝ≥0 | ¬ (0 : ℝ≥0) < s} = {(0 : ℝ≥0)} := by
        ext s
        simp [nonpos_iff_eq_zero]
      rw [hset]
      exact measure_singleton (0 : ℝ≥0)
    refine lintegral_congr_ae (hpos_ae.mono fun s hs ↦ ?_)
    exact (Set.indicator_of_mem (h := hs)
      (fun s ↦ ∫⁻ ω, ENNReal.ofReal (g_pos s ω) ∂P)).symm
  have hΦ_mono : Monotone Φ := fun t₁ t₂ ht ↦ lintegral_mono fun ω ↦
    lintegral_mono_set (Ioc_subset_Ioc_right ht)
  have hΦ_le : ∀ t : ℝ≥0, Φ t ≤ objectiveDisutility P p.ρ p.γ chat := fun t ↦ by
    rw [hΦ_eq_outer t, hobj_eq_outer]
    exact lintegral_mono_set Ioc_subset_Ioi_self
  have hΦ_nat :
      Tendsto (fun n : ℕ ↦ Φ (n : ℝ≥0)) atTop (𝓝 (objectiveDisutility P p.ρ p.γ chat)) := by
    simp_rw [hΦ_eq_outer]
    rw [hobj_eq_outer]
    let ψ : ℝ≥0 → ℝ≥0∞ := fun s ↦ ∫⁻ ω, ENNReal.ofReal (g_pos s ω) ∂P
    have hψ_meas : Measurable ψ := hm_g.ennreal_ofReal.lintegral_prod_right'
    have heq_n : (fun n : ℕ ↦ ∫⁻ s in Ioc 0 (n : ℝ≥0), ψ s ∂nnvolume) =
        fun n : ℕ ↦ ∫⁻ s, (Ioc 0 (n : ℝ≥0)).indicator ψ s ∂nnvolume := by
      ext n
      exact (lintegral_indicator measurableSet_Ioc ψ).symm
    rw [heq_n, ← lintegral_indicator measurableSet_Ioi ψ]
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (hψ_meas.indicator measurableSet_Ioc).aemeasurable)
      (Eventually.of_forall fun s n m hnm ↦
        Set.indicator_le_indicator_of_subset (Ioc_subset_Ioc_right (Nat.cast_le.mpr hnm))
          (fun _ ↦ zero_le) s)
      (Eventually.of_forall fun s ↦ ?_)
    by_cases hs0 : 0 < s
    · obtain ⟨N, hN⟩ := exists_nat_ge (s : ℝ)
      have hmem : ∀ n ≥ N, (Ioc 0 (n : ℝ≥0)).indicator ψ s = (Ioi (0 : ℝ≥0)).indicator ψ s := by
        intro n hn
        have hs_le : s ≤ (n : ℝ≥0) := NNReal.coe_le_coe.mp (hN.trans (Nat.cast_le.mpr hn))
        have hs_mem : s ∈ Ioc (0 : ℝ≥0) (n : ℝ≥0) := ⟨hs0, hs_le⟩
        have hs_mem' : s ∈ Ioi (0 : ℝ≥0) := hs0
        simp only [Set.indicator_of_mem hs_mem, Set.indicator_of_mem hs_mem']
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ (hmem n hn).symm⟩)
    · have hs_eq0 : s = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hs0)
      subst hs_eq0
      simp
  have hfloor_tendsto : Tendsto (fun t : ℝ≥0 ↦ ⌊(t : ℝ)⌋₊) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨(N : ℝ≥0), fun t ht ↦ Nat.le_floor (NNReal.coe_le_coe.mpr ht)⟩
  have hΦ_tendsto : Tendsto Φ atTop (𝓝 (objectiveDisutility P p.ρ p.γ chat)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (hΦ_nat.comp hfloor_tendsto) tendsto_const_nhds
      (fun t ↦ hΦ_mono (NNReal.coe_le_coe.mp (Nat.floor_le t.coe_nonneg))) hΦ_le
  have hgoal_eq : (fun t : ℝ≥0 ↦
      ((∫ ω, (∫ s in Ioc 0 t,
        Real.exp (-p.ρ * (s : ℝ)) *
          ((optimalConsumptionRate p x W s ω) ^ (1 - p.γ) / (1 - p.γ)) ∂nnvolume) ∂P : ℝ) :
        EReal)) = fun t : ℝ≥0 ↦ -(Φ t : EReal) :=
    funext hΦ_eq_neg
  rw [hgoal_eq, objectiveFunctional_def]
  exact continuous_neg.continuousAt.tendsto.comp (EReal.tendsto_coe_ennreal.mpr hΦ_tendsto)

/-- The candidate feedback strategy `(\widehat{c}, \widehat{\pi})` achieves the value function
`J(x; \widehat{c}, \widehat{\pi}) = V(x)` (`arXiv:2508.02596`, Subsection 3.4, Theorem, part 2),
deduced from `\eqref{eq324}` by monotone convergence as `t → ∞`. -/
theorem optimalStrategy_objectiveDisutility_eq {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P) [ℱ.IsComplete P]
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    (p : MertonParams) {x : ℝ} (hx : 0 < x) :
    objectiveDisutility P p.ρ p.γ (optimalConsumptionRate p x W) =
      valueDisutility ℱ W P p.r p.σ p.lam p.ρ p.γ x ∧
    objectiveFunctional P p.ρ p.γ (optimalConsumptionRate p x W) =
      valueFunction ℱ W P p.r p.σ p.lam p.ρ p.γ x := by
  have hval_le_J : valueFunction ℱ W P p.r p.σ p.lam p.ρ p.γ x ≤
      objectiveFunctional P p.ρ p.γ (optimalConsumptionRate p x W) := by
    have hlim := optimalStrategy_finiteHorizon_tendsto_objective hW hcW hWp p hx
    refine ge_of_tendsto hlim (Eventually.of_forall fun t ↦ ?_)
    rw [valueFunction_eq_coe_valueReal hW hcW hWp p hx, EReal.coe_le_coe_iff]
    exact (optimalStrategy_finiteHorizon_expectation_ineq hW hcW hWp p hx t).2
  have hJ_le_val : objectiveFunctional P p.ρ p.γ (optimalConsumptionRate p x W) ≤
      valueFunction ℱ W P p.r p.σ p.lam p.ρ p.γ x :=
    objectiveFunctional_le_valueFunction (optimalStrategy_isAdmissible hW hcW hWp p hx)
  have hfun_eq : objectiveFunctional P p.ρ p.γ (optimalConsumptionRate p x W) =
      valueFunction ℱ W P p.r p.σ p.lam p.ρ p.γ x :=
    le_antisymm hJ_le_val hval_le_J
  refine ⟨?_, hfun_eq⟩
  rw [objectiveFunctional_def, valueFunction_def] at hfun_eq
  exact EReal.coe_ennreal_injective (neg_inj.mp hfun_eq)

/-- **Theorem** (`arXiv:2508.02596`, Subsection 3.4, `\label{sub:ver}`): under the standing high
risk aversion hypothesis (`\eqref{eq:standing}`), the feedback strategy
`(\widehat{c}_t, \widehat{\pi}_t) =`
`(a^{-1/\gamma} \widehat{X}_t, \frac{\lambda}{\sigma\gamma} \widehat{X}_t)`
belongs to `\mathcal{A}(x)` and is optimal starting from any initial wealth `x > 0`, without
requiring verification of transversality conditions. -/
theorem optimalStrategy_isOptimal {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [ℱ.IsComplete P]
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    (p : MertonParams) {x : ℝ} (hx : 0 < x) :
    IsOptimalStrategy ℱ W P p.r p.σ p.lam p.ρ p.γ x
      (optimalConsumptionRate p x W) (optimalPortfolioRate p x W) :=
  ⟨optimalStrategy_isAdmissible hW hcW hWp p hx,
   (optimalStrategy_objectiveDisutility_eq hW hcW hWp p hx).2⟩

/-- **Canonical Wiener-space instantiation**: `optimalStrategy_isOptimal` holds unconditionally on
the usual augmented natural filtration of `gluedWienerProcess` under
`stdWienerInfinitePi.completion` for every `p : MertonParams` and `x > 0`. -/
theorem optimalStrategy_wienerSpace_isOptimal (p : MertonParams) {x : ℝ} (hx : 0 < x) :
    let hmeas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace
        (NullMeasurableSpace (ℕ → C(unitInterval, ℝ)) stdWienerInfinitePi)) :=
      ((Filtration.natural gluedWienerProcess hmeas).nullAugment
        stdWienerInfinitePi).rightCont
    let W : ℝ≥0 → NullMeasurableSpace (ℕ → C(unitInterval, ℝ)) stdWienerInfinitePi → ℝ :=
      fun t ω ↦ gluedWienerProcess t ω
    IsOptimalStrategy ℱ W stdWienerInfinitePi.completion p.r p.σ p.lam p.ρ p.γ x
      (optimalConsumptionRate p x W) (optimalPortfolioRate p x W) := by
  intro hmeas ℱ W
  let ℱ₀ := Filtration.natural gluedWienerProcess hmeas
  have : ℱ.IsComplete stdWienerInfinitePi.completion :=
    ⟨fun s hs t ↦ (ℱ₀.nullAugment stdWienerInfinitePi).le_rightCont t s
      (ℱ₀.measurableSet_nullAugment_of_null stdWienerInfinitePi t
        (show stdWienerInfinitePi s = 0 from hs))⟩
  have hW : IsFilteredPreBrownianReal ℱ W stdWienerInfinitePi.completion :=
    isBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_rightCont_nullAugment_natural hmeas
  have hcW : ∀ᵐ ω ∂stdWienerInfinitePi.completion, Continuous (fun t ↦ W t ω) :=
    .of_forall fun ω ↦ continuous_gluedWienerProcess ω
  have hWp : IsStronglyPredictable ℱ W :=
    hW.adapted.stronglyAdapted.isStronglyPredictable_of_continuous fun ω ↦
      continuous_gluedWienerProcess ω
  exact optimalStrategy_isOptimal hW hcW hWp p hx

/-- **Joint non-vacuity witness with negative discount rate and positive risk premium**:
for `(r, μ, σ, ρ, γ) = (1, 2, 1, -1/2, 2)` and `x = 1`, `MertonParams`, `p.ρ < 0`, `p.lam ≠ 0`,
the usual-augmented Brownian hypotheses, `DynamicProgrammingPrinciple`, `valueFunction_solvesHJB`,
`valueConstant_eq`, and `IsOptimalStrategy` hold simultaneously on Wiener space. -/
theorem optimalStrategy_concrete_witness :
    let p : MertonParams := ⟨1, 2, 1, -1 / 2, 2, by norm_num, by norm_num, by norm_num⟩
    let hmeas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace
        (NullMeasurableSpace (ℕ → C(unitInterval, ℝ)) stdWienerInfinitePi)) :=
      ((Filtration.natural gluedWienerProcess hmeas).nullAugment
        stdWienerInfinitePi).rightCont
    let W : ℝ≥0 → NullMeasurableSpace (ℕ → C(unitInterval, ℝ)) stdWienerInfinitePi → ℝ :=
      fun t ω ↦ gluedWienerProcess t ω
    p.ρ < 0 ∧ p.lam ≠ 0 ∧
      DynamicProgrammingPrinciple ℱ W stdWienerInfinitePi.completion p ∧
      SolvesHJBClassical p.r p.lam p.ρ p.γ (valueReal ℱ W stdWienerInfinitePi.completion p) ∧
      valueConstant ℱ W stdWienerInfinitePi.completion p = optimalValueConstant p ∧
      IsOptimalStrategy ℱ W stdWienerInfinitePi.completion p.r p.σ p.lam p.ρ p.γ 1
        (optimalConsumptionRate p 1 W) (optimalPortfolioRate p 1 W) := by
  intro p hmeas ℱ W
  let ℱ₀ := Filtration.natural gluedWienerProcess hmeas
  have : ℱ.IsComplete stdWienerInfinitePi.completion :=
    ⟨fun s hs t ↦ (ℱ₀.nullAugment stdWienerInfinitePi).le_rightCont t s
      (ℱ₀.measurableSet_nullAugment_of_null stdWienerInfinitePi t
        (show stdWienerInfinitePi s = 0 from hs))⟩
  have hW : IsFilteredPreBrownianReal ℱ W stdWienerInfinitePi.completion :=
    isBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_rightCont_nullAugment_natural hmeas
  have hcW : ∀ᵐ ω ∂stdWienerInfinitePi.completion, Continuous (fun t ↦ W t ω) :=
    .of_forall fun ω ↦ continuous_gluedWienerProcess ω
  have hWp : IsStronglyPredictable ℱ W :=
    hW.adapted.stronglyAdapted.isStronglyPredictable_of_continuous fun ω ↦
      continuous_gluedWienerProcess ω
  refine ⟨by dsimp only [p]; norm_num,
    by dsimp only [p]; rw [MertonParams.lam_def, marketRiskPremium_def]; norm_num,
    dynamicProgrammingPrinciple hW hcW hWp p,
    valueFunction_solvesHJB hW hcW hWp p,
    valueConstant_eq hW hcW hWp p,
    optimalStrategy_wienerSpace_isOptimal p zero_lt_one⟩

/-- **Subsection 3.5 (`\label{remTrCon}`, `\eqref{stra}`)**: for any initial wealth `x > 0`
and any `p : MertonParams`, there exists an admissible strategy `(c, π) ∈ 𝒜(x)` (specifically
`c_t = α X_t`, `π_t ≡ 0` with `α = max 0 (p.ρ / (p.γ - 1) + p.r) + 1 ≥ 0`) such that the
discounted value `E[e^{-ρ t} V(X_t)]` diverges to `-∞`, violating the classical
transversality condition `\eqref{stra}` (`0 ≤ limsup_{t → ∞} E[e^{-ρ t} V(X_t)]`). -/
theorem valueReal_transversality_fails {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hWp : IsStronglyPredictable ℱ W) (p : MertonParams) {x : ℝ} (hx : 0 < x) :
    ∃ (c π X : ℝ≥0 → Ω → ℝ),
      IsWealthProcess ℱ W P p.r p.σ p.lam x c π X ∧
      IsAdmissible ℱ W P p.r p.σ p.lam x c π ∧
      Tendsto (fun t : ℝ≥0 ↦
        ∫ ω, Real.exp (-p.ρ * (t : ℝ)) * valueReal ℱ W P p (X t ω) ∂P) atTop atBot ∧
      ¬ ((0 : EReal) ≤ Filter.limsup (fun t : ℝ≥0 ↦
        ((∫ ω, Real.exp (-p.ρ * (t : ℝ)) * valueReal ℱ W P p (X t ω) ∂P : ℝ) : EReal))
        atTop) := by
  simpa only [valueReal_def, powerValueReal_def] using
    exists_admissible_transversality_fails hW hcW hWp p hx (valueConstant_pos hW hcW hWp p)

end HalfVerificationTheorem

end Papers.arxiv_2508_02596
