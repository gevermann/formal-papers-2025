module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter A. Forsyth, Yuying Li, "Risk Measures
   for DC Pension Plan Decumulation", arXiv:2502.16364 (v1), https://arxiv.org/abs/2502.16364.
   Original paper copyright (c) 2025 the author(s) (with CRSP data-index notice copyright (c) 2024
   Center for Research in Security), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16364.Admissibility
public import Papers.arxiv_2502_16364.MarketMoments
public import Papers.arxiv_2502_16364.OneStepAtomless
import TauCeti.Probability.Distributions.CompoundPoisson.Transforms
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Calibrated CRSP / 30-Day T-Bill Borrowing Witness

This module constructs the calibrated single-period CRSP stock and 30-day US Treasury bill Kou
jump-diffusion borrowing witness (`crspOneStepMarket`) for Peter A. Forsyth and Yuying Li,
*Risk Measures for DC Pension Plan Decumulation* (`arXiv:2502.16364v1`), under standard Lean
axioms:

1. **Calibrated one-step borrowing market (`crspOneStepMarket`)**: at insolvent initial wealth
   `x₀ = (10, 10)` (`W_0^- = 20 < 30 = qMin`), every admissible control withdraws `qMin = 30`
   and yields the identical integrable, atomless, strictly negative terminal wealth law.
2. **Global `EW-LS` optimality and shortfall-probability invertibility**: `bengenControl` at `40`
   (and every admissible control) solves `EW-LS` at `x₀ = (10, 10)`, `AlphaStarWellDefined`
   holds globally, `restrictedLsDomain` equals `{(\mathbb{W}, \hat{κ}) \mid \mathbb{W} < 0 ∧
   \hat{κ} > 0}` (witnessed concretely at `(-15, 30)` for `ε = -10⁻⁴`), and
   `AssumptionAlphaInvertibleAt` holds throughout `restrictedLsDomain`.

## Main declarations

* `Papers.arxiv_2502_16364.crspOneStepMarket`
* `Papers.arxiv_2502_16364.crspOneStepMarket_totalWithdrawals_eq`,
  `Papers.arxiv_2502_16364.crspOneStepMarket_terminalWealth_eq`,
  `Papers.arxiv_2502_16364.crspOneStepMarket_terminalWealth_neg`
* `Papers.arxiv_2502_16364.crspOneStepMarket_integrable_and_nullSingletonClass_terminalWealth`
* `Papers.arxiv_2502_16364.crspOneStepMarket_bengen40_mem_admissibleControls`,
  `Papers.arxiv_2502_16364.crspOneStepMarket_solvesEwLs_iff`,
  `Papers.arxiv_2502_16364.crspOneStepMarket_bengen40_solvesEwLs`
* `Papers.arxiv_2502_16364.crspOneStepMarket_alphaStarWellDefined`,
  `Papers.arxiv_2502_16364.crspOneStepMarket_probShortfall_strictMono_neg`,
  `Papers.arxiv_2502_16364.crspOneStepMarket_probShortfall_eq_one_of_nonneg`
* `Papers.arxiv_2502_16364.crspOneStepMarket_mem_restrictedLsDomain_iff`,
  `Papers.arxiv_2502_16364.crspOneStepMarket_neg15_30_mem_restrictedLsDomain`,
  `Papers.arxiv_2502_16364.crspOneStepMarket_assumptionAlphaInvertibleAt`

## Source correspondence

* `paper.tex` (`arXiv:2502.16364v1`):
  calibrated CRSP stock and 30-day US Treasury bill parameters, shortfall probability map,
  restricted `EW-LS`
  parameter domain, and invertibility assumption.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_16364

/-! ### Internal measure-preserving and measurability helpers -/

private theorem mp_eval_step_aux (m : TwoFundMarket) (i : Fin m.steps) :
    MeasurePreserving (fun ω : Fin m.steps → StepShock ↦ ω i)
      m.trajectoryMeasure m.stepMeasure := by
  rw [m.trajectoryMeasure_def]
  exact measurePreserving_eval (fun _ : Fin m.steps ↦ m.stepMeasure) i

private theorem measurable_bondStepMultiplier_aux (m : TwoFundMarket) (bPost : ℝ) :
    Measurable (m.bondStepMultiplier bPost) := by
  rw [m.bondStepMultiplier_def, m.bondWienerInc_def]; fun_prop

/-! ### Calibrated CRSP / 30-day T-bill one-step borrowing witness (`crspOneStepMarket`) -/

/-- Calibrated one-step CRSP stock and 30-day US Treasury bill Kou jump-diffusion market over a
unit one-year horizon (`horizon = 1`, `steps = 1`, `qMin = 30`, `qMax = 60`). -/
@[expose]
noncomputable def crspOneStepMarket : TwoFundMarket where
  stock := crspStockAsset
  bond := tbillBondAsset
  borrowingSpread := 0.03
  correlation := 0.095933
  horizon := 1
  steps := 1
  qMin := 30
  qMax := 60
  neg_one_le_correlation := by norm_num
  correlation_le_one := by norm_num
  horizon_pos := by norm_num
  steps_pos := by norm_num
  qMin_le_qMax := by norm_num

@[simp] theorem crspOneStepMarket_stock : crspOneStepMarket.stock = crspStockAsset := by rfl
@[simp] theorem crspOneStepMarket_bond : crspOneStepMarket.bond = tbillBondAsset := by rfl
@[simp] theorem crspOneStepMarket_borrowingSpread :
    crspOneStepMarket.borrowingSpread = 0.03 := by rfl
@[simp] theorem crspOneStepMarket_correlation :
    crspOneStepMarket.correlation = 0.095933 := by rfl
@[simp] theorem crspOneStepMarket_horizon : crspOneStepMarket.horizon = 1 := by rfl
@[simp] theorem crspOneStepMarket_steps : crspOneStepMarket.steps = 1 := by rfl
@[simp] theorem crspOneStepMarket_qMin : crspOneStepMarket.qMin = 30 := by rfl
@[simp] theorem crspOneStepMarket_qMax : crspOneStepMarket.qMax = 60 := by rfl

/-- Step length `Δt = 1` of `crspOneStepMarket`. -/
theorem crspOneStepMarket_dt : crspOneStepMarket.dt = 1 := by
  rw [TwoFundMarket.dt_apply, timeStep_apply]; norm_num

/-- At `x₀ = (10, 10)` (`W_0^- = 20 < 30 = qMin`), every admissible control in
`crspOneStepMarket` withdraws `30` in total. -/
theorem crspOneStepMarket_totalWithdrawals_eq
    {P : FeedbackControl crspOneStepMarket.steps}
    (hP : P ∈ crspOneStepMarket.admissibleControls)
    (ω : Fin crspOneStepMarket.steps → StepShock) :
    crspOneStepMarket.totalWithdrawals P (10, 10) ω = 30 := by
  have hw : portfolioWealth ((10 : ℝ), (10 : ℝ)) < crspOneStepMarket.qMin := by
    rw [portfolioWealth_apply]; norm_num
  rw [crspOneStepMarket.totalWithdrawals_of_steps_eq_one rfl hP (10, 10) ω,
    crspOneStepMarket.withdraw_zero_eq_qMin_of_lt_qMin hw hP, crspOneStepMarket_qMin]

/-- At `x₀ = (10, 10)`, every admissible control in `crspOneStepMarket` produces terminal wealth
`-10 * bondStepMultiplier (-10) (ω ⟨0, crspOneStepMarket.steps_pos⟩)`. -/
theorem crspOneStepMarket_terminalWealth_eq
    {P : FeedbackControl crspOneStepMarket.steps}
    (hP : P ∈ crspOneStepMarket.admissibleControls)
    (ω : Fin crspOneStepMarket.steps → StepShock) :
    crspOneStepMarket.terminalWealth P (10, 10) ω =
      -10 * crspOneStepMarket.bondStepMultiplier (-10)
        (ω ⟨0, crspOneStepMarket.steps_pos⟩) := by
  have hw : portfolioWealth ((10 : ℝ), (10 : ℝ)) < crspOneStepMarket.qMin := by
    rw [portfolioWealth_apply]; norm_num
  have hsub : portfolioWealth ((10 : ℝ), (10 : ℝ)) - crspOneStepMarket.qMin = -10 := by
    rw [portfolioWealth_apply]; norm_num
  rw [crspOneStepMarket.terminalWealth_of_steps_eq_one_insolvent rfl hw hP ω, hsub]

/-- At `x₀ = (10, 10)`, terminal wealth under any admissible control in `crspOneStepMarket` is
strictly negative on every sample path. -/
theorem crspOneStepMarket_terminalWealth_neg
    {P : FeedbackControl crspOneStepMarket.steps}
    (hP : P ∈ crspOneStepMarket.admissibleControls)
    (ω : Fin crspOneStepMarket.steps → StepShock) :
    crspOneStepMarket.terminalWealth P (10, 10) ω < 0 := by
  rw [crspOneStepMarket_terminalWealth_eq hP ω]
  exact mul_neg_of_neg_of_pos (by norm_num)
    (crspOneStepMarket.bondStepMultiplier_pos (-10) (ω ⟨0, crspOneStepMarket.steps_pos⟩))

/-- At `x₀ = (10, 10)`, terminal wealth of every admissible control in `crspOneStepMarket` is
integrable and has an atomless distribution (`NullSingletonClass`). -/
theorem crspOneStepMarket_integrable_and_nullSingletonClass_terminalWealth
    {P : FeedbackControl crspOneStepMarket.steps}
    (hP : P ∈ crspOneStepMarket.admissibleControls) :
    Integrable (crspOneStepMarket.terminalWealth P (10, 10))
        crspOneStepMarket.trajectoryMeasure ∧
      NullSingletonClass
        (crspOneStepMarket.trajectoryMeasure.map
          (crspOneStepMarket.terminalWealth P (10, 10))) := by
  have hw : portfolioWealth ((10 : ℝ), (10 : ℝ)) < crspOneStepMarket.qMin := by
    rw [portfolioWealth_apply]; norm_num
  have hσb : 0 < crspOneStepMarket.bond.volatility := by
    rw [crspOneStepMarket_bond, tbillBondAsset_volatility]; norm_num
  refine ⟨?_,
    crspOneStepMarket.nullSingletonClass_map_terminalWealth_of_steps_eq_one_insolvent
      rfl hσb hw hP⟩
  rw [show crspOneStepMarket.terminalWealth P (10, 10) =
      (fun ξ : StepShock ↦ -10 * crspOneStepMarket.bondStepMultiplier (-10) ξ) ∘
        fun ω : Fin crspOneStepMarket.steps → StepShock ↦
          ω ⟨0, crspOneStepMarket.steps_pos⟩ from
      funext (crspOneStepMarket_terminalWealth_eq hP)]
  exact (mp_eval_step_aux crspOneStepMarket
    ⟨0, crspOneStepMarket.steps_pos⟩).integrable_comp_of_integrable
    ((crspOneStepMarket.integrable_bondStepMultiplier (-10)).const_mul (-10))

/-- The Bengen constant-withdrawal rule `bengenControl crspOneStepMarket 40` is admissible in
`crspOneStepMarket`. -/
theorem crspOneStepMarket_bengen40_mem_admissibleControls :
    bengenControl crspOneStepMarket 40 ∈ crspOneStepMarket.admissibleControls :=
  bengenControl_mem_admissibleControls crspOneStepMarket 40

/-- At `x₀ = (10, 10)`, every admissible control in `crspOneStepMarket` yields the identical
`EW-LS` objective value, so `SolvesEwLs` holds if and only if `P` is admissible. -/
theorem crspOneStepMarket_solvesEwLs_iff
    (ε Wbar κHat : ℝ) (P : FeedbackControl crspOneStepMarket.steps) :
    crspOneStepMarket.SolvesEwLs (10, 10) ε Wbar κHat P ↔
      P ∈ crspOneStepMarket.admissibleControls := by
  rw [TwoFundMarket.solvesEwLs_iff]
  refine ⟨And.left, fun hP ↦ ⟨hP, fun Q hQ ↦ le_of_eq ?_⟩⟩
  rw [TwoFundMarket.ewLsObjective_apply, TwoFundMarket.ewLsObjective_apply]
  congr 1; ext ω
  rw [crspOneStepMarket_totalWithdrawals_eq hQ ω, crspOneStepMarket_totalWithdrawals_eq hP ω,
    crspOneStepMarket_terminalWealth_eq hQ ω, crspOneStepMarket_terminalWealth_eq hP ω]

/-- In particular, `bengenControl crspOneStepMarket 40` solves `EW-LS` at `x₀ = (10, 10)` for all
parameters `ε`, `Wbar`, and `κHat`. -/
theorem crspOneStepMarket_bengen40_solvesEwLs (ε Wbar κHat : ℝ) :
    crspOneStepMarket.SolvesEwLs (10, 10) ε Wbar κHat (bengenControl crspOneStepMarket 40) :=
  (crspOneStepMarket_solvesEwLs_iff ε Wbar κHat _).mpr
    crspOneStepMarket_bengen40_mem_admissibleControls

/-- At `x₀ = (10, 10)`, `AlphaStarWellDefined` holds globally in `crspOneStepMarket` for all
stabilization parameters `ε` and risk-aversion weights `κHat`. -/
theorem crspOneStepMarket_alphaStarWellDefined (ε κHat : ℝ) :
    crspOneStepMarket.AlphaStarWellDefined (10, 10) ε κHat := by
  rw [TwoFundMarket.alphaStarWellDefined_iff]
  refine fun Wbar ↦ ⟨⟨_, crspOneStepMarket_bengen40_solvesEwLs ε Wbar κHat⟩,
    fun P₁ P₂ hP₁ hP₂ ↦ ?_⟩
  have h₁ := (crspOneStepMarket_solvesEwLs_iff ε Wbar κHat P₁).mp hP₁
  have h₂ := (crspOneStepMarket_solvesEwLs_iff ε Wbar κHat P₂).mp hP₂
  rw [TwoFundMarket.probShortfall_apply, TwoFundMarket.probShortfall_apply]
  congr 1; ext ω
  change crspOneStepMarket.terminalWealth P₁ (10, 10) ω < Wbar ↔
    crspOneStepMarket.terminalWealth P₂ (10, 10) ω < Wbar
  rw [crspOneStepMarket_terminalWealth_eq h₁ ω, crspOneStepMarket_terminalWealth_eq h₂ ω]

private theorem crsp_stepMeasure_Ioo_pos_aux {u v : ℝ} (huv : u < v) (hv : v < 0) :
    0 < crspOneStepMarket.stepMeasure.real
      {ξ : StepShock | u < -10 * crspOneStepMarket.bondStepMultiplier (-10) ξ ∧
        -10 * crspOneStepMarket.bondStepMultiplier (-10) ξ < v} := by
  let m := crspOneStepMarket
  let C : ℝ := (m.bond.drift - (m.bond.jumpIntensity : ℝ) * m.bond.jumpMeanExcess +
      (if (-10 : ℝ) < 0 then m.borrowingSpread else 0) - m.bond.volatility ^ 2 / 2) * m.dt
  let a₁ : ℝ := m.bond.volatility * Real.sqrt m.dt * m.correlation
  let a₂ : ℝ := m.bond.volatility * Real.sqrt m.dt * Real.sqrt (1 - m.correlation ^ 2)
  have ha₁ : 0 < a₁ := by
    dsimp [a₁, m]; rw [crspOneStepMarket_bond, tbillBondAsset_volatility, crspOneStepMarket_dt,
      crspOneStepMarket_correlation, Real.sqrt_one]; norm_num
  have ha₂ : 0 < a₂ := by
    dsimp [a₂, m]; rw [crspOneStepMarket_bond, tbillBondAsset_volatility, crspOneStepMarket_dt,
      crspOneStepMarket_correlation, Real.sqrt_one]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hvpos : 0 < -v / 10 := by linarith
  have hupos : 0 < -u / 10 := by linarith
  have hlog : Real.log (-v / 10) < Real.log (-u / 10) := Real.log_lt_log hvpos (by linarith)
  let L₁ : ℝ := Real.log (-v / 10) - C
  let L₂ : ℝ := Real.log (-u / 10) - C
  let d : ℝ := (L₂ - L₁) / 3
  have hd : 0 < d := by dsimp [d, L₁, L₂]; linarith
  let I₁ : Set ℝ := Set.Ioo ((L₁ + d) / a₁) ((L₁ + 2 * d) / a₁)
  let I₂ : Set ℝ := Set.Ioo (-d / a₂) (d / a₂)
  let R : Set StepShock := (I₁ ×ˢ I₂) ×ˢ (Set.univ ×ˢ ({(0 : ℝ)} : Set ℝ))
  have hsub : R ⊆ {ξ : StepShock | u < -10 * m.bondStepMultiplier (-10) ξ ∧
      -10 * m.bondStepMultiplier (-10) ξ < v} := by
    rintro ⟨⟨g₁, g₂⟩, ⟨j₁, j₂⟩⟩ ⟨⟨hg₁, hg₂⟩, ⟨_, rfl : j₂ = 0⟩⟩
    have hg₁1 := (div_lt_iff₀ ha₁).mp hg₁.1; have hg₁2 := (lt_div_iff₀ ha₁).mp hg₁.2
    have hg₂1 := (div_lt_iff₀ ha₂).mp hg₂.1; have hg₂2 := (lt_div_iff₀ ha₂).mp hg₂.2
    have hmult : m.bondStepMultiplier (-10) ((g₁, g₂), (j₁, 0)) =
        Real.exp (C + a₁ * g₁ + a₂ * g₂) := by
      rw [TwoFundMarket.bondStepMultiplier_apply, TwoFundMarket.bondWienerInc_apply]
      congr 1; dsimp [C, a₁, a₂]; ring
    have hexp1 : -v / 10 < m.bondStepMultiplier (-10) ((g₁, g₂), (j₁, 0)) := by
      rw [hmult, ← Real.exp_log hvpos]; apply Real.exp_strictMono
      dsimp [d, L₁, L₂] at hg₁1 hg₂1; linarith
    have hexp2 : m.bondStepMultiplier (-10) ((g₁, g₂), (j₁, 0)) < -u / 10 := by
      rw [hmult, ← Real.exp_log hupos]; apply Real.exp_strictMono
      dsimp [d, L₁, L₂] at hg₁2 hg₂2; linarith
    exact ⟨by linarith, by linarith⟩
  have hRpos : 0 < m.stepMeasure.real R := by
    dsimp [R]
    rw [m.stepMeasure_def, measureReal_prod_prod, measureReal_prod_prod,
      measureReal_prod_prod]
    have hp1 : 0 < (gaussianReal 0 1).real I₁ := by
      refine TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
        (l := ((L₁ + d) / a₁ : ℝ)) (r := ((L₁ + 2 * d) / a₁ : ℝ))
        (EReal.coe_lt_coe_iff.mpr (div_lt_div_of_pos_right (by linarith) ha₁)) fun x hx ↦ ?_
      exact ⟨EReal.coe_lt_coe_iff.mp hx.1, EReal.coe_lt_coe_iff.mp hx.2⟩
    have hp2 : 0 < (gaussianReal 0 1).real I₂ := by
      refine TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
        (l := (-d / a₂ : ℝ)) (r := (d / a₂ : ℝ))
        (EReal.coe_lt_coe_iff.mpr (div_lt_div_of_pos_right (by linarith) ha₂)) fun x hx ↦ ?_
      exact ⟨EReal.coe_lt_coe_iff.mp hx.1, EReal.coe_lt_coe_iff.mp hx.2⟩
    have hp3 : 0 < (TauCeti.Probability.compoundPoissonMeasure
        (m.stock.jumpIntensity * m.dtNNReal) m.stock.logJumpLaw).real Set.univ := by
      rw [probReal_univ]; exact zero_lt_one
    have hp4 : 0 < (TauCeti.Probability.compoundPoissonMeasure
        (m.bond.jumpIntensity * m.dtNNReal) m.bond.logJumpLaw).real {(0 : ℝ)} :=
      (Real.exp_pos _).trans_le
        (TauCeti.Probability.exp_neg_le_compoundPoissonMeasure_real_singleton_zero _ _)
    exact mul_pos (mul_pos hp1 hp2) (mul_pos hp3 hp4)
  exact hRpos.trans_le (measureReal_mono hsub (measure_ne_top _ _))

/-- For `Wbar₁ < Wbar₂ < 0`, the shortfall probability at `x₀ = (10, 10)` in
`crspOneStepMarket` satisfies `0 < probShortfall Wbar₁ < probShortfall Wbar₂ < 1`. -/
theorem crspOneStepMarket_probShortfall_strictMono_neg
    {Wbar₁ Wbar₂ : ℝ} (h₁₂ : Wbar₁ < Wbar₂) (h₂ : Wbar₂ < 0)
    {P : FeedbackControl crspOneStepMarket.steps}
    (hP : P ∈ crspOneStepMarket.admissibleControls) :
    0 < crspOneStepMarket.probShortfall (10, 10) Wbar₁ P ∧
      crspOneStepMarket.probShortfall (10, 10) Wbar₁ P <
        crspOneStepMarket.probShortfall (10, 10) Wbar₂ P ∧
      crspOneStepMarket.probShortfall (10, 10) Wbar₂ P < 1 := by
  let Y : StepShock → ℝ := fun ξ ↦ -10 * crspOneStepMarket.bondStepMultiplier (-10) ξ
  have hY : Measurable Y :=
    (measurable_bondStepMultiplier_aux crspOneStepMarket (-10)).const_mul _
  have hps : ∀ w : ℝ, crspOneStepMarket.probShortfall (10, 10) w P =
      crspOneStepMarket.stepMeasure.real {ξ : StepShock | Y ξ < w} := by
    intro w
    rw [TwoFundMarket.probShortfall_apply]
    have hmp := mp_eval_step_aux crspOneStepMarket ⟨0, crspOneStepMarket.steps_pos⟩
    have hpre : {ω | crspOneStepMarket.terminalWealth P (10, 10) ω < w} =
        (fun ω : Fin crspOneStepMarket.steps → StepShock ↦
            ω ⟨0, crspOneStepMarket.steps_pos⟩) ⁻¹' {ξ | Y ξ < w} := by
      ext ω
      change crspOneStepMarket.terminalWealth P (10, 10) ω < w ↔
        Y (ω ⟨0, crspOneStepMarket.steps_pos⟩) < w
      rw [crspOneStepMarket_terminalWealth_eq hP ω]
    have hmY : MeasurableSet (Y ⁻¹' Set.Iio w) := (measurableSet_Iio (a := w)).preimage hY
    rw [hpre, Measure.real_def, Measure.real_def, ← hmp.map_eq,
      Measure.map_apply
        (measurable_pi_apply (⟨0, crspOneStepMarket.steps_pos⟩ : Fin crspOneStepMarket.steps))
        hmY]
  have hlt : ∀ {a b : ℝ}, a < b → b < 0 →
      crspOneStepMarket.stepMeasure.real {ξ | Y ξ < a} <
        crspOneStepMarket.stepMeasure.real {ξ | Y ξ < b} := by
    intro a b hab hb
    have hsub : {ξ | Y ξ < a} ⊆ {ξ | Y ξ < b} := fun _ hξ ↦ lt_trans hξ hab
    have hIoo : {ξ | a < Y ξ ∧ Y ξ < b} ⊆ {ξ | Y ξ < b} \ {ξ | Y ξ < a} :=
      fun _ ⟨h1, h2⟩ ↦ ⟨h2, not_lt.mpr h1.le⟩
    have hdiff := measureReal_sdiff (μ := crspOneStepMarket.stepMeasure)
      hsub ((measurableSet_Iio (a := a)).preimage hY)
    have hpos := (crsp_stepMeasure_Ioo_pos_aux hab hb).trans_le
      (measureReal_mono hIoo (measure_ne_top _ _))
    linarith
  rw [hps Wbar₁, hps Wbar₂]
  refine ⟨?_, hlt h₁₂ h₂, (hlt (by linarith : Wbar₂ < Wbar₂ / 2) (by linarith)).trans_le
    measureReal_le_one⟩
  have hpos := crsp_stepMeasure_Ioo_pos_aux (sub_lt_self Wbar₁ zero_lt_one) (h₁₂.trans h₂)
  exact hpos.trans_le (measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _))

/-- For `0 ≤ Wbar`, the shortfall probability at `x₀ = (10, 10)` in `crspOneStepMarket` equals
`1` since terminal wealth is strictly negative on every path. -/
theorem crspOneStepMarket_probShortfall_eq_one_of_nonneg
    {Wbar : ℝ} (hW : 0 ≤ Wbar) {P : FeedbackControl crspOneStepMarket.steps}
    (hP : P ∈ crspOneStepMarket.admissibleControls) :
    crspOneStepMarket.probShortfall (10, 10) Wbar P = 1 := by
  have huniv : {ω | crspOneStepMarket.terminalWealth P (10, 10) ω < Wbar} = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ (crspOneStepMarket_terminalWealth_neg hP ω).trans_le hW
  rw [TwoFundMarket.probShortfall_apply, huniv, probReal_univ]

/-- At `x₀ = (10, 10)`, the restricted `EW-LS` domain of `crspOneStepMarket` is precisely
`{(\mathbb{W}, \hat{κ}) \mid \mathbb{W} < 0 ∧ \hat{κ} > 0}`. -/
theorem crspOneStepMarket_mem_restrictedLsDomain_iff (ε Wbar κHat : ℝ) :
    (Wbar, κHat) ∈ crspOneStepMarket.restrictedLsDomain (10, 10) ε ↔
      Wbar < 0 ∧ 0 < κHat := by
  rw [TwoFundMarket.mem_restrictedLsDomain_iff,
    crspOneStepMarket.optimalShortfallProb_eq_of_alphaStarWellDefined
      (crspOneStepMarket_alphaStarWellDefined ε κHat)
      (crspOneStepMarket_bengen40_solvesEwLs ε Wbar κHat)]
  have hB := crspOneStepMarket_bengen40_mem_admissibleControls
  refine ⟨fun ⟨_, hlt1, hκ⟩ ↦ ⟨?_, hκ⟩, fun ⟨hW, hκ⟩ ↦ ?_⟩
  · by_contra hnot
    linarith [crspOneStepMarket_probShortfall_eq_one_of_nonneg (not_lt.mp hnot) hB]
  · obtain ⟨h0, hlt, h1⟩ := crspOneStepMarket_probShortfall_strictMono_neg
      (by linarith : Wbar < Wbar / 2) (by linarith) hB
    exact ⟨h0, hlt.trans h1, hκ⟩

/-- Concrete base-case witness
`(-15, 30) ∈ crspOneStepMarket.restrictedLsDomain (10, 10) (-1e-4)` with stabilization
parameter `ε = -10⁻⁴`. -/
theorem crspOneStepMarket_neg15_30_mem_restrictedLsDomain :
    ((-15 : ℝ), (30 : ℝ)) ∈ crspOneStepMarket.restrictedLsDomain (10, 10) (-1e-4) := by
  rw [crspOneStepMarket_mem_restrictedLsDomain_iff]; norm_num

/-- At `x₀ = (10, 10)`, `AssumptionAlphaInvertibleAt` holds at every point
`p ∈ crspOneStepMarket.restrictedLsDomain (10, 10) ε`. -/
theorem crspOneStepMarket_assumptionAlphaInvertibleAt
    (ε : ℝ) {p : ℝ × ℝ} (hp : p ∈ crspOneStepMarket.restrictedLsDomain (10, 10) ε) :
    crspOneStepMarket.AssumptionAlphaInvertibleAt (10, 10) ε p.1 p.2 := by
  obtain ⟨hpW, _⟩ := (crspOneStepMarket_mem_restrictedLsDomain_iff ε p.1 p.2).mp hp
  have hwd := crspOneStepMarket_alphaStarWellDefined ε p.2
  rw [TwoFundMarket.assumptionAlphaInvertibleAt_iff]
  refine ⟨hwd, fun Wbar' hne hp' ↦ ?_⟩
  obtain ⟨hW', _⟩ := (crspOneStepMarket_mem_restrictedLsDomain_iff ε Wbar' p.2).mp hp'
  rw [crspOneStepMarket.optimalShortfallProb_eq_of_alphaStarWellDefined hwd
      (crspOneStepMarket_bengen40_solvesEwLs ε Wbar' p.2),
    crspOneStepMarket.optimalShortfallProb_eq_of_alphaStarWellDefined hwd
      (crspOneStepMarket_bengen40_solvesEwLs ε p.1 p.2)]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (crspOneStepMarket_probShortfall_strictMono_neg hlt hpW
      crspOneStepMarket_bengen40_mem_admissibleControls).2.1.ne
  · exact (crspOneStepMarket_probShortfall_strictMono_neg hgt hW'
      crspOneStepMarket_bengen40_mem_admissibleControls).2.1.ne'

end Papers.arxiv_2502_16364
