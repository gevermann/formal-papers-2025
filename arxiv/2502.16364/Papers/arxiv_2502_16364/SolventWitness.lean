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
# Solvent One-Step Control-Selection Witness

This module constructs an explicit single-period solvent market witness
(`solventSelectionMarket`) with unit log-normal returns (`unitLogNormalAsset`) for the scalarized
`EW-LS` decumulation problem of Peter A. Forsyth and Yuying Li, *Risk Measures for DC Pension Plan
Decumulation* (`arXiv:2502.16364v1`), under standard Lean axioms. At initial holdings
`x₀ = (50, 50)` (`W_0^- = 100 > 60 = qMax`) and stabilization weight `ε = 1`, we prove:

1. **Log-normal one-step trajectory reduction and atomlessness**: every admissible feedback
   control withdraws `P.withdraw 0 (50, 50) ∈ [30, 60]`, evolves almost surely to
   `(100 - P.withdraw 0 (50, 50)) * exp(G₁)` independently of stock fraction, and induces an
   atomless (`NullSingletonClass`) terminal wealth distribution.
2. **Characterization of optimal `EW-LS` controls and Bengen suboptimality**: for `0 ≤ κHat`, an
   admissible control solves `EW-LS` if and only if it chooses minimal initial withdrawal
   `q_0 = 30`; consequently, the Bengen benchmark `bengenControl solventSelectionMarket 40` is
   admissible yet strictly suboptimal.
3. **Global well-definedness, domain identification, and invertibility**: `AlphaStarWellDefined`
   holds for all `0 ≤ κHat`, `restrictedLsDomain (50, 50) 1` equals
   `{(\mathbb{W}, \hat{κ}) \mid \mathbb{W} > 0 ∧ \hat{κ} > 0}` (witnessed by `(70, 1)`), and
   `AssumptionAlphaInvertibleAt` holds throughout `restrictedLsDomain (50, 50) 1`.

## Main declarations

* `Papers.arxiv_2502_16364.unitLogNormalAsset`
* `Papers.arxiv_2502_16364.solventSelectionMarket`,
  `Papers.arxiv_2502_16364.solventSelectionMarket_dt`
* `Papers.arxiv_2502_16364.solventSelectionMarket_withdraw_mem_Icc`,
  `Papers.arxiv_2502_16364.solventSelectionMarket_totalWithdrawals_eq`,
  `Papers.arxiv_2502_16364.solventSelectionMarket_terminalWealth_of_jump_zero`,
  `Papers.arxiv_2502_16364.solventSelectionMarket_terminalWealth_ae_eq`,
  `Papers.arxiv_2502_16364.solventSelectionMarket_nullSingletonClass_map_terminalWealth`,
  `Papers.arxiv_2502_16364.solventSelectionMarket_integral_exp_stepMeasure`
* `Papers.arxiv_2502_16364.solventSelectionMarket_solvesEwLs_iff`,
  `Papers.arxiv_2502_16364.solventSelectionMarket_bengen40_not_solvesEwLs`,
  `Papers.arxiv_2502_16364.solventSelectionMarket_alphaStarWellDefined`,
  `Papers.arxiv_2502_16364.solventSelectionMarket_mem_restrictedLsDomain_iff`,
  `Papers.arxiv_2502_16364.solventSelectionMarket_70_1_mem_restrictedLsDomain`,
  `Papers.arxiv_2502_16364.solventSelectionMarket_assumptionAlphaInvertibleAt`

## Source correspondence

* `paper.tex` (`arXiv:2502.16364v1`):
  the scalarized `EW-LS` problem, restricted Pareto domain `D_LS`, and shortfall-probability
  invertibility assumption, together
  with single-period Kou jump-diffusion asset dynamics and Bengen fixed-withdrawal benchmark
  comparisons.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_16364

/-! ### Solvent control-selection witness (`solventSelectionMarket`) -/

/-- Pure diffusion Kou asset with `μ = 1 / 2`, `σ = 1`, and zero jump intensity `λ_ξ = 0`,
yielding gross one-year log-normal multiplier `exp(G)`. -/
@[expose]
noncomputable def unitLogNormalAsset : KouAsset where
  drift := 1 / 2
  volatility := 1
  jumpIntensity := 0
  upProb := 1 / 2
  upRate := 2
  downRate := 1
  volatility_nonneg := by norm_num
  upProb_nonneg := by norm_num
  upProb_le_one := by norm_num
  one_lt_upRate := by norm_num
  downRate_pos := by norm_num

@[simp] theorem unitLogNormalAsset_drift : unitLogNormalAsset.drift = 1 / 2 := rfl
@[simp] theorem unitLogNormalAsset_volatility : unitLogNormalAsset.volatility = 1 := rfl
@[simp] theorem unitLogNormalAsset_jumpIntensity : unitLogNormalAsset.jumpIntensity = 0 := rfl

/-- One-step solvent market witness with unit log-normal returns (`correlation = 1`,
`horizon = 1`, `steps = 1`, `qMin = 30`, `qMax = 60`). -/
@[expose]
noncomputable def solventSelectionMarket : TwoFundMarket where
  stock := unitLogNormalAsset
  bond := unitLogNormalAsset
  borrowingSpread := 0.03
  correlation := 1
  horizon := 1
  steps := 1
  qMin := 30
  qMax := 60
  neg_one_le_correlation := by norm_num
  correlation_le_one := by norm_num
  horizon_pos := by norm_num
  steps_pos := by norm_num
  qMin_le_qMax := by norm_num

@[simp] theorem solventSelectionMarket_stock :
    solventSelectionMarket.stock = unitLogNormalAsset := rfl
@[simp] theorem solventSelectionMarket_bond :
    solventSelectionMarket.bond = unitLogNormalAsset := rfl
@[simp] theorem solventSelectionMarket_correlation :
    solventSelectionMarket.correlation = 1 := rfl
@[simp] theorem solventSelectionMarket_horizon : solventSelectionMarket.horizon = 1 := rfl
@[simp] theorem solventSelectionMarket_steps : solventSelectionMarket.steps = 1 := rfl
@[simp] theorem solventSelectionMarket_qMin : solventSelectionMarket.qMin = 30 := rfl
@[simp] theorem solventSelectionMarket_qMax : solventSelectionMarket.qMax = 60 := rfl

/-- Step length `Δt = 1` of `solventSelectionMarket`. -/
theorem solventSelectionMarket_dt : solventSelectionMarket.dt = 1 := by
  rw [TwoFundMarket.dt_apply, timeStep_apply]; norm_num

private theorem mp_eval_step_aux (m : TwoFundMarket) (i : Fin m.steps) :
    MeasurePreserving (fun ω : Fin m.steps → StepShock ↦ ω i)
      m.trajectoryMeasure m.stepMeasure := by
  rw [m.trajectoryMeasure_def]
  exact measurePreserving_eval (fun _ : Fin m.steps ↦ m.stepMeasure) i

/-- At `x₀ = (50, 50)` (`W_0^- = 100 > 60 = qMax`), every admissible control in
`solventSelectionMarket` chooses initial withdrawal `P.withdraw 0 (50, 50) ∈ [30, 60]`. -/
theorem solventSelectionMarket_withdraw_mem_Icc
    {P : FeedbackControl solventSelectionMarket.steps}
    (hP : P ∈ solventSelectionMarket.admissibleControls) :
    P.withdraw 0 (50, 50) ∈ Set.Icc 30 60 := by
  have hmem := ((solventSelectionMarket.mem_admissibleControls_iff P).mp hP).2 0 (50, 50)
  rw [TwoFundMarket.mem_admissibleValueSet_iff, TwoFundMarket.mem_admissibleWithdrawalSet_iff,
    portfolioWealth_apply] at hmem
  have h1 := hmem.1
  have hle : (60 : ℝ) ≤ 50 + 50 := by norm_num
  simp only [solventSelectionMarket_steps, solventSelectionMarket_qMin,
    solventSelectionMarket_qMax, Fin.val_zero, ↓reduceIte, hle] at h1
  exact h1

/-- At `x₀ = (50, 50)`, total withdrawals of any admissible control in `solventSelectionMarket`
equal its initial withdrawal `P.withdraw 0 (50, 50)`. -/
theorem solventSelectionMarket_totalWithdrawals_eq
    {P : FeedbackControl solventSelectionMarket.steps}
    (hP : P ∈ solventSelectionMarket.admissibleControls)
    (ω : Fin solventSelectionMarket.steps → StepShock) :
    solventSelectionMarket.totalWithdrawals P (50, 50) ω = P.withdraw 0 (50, 50) :=
  solventSelectionMarket.totalWithdrawals_of_steps_eq_one rfl hP (50, 50) ω

/-- On any path with zero jump increments `(ω ⟨0, solventSelectionMarket.steps_pos⟩).2 = (0, 0)`,
terminal wealth at `x₀ = (50, 50)` in `solventSelectionMarket` equals
`(100 - P.withdraw 0 (50, 50)) * Real.exp ((ω ⟨0, solventSelectionMarket.steps_pos⟩).1.1)`,
independently of stock allocation `P.stockFrac 0 (50, 50) ∈ [0, 1]`. -/
theorem solventSelectionMarket_terminalWealth_of_jump_zero
    {P : FeedbackControl solventSelectionMarket.steps}
    (hP : P ∈ solventSelectionMarket.admissibleControls)
    {ω : Fin solventSelectionMarket.steps → StepShock}
    (hj : (ω ⟨0, solventSelectionMarket.steps_pos⟩).2 = (0, 0)) :
    solventSelectionMarket.terminalWealth P (50, 50) ω =
      (100 - P.withdraw 0 (50, 50)) *
        Real.exp ((ω ⟨0, solventSelectionMarket.steps_pos⟩).1.1) := by
  have hq := solventSelectionMarket_withdraw_mem_Icc hP
  have hwPlus : 0 < (50 : ℝ) + 50 - P.withdraw 0 (50, 50) := by linarith [hq.2]
  have hpMem := ((solventSelectionMarket.mem_admissibleControls_iff P).mp hP).2 0 (50, 50)
  rw [TwoFundMarket.mem_admissibleValueSet_iff, TwoFundMarket.mem_admissibleAllocationSet_iff,
    postWithdrawalWealth_apply, portfolioWealth_apply] at hpMem
  have h2 := hpMem.2
  have h0ne : (0 : Fin (solventSelectionMarket.steps + 1)).val ≠ solventSelectionMarket.steps :=
    by decide
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0ne),
    ite_eq_left_iff.mpr (fun h ↦ absurd hwPlus h)] at h2
  have hbNonneg :
      ¬ (1 - P.stockFrac 0 (50, 50)) * ((50 : ℝ) + 50 - P.withdraw 0 (50, 50)) < 0 :=
    not_lt.mpr (mul_nonneg (sub_nonneg.mpr h2.2) hwPlus.le)
  have hj1 : (ω ⟨0, solventSelectionMarket.steps_pos⟩).2.1 = 0 := by rw [hj]
  have hj2 : (ω ⟨0, solventSelectionMarket.steps_pos⟩).2.2 = 0 := by rw [hj]
  rw [solventSelectionMarket.terminalWealth_of_steps_eq_one rfl hP (50, 50) ω,
    rebalanceHoldings_apply, postWithdrawalWealth_apply, portfolioWealth_apply,
    TwoFundMarket.evolveHoldings_apply, portfolioWealth_apply,
    TwoFundMarket.stockStepMultiplier_apply, TwoFundMarket.bondStepMultiplier_apply,
    TwoFundMarket.stockWienerInc_apply, TwoFundMarket.bondWienerInc_apply,
    solventSelectionMarket_stock, solventSelectionMarket_bond, solventSelectionMarket_dt,
    solventSelectionMarket_correlation, unitLogNormalAsset_drift, unitLogNormalAsset_volatility,
    unitLogNormalAsset_jumpIntensity, hj1, hj2]
  simp only [hbNonneg, ↓reduceIte, NNReal.coe_zero, zero_mul, sub_zero, Real.sqrt_one, one_mul,
    one_pow, add_zero]
  rw [show ((1 : ℝ) / 2 - 1 / 2) * 1 + (ω ⟨0, solventSelectionMarket.steps_pos⟩).1.1 =
        (ω ⟨0, solventSelectionMarket.steps_pos⟩).1.1 by ring,
    show ((1 : ℝ) / 2 - 1 / 2) * 1 +
          ((ω ⟨0, solventSelectionMarket.steps_pos⟩).1.1 +
            Real.sqrt (1 - 1) * (ω ⟨0, solventSelectionMarket.steps_pos⟩).1.2) =
        (ω ⟨0, solventSelectionMarket.steps_pos⟩).1.1 by
      rw [show (1 : ℝ) - 1 = 0 by norm_num, Real.sqrt_zero]; ring]
  ring

private theorem solvent_ae_jump_zero_aux :
    ∀ᵐ ω ∂solventSelectionMarket.trajectoryMeasure,
      (ω ⟨0, solventSelectionMarket.steps_pos⟩).2 = (0, 0) := by
  have hmp := mp_eval_step_aux solventSelectionMarket ⟨0, solventSelectionMarket.steps_pos⟩
  have hstep : solventSelectionMarket.stepMeasure {ξ : StepShock | ξ.2 ≠ (0, 0)} = 0 := by
    rw [show {ξ : StepShock | ξ.2 ≠ (0, 0)} = Set.univ ×ˢ ({((0 : ℝ), (0 : ℝ))}ᶜ) by
        ext ⟨_, _⟩; simp,
      solventSelectionMarket.stepMeasure_def, Measure.prod_prod,
      solventSelectionMarket_stock, solventSelectionMarket_bond,
      unitLogNormalAsset_jumpIntensity, zero_mul,
      TauCeti.Probability.compoundPoissonMeasure_zero,
      Measure.dirac_prod_dirac, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    simp
  rw [ae_iff]
  have hmeas : MeasurableSet {ξ : StepShock | ξ.2 ≠ (0, 0)} :=
    (measurableSet_singleton (0, 0)).compl.preimage measurable_snd
  have hmap := Measure.map_apply (μ := solventSelectionMarket.trajectoryMeasure)
    hmp.measurable hmeas
  rw [hmp.map_eq, hstep] at hmap
  exact hmap.symm

/-- Because `solventSelectionMarket` has zero jump intensity (`compoundPoissonMeasure 0 _ =
Measure.dirac 0`), terminal wealth at `x₀ = (50, 50)` equals
`(100 - P.withdraw 0 (50, 50)) * Real.exp ((ω ⟨0, solventSelectionMarket.steps_pos⟩).1.1)`
almost surely under `trajectoryMeasure`. -/
theorem solventSelectionMarket_terminalWealth_ae_eq
    {P : FeedbackControl solventSelectionMarket.steps}
    (hP : P ∈ solventSelectionMarket.admissibleControls) :
    solventSelectionMarket.terminalWealth P (50, 50) =ᵐ[solventSelectionMarket.trajectoryMeasure]
      fun ω ↦ (100 - P.withdraw 0 (50, 50)) *
        Real.exp ((ω ⟨0, solventSelectionMarket.steps_pos⟩).1.1) := by
  filter_upwards [solvent_ae_jump_zero_aux] with ω hj
  exact solventSelectionMarket_terminalWealth_of_jump_zero hP hj

/-- At `x₀ = (50, 50)`, the terminal wealth distribution of every admissible control in
`solventSelectionMarket` has no atoms (`NullSingletonClass`). -/
theorem solventSelectionMarket_nullSingletonClass_map_terminalWealth
    {P : FeedbackControl solventSelectionMarket.steps}
    (hP : P ∈ solventSelectionMarket.admissibleControls) :
    NullSingletonClass
      (solventSelectionMarket.trajectoryMeasure.map
        (solventSelectionMarket.terminalWealth P (50, 50))) := by
  have hσ : 0 < unitLogNormalAsset.volatility := by norm_num
  have hw : solventSelectionMarket.qMax < portfolioWealth ((50 : ℝ), (50 : ℝ)) := by
    rw [portfolioWealth_apply]; norm_num
  exact solventSelectionMarket.nullSingletonClass_map_terminalWealth_of_steps_eq_one_corr_one
    rfl hσ hσ rfl hw hP

private theorem mp_firstGaussian_step_aux (m : TwoFundMarket) :
    MeasurePreserving (fun ξ : StepShock ↦ ξ.1.1) m.stepMeasure (gaussianReal 0 1) := by
  rw [m.stepMeasure_def]
  exact measurePreserving_fst.comp measurePreserving_fst

/-- Expected gross unit log-normal return `∫ ξ, exp(G₁) ∂stepMeasure = exp(1 / 2)` in
`solventSelectionMarket`. -/
theorem solventSelectionMarket_integral_exp_stepMeasure :
    ∫ ξ, Real.exp ξ.1.1 ∂solventSelectionMarket.stepMeasure = Real.exp (1 / 2) := by
  have hmp := mp_firstGaussian_step_aux solventSelectionMarket
  have hint := integral_map hmp.aemeasurable Real.continuous_exp.measurable.aestronglyMeasurable
  rw [hmp.map_eq] at hint
  rw [← hint]
  have hmgf := congr_fun (mgf_id_gaussianReal (μ := 0) (v := 1)) 1
  rw [mgf] at hmgf
  simpa using hmgf

private theorem solvent_ewLsObj_eq_gaussian_aux
    (Wbar κHat : ℝ) {P : FeedbackControl solventSelectionMarket.steps}
    (hP : P ∈ solventSelectionMarket.admissibleControls) :
    solventSelectionMarket.ewLsObjective (50, 50) 1 Wbar κHat P =
      ∫ g, (P.withdraw 0 (50, 50) +
          κHat * min ((100 - P.withdraw 0 (50, 50)) * Real.exp g - Wbar) 0 +
          (100 - P.withdraw 0 (50, 50)) * Real.exp g) ∂gaussianReal 0 1 := by
  let q := P.withdraw 0 (50, 50)
  let φ : ℝ → ℝ := fun g ↦
    q + κHat * min ((100 - q) * Real.exp g - Wbar) 0 + (100 - q) * Real.exp g
  have hφ : Measurable φ := by dsimp [φ]; fun_prop
  rw [TwoFundMarket.ewLsObjective_apply]
  have hae : (fun ω ↦ solventSelectionMarket.totalWithdrawals P (50, 50) ω +
      κHat * payoffLS Wbar (solventSelectionMarket.terminalWealth P (50, 50) ω) +
      1 * solventSelectionMarket.terminalWealth P (50, 50) ω) =ᵐ[
        solventSelectionMarket.trajectoryMeasure]
      fun ω ↦ φ ((ω ⟨0, solventSelectionMarket.steps_pos⟩).1.1) := by
    filter_upwards [solventSelectionMarket_terminalWealth_ae_eq hP] with ω hω
    rw [solventSelectionMarket_totalWithdrawals_eq hP ω, hω, payoffLS_apply, one_mul]
  rw [integral_congr_ae hae]
  have hmp := (mp_firstGaussian_step_aux solventSelectionMarket).comp
    (mp_eval_step_aux solventSelectionMarket ⟨0, solventSelectionMarket.steps_pos⟩)
  exact (hmp.map_eq ▸ integral_map hmp.aemeasurable hφ.aestronglyMeasurable).symm

private theorem integrable_solvent_integrand_aux (q Wbar κHat : ℝ) :
    Integrable (fun g : ℝ ↦ q + κHat * min ((100 - q) * Real.exp g - Wbar) 0 +
      (100 - q) * Real.exp g) (gaussianReal 0 1) := by
  have hexp : Integrable Real.exp (gaussianReal 0 1) := by
    simpa only [one_mul] using (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1)
  have hterm := hexp.const_mul (100 - q)
  exact ((integrable_const q).add
    (((hterm.sub (integrable_const Wbar)).inf (integrable_const 0)).const_mul κHat)).add hterm

private theorem solvent_bengen30_aux :
    bengenControl solventSelectionMarket 30 ∈ solventSelectionMarket.admissibleControls ∧
      (bengenControl solventSelectionMarket 30).withdraw 0 (50, 50) = 30 := by
  refine ⟨bengenControl_mem_admissibleControls solventSelectionMarket 30, ?_⟩
  rw [bengenControl_withdraw, portfolioWealth_apply]; norm_num

/-- At `x₀ = (50, 50)` with stabilization `ε = 1` and `0 ≤ κHat`, an admissible control in
`solventSelectionMarket` solves `EW-LS` if and only if it withdraws the minimum `q_0 = 30`. -/
theorem solventSelectionMarket_solvesEwLs_iff
    (Wbar : ℝ) {κHat : ℝ} (hκ : 0 ≤ κHat)
    (P : FeedbackControl solventSelectionMarket.steps) :
    solventSelectionMarket.SolvesEwLs (50, 50) 1 Wbar κHat P ↔
      P ∈ solventSelectionMarket.admissibleControls ∧ P.withdraw 0 (50, 50) = 30 := by
  rw [TwoFundMarket.solvesEwLs_iff]
  have hexp_int : Integrable Real.exp (gaussianReal 0 1) := by
    simpa only [one_mul] using (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1)
  have hexp_val : ∫ g, Real.exp g ∂gaussianReal 0 1 = Real.exp (1 / 2) := by
    have hmgf := congr_fun (mgf_id_gaussianReal (μ := 0) (v := 1)) 1
    rw [mgf] at hmgf; simpa using hmgf
  have hgap : ∀ {Q : FeedbackControl solventSelectionMarket.steps},
      Q ∈ solventSelectionMarket.admissibleControls →
      (Q.withdraw 0 (50, 50) - 30) * (Real.exp (1 / 2) - 1) ≤
        solventSelectionMarket.ewLsObjective (50, 50) 1 Wbar κHat
            (bengenControl solventSelectionMarket 30) -
          solventSelectionMarket.ewLsObjective (50, 50) 1 Wbar κHat Q := by
    intro Q hQ
    obtain ⟨hB30, hq30⟩ := solvent_bengen30_aux
    have hqQ := (solventSelectionMarket_withdraw_mem_Icc hQ).1
    rw [solvent_ewLsObj_eq_gaussian_aux Wbar κHat hB30,
      solvent_ewLsObj_eq_gaussian_aux Wbar κHat hQ, hq30,
      ← integral_sub (integrable_solvent_integrand_aux 30 Wbar κHat)
        (integrable_solvent_integrand_aux (Q.withdraw 0 (50, 50)) Wbar κHat)]
    have hlow_int : Integrable
        (fun g : ℝ ↦ (Q.withdraw 0 (50, 50) - 30) * (Real.exp g - 1)) (gaussianReal 0 1) :=
      (hexp_int.sub (integrable_const 1)).const_mul _
    have hint_le := integral_mono hlow_int
      ((integrable_solvent_integrand_aux 30 Wbar κHat).sub
        (integrable_solvent_integrand_aux (Q.withdraw 0 (50, 50)) Wbar κHat)) fun g ↦ by
      dsimp only [Pi.sub_apply]
      have hexp_pos := Real.exp_pos g
      have hmin_le : min ((100 - Q.withdraw 0 (50, 50)) * Real.exp g - Wbar) 0 ≤
          min ((100 - 30) * Real.exp g - Wbar) 0 := min_le_min_right 0 (by nlinarith)
      have := mul_nonneg hκ (sub_nonneg.mpr hmin_le)
      linarith
    dsimp only [Pi.sub_apply] at hint_le
    have hlow_val : ∫ g, (Q.withdraw 0 (50, 50) - 30) * (Real.exp g - 1) ∂gaussianReal 0 1 =
        (Q.withdraw 0 (50, 50) - 30) * (Real.exp (1 / 2) - 1) := by
      rw [integral_const_mul, integral_sub hexp_int (integrable_const 1), hexp_val,
        integral_const, probReal_univ, smul_eq_mul, mul_one]
    exact hlow_val.symm.trans_le hint_le
  constructor
  · rintro ⟨hP, hmax⟩
    refine ⟨hP, ?_⟩
    have hle0 :
        solventSelectionMarket.ewLsObjective (50, 50) 1 Wbar κHat
            (bengenControl solventSelectionMarket 30) ≤
          solventSelectionMarket.ewLsObjective (50, 50) 1 Wbar κHat P :=
      hmax solvent_bengen30_aux.1
    have hqP := (solventSelectionMarket_withdraw_mem_Icc hP).1
    have hexp_gt : 0 < Real.exp ((1 : ℝ) / 2) - 1 := by
      have h0 := Real.exp_strictMono (by norm_num : (0 : ℝ) < 1 / 2)
      rw [Real.exp_zero] at h0
      exact sub_pos.mpr h0
    have hprod_le := (hgap hP).trans (sub_nonpos.mpr hle0)
    nlinarith
  · rintro ⟨hP, hqP⟩
    refine ⟨hP, fun Q hQ ↦ ?_⟩
    obtain ⟨hB30, hq30⟩ := solvent_bengen30_aux
    have hEqP : solventSelectionMarket.ewLsObjective (50, 50) 1 Wbar κHat P =
        solventSelectionMarket.ewLsObjective (50, 50) 1 Wbar κHat
          (bengenControl solventSelectionMarket 30) := by
      rw [solvent_ewLsObj_eq_gaussian_aux Wbar κHat hP,
        solvent_ewLsObj_eq_gaussian_aux Wbar κHat hB30, hqP, hq30]
    have hnonneg : 0 ≤ (Q.withdraw 0 (50, 50) - 30) * (Real.exp (1 / 2) - 1) :=
      mul_nonneg (sub_nonneg.mpr (solventSelectionMarket_withdraw_mem_Icc hQ).1)
        (sub_nonneg.mpr (Real.one_le_exp (by norm_num)))
    change solventSelectionMarket.ewLsObjective (50, 50) 1 Wbar κHat Q ≤
      solventSelectionMarket.ewLsObjective (50, 50) 1 Wbar κHat P
    linarith [hgap hQ]

/-- The 4% Bengen benchmark rule `bengenControl solventSelectionMarket 40` is admissible in
`solventSelectionMarket` yet strictly suboptimal for `EW-LS` at `x₀ = (50, 50)` for all `Wbar`
and `0 ≤ κHat`. -/
theorem solventSelectionMarket_bengen40_not_solvesEwLs
    (Wbar : ℝ) {κHat : ℝ} (hκ : 0 ≤ κHat) :
    bengenControl solventSelectionMarket 40 ∈ solventSelectionMarket.admissibleControls ∧
      ¬ solventSelectionMarket.SolvesEwLs (50, 50) 1 Wbar κHat
          (bengenControl solventSelectionMarket 40) := by
  refine ⟨bengenControl_mem_admissibleControls solventSelectionMarket 40, fun hsol ↦ ?_⟩
  have hq := ((solventSelectionMarket_solvesEwLs_iff Wbar hκ _).mp hsol).2
  rw [bengenControl_withdraw, portfolioWealth_apply] at hq
  norm_num at hq

/-- At `x₀ = (50, 50)` with `ε = 1` and `0 ≤ κHat`, `AlphaStarWellDefined` holds in
`solventSelectionMarket`. -/
theorem solventSelectionMarket_alphaStarWellDefined
    {κHat : ℝ} (hκ : 0 ≤ κHat) :
    solventSelectionMarket.AlphaStarWellDefined (50, 50) 1 κHat := by
  rw [TwoFundMarket.alphaStarWellDefined_iff]
  intro Wbar
  obtain ⟨hB30, hq30⟩ := solvent_bengen30_aux
  refine ⟨⟨_, (solventSelectionMarket_solvesEwLs_iff Wbar hκ _).mpr ⟨hB30, hq30⟩⟩,
    fun P₁ P₂ hP₁ hP₂ ↦ ?_⟩
  obtain ⟨h1, hq1⟩ := (solventSelectionMarket_solvesEwLs_iff Wbar hκ P₁).mp hP₁
  obtain ⟨h2, hq2⟩ := (solventSelectionMarket_solvesEwLs_iff Wbar hκ P₂).mp hP₂
  rw [TwoFundMarket.probShortfall_apply, TwoFundMarket.probShortfall_apply,
    Measure.real_def, Measure.real_def]
  congr 1; refine measure_congr ?_
  filter_upwards [solventSelectionMarket_terminalWealth_ae_eq h1,
    solventSelectionMarket_terminalWealth_ae_eq h2] with ω hω1 hω2
  rw [hω1, hω2, hq1, hq2]

private theorem solvent_optimalShortfallProb_eq_aux
    (Wbar : ℝ) {κHat : ℝ} (hκ : 0 ≤ κHat) :
    solventSelectionMarket.optimalShortfallProb (50, 50) 1 κHat Wbar =
      if 0 < Wbar then cdf (gaussianReal 0 1) (Real.log (Wbar / 70)) else 0 := by
  obtain ⟨hB30, hq30⟩ := solvent_bengen30_aux
  have hsol := (solventSelectionMarket_solvesEwLs_iff Wbar hκ _).mpr ⟨hB30, hq30⟩
  rw [solventSelectionMarket.optimalShortfallProb_eq_of_alphaStarWellDefined
    (solventSelectionMarket_alphaStarWellDefined hκ) hsol, TwoFundMarket.probShortfall_apply]
  have hcongr : solventSelectionMarket.trajectoryMeasure
      {ω | solventSelectionMarket.terminalWealth (bengenControl solventSelectionMarket 30)
        (50, 50) ω < Wbar} =
      solventSelectionMarket.trajectoryMeasure
        {ω | 70 * Real.exp ((ω ⟨0, solventSelectionMarket.steps_pos⟩).1.1) < Wbar} := by
    refine measure_congr ?_
    filter_upwards [solventSelectionMarket_terminalWealth_ae_eq hB30] with ω hω
    rw [hω, hq30]; norm_num
  rw [Measure.real_def, hcongr]
  have hmp := (mp_firstGaussian_step_aux solventSelectionMarket).comp
    (mp_eval_step_aux solventSelectionMarket ⟨0, solventSelectionMarket.steps_pos⟩)
  have hmset : MeasurableSet {g : ℝ | 70 * Real.exp g < Wbar} :=
    (measurableSet_Iio (a := Wbar)).preimage (Real.continuous_exp.measurable.const_mul 70)
  have hmap : solventSelectionMarket.trajectoryMeasure
      {ω | 70 * Real.exp ((ω ⟨0, solventSelectionMarket.steps_pos⟩).1.1) < Wbar} =
      gaussianReal 0 1 {g : ℝ | 70 * Real.exp g < Wbar} := by
    have h := Measure.map_apply (μ := solventSelectionMarket.trajectoryMeasure)
      hmp.measurable hmset
    rw [hmp.map_eq] at h
    exact h.symm
  rw [hmap]
  split_ifs with hW
  · have hIio : {g : ℝ | 70 * Real.exp g < Wbar} = Set.Iio (Real.log (Wbar / 70)) := by
      ext g; change 70 * Real.exp g < Wbar ↔ g < Real.log (Wbar / 70)
      refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
      · rw [← Real.log_exp g]; exact Real.log_lt_log (Real.exp_pos g) (by linarith)
      · have hexp := Real.exp_strictMono hg
        rw [Real.exp_log (by linarith)] at hexp; linarith
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [hIio, cdf_eq_real, Measure.real_def, ← Iio_union_right,
      measure_union (by simp) (measurableSet_singleton _), measure_singleton, add_zero]
  · have hemp : {g : ℝ | 70 * Real.exp g < Wbar} = ∅ := by
      ext g; change (70 * Real.exp g < Wbar) ↔ g ∈ (∅ : Set ℝ)
      simp only [Set.mem_empty_iff_false, iff_false, not_lt]
      exact (not_lt.mp hW).trans (mul_pos (by norm_num) (Real.exp_pos g)).le
    simp [hemp]

/-- At `x₀ = (50, 50)` with `ε = 1`, the restricted `EW-LS` domain of `solventSelectionMarket`
is precisely `{(\mathbb{W}, \hat{κ}) \mid \mathbb{W} > 0 ∧ \hat{κ} > 0}`. -/
theorem solventSelectionMarket_mem_restrictedLsDomain_iff (Wbar κHat : ℝ) :
    (Wbar, κHat) ∈ solventSelectionMarket.restrictedLsDomain (50, 50) 1 ↔
      0 < Wbar ∧ 0 < κHat := by
  rw [TwoFundMarket.mem_restrictedLsDomain_iff]
  refine ⟨fun ⟨h0, _, hκ⟩ ↦ ⟨?_, hκ⟩, fun ⟨hW, hκ⟩ ↦ ?_⟩
  · rw [solvent_optimalShortfallProb_eq_aux Wbar hκ.le] at h0
    by_contra hnot; simp [hnot] at h0
  · rw [solvent_optimalShortfallProb_eq_aux Wbar hκ.le,
      ite_eq_left_iff.mpr (fun hnot ↦ absurd hW hnot)]
    exact ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _, hκ⟩

/-- Concrete solvent witness `(70, 1) ∈ solventSelectionMarket.restrictedLsDomain (50, 50) 1`. -/
theorem solventSelectionMarket_70_1_mem_restrictedLsDomain :
    ((70 : ℝ), (1 : ℝ)) ∈ solventSelectionMarket.restrictedLsDomain (50, 50) 1 := by
  rw [solventSelectionMarket_mem_restrictedLsDomain_iff]; norm_num

/-- At `x₀ = (50, 50)` with `ε = 1`, `AssumptionAlphaInvertibleAt` holds at every point
`p ∈ solventSelectionMarket.restrictedLsDomain (50, 50) 1`. -/
theorem solventSelectionMarket_assumptionAlphaInvertibleAt
    {p : ℝ × ℝ} (hp : p ∈ solventSelectionMarket.restrictedLsDomain (50, 50) 1) :
    solventSelectionMarket.AssumptionAlphaInvertibleAt (50, 50) 1 p.1 p.2 := by
  obtain ⟨hpW, hpκ⟩ := (solventSelectionMarket_mem_restrictedLsDomain_iff p.1 p.2).mp hp
  rw [TwoFundMarket.assumptionAlphaInvertibleAt_iff]
  refine ⟨solventSelectionMarket_alphaStarWellDefined hpκ.le, fun Wbar' hne hp' ↦ ?_⟩
  obtain ⟨hW', _⟩ := (solventSelectionMarket_mem_restrictedLsDomain_iff Wbar' p.2).mp hp'
  rw [solvent_optimalShortfallProb_eq_aux Wbar' hpκ.le,
    solvent_optimalShortfallProb_eq_aux p.1 hpκ.le,
    ite_eq_left_iff.mpr (fun hnot ↦ absurd hW' hnot),
    ite_eq_left_iff.mpr (fun hnot ↦ absurd hpW hnot)]
  intro heq
  have hlog := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).injective heq
  have hdiv := Real.log_injOn_pos (div_pos hW' (by norm_num)) (div_pos hpW (by norm_num)) hlog
  exact hne (by linarith)

end Papers.arxiv_2502_16364
