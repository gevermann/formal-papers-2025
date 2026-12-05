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

public import Papers.arxiv_2502_16364.ParetoEquivalence
public import Papers.arxiv_2502_16364.TimeConsistency
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.CompoundPoisson.Transforms
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Induced Time-Consistency of `EW-ES` and Two-Step Counterexample

Formalizes induced `EW-ES`→`EW-LS` time-consistency and a two-step pure-diffusion counterexample
showing `EW-ES` is time-inconsistent in Forsyth and Li (`arXiv:2502.16364v1`), under standard Lean
axioms:

* `TwoFundMarket.inducedTimeConsistent_of_solvesEwEs`: `EW-ES_{t_0}` solutions restrict a.s. to
  `EW-LS_{t_n}(Wstar, κ / α)` subgames and admit global tail splicing.
* `oneStepTimeInconsistent_solvesEwEs_iff`: at `(1, 1 / 2, 16)` and `0 < wealth`, `EW-ES_{t_1}`
  optimality holds iff `Q` is admissible and `Q.stockFrac 0 x₁ = 0`.
* `twoStepTimeInconsistent_no_timeConsistent_solvesEwEs` and
  `twoStepTimeInconsistent_deviates_ewEs_yet_induced_ewLs_timeConsistent`: from `(0, 1)`, bond
  continuation at `t_1` gives `ewEsObjective ≤ 17 < Real.exp 4 ≤ ewEsObjective` of all-stock.

## Main declarations

* `TwoFundMarket.inducedTimeConsistent_of_solvesEwEs`, `unitVol2Asset`, `detZeroAsset`,
  `oneStepTimeInconsistentMarket`, `twoStepTimeInconsistentMarket`,
  `oneStepTimeInconsistentMarket_dt`, `twoStepTimeInconsistentMarket_dt`
* `oneStepTimeInconsistent_terminalWealth_ae_eq`, `oneStepTimeInconsistent_ewEsObjective_eq`,
  `oneStepTimeInconsistent_solvesEwEs_iff`, `twoStepAllStockControl`,
  `twoStepAllStockControl_mem_admissibleControls`,
  `twoStepTimeInconsistent_no_timeConsistent_solvesEwEs`,
  `twoStepTimeInconsistent_deviates_ewEs_yet_induced_ewLs_timeConsistent`

## Source correspondence & errata
`paper.tex` (`arXiv:2502.16364v1`): `\label{subsec:EWEStoEWLS}`, `\label{timec_equiv}`. Errata:
None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2502_16364

/-! ### Induced time-consistency of `EW-ES` optimal strategies -/

/-- Any `EW-ES_{t_0}(α, κ)` solution `Pstar` for `(α, κ) ∈ esParamDomain` is induced
time-consistent relative to `EW-LS_{t_n}(Wstar, κ / α)` at
`Wstar = m.wealthValueAtRisk x₀ α Pstar`: `Pstar.toTail hn` solves `EW-LS_{t_n}` a.s. and
`Pstar.replaceTail hn Pn` solves `EW-ES_{t_0}`. -/
theorem TwoFundMarket.inducedTimeConsistent_of_solvesEwEs
    {m : TwoFundMarket} {n : ℕ} (hn : n ≤ m.steps)
    {x₀ : ℝ × ℝ} {ε α κ : ℝ} (hακ : (α, κ) ∈ esParamDomain)
    {Pstar : FeedbackControl m.steps} {Pn : TailControl m.steps n}
    (hP : m.SolvesEwEs x₀ ε α κ Pstar)
    (hPn : ∀ x_n : ℝ × ℝ,
      m.SolvesEwLsTail hn x_n ε (m.wealthValueAtRisk x₀ α Pstar) (κ / α) Pn) :
    (∀ᵐ ω ∂m.trajectoryMeasure,
      m.SolvesEwLsTail hn (m.preHoldings Pstar x₀ ⟨n, by omega⟩ ω) ε
        (m.wealthValueAtRisk x₀ α Pstar) (κ / α) (Pstar.toTail hn)) ∧
      m.SolvesEwEs x₀ ε α κ (Pstar.replaceTail hn Pn) := by
  obtain ⟨hOuter, hLs⟩ := m.prop_time_i hακ hP
  exact ⟨m.ewLs_subgame_optimality_ae hn hLs hPn,
    (m.prop_time_ii hακ hOuter (m.solvesEwLs_replaceTail_of_solvesEwLsTail hn hLs hPn)).1⟩

/-! ### Concrete pure-diffusion markets for time-inconsistency -/

/-- Pure-diffusion risky stock with drift `2`, volatility `2`, and zero jump intensity, yielding
single-step gross return `exp (2 * G₁)` over `Δt = 1`. -/
@[expose]
noncomputable def unitVol2Asset : KouAsset :=
  { drift := 2, volatility := 2, jumpIntensity := 0, upProb := 1 / 2, upRate := 2, downRate := 1,
    volatility_nonneg := by norm_num, upProb_nonneg := by norm_num, upProb_le_one := by norm_num,
    one_lt_upRate := by norm_num, downRate_pos := by norm_num }

@[simp] theorem unitVol2Asset_drift : unitVol2Asset.drift = 2 := by rfl
@[simp] theorem unitVol2Asset_volatility : unitVol2Asset.volatility = 2 := by rfl
@[simp] theorem unitVol2Asset_jumpIntensity : unitVol2Asset.jumpIntensity = 0 := by rfl
@[simp] theorem unitVol2Asset_upProb : unitVol2Asset.upProb = 1 / 2 := by rfl
@[simp] theorem unitVol2Asset_upRate : unitVol2Asset.upRate = 2 := by rfl
@[simp] theorem unitVol2Asset_downRate : unitVol2Asset.downRate = 1 := by rfl

/-- Deterministic zero-return bond asset with drift `0`, volatility `0`, and zero jump intensity,
yielding single-step gross return `1`. -/
@[expose]
noncomputable def detZeroAsset : KouAsset :=
  { drift := 0, volatility := 0, jumpIntensity := 0, upProb := 1 / 2, upRate := 2, downRate := 1,
    volatility_nonneg := by norm_num, upProb_nonneg := by norm_num, upProb_le_one := by norm_num,
    one_lt_upRate := by norm_num, downRate_pos := by norm_num }

@[simp] theorem detZeroAsset_drift : detZeroAsset.drift = 0 := by rfl
@[simp] theorem detZeroAsset_volatility : detZeroAsset.volatility = 0 := by rfl
@[simp] theorem detZeroAsset_jumpIntensity : detZeroAsset.jumpIntensity = 0 := by rfl
@[simp] theorem detZeroAsset_upProb : detZeroAsset.upProb = 1 / 2 := by rfl
@[simp] theorem detZeroAsset_upRate : detZeroAsset.upRate = 2 := by rfl
@[simp] theorem detZeroAsset_downRate : detZeroAsset.downRate = 1 := by rfl

/-- One-step pure-diffusion two-fund market (`horizon = 1`, `steps = 1`, zero withdrawals) used as
the `t_1`-subproblem in the two-step `EW-ES` time-inconsistency counterexample. -/
@[expose]
noncomputable def oneStepTimeInconsistentMarket : TwoFundMarket :=
  { stock := unitVol2Asset, bond := detZeroAsset, borrowingSpread := 0, correlation := 0,
    horizon := 1, steps := 1, qMin := 0, qMax := 0,
    neg_one_le_correlation := by norm_num, correlation_le_one := by norm_num,
    horizon_pos := by norm_num, steps_pos := by norm_num, qMin_le_qMax := by norm_num }

@[simp] theorem oneStepTimeInconsistentMarket_stock :
    oneStepTimeInconsistentMarket.stock = unitVol2Asset := by rfl
@[simp] theorem oneStepTimeInconsistentMarket_bond :
    oneStepTimeInconsistentMarket.bond = detZeroAsset := by rfl
@[simp] theorem oneStepTimeInconsistentMarket_borrowingSpread :
    oneStepTimeInconsistentMarket.borrowingSpread = 0 := by rfl
@[simp] theorem oneStepTimeInconsistentMarket_correlation :
    oneStepTimeInconsistentMarket.correlation = 0 := by rfl
@[simp] theorem oneStepTimeInconsistentMarket_horizon :
    oneStepTimeInconsistentMarket.horizon = 1 := by rfl
@[simp] theorem oneStepTimeInconsistentMarket_steps :
    oneStepTimeInconsistentMarket.steps = 1 := by rfl
@[simp] theorem oneStepTimeInconsistentMarket_qMin :
    oneStepTimeInconsistentMarket.qMin = 0 := by rfl
@[simp] theorem oneStepTimeInconsistentMarket_qMax :
    oneStepTimeInconsistentMarket.qMax = 0 := by rfl

/-- Step length `Δt = 1` for `oneStepTimeInconsistentMarket`. -/
theorem oneStepTimeInconsistentMarket_dt : oneStepTimeInconsistentMarket.dt = 1 := by
  rw [TwoFundMarket.dt_apply, timeStep_apply]; norm_num

/-- Two-step pure-diffusion two-fund market (`horizon = 2`, `steps = 2`, zero withdrawals)
exhibiting strict time-inconsistency of `EW-ES`. -/
@[expose]
noncomputable def twoStepTimeInconsistentMarket : TwoFundMarket :=
  { stock := unitVol2Asset, bond := detZeroAsset, borrowingSpread := 0, correlation := 0,
    horizon := 2, steps := 2, qMin := 0, qMax := 0,
    neg_one_le_correlation := by norm_num, correlation_le_one := by norm_num,
    horizon_pos := by norm_num, steps_pos := by norm_num, qMin_le_qMax := by norm_num }

@[simp] theorem twoStepTimeInconsistentMarket_stock :
    twoStepTimeInconsistentMarket.stock = unitVol2Asset := by rfl
@[simp] theorem twoStepTimeInconsistentMarket_bond :
    twoStepTimeInconsistentMarket.bond = detZeroAsset := by rfl
@[simp] theorem twoStepTimeInconsistentMarket_borrowingSpread :
    twoStepTimeInconsistentMarket.borrowingSpread = 0 := by rfl
@[simp] theorem twoStepTimeInconsistentMarket_correlation :
    twoStepTimeInconsistentMarket.correlation = 0 := by rfl
@[simp] theorem twoStepTimeInconsistentMarket_horizon :
    twoStepTimeInconsistentMarket.horizon = 2 := by rfl
@[simp] theorem twoStepTimeInconsistentMarket_steps :
    twoStepTimeInconsistentMarket.steps = 2 := by rfl
@[simp] theorem twoStepTimeInconsistentMarket_qMin :
    twoStepTimeInconsistentMarket.qMin = 0 := by rfl
@[simp] theorem twoStepTimeInconsistentMarket_qMax :
    twoStepTimeInconsistentMarket.qMax = 0 := by rfl

/-- Step length `Δt = 1` for `twoStepTimeInconsistentMarket`. -/
theorem twoStepTimeInconsistentMarket_dt : twoStepTimeInconsistentMarket.dt = 1 := by
  rw [TwoFundMarket.dt_apply, timeStep_apply]; norm_num

/-! ### Gaussian tail integral bound and single-period `EW-ES` maximization -/

private noncomputable def unitGaussianWealth (w p g : ℝ) : ℝ :=
  w * (p * Real.exp (2 * g) + (1 - p))

private theorem ae_jump_zero_of_intensity_zero (m : TwoFundMarket)
    (hs : m.stock.jumpIntensity = 0) (hb : m.bond.jumpIntensity = 0) (i : Fin m.steps) :
    ∀ᵐ ω ∂m.trajectoryMeasure, (ω i).2 = (0, 0) := by
  have hmp : MeasurePreserving (fun ω : Fin m.steps → StepShock ↦ ω i)
      m.trajectoryMeasure m.stepMeasure :=
    m.trajectoryMeasure_def ▸ measurePreserving_eval (fun _ : Fin m.steps ↦ m.stepMeasure) i
  have hmeas : MeasurableSet {ξ : StepShock | ξ.2 ≠ (0, 0)} :=
    (measurableSet_singleton (0, 0)).compl.preimage measurable_snd
  have hstep : m.stepMeasure {ξ : StepShock | ξ.2 ≠ (0, 0)} = 0 := by
    rw [show {ξ : StepShock | ξ.2 ≠ (0, 0)} = Set.univ ×ˢ ({((0 : ℝ), (0 : ℝ))}ᶜ) by
        ext ⟨_, _⟩; simp, m.stepMeasure_def, Measure.prod_prod]
    simp [hs, hb, TauCeti.Probability.compoundPoissonMeasure_zero,
      Measure.dirac_prod_dirac, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
  have hmap := Measure.map_apply (μ := m.trajectoryMeasure) hmp.measurable hmeas
  rw [hmp.map_eq, hstep] at hmap; exact ae_iff.mpr hmap.symm

private theorem withdraw_eq_zero_of_qMin_qMax_zero {m : TwoFundMarket}
    (hqmin : m.qMin = 0) (hqmax : m.qMax = 0) {P : FeedbackControl m.steps}
    (hP : P ∈ m.admissibleControls) (i : Fin (m.steps + 1)) (x : ℝ × ℝ) :
    P.withdraw i x = 0 := by
  by_cases hi : i.val < m.steps
  · have hmem := m.withdraw_mem_Icc_of_lt hP hi x
    rw [hqmin, hqmax] at hmem; linarith [hmem.1, hmem.2]
  · rw [show i = Fin.last m.steps from Fin.ext (by have := i.isLt; simp; omega)]
    exact m.withdraw_last_eq_zero hP x

private theorem totalWithdrawals_eq_zero_of_qMin_qMax_zero {m : TwoFundMarket}
    (hqmin : m.qMin = 0) (hqmax : m.qMax = 0) {P : FeedbackControl m.steps}
    (hP : P ∈ m.admissibleControls) (x₀ : ℝ × ℝ) (ω : Fin m.steps → StepShock) :
    m.totalWithdrawals P x₀ ω = 0 := by
  rw [m.totalWithdrawals_apply]
  exact Finset.sum_eq_zero fun i _ ↦ withdraw_eq_zero_of_qMin_qMax_zero hqmin hqmax hP i _

private theorem unitVol2_step_wealth_eq {m : TwoFundMarket}
    (hs : m.stock = unitVol2Asset) (hb : m.bond = detZeroAsset)
    (hspr : m.borrowingSpread = 0) (hqmin : m.qMin = 0) (hqmax : m.qMax = 0) (hdt : m.dt = 1)
    {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (x₀ : ℝ × ℝ) (i : Fin m.steps) {ω : Fin m.steps → StepShock} (hj : (ω i).2 = (0, 0)) :
    let x := m.preHoldings P x₀ i.castSucc ω
    portfolioWealth (m.preHoldings P x₀ i.succ ω) =
      unitGaussianWealth (portfolioWealth x) (P.stockFrac i.castSucc x) (ω i).1.1 := by
  intro x
  have hstock : m.stockStepMultiplier (ω i) = Real.exp (2 * (ω i).1.1) := by
    rw [m.stockStepMultiplier_apply, m.stockWienerInc_apply, hs, hdt,
      show (ω i).2.1 = 0 by rw [hj]]
    simp [unitVol2Asset_drift, unitVol2Asset_jumpIntensity, unitVol2Asset_volatility]; norm_num
  have hbond : ∀ bPost : ℝ, m.bondStepMultiplier bPost (ω i) = 1 := fun bPost ↦ by
    rw [m.bondStepMultiplier_apply, m.bondWienerInc_apply, hb, hspr, hdt,
      show (ω i).2.2 = 0 by rw [hj]]
    simp [detZeroAsset_drift, detZeroAsset_jumpIntensity, detZeroAsset_volatility]
  rw [m.preHoldings_succ, rebalanceHoldings_apply, postWithdrawalWealth_apply,
    withdraw_eq_zero_of_qMin_qMax_zero hqmin hqmax hP i.castSucc x, sub_zero,
    TwoFundMarket.evolveHoldings_apply, portfolioWealth_apply, hstock, hbond]
  dsimp [unitGaussianWealth]; ring

private theorem integral_Iio_zero_exp_two_mul_gaussianReal_le :
    ∫ g in Iio 0, Real.exp (2 * g) ∂gaussianReal 0 1 ≤ 1 / 4 := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (2 * t)) (Real.exp (2 * x)) x := fun x ↦ by
    have h := ((Real.hasDerivAt_exp (2 * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul (2 : ℝ))).const_mul (1 / 2 : ℝ)
    rwa [show (1 / 2 : ℝ) * (Real.exp (2 * x) * 2) = Real.exp (2 * x) by ring] at h
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (2 * x)) := by fun_prop
  have hint_on : IntegrableOn (fun x : ℝ ↦ Real.exp (2 * x)) (Iic 0) := by
    refine integrableOn_Iic_of_intervalIntegral_norm_bounded (1 / 2) 0
      (fun _ ↦ hcont.integrableOn_Ioc)
      (Filter.tendsto_neg_atBot_iff.mpr tendsto_natCast_atTop_atTop)
      (Filter.Eventually.of_forall fun i : ℕ ↦ ?_)
    rw [intervalIntegral.integral_congr (fun x _ ↦ Real.norm_of_nonneg (Real.exp_pos _).le),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
        hcont.continuousOn.intervalIntegrable]
    simp only [mul_zero, Real.exp_zero, mul_one]; linarith [Real.exp_pos (2 * -(i : ℝ))]
  have hIic : ∫ x in Iic (0 : ℝ), Real.exp (2 * x) = 1 / 2 := by
    have htend : Filter.Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (2 * x))
        Filter.atBot (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atBot (by norm_num) Filter.tendsto_id))
    simpa using integral_Iic_of_hasDerivAt_of_tendsto
      (continuous_const.mul hcont).continuousWithinAt (fun x _ ↦ hderiv x) hint_on htend
  have hint_pdf : Integrable (fun g : ℝ ↦ gaussianPDFReal 0 1 g * Real.exp (2 * g)) := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero).mp (integrable_exp_mul_gaussianReal 2)
  have hpdf_le : ∀ g : ℝ, gaussianPDFReal 0 1 g ≤ 1 / 2 := fun g ↦ by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one g]
    have hsqrt : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
      (Real.sqrt_sq (by norm_num)).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [Real.two_le_pi]))
    exact (mul_le_mul (by simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hsqrt)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      (Real.exp_pos _).le (by norm_num)).trans_eq (mul_one _)
  calc ∫ g in Iio 0, Real.exp (2 * g) ∂gaussianReal 0 1
    _ = ∫ g in Iio 0, gaussianPDFReal 0 1 g * Real.exp (2 * g) := by
        rw [← integral_indicator measurableSet_Iio,
          integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0),
          show (fun g : ℝ ↦ gaussianPDFReal 0 1 g •
              (Iio (0 : ℝ)).indicator (fun t ↦ Real.exp (2 * t)) g) =
            (Iio (0 : ℝ)).indicator (fun t ↦ gaussianPDFReal 0 1 t * Real.exp (2 * t)) by
            ext g; by_cases hg : g < 0 <;> simp [hg, smul_eq_mul],
          integral_indicator measurableSet_Iio]
    _ ≤ ∫ g in Iio 0, (1 / 2 : ℝ) * Real.exp (2 * g) := setIntegral_mono_on hint_pdf.integrableOn
        ((hint_on.mono_set Iio_subset_Iic_self).const_mul (1 / 2)) measurableSet_Iio
        fun g _ ↦ mul_le_mul_of_nonneg_right (hpdf_le g) (Real.exp_pos _).le
    _ = (1 / 2 : ℝ) * ∫ g in Iic (0 : ℝ), Real.exp (2 * g) := by
        rw [integral_const_mul, setIntegral_congr_set (Iio_ae_eq_Iic (μ := volume))]
    _ = 1 / 4 := by rw [hIic]; norm_num

private theorem oneStep_coeff_neg :
    (Real.exp 2 - 1) +
      16 * (2 * (∫ g in Iio 0, Real.exp (2 * g) ∂gaussianReal 0 1) - 1) < 0 := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < 2.72 ^ 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  linarith [integral_Iio_zero_exp_two_mul_gaussianReal_le]

private theorem ewEsObjective_unitGaussian_eq {m : TwoFundMarket}
    {P : FeedbackControl m.steps} (x₀ : ℝ × ℝ) (i : Fin m.steps) {w p : ℝ}
    (hw : 0 < w) (hp0 : 0 ≤ p)
    (htw : m.totalWithdrawals P x₀ =ᵐ[m.trajectoryMeasure] fun _ ↦ 0)
    (hwealth : m.terminalWealth P x₀ =ᵐ[m.trajectoryMeasure]
      fun ω ↦ unitGaussianWealth w p ((ω i).1.1)) :
    m.ewEsObjective x₀ 1 (1 / 2) 16 P =
      17 * w + w * p * ((Real.exp 2 - 1) +
        16 * (2 * (∫ g in Iio 0, Real.exp (2 * g) ∂gaussianReal 0 1) - 1)) := by
  let term1 : ℝ → ℝ → ℝ := fun W' g ↦ 16 * (W' + 2 * min (unitGaussianWealth w p g - W') 0)
  let obj : ℝ → ℝ → ℝ := fun W' g ↦ term1 W' g + unitGaussianWealth w p g
  have hle_w : ∀ g ≤ 0, unitGaussianWealth w p g ≤ w := fun g hg ↦ by
    have := Real.exp_le_one_iff.mpr (by linarith : 2 * g ≤ 0)
    dsimp [unitGaussianWealth]; nlinarith [mul_le_mul_of_nonneg_left this hp0]
  have hge_w : ∀ g, 0 ≤ g → w ≤ unitGaussianWealth w p g := fun g hg ↦ by
    have := Real.one_le_exp (by linarith : 0 ≤ 2 * g)
    dsimp [unitGaussianWealth]; nlinarith [mul_le_mul_of_nonneg_left this hp0]
  have hint_w : Integrable (unitGaussianWealth w p) (gaussianReal 0 1) :=
    (((integrable_exp_mul_gaussianReal 2).const_mul p).add (integrable_const (1 - p))).const_mul w
  have hint_min : ∀ W' : ℝ,
      Integrable (fun g ↦ min (unitGaussianWealth w p g - W') 0) (gaussianReal 0 1) := fun W' ↦
    (hint_w.sub (integrable_const W')).inf (integrable_const 0)
  have hint_t1 : ∀ W' : ℝ, Integrable (term1 W') (gaussianReal 0 1) := fun W' ↦
    ((integrable_const W').add ((hint_min W').const_mul 2)).const_mul 16
  have hmp : MeasurePreserving (fun ω : Fin m.steps → StepShock ↦ (ω i).1.1)
      m.trajectoryMeasure (gaussianReal 0 1) :=
    (m.stepMeasure_def ▸ (measurePreserving_fst.comp measurePreserving_fst)).comp
      (m.trajectoryMeasure_def ▸ measurePreserving_eval (fun _ : Fin m.steps ↦ m.stepMeasure) i)
  have haux : ∀ W' : ℝ, m.ewEsAuxObjective x₀ 1 (1 / 2) 16 W' P =
      ∫ g, obj W' g ∂gaussianReal 0 1 := fun W' ↦ by
    have hae : (fun ω ↦ m.totalWithdrawals P x₀ ω +
        (16 : ℝ) * (W' + (1 / 2 : ℝ)⁻¹ * min (m.terminalWealth P x₀ ω - W') 0) +
        (1 : ℝ) * m.terminalWealth P x₀ ω) =ᵐ[m.trajectoryMeasure]
        fun ω ↦ obj W' ((ω i).1.1) := by
      filter_upwards [htw, hwealth] with ω h0 hW; dsimp [obj, term1]; rw [h0, hW]; norm_num
    rw [m.ewEsAuxObjective_apply, integral_congr_ae hae]
    exact (hmp.map_eq ▸ integral_map hmp.aemeasurable
      (by dsimp [obj, term1, unitGaussianWealth]; fun_prop :
        Measurable (obj W')).aestronglyMeasurable).symm
  have hmax : IsGreatest (Set.range fun W' : ℝ ↦ m.ewEsAuxObjective x₀ 1 (1 / 2) 16 W' P)
      (m.ewEsAuxObjective x₀ 1 (1 / 2) 16 w P) := by
    refine ⟨⟨w, rfl⟩, ?_⟩; rintro _ ⟨W', rfl⟩; dsimp only; rw [haux W', haux w]
    let ind : ℝ → ℝ := (Iic (0 : ℝ)).indicator (fun _ ↦ 1)
    let δ : ℝ → ℝ := fun g ↦ 16 * (w - W') * (2 * ind g - 1)
    have hind : Integrable ind (gaussianReal 0 1) :=
      (integrable_const _).indicator measurableSet_Iic
    have hδ_int : Integrable δ (gaussianReal 0 1) :=
      ((hind.const_mul 2).sub (integrable_const 1)).const_mul (16 * (w - W'))
    have hδ_val : ∫ g, δ g ∂gaussianReal 0 1 = 0 := by
      rw [integral_const_mul, integral_sub (hind.const_mul 2) (integrable_const 1),
        integral_const_mul, integral_indicator measurableSet_Iic, setIntegral_const,
        integral_const, probReal_univ, one_smul, smul_eq_mul, mul_one, ← cdf_eq_real,
        TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]; norm_num
    have hint_obj (u : ℝ) : Integrable (obj u) (gaussianReal 0 1) := (hint_t1 u).add hint_w
    have hmono := integral_mono (hint_obj W') ((hint_obj w).add hδ_int) fun g ↦ by
      dsimp [obj, term1, δ, ind]; by_cases hg : g ≤ 0 <;>
        simp only [Set.indicator_apply, mem_Iic, hg, ↓reduceIte]
      · linarith [min_eq_left (sub_nonpos.mpr (hle_w g hg)),
          min_le_left (unitGaussianWealth w p g - W') 0]
      · linarith [min_eq_right (sub_nonneg.mpr (hge_w g (le_of_not_ge hg))),
          min_le_right (unitGaussianWealth w p g - W') 0]
    dsimp only [Pi.add_apply] at hmono
    rwa [integral_add (hint_obj w) hδ_int, hδ_val, add_zero] at hmono
  have hIio : (gaussianReal 0 1).real (Iio 0) = 1 / 2 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [measureReal_congr (Iio_ae_eq_Iic (μ := gaussianReal 0 1)), ← cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  have hmgf : ∫ g, Real.exp (2 * g) ∂gaussianReal 0 1 = Real.exp 2 := by
    have h := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) 2
    simp only [mgf, zero_mul, NNReal.coe_one, one_mul, zero_add] at h; norm_num at h; exact h
  have hw_int :
      ∫ g, unitGaussianWealth w p g ∂gaussianReal 0 1 = w + w * p * (Real.exp 2 - 1) := by
    rw [show unitGaussianWealth w p = fun g ↦ w * (p * Real.exp (2 * g) + (1 - p)) from rfl,
      integral_const_mul, integral_add ((integrable_exp_mul_gaussianReal 2).const_mul p)
        (integrable_const (1 - p)), integral_const_mul, hmgf, integral_const, probReal_univ,
      one_smul]; ring
  have hls : ∫ g, min (unitGaussianWealth w p g - w) 0 ∂gaussianReal 0 1 =
      w * p * ((∫ g in Iio 0, Real.exp (2 * g) ∂gaussianReal 0 1) - 1 / 2) := by
    rw [show (fun g : ℝ ↦ min (unitGaussianWealth w p g - w) 0) =
        (Iio (0 : ℝ)).indicator (fun g ↦ w * p * (Real.exp (2 * g) - 1)) by
          ext g; rw [Set.indicator_apply]; split_ifs with hg
          · rw [min_eq_left (sub_nonpos.mpr (hle_w g hg.le))]; dsimp [unitGaussianWealth]; ring
          · exact min_eq_right (sub_nonneg.mpr (hge_w g (not_lt.mp hg))),
      integral_indicator measurableSet_Iio, integral_const_mul,
      integral_sub (integrable_exp_mul_gaussianReal 2).integrableOn
        (integrableOn_const (by simp)), setIntegral_const, smul_eq_mul, hIio, mul_one]
  rw [m.ewEsObjective_apply, hmax.csSup_eq, haux w]
  dsimp only [obj, term1]
  rw [integral_add (hint_t1 w) hint_w, integral_const_mul (μ := gaussianReal 0 1),
    integral_add (integrable_const w) ((hint_min w).const_mul 2), integral_const, probReal_univ,
    one_smul, integral_const_mul, hls, hw_int]; ring

/-- Almost-sure terminal wealth formula in `oneStepTimeInconsistentMarket` for admissible `Q`. -/
theorem oneStepTimeInconsistent_terminalWealth_ae_eq
    {Q : FeedbackControl oneStepTimeInconsistentMarket.steps}
    (hQ : Q ∈ oneStepTimeInconsistentMarket.admissibleControls) (x₁ : ℝ × ℝ) :
    oneStepTimeInconsistentMarket.terminalWealth Q x₁ =ᵐ[
      oneStepTimeInconsistentMarket.trajectoryMeasure]
      fun ω ↦ portfolioWealth x₁ *
        (Q.stockFrac 0 x₁ * Real.exp (2 * (ω ⟨0, oneStepTimeInconsistentMarket.steps_pos⟩).1.1) +
          (1 - Q.stockFrac 0 x₁)) := by
  let M := oneStepTimeInconsistentMarket; let i₀ : Fin M.steps := ⟨0, M.steps_pos⟩
  filter_upwards [ae_jump_zero_of_intensity_zero M rfl rfl i₀] with ω hj
  have hstep := unitVol2_step_wealth_eq rfl rfl rfl rfl rfl oneStepTimeInconsistentMarket_dt hQ
    x₁ i₀ hj
  rw [M.terminalWealth_apply, postWithdrawalWealth_apply, M.withdraw_last_eq_zero hQ _, sub_zero,
    show Fin.last M.steps = i₀.succ from rfl]
  simpa [M, show i₀.castSucc = (0 : Fin (M.steps + 1)) from rfl,
    oneStepTimeInconsistentMarket.preHoldings_zero, unitGaussianWealth] using hstep

/-- Exact closed-form formula for `oneStepTimeInconsistentMarket.ewEsObjective x₁ 1 (1 / 2) 16 Q`
at positive initial wealth `0 < portfolioWealth x₁` for any admissible control `Q`. -/
theorem oneStepTimeInconsistent_ewEsObjective_eq
    {x₁ : ℝ × ℝ} (hx₁ : 0 < portfolioWealth x₁)
    {Q : FeedbackControl oneStepTimeInconsistentMarket.steps}
    (hQ : Q ∈ oneStepTimeInconsistentMarket.admissibleControls) :
    oneStepTimeInconsistentMarket.ewEsObjective x₁ 1 (1 / 2) 16 Q =
      17 * portfolioWealth x₁ + portfolioWealth x₁ * Q.stockFrac 0 x₁ *
        ((Real.exp 2 - 1) +
          16 * (2 * (∫ g in Iio 0, Real.exp (2 * g) ∂gaussianReal 0 1) - 1)) :=
  ewEsObjective_unitGaussian_eq x₁ ⟨0, oneStepTimeInconsistentMarket.steps_pos⟩ hx₁
    (oneStepTimeInconsistentMarket.stockFrac_mem_Icc hQ 0 x₁).1
    (Filter.Eventually.of_forall (totalWithdrawals_eq_zero_of_qMin_qMax_zero rfl rfl hQ x₁))
    (oneStepTimeInconsistent_terminalWealth_ae_eq hQ x₁)

private noncomputable def oneStepBondOnlyControl :
    FeedbackControl oneStepTimeInconsistentMarket.steps :=
  { withdraw := fun _ _ ↦ 0, stockFrac := fun _ _ ↦ 0 }

private theorem oneStepBondOnlyControl_mem_admissibleControls :
    oneStepBondOnlyControl ∈ oneStepTimeInconsistentMarket.admissibleControls := by
  rw [oneStepTimeInconsistentMarket.mem_admissibleControls_iff]
  refine ⟨fun _ ↦ ⟨measurable_const, measurable_const⟩, fun i x ↦ ?_⟩
  simp [TwoFundMarket.mem_admissibleValueSet_iff, TwoFundMarket.mem_admissibleWithdrawalSet_iff,
    TwoFundMarket.mem_admissibleAllocationSet_iff, postWithdrawalWealth_apply,
    oneStepBondOnlyControl]

/-- Characterization of `EW-ES_{t_1}` optimality in `oneStepTimeInconsistentMarket`: at
`0 < portfolioWealth x₁`, `Q` solves `EW-ES` at `(1, 1 / 2, 16)` iff `Q` is admissible and
`Q.stockFrac 0 x₁ = 0`. -/
theorem oneStepTimeInconsistent_solvesEwEs_iff
    {x₁ : ℝ × ℝ} (hx₁ : 0 < portfolioWealth x₁)
    (Q : FeedbackControl oneStepTimeInconsistentMarket.steps) :
    oneStepTimeInconsistentMarket.SolvesEwEs x₁ 1 (1 / 2) 16 Q ↔
      Q ∈ oneStepTimeInconsistentMarket.admissibleControls ∧ Q.stockFrac 0 x₁ = 0 := by
  let M := oneStepTimeInconsistentMarket
  rw [M.solvesEwEs_iff, isMaxOn_iff]
  have hB := oneStepBondOnlyControl_mem_admissibleControls
  have hnonpos : ∀ {r : ℝ}, 0 ≤ r → portfolioWealth x₁ * r * ((Real.exp 2 - 1) +
      16 * (2 * (∫ g in Iio 0, Real.exp (2 * g) ∂gaussianReal 0 1) - 1)) ≤ 0 := fun hr ↦
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx₁.le hr) oneStep_coeff_neg.le
  constructor
  · rintro ⟨hQ, hmax⟩; refine ⟨hQ, ?_⟩
    have hle := hmax oneStepBondOnlyControl hB
    rw [oneStepTimeInconsistent_ewEsObjective_eq hx₁ hB,
      oneStepTimeInconsistent_ewEsObjective_eq hx₁ hQ] at hle
    change 17 * portfolioWealth x₁ + portfolioWealth x₁ * 0 * _ ≤ _ at hle
    rcases mul_eq_zero.mp (le_antisymm
        (hnonpos (M.stockFrac_mem_Icc hQ 0 x₁).1) (by linarith)) with hwp | hne
    · exact (mul_eq_zero.mp hwp).resolve_left hx₁.ne'
    · exact False.elim (oneStep_coeff_neg.ne hne)
  · rintro ⟨hQ, hp0⟩; refine ⟨hQ, fun R hR ↦ ?_⟩
    rw [oneStepTimeInconsistent_ewEsObjective_eq hx₁ hR,
      oneStepTimeInconsistent_ewEsObjective_eq hx₁ hQ, hp0, mul_zero, zero_mul, add_zero]
    linarith [hnonpos (M.stockFrac_mem_Icc hR 0 x₁).1]

/-! ### Concrete two-step `EW-ES` time-inconsistency counterexample -/

/-- All-stock feedback control for `twoStepTimeInconsistentMarket`: zero withdrawals and `100%`
stock allocation whenever post-withdrawal wealth is strictly positive prior to terminal date. -/
noncomputable def twoStepAllStockControl :
    FeedbackControl twoStepTimeInconsistentMarket.steps :=
  { withdraw := fun _ _ ↦ 0,
    stockFrac := fun i x ↦ if i.val = 2 then 0 else if 0 < portfolioWealth x then 1 else 0 }

/-- `twoStepAllStockControl` is an admissible control in `twoStepTimeInconsistentMarket`. -/
theorem twoStepAllStockControl_mem_admissibleControls :
    twoStepAllStockControl ∈ twoStepTimeInconsistentMarket.admissibleControls := by
  rw [twoStepTimeInconsistentMarket.mem_admissibleControls_iff]
  have hw : Measurable portfolioWealth := by rw [portfolioWealth_def]; fun_prop
  refine ⟨fun i ↦ ⟨measurable_const, ?_⟩, fun i x ↦ ?_⟩
  · by_cases hi : i.val = 2
    · simp [twoStepAllStockControl, hi, measurable_const]
    · simp only [twoStepAllStockControl, hi, ↓reduceIte]
      exact Measurable.ite (measurableSet_Ioi.preimage hw) measurable_const measurable_const
  · simp only [TwoFundMarket.mem_admissibleValueSet_iff,
      TwoFundMarket.mem_admissibleWithdrawalSet_iff,
      TwoFundMarket.mem_admissibleAllocationSet_iff, postWithdrawalWealth_apply,
      twoStepAllStockControl, twoStepTimeInconsistentMarket_steps,
      twoStepTimeInconsistentMarket_qMin, twoStepTimeInconsistentMarket_qMax,
      sub_zero, portfolioWealth_apply]
    exact ⟨by split_ifs <;> simp, by split_ifs <;> norm_num⟩

private theorem twoStepAllStockControl_ewEsObjective_gt_seventeen :
    17 < twoStepTimeInconsistentMarket.ewEsObjective (0, 1) 1 (1 / 2) 16
      twoStepAllStockControl := by
  let M := twoStepTimeInconsistentMarket; let S := twoStepAllStockControl
  have hAdm : S ∈ M.admissibleControls := twoStepAllStockControl_mem_admissibleControls
  let i₀ : Fin M.steps := ⟨0, by decide⟩; let i₁ : Fin M.steps := ⟨1, by decide⟩
  have hterm : ∀ ω,
      M.terminalWealth S (0, 1) ω = ∏ i : Fin M.steps, M.stockStepMultiplier (ω i) := fun ω ↦ by
    have hpre1 : M.preHoldings S (0, 1) i₀.succ ω = (M.stockStepMultiplier (ω i₀), 0) := by
      rw [M.preHoldings_succ, show i₀.castSucc = (0 : Fin (M.steps + 1)) from rfl,
        M.preHoldings_zero, rebalanceHoldings_apply, postWithdrawalWealth_apply,
        show S.withdraw 0 (0, 1) = 0 from rfl,
        show S.stockFrac 0 (0, 1) = 1 by dsimp [S, twoStepAllStockControl]; simp [
          portfolioWealth_apply],
        portfolioWealth_apply]
      norm_num [TwoFundMarket.evolveHoldings_apply]
    have hsf1 : S.stockFrac i₀.succ (M.preHoldings S (0, 1) i₀.succ ω) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd (by
        rw [hpre1, portfolioWealth_apply, add_zero]; exact M.stockStepMultiplier_pos _) h
    rw [M.terminalWealth_apply, postWithdrawalWealth_apply,
      show S.withdraw _ _ = 0 from rfl, sub_zero, show Fin.last M.steps = i₁.succ from rfl,
      M.preHoldings_succ, show i₁.castSucc = i₀.succ from rfl, rebalanceHoldings_apply,
      postWithdrawalWealth_apply, hsf1, show S.withdraw _ _ = 0 from rfl, hpre1]
    simp only [sub_zero, one_mul, sub_self, zero_mul, TwoFundMarket.evolveHoldings_apply,
      portfolioWealth_apply, add_zero]
    exact (Fin.prod_univ_two fun i ↦ M.stockStepMultiplier (ω i)).symm
  have haux_eq : M.ewEsAuxObjective (0, 1) 1 (1 / 2) 16 0 S = Real.exp 4 := by
    have hae : (fun ω ↦ M.totalWithdrawals S (0, 1) ω +
        16 * (0 + (1 / 2 : ℝ)⁻¹ * min (M.terminalWealth S (0, 1) ω - 0) 0) +
        1 * M.terminalWealth S (0, 1) ω) =
        fun ω ↦ ∏ i : Fin M.steps, M.stockStepMultiplier (ω i) := by
      ext ω; rw [totalWithdrawals_eq_zero_of_qMin_qMax_zero rfl rfl hAdm (0, 1) ω, hterm ω]
      simp only [sub_zero, min_eq_right
        (Finset.prod_nonneg fun i _ ↦ (M.stockStepMultiplier_pos _).le),
        mul_zero, add_zero, zero_add, one_mul]
    rw [M.ewEsAuxObjective_apply, hae, M.trajectoryMeasure_def, integral_fintype_prod_eq_pow,
      Fintype.card_fin, M.integral_stockStepMultiplier, twoStepTimeInconsistentMarket_stock,
      unitVol2Asset_drift, twoStepTimeInconsistentMarket_dt, twoStepTimeInconsistentMarket_steps,
      mul_one, ← Real.exp_nat_mul]; norm_num
  have h4 : (2.1 : ℝ) ^ (4 : ℕ) < Real.exp 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9)
      (by norm_num) (by norm_num)
  have hle := M.ewEsAuxObjective_le_ewEsObjective (0, 1) 1 (α := 1 / 2) (κ := 16)
    (by norm_num) (by norm_num) (by norm_num) 0 hAdm
  norm_num at h4; linarith

private theorem preHoldings_one_wealth_pos_of_admissible
    {P : FeedbackControl twoStepTimeInconsistentMarket.steps}
    (hP : P ∈ twoStepTimeInconsistentMarket.admissibleControls)
    (ω : Fin twoStepTimeInconsistentMarket.steps → StepShock) :
    0 < portfolioWealth (twoStepTimeInconsistentMarket.preHoldings P (0, 1) 1 ω) := by
  let M := twoStepTimeInconsistentMarket; let i₀ : Fin M.steps := ⟨0, by decide⟩
  have hp := M.stockFrac_mem_Icc hP 0 (0, 1)
  have hb := M.bondStepMultiplier_pos (1 - P.stockFrac 0 (0, 1)) (ω i₀)
  rw [show (1 : Fin (M.steps + 1)) = i₀.succ from rfl, M.preHoldings_succ,
    show i₀.castSucc = (0 : Fin (M.steps + 1)) from rfl, M.preHoldings_zero,
    rebalanceHoldings_apply, postWithdrawalWealth_apply,
    withdraw_eq_zero_of_qMin_qMax_zero rfl rfl hP 0 (0, 1),
    show portfolioWealth ((0 : ℝ), (1 : ℝ)) - 0 = 1 by rw [portfolioWealth_apply]; norm_num,
    mul_one, mul_one, TwoFundMarket.evolveHoldings_apply, portfolioWealth_apply]
  rcases eq_or_lt_of_le hp.1 with hp0 | hp0
  · rw [← hp0, sub_zero] at hb; rw [← hp0]; simpa using hb
  · have := mul_pos hp0 (M.stockStepMultiplier_pos (ω i₀))
    have := mul_nonneg (sub_nonneg.mpr hp.2) hb.le; linarith

private theorem twoStep_ewEsObjective_le_seventeen_of_ae_stockFrac_one_eq_zero
    {P : FeedbackControl twoStepTimeInconsistentMarket.steps}
    (hP : P ∈ twoStepTimeInconsistentMarket.admissibleControls)
    (hae_zero : ∀ᵐ ω ∂twoStepTimeInconsistentMarket.trajectoryMeasure,
      P.stockFrac 1 (twoStepTimeInconsistentMarket.preHoldings P (0, 1) 1 ω) = 0) :
    twoStepTimeInconsistentMarket.ewEsObjective (0, 1) 1 (1 / 2) 16 P ≤ 17 := by
  let M := twoStepTimeInconsistentMarket
  let i₀ : Fin M.steps := ⟨0, by decide⟩; let i₁ : Fin M.steps := ⟨1, by decide⟩
  have hwealth : M.terminalWealth P (0, 1) =ᵐ[M.trajectoryMeasure]
      fun ω ↦ unitGaussianWealth 1 (P.stockFrac 0 (0, 1)) ((ω i₀).1.1) := by
    filter_upwards [hae_zero, ae_jump_zero_of_intensity_zero M rfl rfl i₀,
      ae_jump_zero_of_intensity_zero M rfl rfl i₁] with ω hp1 hj0 hj1
    let step := unitVol2_step_wealth_eq rfl rfl rfl rfl rfl twoStepTimeInconsistentMarket_dt hP
      (0, 1)
    have hstep0 := step i₀ hj0; have hstep1 := step i₁ hj1
    rw [M.terminalWealth_apply, postWithdrawalWealth_apply, M.withdraw_last_eq_zero hP _,
      sub_zero, show Fin.last M.steps = i₁.succ from rfl]
    dsimp only at hstep0 hstep1
    rw [hstep1, show i₁.castSucc = (1 : Fin (M.steps + 1)) from rfl, hp1,
      show ∀ w g, unitGaussianWealth w 0 g = w from fun w g ↦ by dsimp [unitGaussianWealth]; ring,
      show (1 : Fin (M.steps + 1)) = i₀.succ from rfl, hstep0,
      show i₀.castSucc = (0 : Fin (M.steps + 1)) from rfl, M.preHoldings_zero,
      show portfolioWealth ((0 : ℝ), (1 : ℝ)) = 1 by rw [portfolioWealth_apply]; norm_num]
  have hp0 := (M.stockFrac_mem_Icc hP 0 (0, 1)).1
  rw [ewEsObjective_unitGaussian_eq (0, 1) i₀ zero_lt_one hp0
    (Filter.Eventually.of_forall (totalWithdrawals_eq_zero_of_qMin_qMax_zero rfl rfl hP (0, 1)))
    hwealth]
  linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_one hp0) oneStep_coeff_neg.le]

private theorem twoStepTimeInconsistent_not_ae_stockFrac_one_eq_zero
    {P : FeedbackControl twoStepTimeInconsistentMarket.steps}
    (hP : twoStepTimeInconsistentMarket.SolvesEwEs (0, 1) 1 (1 / 2) 16 P) :
    ¬ ∀ᵐ ω ∂twoStepTimeInconsistentMarket.trajectoryMeasure,
      P.stockFrac 1 (twoStepTimeInconsistentMarket.preHoldings P (0, 1) 1 ω) = 0 := by
  intro hae
  rw [twoStepTimeInconsistentMarket.solvesEwEs_iff, isMaxOn_iff] at hP
  linarith [twoStep_ewEsObjective_le_seventeen_of_ae_stockFrac_one_eq_zero hP.1 hae,
    twoStepAllStockControl_ewEsObjective_gt_seventeen,
    hP.2 twoStepAllStockControl twoStepAllStockControl_mem_admissibleControls]

/-- Time-inconsistency of `EW-ES`: in `twoStepTimeInconsistentMarket` from `x₀ = (0, 1)` at
`(ε, α, κ) = (1, 1 / 2, 16)`, no `P` choosing `P.stockFrac 1 x₁ = 0` at every `0 < wealth` state
`x₁` solves `EW-ES_{t_0}`. -/
theorem twoStepTimeInconsistent_no_timeConsistent_solvesEwEs
    (P : FeedbackControl twoStepTimeInconsistentMarket.steps)
    (hcons : ∀ x₁ : ℝ × ℝ, 0 < portfolioWealth x₁ → P.stockFrac 1 x₁ = 0) :
    ¬ twoStepTimeInconsistentMarket.SolvesEwEs (0, 1) 1 (1 / 2) 16 P := fun hsol ↦
  twoStepTimeInconsistent_not_ae_stockFrac_one_eq_zero hsol <|
    Filter.Eventually.of_forall fun ω ↦
      hcons _ (preHoldings_one_wealth_pos_of_admissible
        ((twoStepTimeInconsistentMarket.solvesEwEs_iff _ _ _ _ _).mp hsol).1 ω)

/-- Any `EW-ES_{t_0}(1 / 2, 16)` solution `Pstar` from `(0, 1)` in `twoStepTimeInconsistentMarket`
deviates with positive probability from the `EW-ES_{t_1}`-optimal bond-only policy, yet is induced
time-consistent relative to `EW-LS_{t_1}(Wstar, 32)` at `Wstar = wealthValueAtRisk (0, 1) (1 / 2)
Pstar`. -/
theorem twoStepTimeInconsistent_deviates_ewEs_yet_induced_ewLs_timeConsistent
    {Pstar : FeedbackControl twoStepTimeInconsistentMarket.steps}
    (hP : twoStepTimeInconsistentMarket.SolvesEwEs (0, 1) 1 (1 / 2) 16 Pstar) :
    (¬ ∀ᵐ ω ∂twoStepTimeInconsistentMarket.trajectoryMeasure,
      Pstar.stockFrac 1 (twoStepTimeInconsistentMarket.preHoldings Pstar (0, 1) 1 ω) = 0) ∧
    (∃ x₁ : ℝ × ℝ, 0 < portfolioWealth x₁ ∧ Pstar.stockFrac 1 x₁ ≠ 0) ∧
    (∀ Pn : TailControl twoStepTimeInconsistentMarket.steps 1,
      (∀ x₁ : ℝ × ℝ, twoStepTimeInconsistentMarket.SolvesEwLsTail (n := 1) (by decide) x₁ 1
        (twoStepTimeInconsistentMarket.wealthValueAtRisk (0, 1) (1 / 2) Pstar) 32 Pn) →
      (∀ᵐ ω ∂twoStepTimeInconsistentMarket.trajectoryMeasure,
        twoStepTimeInconsistentMarket.SolvesEwLsTail (n := 1) (by decide)
          (twoStepTimeInconsistentMarket.preHoldings Pstar (0, 1) ⟨1, by decide⟩ ω) 1
          (twoStepTimeInconsistentMarket.wealthValueAtRisk (0, 1) (1 / 2) Pstar) 32
          (Pstar.toTail (n := 1) (by decide))) ∧
        twoStepTimeInconsistentMarket.SolvesEwEs (0, 1) 1 (1 / 2) 16
          (Pstar.replaceTail (n := 1) (by decide) Pn)) := by
  refine ⟨twoStepTimeInconsistent_not_ae_stockFrac_one_eq_zero hP,
    by_contra fun hnone ↦ twoStepTimeInconsistent_no_timeConsistent_solvesEwEs Pstar
      (by push Not at hnone; exact hnone) hP, fun Pn hPn ↦ ?_⟩
  have hακ : ((1 / 2 : ℝ), (16 : ℝ)) ∈ esParamDomain := by rw [mem_esParamDomain_iff]; norm_num
  have hdiv : (16 : ℝ) / (1 / 2 : ℝ) = 32 := by norm_num
  rw [← hdiv]
  exact twoStepTimeInconsistentMarket.inducedTimeConsistent_of_solvesEwEs
    (by decide : 1 ≤ twoStepTimeInconsistentMarket.steps) hακ hP (fun x₁ ↦ hdiv ▸ hPn x₁)

end Papers.arxiv_2502_16364
