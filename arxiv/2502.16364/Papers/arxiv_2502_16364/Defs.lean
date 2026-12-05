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

public import PaperLib.Probability.Distributions.KouDoubleExponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic

/-!
# Problem Setting, Kou Jump-Diffusion Market, and Admissible Feedback Controls

This module formalizes the two-fund Defined Contribution decumulation market, feedback control
policies, and controlled wealth trajectories of Peter A. Forsyth and Yuying Li, *Risk Measures for
DC Pension Plan Decumulation* (`arXiv:2502.16364v1`), under standard Lean axioms:

1. **Parametric Kou jump-diffusion market**: real stock and constant-maturity bond holdings
   `(s, b) : ℝ × ℝ` with total wealth `W = s + b`, uniform rebalancing schedule `t_i = i * (T / M)`,
   Kou double-exponential log-jump laws and mean relative jump sizes `γ_ξ`, correlated Brownian
   increments (`dZ^s · dZ^b = ρ_{sb} dt`), independent compound-Poisson jump increments, asymmetric
   bond borrowing spread `μ_c^b 1_{B_{t^-} < 0}`, and the calibrated CRSP / 30-day T-bill base-case
   market (`crspBaseMarket`).
2. **Admissible feedback and tail controls**: withdrawal admissibility `admissibleWithdrawalSet`,
   stock-allocation admissibility `admissibleAllocationSet`, full-horizon Borel feedback controls
   `FeedbackControl` and `admissibleControls`, tail controls `TailControl` and
   `admissibleTailControls`, prefix-tail splicing `FeedbackControl.replaceTail`, controlled
   portfolio trajectories `preHoldings`, `terminalWealth`, and `totalWithdrawals`, and the Bengen
   constant-withdrawal benchmark rule `bengenControl`.

## Main declarations

* `Papers.arxiv_2502_16364.portfolioWealth`, `Papers.arxiv_2502_16364.timeStep`,
  `Papers.arxiv_2502_16364.rebalanceTime`
* `Papers.arxiv_2502_16364.KouAsset`, `Papers.arxiv_2502_16364.TwoFundMarket`,
  `Papers.arxiv_2502_16364.crspStockAsset`, `Papers.arxiv_2502_16364.tbillBondAsset`,
  `Papers.arxiv_2502_16364.crspBaseMarket`
* `Papers.arxiv_2502_16364.FeedbackControl`, `Papers.arxiv_2502_16364.TailControl`,
  `Papers.arxiv_2502_16364.TwoFundMarket.admissibleControls`,
  `Papers.arxiv_2502_16364.TwoFundMarket.admissibleTailControls`,
  `Papers.arxiv_2502_16364.bengenControl`
* `Papers.arxiv_2502_16364.TwoFundMarket.preHoldings`,
  `Papers.arxiv_2502_16364.TwoFundMarket.terminalWealth`,
  `Papers.arxiv_2502_16364.TwoFundMarket.totalWithdrawals`

## Source correspondence

* `paper.tex` (`arXiv:2502.16364v1`):
  Section 2.1, Section 5 (Tables `\label{base_case_1}` and `\label{fit_params}`), and
  Appendix A.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_16364

/-! ### Portfolio wealth, rebalancing schedule, and Kou jump-diffusion market -/

/-- Total real portfolio wealth `W = s + b` of stock holding `s` and bond holding `b`. -/
def portfolioWealth (x : ℝ × ℝ) : ℝ := x.1 + x.2
theorem portfolioWealth_def : portfolioWealth = fun x : ℝ × ℝ ↦ x.1 + x.2 := by rfl
@[simp, grind =] theorem portfolioWealth_apply (x : ℝ × ℝ) : portfolioWealth x = x.1 + x.2 := by rfl

/-- Constant rebalancing interval `Δt = T / M` over horizon `T` with `M` steps. -/
noncomputable def timeStep (T : ℝ) (M : ℕ) : ℝ := T / (M : ℝ)
theorem timeStep_def (T : ℝ) (M : ℕ) : timeStep T M = T / (M : ℝ) := by rfl
@[simp, grind =] theorem timeStep_apply (T : ℝ) (M : ℕ) : timeStep T M = T / (M : ℝ) := by rfl

/-- Discrete withdrawal and rebalancing dates `t_i = i * (T / M)` for `i ∈ {0, ..., M}`. -/
noncomputable def rebalanceTime (T : ℝ) (M : ℕ) (i : Fin (M + 1)) : ℝ :=
  (i.val : ℝ) * timeStep T M

theorem rebalanceTime_def (T : ℝ) (M : ℕ) :
    rebalanceTime T M = fun i : Fin (M + 1) ↦ (i.val : ℝ) * timeStep T M := by rfl

@[simp, grind =] theorem rebalanceTime_apply (T : ℝ) (M : ℕ) (i : Fin (M + 1)) :
    rebalanceTime T M i = (i.val : ℝ) * timeStep T M := by rfl

/-- Single-asset Kou jump-diffusion parameters `(μ, σ, λ_ξ, u, η₁, η₂)` with standing parameter
domain bounds ensuring nonnegativity of volatility, valid upward-jump probability `u ∈ [0, 1]`, and
integrable positive jump multipliers (`η₁ > 1`, `η₂ > 0`). -/
@[ext]
structure KouAsset where
  /-- Uncompensated real drift rate `μ`. -/
  drift : ℝ
  /-- Diffusion volatility `σ`. -/
  volatility : ℝ
  /-- Poisson jump arrival intensity `λ_ξ ≥ 0`. -/
  jumpIntensity : ℝ≥0
  /-- Conditional probability `u ∈ [0, 1]` of an upward jump. -/
  upProb : ℝ
  /-- Upward exponential log-jump decay rate `η₁ > 1`. -/
  upRate : ℝ
  /-- Downward exponential log-jump decay rate `η₂ > 0`. -/
  downRate : ℝ
  /-- Diffusion volatility is nonnegative. -/
  volatility_nonneg : 0 ≤ volatility
  /-- Upward jump probability is nonnegative. -/
  upProb_nonneg : 0 ≤ upProb
  /-- Upward jump probability is at most `1`. -/
  upProb_le_one : upProb ≤ 1
  /-- Upward exponential decay rate exceeds `1`, ensuring finite expected jump size `E[exp Y]`. -/
  one_lt_upRate : 1 < upRate
  /-- Downward exponential decay rate is strictly positive. -/
  downRate_pos : 0 < downRate

/-- Upward log-jump decay rate `η₁` of any `KouAsset` is strictly positive. -/
theorem KouAsset.upRate_pos (a : KouAsset) : 0 < a.upRate := by
  exact zero_lt_one.trans a.one_lt_upRate

/-- Kou double-exponential log-jump law of `y = log ξ` for asset `a`. -/
noncomputable def KouAsset.logJumpLaw (a : KouAsset) : Measure ℝ :=
  kouDoubleExpMeasure a.upProb a.upRate a.downRate
theorem KouAsset.logJumpLaw_def (a : KouAsset) :
    a.logJumpLaw = kouDoubleExpMeasure a.upProb a.upRate a.downRate := by rfl
@[simp, grind =] theorem KouAsset.logJumpLaw_apply (a : KouAsset) :
    a.logJumpLaw = kouDoubleExpMeasure a.upProb a.upRate a.downRate := by rfl

/-- Mean relative jump size `γ_ξ = E[ξ - 1]` of asset `a`. -/
noncomputable def KouAsset.jumpMeanExcess (a : KouAsset) : ℝ :=
  kouJumpMeanExcess a.upProb a.upRate a.downRate
theorem KouAsset.jumpMeanExcess_def (a : KouAsset) :
    a.jumpMeanExcess = kouJumpMeanExcess a.upProb a.upRate a.downRate := by rfl
@[simp, grind =] theorem KouAsset.jumpMeanExcess_apply (a : KouAsset) :
    a.jumpMeanExcess = kouJumpMeanExcess a.upProb a.upRate a.downRate := by rfl

/-- Two-fund Defined Contribution decumulation market consisting of a stock index, a constant
maturity bond index with borrowing spread `borrowingSpread`, Brownian correlation `correlation ∈
[-1, 1]`, investment horizon `horizon > 0`, rebalancing count `steps > 0`, and annual real
withdrawal bounds `qMin ≤ qMax`. -/
@[ext]
structure TwoFundMarket where
  /-- Stock index jump-diffusion dynamics. -/
  stock : KouAsset
  /-- Constant-maturity bond index jump-diffusion dynamics. -/
  bond : KouAsset
  /-- Extra borrowing spread `μ_c^b` applied when bond holdings are negative (`B_{t^-} < 0`). -/
  borrowingSpread : ℝ
  /-- Instantaneous correlation `ρ_{sb} ∈ [-1, 1]` between stock and bond Wiener processes. -/
  correlation : ℝ
  /-- Total retirement investment horizon `T > 0`. -/
  horizon : ℝ
  /-- Number of rebalancing intervals `M > 0`. -/
  steps : ℕ
  /-- Minimum real withdrawal `q_min` per period. -/
  qMin : ℝ
  /-- Maximum real withdrawal `q_max` per period. -/
  qMax : ℝ
  /-- Brownian correlation is at least `-1`. -/
  neg_one_le_correlation : -1 ≤ correlation
  /-- Brownian correlation is at most `1`. -/
  correlation_le_one : correlation ≤ 1
  /-- Investment horizon is strictly positive. -/
  horizon_pos : 0 < horizon
  /-- Number of rebalancing steps is strictly positive. -/
  steps_pos : 0 < steps
  /-- Minimum withdrawal does not exceed maximum withdrawal. -/
  qMin_le_qMax : qMin ≤ qMax

/-- Rebalancing step length `Δt = T / M` of market `m`. -/
noncomputable def TwoFundMarket.dt (m : TwoFundMarket) : ℝ := timeStep m.horizon m.steps
theorem TwoFundMarket.dt_def (m : TwoFundMarket) : m.dt = timeStep m.horizon m.steps := by rfl
@[simp, grind =] theorem TwoFundMarket.dt_apply (m : TwoFundMarket) :
    m.dt = timeStep m.horizon m.steps := by rfl

/-- Step length `Δt` of any `TwoFundMarket` is strictly positive. -/
theorem TwoFundMarket.dt_pos (m : TwoFundMarket) : 0 < m.dt := by
  rw [dt_apply, timeStep_apply]
  exact div_pos m.horizon_pos (Nat.cast_pos.mpr m.steps_pos)

/-- Nonnegative step length `Δt` used to scale Poisson jump arrival intensities. -/
noncomputable def TwoFundMarket.dtNNReal (m : TwoFundMarket) : ℝ≥0 := Real.toNNReal m.dt
theorem TwoFundMarket.dtNNReal_def (m : TwoFundMarket) : m.dtNNReal = Real.toNNReal m.dt := by rfl
@[simp, grind =] theorem TwoFundMarket.dtNNReal_apply (m : TwoFundMarket) :
    m.dtNNReal = Real.toNNReal m.dt := by rfl
/-- Coercion of `dtNNReal` to `ℝ` equals `m.dt`. -/
theorem TwoFundMarket.coe_dtNNReal (m : TwoFundMarket) : (m.dtNNReal : ℝ) = m.dt := by
  rw [dtNNReal_apply, Real.coe_toNNReal _ m.dt_pos.le]

/-- Calibrated real CRSP value-weighted stock index parameters. -/
noncomputable def crspStockAsset : KouAsset where
  drift := 0.087323
  volatility := 0.147716
  jumpIntensity := ⟨0.316326, by norm_num⟩
  upProb := 0.225806
  upRate := 4.3591
  downRate := 5.53370
  volatility_nonneg := by norm_num
  upProb_nonneg := by norm_num
  upProb_le_one := by norm_num
  one_lt_upRate := by norm_num
  downRate_pos := by norm_num

/-- Calibrated real 30-day US Treasury bill index parameters. -/
noncomputable def tbillBondAsset : KouAsset where
  drift := 0.0032
  volatility := 0.0140
  jumpIntensity := ⟨0.3878, by norm_num⟩
  upProb := 0.3947
  upRate := 61.5350
  downRate := 53.4043
  volatility_nonneg := by norm_num
  upProb_nonneg := by norm_num
  upProb_le_one := by norm_num
  one_lt_upRate := by norm_num
  downRate_pos := by norm_num

/-- Calibrated 30-year retirement decumulation market (monetary units: thousands of real
dollars). -/
noncomputable def crspBaseMarket : TwoFundMarket where
  stock := crspStockAsset
  bond := tbillBondAsset
  borrowingSpread := 0.03
  correlation := 0.095933
  horizon := 30
  steps := 30
  qMin := 30
  qMax := 60
  neg_one_le_correlation := by norm_num
  correlation_le_one := by norm_num
  horizon_pos := by norm_num
  steps_pos := by norm_num
  qMin_le_qMax := by norm_num

@[simp] theorem crspStockAsset_volatility : crspStockAsset.volatility = 0.147716 := by rfl
@[simp] theorem crspStockAsset_jumpIntensity :
    (crspStockAsset.jumpIntensity : ℝ) = 0.316326 := by rfl
@[simp] theorem tbillBondAsset_volatility : tbillBondAsset.volatility = 0.0140 := by rfl
@[simp] theorem tbillBondAsset_jumpIntensity : (tbillBondAsset.jumpIntensity : ℝ) = 0.3878 := by rfl
@[simp] theorem crspBaseMarket_stock : crspBaseMarket.stock = crspStockAsset := by rfl
@[simp] theorem crspBaseMarket_bond : crspBaseMarket.bond = tbillBondAsset := by rfl
@[simp] theorem crspBaseMarket_correlation : crspBaseMarket.correlation = 0.095933 := by rfl
@[simp] theorem crspBaseMarket_horizon : crspBaseMarket.horizon = 30 := by rfl
@[simp] theorem crspBaseMarket_steps : crspBaseMarket.steps = 30 := by rfl
@[simp] theorem crspBaseMarket_qMin : crspBaseMarket.qMin = 30 := by rfl
@[simp] theorem crspBaseMarket_qMax : crspBaseMarket.qMax = 60 := by rfl

/-! ### Step noise measure and jump-diffusion state evolution -/

/-- Single-period innovation tuple `((G₁, G₂), (J^s, J^b))` comprising two independent standard
Gaussian increments `(G₁, G₂)` and independent compound-Poisson log-jump sums `(J^s, J^b)`. -/
abbrev StepShock : Type := (ℝ × ℝ) × (ℝ × ℝ)

/-- Single-period law of `((G₁, G₂), (J^s, J^b))` under `m`. -/
noncomputable def TwoFundMarket.stepMeasure (m : TwoFundMarket) : Measure StepShock :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod
    ((TauCeti.Probability.compoundPoissonMeasure (m.stock.jumpIntensity * m.dtNNReal)
        m.stock.logJumpLaw).prod
      (TauCeti.Probability.compoundPoissonMeasure (m.bond.jumpIntensity * m.dtNNReal)
        m.bond.logJumpLaw))

theorem TwoFundMarket.stepMeasure_def (m : TwoFundMarket) :
    m.stepMeasure =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod
        ((TauCeti.Probability.compoundPoissonMeasure (m.stock.jumpIntensity * m.dtNNReal)
            m.stock.logJumpLaw).prod
          (TauCeti.Probability.compoundPoissonMeasure (m.bond.jumpIntensity * m.dtNNReal)
            m.bond.logJumpLaw)) := by rfl

/-- Full `M`-period product probability measure over inter-rebalancing shocks. -/
noncomputable def TwoFundMarket.trajectoryMeasure (m : TwoFundMarket) :
    Measure (Fin m.steps → StepShock) :=
  Measure.pi fun _ : Fin m.steps ↦ m.stepMeasure

theorem TwoFundMarket.trajectoryMeasure_def (m : TwoFundMarket) :
    m.trajectoryMeasure = Measure.pi fun _ : Fin m.steps ↦ m.stepMeasure := by rfl

/-- Stock Wiener increment `ΔZ^s = √Δt · G₁` over one rebalancing step. -/
noncomputable def TwoFundMarket.stockWienerInc (m : TwoFundMarket) (ξ : StepShock) : ℝ :=
  Real.sqrt m.dt * ξ.1.1

theorem TwoFundMarket.stockWienerInc_def (m : TwoFundMarket) :
    m.stockWienerInc = fun ξ ↦ Real.sqrt m.dt * ξ.1.1 := by rfl

@[simp, grind =] theorem TwoFundMarket.stockWienerInc_apply (m : TwoFundMarket) (ξ : StepShock) :
    m.stockWienerInc ξ = Real.sqrt m.dt * ξ.1.1 := by rfl

/-- Correlated bond Wiener increment `ΔZ^b = √Δt · (ρ G₁ + √(1 - ρ²) G₂)` satisfying
`E[ΔZ^s ΔZ^b] = ρ Δt`. -/
noncomputable def TwoFundMarket.bondWienerInc (m : TwoFundMarket) (ξ : StepShock) : ℝ :=
  Real.sqrt m.dt * (m.correlation * ξ.1.1 + Real.sqrt (1 - m.correlation ^ 2) * ξ.1.2)

theorem TwoFundMarket.bondWienerInc_def (m : TwoFundMarket) :
    m.bondWienerInc = fun ξ ↦
      Real.sqrt m.dt * (m.correlation * ξ.1.1 + Real.sqrt (1 - m.correlation ^ 2) * ξ.1.2) := by rfl

@[simp, grind =] theorem TwoFundMarket.bondWienerInc_apply (m : TwoFundMarket) (ξ : StepShock) :
    m.bondWienerInc ξ =
      Real.sqrt m.dt * (m.correlation * ξ.1.1 + Real.sqrt (1 - m.correlation ^ 2) * ξ.1.2) := by rfl

/-- Gross one-period return multiplier of the stock index over `[t_ℓ, t_{ℓ+1}]` in the absence of
control. -/
noncomputable def TwoFundMarket.stockStepMultiplier (m : TwoFundMarket) (ξ : StepShock) : ℝ :=
  Real.exp
    ((m.stock.drift - (m.stock.jumpIntensity : ℝ) * m.stock.jumpMeanExcess -
        m.stock.volatility ^ 2 / 2) * m.dt +
      m.stock.volatility * m.stockWienerInc ξ + ξ.2.1)

theorem TwoFundMarket.stockStepMultiplier_def (m : TwoFundMarket) :
    m.stockStepMultiplier = fun ξ ↦
      Real.exp
        ((m.stock.drift - (m.stock.jumpIntensity : ℝ) * m.stock.jumpMeanExcess -
            m.stock.volatility ^ 2 / 2) * m.dt +
          m.stock.volatility * m.stockWienerInc ξ + ξ.2.1) := by rfl

@[simp, grind =]
theorem TwoFundMarket.stockStepMultiplier_apply (m : TwoFundMarket) (ξ : StepShock) :
    m.stockStepMultiplier ξ =
      Real.exp
        ((m.stock.drift - (m.stock.jumpIntensity : ℝ) * m.stock.jumpMeanExcess -
            m.stock.volatility ^ 2 / 2) * m.dt +
          m.stock.volatility * m.stockWienerInc ξ + ξ.2.1) := by rfl

/-- Gross one-period return/accumulation multiplier of the bond index over `[t_ℓ, t_{ℓ+1}]`,
incorporating the borrowing spread `μ_c^b` whenever `bPost < 0`. -/
noncomputable def TwoFundMarket.bondStepMultiplier
    (m : TwoFundMarket) (bPost : ℝ) (ξ : StepShock) : ℝ :=
  let spread := if bPost < 0 then m.borrowingSpread else 0
  Real.exp
    ((m.bond.drift - (m.bond.jumpIntensity : ℝ) * m.bond.jumpMeanExcess + spread -
        m.bond.volatility ^ 2 / 2) * m.dt +
      m.bond.volatility * m.bondWienerInc ξ + ξ.2.2)

theorem TwoFundMarket.bondStepMultiplier_def (m : TwoFundMarket) (bPost : ℝ) :
    m.bondStepMultiplier bPost = fun ξ ↦
      Real.exp
        ((m.bond.drift - (m.bond.jumpIntensity : ℝ) * m.bond.jumpMeanExcess +
            (if bPost < 0 then m.borrowingSpread else 0) -
            m.bond.volatility ^ 2 / 2) * m.dt +
          m.bond.volatility * m.bondWienerInc ξ + ξ.2.2) := by rfl

@[simp, grind =] theorem TwoFundMarket.bondStepMultiplier_apply
    (m : TwoFundMarket) (bPost : ℝ) (ξ : StepShock) :
    m.bondStepMultiplier bPost ξ =
      Real.exp
        ((m.bond.drift - (m.bond.jumpIntensity : ℝ) * m.bond.jumpMeanExcess +
            (if bPost < 0 then m.borrowingSpread else 0) -
            m.bond.volatility ^ 2 / 2) * m.dt +
          m.bond.volatility * m.bondWienerInc ξ + ξ.2.2) := by rfl

/-- Inter-rebalancing evolution mapping `(S_ℓ^+, B_ℓ^+)` at `t_ℓ^+` to `(S_{ℓ+1}^-, B_{ℓ+1}^-)` at
`t_{ℓ+1}^-` under shock `ξ`. -/
noncomputable def TwoFundMarket.evolveHoldings
    (m : TwoFundMarket) (xPost : ℝ × ℝ) (ξ : StepShock) : ℝ × ℝ :=
  (xPost.1 * m.stockStepMultiplier ξ, xPost.2 * m.bondStepMultiplier xPost.2 ξ)

theorem TwoFundMarket.evolveHoldings_def (m : TwoFundMarket) :
    m.evolveHoldings = fun xPost ξ ↦
      (xPost.1 * m.stockStepMultiplier ξ, xPost.2 * m.bondStepMultiplier xPost.2 ξ) := by rfl

@[simp, grind =] theorem TwoFundMarket.evolveHoldings_apply
    (m : TwoFundMarket) (xPost : ℝ × ℝ) (ξ : StepShock) :
    m.evolveHoldings xPost ξ =
      (xPost.1 * m.stockStepMultiplier ξ, xPost.2 * m.bondStepMultiplier xPost.2 ξ) := by rfl

/-! ### Admissible withdrawal/rebalancing controls and portfolio trajectories -/

/-- Admissible withdrawal set `\mathcal{Z}_{\mathfrak{q}}(W_i^-, t_i)` at step `i` for
pre-withdrawal wealth `wMinus`. -/
noncomputable def TwoFundMarket.admissibleWithdrawalSet
    (m : TwoFundMarket) (wMinus : ℝ) (i : Fin (m.steps + 1)) : Set ℝ :=
  if i.val = m.steps then {(0 : ℝ)}
  else if m.qMax ≤ wMinus then Set.Icc m.qMin m.qMax
  else Set.Icc m.qMin (max m.qMin wMinus)

theorem TwoFundMarket.admissibleWithdrawalSet_def
    (m : TwoFundMarket) (wMinus : ℝ) (i : Fin (m.steps + 1)) :
    m.admissibleWithdrawalSet wMinus i =
      if i.val = m.steps then {(0 : ℝ)}
      else if m.qMax ≤ wMinus then Set.Icc m.qMin m.qMax
      else Set.Icc m.qMin (max m.qMin wMinus) := by rfl

@[simp, grind =] theorem TwoFundMarket.mem_admissibleWithdrawalSet_iff
    (m : TwoFundMarket) (wMinus : ℝ) (i : Fin (m.steps + 1)) (q : ℝ) :
    q ∈ m.admissibleWithdrawalSet wMinus i ↔
      if i.val = m.steps then q = 0
      else if m.qMax ≤ wMinus then m.qMin ≤ q ∧ q ≤ m.qMax
      else m.qMin ≤ q ∧ q ≤ max m.qMin wMinus := by
  rw [admissibleWithdrawalSet_def]
  split_ifs <;> simp

/-- Admissible stock-allocation set `\mathcal{Z}_{\mathfrak{p}}(W_i^+, t_i)` at step `i` for
post-withdrawal wealth `wPlus`. -/
noncomputable def TwoFundMarket.admissibleAllocationSet
    (m : TwoFundMarket) (wPlus : ℝ) (i : Fin (m.steps + 1)) : Set ℝ :=
  if i.val = m.steps then {(0 : ℝ)}
  else if 0 < wPlus then Set.Icc 0 1
  else {(0 : ℝ)}

theorem TwoFundMarket.admissibleAllocationSet_def
    (m : TwoFundMarket) (wPlus : ℝ) (i : Fin (m.steps + 1)) :
    m.admissibleAllocationSet wPlus i =
      if i.val = m.steps then {(0 : ℝ)}
      else if 0 < wPlus then Set.Icc 0 1
      else {(0 : ℝ)} := by rfl

@[simp, grind =] theorem TwoFundMarket.mem_admissibleAllocationSet_iff
    (m : TwoFundMarket) (wPlus : ℝ) (i : Fin (m.steps + 1)) (p : ℝ) :
    p ∈ m.admissibleAllocationSet wPlus i ↔
      if i.val = m.steps then p = 0
      else if 0 < wPlus then 0 ≤ p ∧ p ≤ 1
      else p = 0 := by
  rw [admissibleAllocationSet_def]
  split_ifs <;> simp

/-- Joint admissible control value set `\mathcal{Z}(W_i^-, W_i^+, t_i)`. -/
noncomputable def TwoFundMarket.admissibleValueSet
    (m : TwoFundMarket) (wMinus wPlus : ℝ) (i : Fin (m.steps + 1)) : Set (ℝ × ℝ) :=
  m.admissibleWithdrawalSet wMinus i ×ˢ m.admissibleAllocationSet wPlus i

theorem TwoFundMarket.admissibleValueSet_def
    (m : TwoFundMarket) (wMinus wPlus : ℝ) (i : Fin (m.steps + 1)) :
    m.admissibleValueSet wMinus wPlus i =
      m.admissibleWithdrawalSet wMinus i ×ˢ m.admissibleAllocationSet wPlus i := by rfl

@[simp, grind =] theorem TwoFundMarket.mem_admissibleValueSet_iff
    (m : TwoFundMarket) (wMinus wPlus : ℝ) (i : Fin (m.steps + 1)) (qp : ℝ × ℝ) :
    qp ∈ m.admissibleValueSet wMinus wPlus i ↔
      qp.1 ∈ m.admissibleWithdrawalSet wMinus i ∧ qp.2 ∈ m.admissibleAllocationSet wPlus i := by
  rfl

/-- Dynamic feedback control
`\mathcal{P} = \{(\mathfrak{q}_i(\cdot), \mathfrak{p}_i(\cdot))\}_{0 ≤ i ≤ M}` mapping
pre-withdrawal holdings `(s, b)` at each rebalancing date `t_i` to withdrawal amount
and post-withdrawal stock fraction. -/
@[ext]
structure FeedbackControl (M : ℕ) where
  /-- Feedback withdrawal rule `\mathfrak{q}_i(s, b)` at date `t_i`. -/
  withdraw : Fin (M + 1) → ℝ × ℝ → ℝ
  /-- Feedback stock-allocation fraction `\mathfrak{p}_i(s, b)` at date `t_i`. -/
  stockFrac : Fin (M + 1) → ℝ × ℝ → ℝ

/-- Post-withdrawal wealth `W(t_i^+) = W(t_i^-) - \mathfrak{q}_i(x)` at date `t_i` in state `x`. -/
def postWithdrawalWealth {M : ℕ} (P : FeedbackControl M) (i : Fin (M + 1)) (x : ℝ × ℝ) : ℝ :=
  portfolioWealth x - P.withdraw i x

theorem postWithdrawalWealth_def {M : ℕ} (P : FeedbackControl M) (i : Fin (M + 1)) :
    postWithdrawalWealth P i = fun x : ℝ × ℝ ↦ portfolioWealth x - P.withdraw i x := by rfl

@[simp, grind =] theorem postWithdrawalWealth_apply
    {M : ℕ} (P : FeedbackControl M) (i : Fin (M + 1)) (x : ℝ × ℝ) :
    postWithdrawalWealth P i x = portfolioWealth x - P.withdraw i x := by rfl

/-- Post-rebalancing holdings `(S(t_i^+), B(t_i^+)) = (\mathfrak{p}_i W_i^+, (1 - \mathfrak{p}_i)
W_i^+)`. -/
def rebalanceHoldings {M : ℕ} (P : FeedbackControl M) (i : Fin (M + 1)) (x : ℝ × ℝ) : ℝ × ℝ :=
  let wPlus := postWithdrawalWealth P i x
  (P.stockFrac i x * wPlus, (1 - P.stockFrac i x) * wPlus)

theorem rebalanceHoldings_def {M : ℕ} (P : FeedbackControl M) (i : Fin (M + 1)) :
    rebalanceHoldings P i = fun x : ℝ × ℝ ↦
      (P.stockFrac i x * postWithdrawalWealth P i x,
        (1 - P.stockFrac i x) * postWithdrawalWealth P i x) := by rfl

@[simp, grind =] theorem rebalanceHoldings_apply
    {M : ℕ} (P : FeedbackControl M) (i : Fin (M + 1)) (x : ℝ × ℝ) :
    rebalanceHoldings P i x =
      (P.stockFrac i x * postWithdrawalWealth P i x,
        (1 - P.stockFrac i x) * postWithdrawalWealth P i x) := by rfl

/-- Set `\mathcal{A}` of Borel-measurable admissible feedback controls satisfying withdrawal and
stock-allocation constraints across all rebalancing dates and states. -/
def TwoFundMarket.admissibleControls (m : TwoFundMarket) : Set (FeedbackControl m.steps) :=
  {P | (∀ i, Measurable (P.withdraw i) ∧ Measurable (P.stockFrac i)) ∧
    ∀ (i : Fin (m.steps + 1)) (x : ℝ × ℝ),
      (P.withdraw i x, P.stockFrac i x) ∈
        m.admissibleValueSet (portfolioWealth x) (postWithdrawalWealth P i x) i}

theorem TwoFundMarket.admissibleControls_def (m : TwoFundMarket) :
    m.admissibleControls =
      {P | (∀ i, Measurable (P.withdraw i) ∧ Measurable (P.stockFrac i)) ∧
        ∀ (i : Fin (m.steps + 1)) (x : ℝ × ℝ),
          (P.withdraw i x, P.stockFrac i x) ∈
            m.admissibleValueSet (portfolioWealth x) (postWithdrawalWealth P i x) i} := by rfl

@[simp, grind =] theorem TwoFundMarket.mem_admissibleControls_iff
    (m : TwoFundMarket) (P : FeedbackControl m.steps) :
    P ∈ m.admissibleControls ↔
      (∀ i, Measurable (P.withdraw i) ∧ Measurable (P.stockFrac i)) ∧
        ∀ (i : Fin (m.steps + 1)) (x : ℝ × ℝ),
          (P.withdraw i x, P.stockFrac i x) ∈
            m.admissibleValueSet (portfolioWealth x) (postWithdrawalWealth P i x) i := by rfl

/-- Bengen constant-withdrawal benchmark rule: withdraw `qBengen` (clipped to the admissible
withdrawal interval) and rebalance to `50%` stocks / `50%` bonds whenever post-withdrawal wealth is
strictly positive before `t_M`. -/
noncomputable def bengenControl (m : TwoFundMarket) (qBengen : ℝ) : FeedbackControl m.steps where
  withdraw i x :=
    if i.val = m.steps then 0
    else min (max m.qMin qBengen) (if m.qMax ≤ portfolioWealth x then m.qMax
      else max m.qMin (portfolioWealth x))
  stockFrac i x :=
    let q := if i.val = m.steps then 0
      else min (max m.qMin qBengen) (if m.qMax ≤ portfolioWealth x then m.qMax
        else max m.qMin (portfolioWealth x))
    if i.val = m.steps then 0
    else if 0 < portfolioWealth x - q then (1 : ℝ) / 2
    else 0

@[simp, grind =] theorem bengenControl_withdraw
    (m : TwoFundMarket) (qBengen : ℝ) (i : Fin (m.steps + 1)) (x : ℝ × ℝ) :
    (bengenControl m qBengen).withdraw i x =
      if i.val = m.steps then 0
      else min (max m.qMin qBengen) (if m.qMax ≤ portfolioWealth x then m.qMax
        else max m.qMin (portfolioWealth x)) := by rfl

@[simp, grind =] theorem bengenControl_stockFrac
    (m : TwoFundMarket) (qBengen : ℝ) (i : Fin (m.steps + 1)) (x : ℝ × ℝ) :
    (bengenControl m qBengen).stockFrac i x =
      if i.val = m.steps then 0
      else if 0 < portfolioWealth x - (bengenControl m qBengen).withdraw i x then (1 : ℝ) / 2
      else 0 := by rfl

/-- Pre-withdrawal state trajectory `\mathcal{X}(t_i^-) = (S(t_i^-), B(t_i^-))` for `0 ≤ i ≤ M`
starting from `\mathcal{X}(t_0^-) = x₀` under feedback control `P` and shock path `ω`. -/
noncomputable def TwoFundMarket.preHoldings
    (m : TwoFundMarket) (P : FeedbackControl m.steps) (x₀ : ℝ × ℝ) :
    Fin (m.steps + 1) → (Fin m.steps → StepShock) → ℝ × ℝ :=
  Fin.induction
    (fun _ ↦ x₀)
    (fun i prev ω ↦ m.evolveHoldings (rebalanceHoldings P i.castSucc (prev ω)) (ω i))

theorem TwoFundMarket.preHoldings_def
    (m : TwoFundMarket) (P : FeedbackControl m.steps) (x₀ : ℝ × ℝ) :
    m.preHoldings P x₀ =
      Fin.induction
        (fun _ ↦ x₀)
        (fun i prev ω ↦ m.evolveHoldings (rebalanceHoldings P i.castSucc (prev ω)) (ω i)) := by rfl

@[simp, grind =] theorem TwoFundMarket.preHoldings_zero
    (m : TwoFundMarket) (P : FeedbackControl m.steps) (x₀ : ℝ × ℝ)
    (ω : Fin m.steps → StepShock) :
    m.preHoldings P x₀ 0 ω = x₀ := by rfl

@[simp, grind =] theorem TwoFundMarket.preHoldings_succ
    (m : TwoFundMarket) (P : FeedbackControl m.steps) (x₀ : ℝ × ℝ)
    (i : Fin m.steps) (ω : Fin m.steps → StepShock) :
    m.preHoldings P x₀ i.succ ω =
      m.evolveHoldings
        (rebalanceHoldings P i.castSucc (m.preHoldings P x₀ i.castSucc ω)) (ω i) := by rfl

/-- Terminal wealth `W_T` after terminal liquidation at `t_M = T`. -/
noncomputable def TwoFundMarket.terminalWealth
    (m : TwoFundMarket) (P : FeedbackControl m.steps) (x₀ : ℝ × ℝ)
    (ω : Fin m.steps → StepShock) : ℝ :=
  postWithdrawalWealth P (Fin.last m.steps) (m.preHoldings P x₀ (Fin.last m.steps) ω)

theorem TwoFundMarket.terminalWealth_def
    (m : TwoFundMarket) (P : FeedbackControl m.steps) (x₀ : ℝ × ℝ) :
    m.terminalWealth P x₀ = fun ω ↦
      postWithdrawalWealth P (Fin.last m.steps) (m.preHoldings P x₀ (Fin.last m.steps) ω) := by rfl

@[simp, grind =] theorem TwoFundMarket.terminalWealth_apply
    (m : TwoFundMarket) (P : FeedbackControl m.steps) (x₀ : ℝ × ℝ)
    (ω : Fin m.steps → StepShock) :
    m.terminalWealth P x₀ ω =
      postWithdrawalWealth P (Fin.last m.steps) (m.preHoldings P x₀ (Fin.last m.steps) ω) := by rfl

/-- Cumulative real cash withdrawals `\sum_{i=0}^M \mathfrak{q}_i` along trajectory `ω`. -/
noncomputable def TwoFundMarket.totalWithdrawals
    (m : TwoFundMarket) (P : FeedbackControl m.steps) (x₀ : ℝ × ℝ)
    (ω : Fin m.steps → StepShock) : ℝ :=
  ∑ i : Fin (m.steps + 1), P.withdraw i (m.preHoldings P x₀ i ω)

theorem TwoFundMarket.totalWithdrawals_def
    (m : TwoFundMarket) (P : FeedbackControl m.steps) (x₀ : ℝ × ℝ) :
    m.totalWithdrawals P x₀ = fun ω ↦
      ∑ i : Fin (m.steps + 1), P.withdraw i (m.preHoldings P x₀ i ω) := by rfl

@[simp, grind =] theorem TwoFundMarket.totalWithdrawals_apply
    (m : TwoFundMarket) (P : FeedbackControl m.steps) (x₀ : ℝ × ℝ)
    (ω : Fin m.steps → StepShock) :
    m.totalWithdrawals P x₀ ω =
      ∑ i : Fin (m.steps + 1), P.withdraw i (m.preHoldings P x₀ i ω) := by rfl

/-! ### Tail controls and subgame trajectories from `t_n` (`0 ≤ n ≤ M`) -/

/-- Tail feedback control `\mathcal{P}_n = \{(\mathfrak{q}_i(\cdot), \mathfrak{p}_i(\cdot))\}_{n ≤
i ≤ M}` on the remaining `M - n` intervals. -/
@[ext]
structure TailControl (M n : ℕ) where
  /-- Withdrawal rule at step `n + k`. -/
  withdraw : Fin (M - n + 1) → ℝ × ℝ → ℝ
  /-- Stock-allocation rule at step `n + k`. -/
  stockFrac : Fin (M - n + 1) → ℝ × ℝ → ℝ

/-- Index map embedding remaining step `k ∈ {0, ..., M - n}` into `{0, ..., M}` when `n ≤ M`. -/
def tailStepIndex {M n : ℕ} (hn : n ≤ M) (k : Fin (M - n + 1)) : Fin (M + 1) :=
  ⟨n + k.val, by omega⟩

@[simp, grind =] theorem tailStepIndex_val {M n : ℕ} (hn : n ≤ M) (k : Fin (M - n + 1)) :
    (tailStepIndex hn k).val = n + k.val := by rfl

/-- Restriction `\mathcal{P}_n` of a full-horizon control `\mathcal{P}` to `[t_n, ..., t_M]`. -/
def FeedbackControl.toTail {M n : ℕ} (hn : n ≤ M) (P : FeedbackControl M) : TailControl M n where
  withdraw k := P.withdraw (tailStepIndex hn k)
  stockFrac k := P.stockFrac (tailStepIndex hn k)

@[simp, grind =] theorem FeedbackControl.toTail_withdraw
    {M n : ℕ} (hn : n ≤ M) (P : FeedbackControl M) (k : Fin (M - n + 1)) (x : ℝ × ℝ) :
    (P.toTail hn).withdraw k x = P.withdraw (tailStepIndex hn k) x := by rfl

@[simp, grind =] theorem FeedbackControl.toTail_stockFrac
    {M n : ℕ} (hn : n ≤ M) (P : FeedbackControl M) (k : Fin (M - n + 1)) (x : ℝ × ℝ) :
    (P.toTail hn).stockFrac k x = P.stockFrac (tailStepIndex hn k) x := by rfl

/-- Full-horizon feedback control following `P` before step `n` and `Pn` from step `n` onward. -/
def FeedbackControl.replaceTail {M n : ℕ} (hn : n ≤ M) (P : FeedbackControl M)
    (Pn : TailControl M n) : FeedbackControl M where
  withdraw i x :=
    if h : n ≤ i.val then Pn.withdraw ⟨i.val - n, by omega⟩ x else P.withdraw i x
  stockFrac i x :=
    if h : n ≤ i.val then Pn.stockFrac ⟨i.val - n, by omega⟩ x else P.stockFrac i x

@[simp]
theorem FeedbackControl.replaceTail_withdraw_of_lt {M n : ℕ} (hn : n ≤ M) (P : FeedbackControl M)
    (Pn : TailControl M n) {i : Fin (M + 1)} (hi : i.val < n) (x : ℝ × ℝ) :
    (P.replaceTail hn Pn).withdraw i x = P.withdraw i x := by
  change (if h : n ≤ i.val then Pn.withdraw ⟨i.val - n, by omega⟩ x else P.withdraw i x) = _
  split_ifs <;> first | omega | rfl

@[simp]
theorem FeedbackControl.replaceTail_withdraw_tailStepIndex {M n : ℕ} (hn : n ≤ M)
    (P : FeedbackControl M) (Pn : TailControl M n) (k : Fin (M - n + 1)) (x : ℝ × ℝ) :
    (P.replaceTail hn Pn).withdraw (tailStepIndex hn k) x = Pn.withdraw k x := by
  have hle : n ≤ (tailStepIndex hn k).val := Nat.le_add_right n k.val
  change (if h : n ≤ (tailStepIndex hn k).val then Pn.withdraw ⟨_, by omega⟩ x else _) = _
  rw [dite_eq_left hle]; congr 1; ext; simp

@[simp]
theorem FeedbackControl.replaceTail_stockFrac_of_lt {M n : ℕ} (hn : n ≤ M) (P : FeedbackControl M)
    (Pn : TailControl M n) {i : Fin (M + 1)} (hi : i.val < n) (x : ℝ × ℝ) :
    (P.replaceTail hn Pn).stockFrac i x = P.stockFrac i x := by
  change (if h : n ≤ i.val then Pn.stockFrac ⟨i.val - n, by omega⟩ x else P.stockFrac i x) = _
  split_ifs <;> first | omega | rfl

@[simp]
theorem FeedbackControl.replaceTail_stockFrac_tailStepIndex {M n : ℕ} (hn : n ≤ M)
    (P : FeedbackControl M) (Pn : TailControl M n) (k : Fin (M - n + 1)) (x : ℝ × ℝ) :
    (P.replaceTail hn Pn).stockFrac (tailStepIndex hn k) x = Pn.stockFrac k x := by
  have hle : n ≤ (tailStepIndex hn k).val := Nat.le_add_right n k.val
  change (if h : n ≤ (tailStepIndex hn k).val then Pn.stockFrac ⟨_, by omega⟩ x else _) = _
  rw [dite_eq_left hle]; congr 1; ext; simp

@[simp]
theorem FeedbackControl.replaceTail_toTail_self {M n : ℕ} (hn : n ≤ M) (P : FeedbackControl M) :
    P.replaceTail hn (P.toTail hn) = P := by
  ext i x <;> by_cases h : n ≤ i.val
  · have hi : i = tailStepIndex hn ⟨i.val - n, by omega⟩ := by ext; simp; omega
    rw [hi, replaceTail_withdraw_tailStepIndex, toTail_withdraw]
  · exact replaceTail_withdraw_of_lt hn P (P.toTail hn) (lt_of_not_ge h) x
  · have hi : i = tailStepIndex hn ⟨i.val - n, by omega⟩ := by ext; simp; omega
    rw [hi, replaceTail_stockFrac_tailStepIndex, toTail_stockFrac]
  · exact replaceTail_stockFrac_of_lt hn P (P.toTail hn) (lt_of_not_ge h) x

/-- Admissible tail control set `\mathcal{A}_n`. -/
def TwoFundMarket.admissibleTailControls
    (m : TwoFundMarket) {n : ℕ} (hn : n ≤ m.steps) : Set (TailControl m.steps n) :=
  {Pn | (∀ k, Measurable (Pn.withdraw k) ∧ Measurable (Pn.stockFrac k)) ∧
    ∀ (k : Fin (m.steps - n + 1)) (x : ℝ × ℝ),
      (Pn.withdraw k x, Pn.stockFrac k x) ∈
        m.admissibleValueSet (portfolioWealth x) (portfolioWealth x - Pn.withdraw k x)
          (tailStepIndex hn k)}

theorem TwoFundMarket.admissibleTailControls_def
    (m : TwoFundMarket) {n : ℕ} (hn : n ≤ m.steps) :
    m.admissibleTailControls hn =
      {Pn | (∀ k, Measurable (Pn.withdraw k) ∧ Measurable (Pn.stockFrac k)) ∧
        ∀ (k : Fin (m.steps - n + 1)) (x : ℝ × ℝ),
          (Pn.withdraw k x, Pn.stockFrac k x) ∈
            m.admissibleValueSet (portfolioWealth x) (portfolioWealth x - Pn.withdraw k x)
              (tailStepIndex hn k)} := by rfl

@[simp, grind =] theorem TwoFundMarket.mem_admissibleTailControls_iff
    (m : TwoFundMarket) {n : ℕ} (hn : n ≤ m.steps) (Pn : TailControl m.steps n) :
    Pn ∈ m.admissibleTailControls hn ↔
      (∀ k, Measurable (Pn.withdraw k) ∧ Measurable (Pn.stockFrac k)) ∧
        ∀ (k : Fin (m.steps - n + 1)) (x : ℝ × ℝ),
          (Pn.withdraw k x, Pn.stockFrac k x) ∈
            m.admissibleValueSet (portfolioWealth x) (portfolioWealth x - Pn.withdraw k x)
              (tailStepIndex hn k) := by rfl

/-- Probability measure on the remaining `M - n` shock increments `[t_n, ..., t_M]`. -/
noncomputable def TwoFundMarket.tailTrajectoryMeasure (m : TwoFundMarket) (n : ℕ) :
    Measure (Fin (m.steps - n) → StepShock) :=
  Measure.pi fun _ : Fin (m.steps - n) ↦ m.stepMeasure

theorem TwoFundMarket.tailTrajectoryMeasure_def (m : TwoFundMarket) (n : ℕ) :
    m.tailTrajectoryMeasure n = Measure.pi fun _ : Fin (m.steps - n) ↦ m.stepMeasure := by rfl

/-- Pre-withdrawal holdings along the tail subgame starting from `\mathcal{X}(t_n^-) = x_n`. -/
noncomputable def TwoFundMarket.tailPreHoldings
    (m : TwoFundMarket) (n : ℕ) (Pn : TailControl m.steps n) (x_n : ℝ × ℝ) :
    Fin (m.steps - n + 1) → (Fin (m.steps - n) → StepShock) → ℝ × ℝ :=
  Fin.induction
    (fun _ ↦ x_n)
    (fun k prev ω ↦
      let x := prev ω
      let wPlus := portfolioWealth x - Pn.withdraw k.castSucc x
      let p := Pn.stockFrac k.castSucc x
      m.evolveHoldings (p * wPlus, (1 - p) * wPlus) (ω k))

theorem TwoFundMarket.tailPreHoldings_def
    (m : TwoFundMarket) (n : ℕ) (Pn : TailControl m.steps n) (x_n : ℝ × ℝ) :
    m.tailPreHoldings n Pn x_n =
      Fin.induction
        (fun _ ↦ x_n)
        (fun k prev ω ↦
          let x := prev ω
          let wPlus := portfolioWealth x - Pn.withdraw k.castSucc x
          let p := Pn.stockFrac k.castSucc x
          m.evolveHoldings (p * wPlus, (1 - p) * wPlus) (ω k)) := by rfl

@[simp, grind =] theorem TwoFundMarket.tailPreHoldings_zero
    (m : TwoFundMarket) (n : ℕ) (Pn : TailControl m.steps n) (x_n : ℝ × ℝ)
    (ω : Fin (m.steps - n) → StepShock) :
    m.tailPreHoldings n Pn x_n 0 ω = x_n := by rfl

@[simp, grind =] theorem TwoFundMarket.tailPreHoldings_succ
    (m : TwoFundMarket) (n : ℕ) (Pn : TailControl m.steps n) (x_n : ℝ × ℝ)
    (k : Fin (m.steps - n)) (ω : Fin (m.steps - n) → StepShock) :
    m.tailPreHoldings n Pn x_n k.succ ω =
      let x := m.tailPreHoldings n Pn x_n k.castSucc ω
      let wPlus := portfolioWealth x - Pn.withdraw k.castSucc x
      let p := Pn.stockFrac k.castSucc x
      m.evolveHoldings (p * wPlus, (1 - p) * wPlus) (ω k) := by rfl

/-- Terminal wealth `W_T` in the tail subgame starting at `t_n` from `x_n`. -/
noncomputable def TwoFundMarket.tailTerminalWealth
    (m : TwoFundMarket) (n : ℕ) (Pn : TailControl m.steps n) (x_n : ℝ × ℝ)
    (ω : Fin (m.steps - n) → StepShock) : ℝ :=
  let xLast := m.tailPreHoldings n Pn x_n (Fin.last (m.steps - n)) ω
  portfolioWealth xLast - Pn.withdraw (Fin.last (m.steps - n)) xLast

theorem TwoFundMarket.tailTerminalWealth_def
    (m : TwoFundMarket) (n : ℕ) (Pn : TailControl m.steps n) (x_n : ℝ × ℝ) :
    m.tailTerminalWealth n Pn x_n = fun ω ↦
      let xLast := m.tailPreHoldings n Pn x_n (Fin.last (m.steps - n)) ω
      portfolioWealth xLast - Pn.withdraw (Fin.last (m.steps - n)) xLast := by rfl

@[simp, grind =] theorem TwoFundMarket.tailTerminalWealth_apply
    (m : TwoFundMarket) (n : ℕ) (Pn : TailControl m.steps n) (x_n : ℝ × ℝ)
    (ω : Fin (m.steps - n) → StepShock) :
    m.tailTerminalWealth n Pn x_n ω =
      portfolioWealth (m.tailPreHoldings n Pn x_n (Fin.last (m.steps - n)) ω) -
        Pn.withdraw (Fin.last (m.steps - n))
          (m.tailPreHoldings n Pn x_n (Fin.last (m.steps - n)) ω) := by rfl

/-- Cumulative withdrawals `\sum_{i=n}^M \mathfrak{q}_i` in the tail subgame starting at `t_n`. -/
noncomputable def TwoFundMarket.tailTotalWithdrawals
    (m : TwoFundMarket) (n : ℕ) (Pn : TailControl m.steps n) (x_n : ℝ × ℝ)
    (ω : Fin (m.steps - n) → StepShock) : ℝ :=
  ∑ k : Fin (m.steps - n + 1), Pn.withdraw k (m.tailPreHoldings n Pn x_n k ω)

theorem TwoFundMarket.tailTotalWithdrawals_def
    (m : TwoFundMarket) (n : ℕ) (Pn : TailControl m.steps n) (x_n : ℝ × ℝ) :
    m.tailTotalWithdrawals n Pn x_n = fun ω ↦
      ∑ k : Fin (m.steps - n + 1), Pn.withdraw k (m.tailPreHoldings n Pn x_n k ω) := by rfl

@[simp, grind =] theorem TwoFundMarket.tailTotalWithdrawals_apply
    (m : TwoFundMarket) (n : ℕ) (Pn : TailControl m.steps n) (x_n : ℝ × ℝ)
    (ω : Fin (m.steps - n) → StepShock) :
    m.tailTotalWithdrawals n Pn x_n ω =
      ∑ k : Fin (m.steps - n + 1), Pn.withdraw k (m.tailPreHoldings n Pn x_n k ω) := by rfl

end Papers.arxiv_2502_16364
