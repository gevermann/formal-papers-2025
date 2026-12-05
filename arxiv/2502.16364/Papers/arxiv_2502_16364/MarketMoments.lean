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

public import Papers.arxiv_2502_16364.RiskFormulations

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.CompoundPoisson.Transforms
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Market Measure Properties and Compensated Jump-Diffusion Moments

This module establishes probability measure instances and single-step jump-diffusion moment and
compensated drift identities for the two-fund Kou jump-diffusion decumulation market of Peter A.
Forsyth and Yuying Li, *Risk Measures for DC Pension Plan Decumulation* (`arXiv:2502.16364v1`),
under standard Lean axioms:

1. **Probability measure instances**: probability-measure instances for `KouAsset.logJumpLaw`,
   `TwoFundMarket.stepMeasure`, `TwoFundMarket.trajectoryMeasure`, and
   `TwoFundMarket.tailTrajectoryMeasure`.
2. **Jump-diffusion moments and compensated drift**: mean relative jump excess identity, centered
   and correlated Wiener increment moments, positivity and integrability of single-step asset
   return multipliers, and exact expected one-step gross return identities verifying Lévy–Itô
   drift compensation.

## Main declarations

* `Papers.arxiv_2502_16364.KouAsset.isProbabilityMeasure_logJumpLaw`,
  `Papers.arxiv_2502_16364.KouAsset.instIsProbabilityMeasureLogJumpLaw`,
  `Papers.arxiv_2502_16364.TwoFundMarket.instIsProbabilityMeasureStepMeasure`,
  `Papers.arxiv_2502_16364.TwoFundMarket.instIsProbabilityMeasureTrajectoryMeasure`,
  `Papers.arxiv_2502_16364.TwoFundMarket.instIsProbabilityMeasureTailTrajectoryMeasure`
* `Papers.arxiv_2502_16364.KouAsset.integral_exp_sub_one_logJumpLaw`,
  `Papers.arxiv_2502_16364.TwoFundMarket.integral_stockWienerInc`,
  `Papers.arxiv_2502_16364.TwoFundMarket.integral_bondWienerInc`,
  `Papers.arxiv_2502_16364.TwoFundMarket.integral_mul_wienerInc`
* `Papers.arxiv_2502_16364.TwoFundMarket.stockStepMultiplier_pos`,
  `Papers.arxiv_2502_16364.TwoFundMarket.bondStepMultiplier_pos`,
  `Papers.arxiv_2502_16364.TwoFundMarket.integrable_stockStepMultiplier`,
  `Papers.arxiv_2502_16364.TwoFundMarket.integrable_bondStepMultiplier`,
  `Papers.arxiv_2502_16364.TwoFundMarket.integral_stockStepMultiplier`,
  `Papers.arxiv_2502_16364.TwoFundMarket.integral_bondStepMultiplier`

## Source correspondence

* `paper.tex` (`arXiv:2502.16364v1`):
  jump-diffusion asset dynamics and single-step return distributions.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_16364

/-! ### Probability measure instances -/

/-- The Kou double-exponential log-jump law of any `KouAsset` is a probability measure. -/
theorem KouAsset.isProbabilityMeasure_logJumpLaw (a : KouAsset) :
    IsProbabilityMeasure a.logJumpLaw := by
  rw [a.logJumpLaw_apply]
  exact isProbabilityMeasure_kouDoubleExpMeasure
    a.upProb_nonneg a.upProb_le_one a.upRate_pos a.downRate_pos

instance KouAsset.instIsProbabilityMeasureLogJumpLaw (a : KouAsset) :
    IsProbabilityMeasure a.logJumpLaw :=
  a.isProbabilityMeasure_logJumpLaw

instance TwoFundMarket.instIsProbabilityMeasureStepMeasure (m : TwoFundMarket) :
    IsProbabilityMeasure m.stepMeasure := by
  rw [m.stepMeasure_def]; infer_instance

instance TwoFundMarket.instIsProbabilityMeasureTrajectoryMeasure (m : TwoFundMarket) :
    IsProbabilityMeasure m.trajectoryMeasure := by
  rw [m.trajectoryMeasure_def]; infer_instance

instance TwoFundMarket.instIsProbabilityMeasureTailTrajectoryMeasure
    (m : TwoFundMarket) (n : ℕ) :
    IsProbabilityMeasure (m.tailTrajectoryMeasure n) := by
  rw [m.tailTrajectoryMeasure_def]; infer_instance

/-! ### Jump-diffusion moments and compensated drift -/

/-- Expected relative jump excess `E[exp Y - 1]` under `a.logJumpLaw` equals
`a.jumpMeanExcess`. -/
theorem KouAsset.integral_exp_sub_one_logJumpLaw (a : KouAsset) :
    ∫ y, (Real.exp y - 1) ∂a.logJumpLaw = a.jumpMeanExcess := by
  rw [a.logJumpLaw_apply, a.jumpMeanExcess_apply]
  exact integral_exp_sub_one_kouDoubleExpMeasure
    a.upProb_nonneg a.upProb_le_one a.one_lt_upRate a.downRate_pos

private theorem integrable_exp_compoundPoisson_logJumpLaw (a : KouAsset) (r : ℝ≥0) :
    Integrable Real.exp (TauCeti.Probability.compoundPoissonMeasure r a.logJumpLaw) := by
  have h1 : Integrable (fun y ↦ Real.exp (1 * (AddMonoidHom.id ℝ) y)) a.logJumpLaw := by
    rw [a.logJumpLaw_apply]
    simpa using integrable_exp_kouDoubleExpMeasure
      a.upProb_nonneg a.upProb_le_one a.one_lt_upRate a.downRate_pos
  simpa using TauCeti.Probability.integrable_exp_mul_compoundPoissonMeasure r measurable_id h1

private theorem integral_exp_compoundPoisson_logJumpLaw (a : KouAsset) (r : ℝ≥0) :
    ∫ y, Real.exp y ∂TauCeti.Probability.compoundPoissonMeasure r a.logJumpLaw =
      Real.exp ((r : ℝ) * a.jumpMeanExcess) := by
  have hint := integrable_exp_compoundPoisson_logJumpLaw a r
  have hmem : (1 : ℝ) ∈ integrableExpSet (AddMonoidHom.id ℝ)
      (TauCeti.Probability.compoundPoissonMeasure r a.logJumpLaw) := by
    change Integrable (fun y ↦ Real.exp (1 * y)) _; simpa using hint
  have hmgf := TauCeti.Probability.mgf_compoundPoissonMeasure r measurable_id hmem
  have hexp : Integrable Real.exp a.logJumpLaw := by
    rw [a.logJumpLaw_apply]
    exact integrable_exp_kouDoubleExpMeasure
      a.upProb_nonneg a.upProb_le_one a.one_lt_upRate a.downRate_pos
  have hmgf_base : mgf (AddMonoidHom.id ℝ) a.logJumpLaw 1 - 1 = a.jumpMeanExcess := by
    change (∫ y, Real.exp (1 * y) ∂a.logJumpLaw) - 1 = a.jumpMeanExcess
    simp only [one_mul]
    rw [← a.integral_exp_sub_one_logJumpLaw, integral_sub hexp (integrable_const 1),
      integral_const, probReal_univ, one_smul]
  have hmgf_cp : mgf (AddMonoidHom.id ℝ)
      (TauCeti.Probability.compoundPoissonMeasure r a.logJumpLaw) 1 =
      ∫ y, Real.exp y ∂TauCeti.Probability.compoundPoissonMeasure r a.logJumpLaw := by
    change (∫ y, Real.exp (1 * y) ∂_) = _; simp
  rw [← hmgf_cp, hmgf, hmgf_base]

private theorem integral_exp_mul_stdGaussian (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := by
  have h := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
  change (∫ x, Real.exp (t * x) ∂gaussianReal 0 1) = _ at h
  simpa using h

/-- Stock Wiener increment `ΔZ^s` has mean zero under `m.stepMeasure`. -/
theorem TwoFundMarket.integral_stockWienerInc (m : TwoFundMarket) :
    ∫ ξ, m.stockWienerInc ξ ∂m.stepMeasure = 0 := by
  rw [m.stepMeasure_def]
  simp_rw [m.stockWienerInc_apply]
  rw [integral_fun_fst (fun g : ℝ × ℝ ↦ Real.sqrt m.dt * g.1), probReal_univ, one_smul,
    integral_fun_fst (fun g₁ : ℝ ↦ Real.sqrt m.dt * g₁), probReal_univ, one_smul,
    integral_const_mul, integral_id_gaussianReal, mul_zero]

/-- Correlated bond Wiener increment `ΔZ^b` has mean zero under `m.stepMeasure`. -/
theorem TwoFundMarket.integral_bondWienerInc (m : TwoFundMarket) :
    ∫ ξ, m.bondWienerInc ξ ∂m.stepMeasure = 0 := by
  rw [m.stepMeasure_def]
  have hrew : ∀ ξ : StepShock, m.bondWienerInc ξ =
      (Real.sqrt m.dt * m.correlation) * ξ.1.1 +
        (Real.sqrt m.dt * Real.sqrt (1 - m.correlation ^ 2)) * ξ.1.2 := by
    intro ξ; rw [m.bondWienerInc_apply]; ring
  simp_rw [hrew]
  rw [integral_fun_fst (fun g : ℝ × ℝ ↦
      (Real.sqrt m.dt * m.correlation) * g.1 +
        (Real.sqrt m.dt * Real.sqrt (1 - m.correlation ^ 2)) * g.2),
    probReal_univ, one_smul]
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have h1 : Integrable (fun g : ℝ × ℝ ↦ (Real.sqrt m.dt * m.correlation) * g.1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    simpa [Function.comp_def] using
      (hid.const_mul (Real.sqrt m.dt * m.correlation)).comp_fst (ν := gaussianReal 0 1)
  have h2 : Integrable
      (fun g : ℝ × ℝ ↦ (Real.sqrt m.dt * Real.sqrt (1 - m.correlation ^ 2)) * g.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    simpa [Function.comp_def] using
      (hid.const_mul (Real.sqrt m.dt * Real.sqrt (1 - m.correlation ^ 2))).comp_snd
        (μ := gaussianReal 0 1)
  rw [integral_add h1 h2,
    integral_fun_fst (fun x : ℝ ↦ (Real.sqrt m.dt * m.correlation) * x),
    integral_fun_snd (fun y : ℝ ↦ (Real.sqrt m.dt * Real.sqrt (1 - m.correlation ^ 2)) * y),
    probReal_univ, one_smul, one_smul, integral_const_mul, integral_const_mul,
    integral_id_gaussianReal, mul_zero, mul_zero, add_zero]

/-- Covariance of stock and bond Wiener increments over one rebalancing step equals
`ρ_{sb} Δt`. -/
theorem TwoFundMarket.integral_mul_wienerInc (m : TwoFundMarket) :
    ∫ ξ, m.stockWienerInc ξ * m.bondWienerInc ξ ∂m.stepMeasure = m.correlation * m.dt := by
  rw [m.stepMeasure_def]
  have hsq : Real.sqrt m.dt * Real.sqrt m.dt = m.dt := Real.mul_self_sqrt m.dt_pos.le
  have hrew : ∀ ξ : StepShock, m.stockWienerInc ξ * m.bondWienerInc ξ =
      m.dt * m.correlation * ξ.1.1 ^ 2 +
        (m.dt * Real.sqrt (1 - m.correlation ^ 2) * ξ.1.1) * ξ.1.2 := by
    intro ξ; rw [m.stockWienerInc_apply, m.bondWienerInc_apply]
    calc (Real.sqrt m.dt * ξ.1.1) *
          (Real.sqrt m.dt * (m.correlation * ξ.1.1 + Real.sqrt (1 - m.correlation ^ 2) * ξ.1.2))
      _ = (Real.sqrt m.dt * Real.sqrt m.dt) *
            (m.correlation * ξ.1.1 ^ 2 +
              Real.sqrt (1 - m.correlation ^ 2) * ξ.1.1 * ξ.1.2) := by
          ring
      _ = _ := by rw [hsq]; ring
  simp_rw [hrew]
  rw [integral_fun_fst (fun g : ℝ × ℝ ↦
      m.dt * m.correlation * g.1 ^ 2 + (m.dt * Real.sqrt (1 - m.correlation ^ 2) * g.1) * g.2),
    probReal_univ, one_smul]
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have h1 : Integrable (fun g : ℝ × ℝ ↦ m.dt * m.correlation * g.1 ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    simpa [Function.comp_def] using
      (hsq_int.const_mul (m.dt * m.correlation)).comp_fst (ν := gaussianReal 0 1)
  have h2 : Integrable
      (fun g : ℝ × ℝ ↦ (m.dt * Real.sqrt (1 - m.correlation ^ 2) * g.1) * g.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (hid.const_mul (m.dt * Real.sqrt (1 - m.correlation ^ 2))).mul_prod hid
  have hsq_val : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  rw [integral_add h1 h2,
    integral_fun_fst (fun x : ℝ ↦ m.dt * m.correlation * x ^ 2), probReal_univ, one_smul,
    integral_prod_mul (fun x : ℝ ↦ m.dt * Real.sqrt (1 - m.correlation ^ 2) * x)
      (fun y : ℝ ↦ y),
    integral_const_mul, hsq_val, integral_id_gaussianReal, mul_zero, add_zero, mul_one,
    mul_comm]

/-- Single-step stock return multiplier is strictly positive for every shock `ξ`. -/
theorem TwoFundMarket.stockStepMultiplier_pos (m : TwoFundMarket) (ξ : StepShock) :
    0 < m.stockStepMultiplier ξ := by
  rw [m.stockStepMultiplier_apply]; exact Real.exp_pos _

/-- Single-step bond return multiplier is strictly positive for every `bPost` and shock `ξ`. -/
theorem TwoFundMarket.bondStepMultiplier_pos (m : TwoFundMarket) (bPost : ℝ) (ξ : StepShock) :
    0 < m.bondStepMultiplier bPost ξ := by
  rw [m.bondStepMultiplier_apply]; exact Real.exp_pos _

private theorem stepMeasure_exp_prod_integrable (m : TwoFundMarket) (c a₁ a₂ : ℝ)
    {h₁ h₂ : ℝ → ℝ}
    (hh₁ : Integrable h₁
      (TauCeti.Probability.compoundPoissonMeasure (m.stock.jumpIntensity * m.dtNNReal)
        m.stock.logJumpLaw))
    (hh₂ : Integrable h₂
      (TauCeti.Probability.compoundPoissonMeasure (m.bond.jumpIntensity * m.dtNNReal)
        m.bond.logJumpLaw)) :
    Integrable
      (fun ξ : StepShock ↦
        (Real.exp c * (Real.exp (a₁ * ξ.1.1) * Real.exp (a₂ * ξ.1.2))) * (h₁ ξ.2.1 * h₂ ξ.2.2))
      m.stepMeasure := by
  rw [m.stepMeasure_def]
  exact (((integrable_exp_mul_gaussianReal a₁).mul_prod
    (integrable_exp_mul_gaussianReal a₂)).const_mul (Real.exp c)).mul_prod (hh₁.mul_prod hh₂)

/-- Single-step stock return multiplier is integrable under `m.stepMeasure`. -/
theorem TwoFundMarket.integrable_stockStepMultiplier (m : TwoFundMarket) :
    Integrable m.stockStepMultiplier m.stepMeasure := by
  let c := (m.stock.drift - (m.stock.jumpIntensity : ℝ) * m.stock.jumpMeanExcess -
      m.stock.volatility ^ 2 / 2) * m.dt
  let a₁ := m.stock.volatility * Real.sqrt m.dt
  have hrew : m.stockStepMultiplier = fun ξ : StepShock ↦
      (Real.exp c * (Real.exp (a₁ * ξ.1.1) * Real.exp (0 * ξ.1.2))) *
        (Real.exp ξ.2.1 * (1 : ℝ)) := by
    ext ξ; rw [m.stockStepMultiplier_apply, m.stockWienerInc_apply]
    simp only [zero_mul, Real.exp_zero, mul_one, ← Real.exp_add]; congr 1; ring
  rw [hrew]
  exact stepMeasure_exp_prod_integrable m c a₁ 0
    (integrable_exp_compoundPoisson_logJumpLaw m.stock _) (integrable_const 1)

/-- Single-step bond return multiplier is integrable under `m.stepMeasure`. -/
theorem TwoFundMarket.integrable_bondStepMultiplier (m : TwoFundMarket) (bPost : ℝ) :
    Integrable (m.bondStepMultiplier bPost) m.stepMeasure := by
  let spread := if bPost < 0 then m.borrowingSpread else 0
  let c := (m.bond.drift - (m.bond.jumpIntensity : ℝ) * m.bond.jumpMeanExcess + spread -
      m.bond.volatility ^ 2 / 2) * m.dt
  let a₁ := m.bond.volatility * Real.sqrt m.dt * m.correlation
  let a₂ := m.bond.volatility * Real.sqrt m.dt * Real.sqrt (1 - m.correlation ^ 2)
  have hrew : m.bondStepMultiplier bPost = fun ξ : StepShock ↦
      (Real.exp c * (Real.exp (a₁ * ξ.1.1) * Real.exp (a₂ * ξ.1.2))) *
        ((1 : ℝ) * Real.exp ξ.2.2) := by
    ext ξ; rw [m.bondStepMultiplier_apply, m.bondWienerInc_apply]
    simp only [one_mul, ← Real.exp_add]; congr 1; ring
  rw [hrew]
  exact stepMeasure_exp_prod_integrable m c a₁ a₂ (integrable_const 1)
    (integrable_exp_compoundPoisson_logJumpLaw m.bond _)

/-- Expected single-step stock return multiplier equals `exp(μ^s Δt)`. -/
theorem TwoFundMarket.integral_stockStepMultiplier (m : TwoFundMarket) :
    ∫ ξ, m.stockStepMultiplier ξ ∂m.stepMeasure = Real.exp (m.stock.drift * m.dt) := by
  let c := (m.stock.drift - (m.stock.jumpIntensity : ℝ) * m.stock.jumpMeanExcess -
      m.stock.volatility ^ 2 / 2) * m.dt
  let a₁ := m.stock.volatility * Real.sqrt m.dt
  have hrew : ∀ ξ : StepShock, m.stockStepMultiplier ξ =
      (Real.exp c * (Real.exp (a₁ * ξ.1.1) * Real.exp (0 * ξ.1.2))) *
        (Real.exp ξ.2.1 * (1 : ℝ)) := by
    intro ξ; rw [m.stockStepMultiplier_apply, m.stockWienerInc_apply]
    simp only [zero_mul, Real.exp_zero, mul_one, ← Real.exp_add]; congr 1; ring
  simp_rw [hrew]
  rw [m.stepMeasure_def,
    integral_prod_mul
      (fun g : ℝ × ℝ ↦ Real.exp c * (Real.exp (a₁ * g.1) * Real.exp (0 * g.2)))
      (fun j : ℝ × ℝ ↦ Real.exp j.1 * (1 : ℝ)),
    integral_const_mul,
    integral_prod_mul (fun x : ℝ ↦ Real.exp (a₁ * x)) (fun y : ℝ ↦ Real.exp (0 * y)),
    integral_prod_mul Real.exp (fun _ : ℝ ↦ (1 : ℝ)),
    integral_exp_mul_stdGaussian a₁, integral_exp_mul_stdGaussian 0,
    integral_exp_compoundPoisson_logJumpLaw m.stock (m.stock.jumpIntensity * m.dtNNReal),
    integral_const, probReal_univ, one_smul]
  have hsq : (Real.sqrt m.dt) ^ 2 = m.dt := Real.sq_sqrt m.dt_pos.le
  have ha₁ : a₁ ^ 2 / 2 = m.stock.volatility ^ 2 * m.dt / 2 := by
    dsimp [a₁]; rw [mul_pow, hsq]
  simp only [NNReal.coe_mul, m.coe_dtNNReal, zero_pow (by positivity : 2 ≠ 0), zero_div,
    Real.exp_zero, mul_one, ha₁, ← Real.exp_add]
  congr 1; dsimp [c]; ring

/-- Expected single-step bond return multiplier equals
`exp((μ^b + μ_c^b 1_{bPost < 0}) Δt)`. -/
theorem TwoFundMarket.integral_bondStepMultiplier (m : TwoFundMarket) (bPost : ℝ) :
    ∫ ξ, m.bondStepMultiplier bPost ξ ∂m.stepMeasure =
      Real.exp ((m.bond.drift + if bPost < 0 then m.borrowingSpread else 0) * m.dt) := by
  let spread := if bPost < 0 then m.borrowingSpread else 0
  let c := (m.bond.drift - (m.bond.jumpIntensity : ℝ) * m.bond.jumpMeanExcess + spread -
      m.bond.volatility ^ 2 / 2) * m.dt
  let a₁ := m.bond.volatility * Real.sqrt m.dt * m.correlation
  let a₂ := m.bond.volatility * Real.sqrt m.dt * Real.sqrt (1 - m.correlation ^ 2)
  have hrew : ∀ ξ : StepShock, m.bondStepMultiplier bPost ξ =
      (Real.exp c * (Real.exp (a₁ * ξ.1.1) * Real.exp (a₂ * ξ.1.2))) *
        ((1 : ℝ) * Real.exp ξ.2.2) := by
    intro ξ; rw [m.bondStepMultiplier_apply, m.bondWienerInc_apply]
    simp only [one_mul, ← Real.exp_add]; congr 1; ring
  simp_rw [hrew]
  rw [m.stepMeasure_def,
    integral_prod_mul
      (fun g : ℝ × ℝ ↦ Real.exp c * (Real.exp (a₁ * g.1) * Real.exp (a₂ * g.2)))
      (fun j : ℝ × ℝ ↦ (1 : ℝ) * Real.exp j.2),
    integral_const_mul,
    integral_prod_mul (fun x : ℝ ↦ Real.exp (a₁ * x)) (fun y : ℝ ↦ Real.exp (a₂ * y)),
    integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) Real.exp,
    integral_exp_mul_stdGaussian a₁, integral_exp_mul_stdGaussian a₂,
    integral_exp_compoundPoisson_logJumpLaw m.bond (m.bond.jumpIntensity * m.dtNNReal),
    integral_const, probReal_univ, one_smul, one_mul]
  have hdt : (Real.sqrt m.dt) ^ 2 = m.dt := Real.sq_sqrt m.dt_pos.le
  have hρ : 0 ≤ 1 - m.correlation ^ 2 := by
    nlinarith [m.neg_one_le_correlation, m.correlation_le_one]
  have hρsq : (Real.sqrt (1 - m.correlation ^ 2)) ^ 2 = 1 - m.correlation ^ 2 := Real.sq_sqrt hρ
  have ha : a₁ ^ 2 / 2 + a₂ ^ 2 / 2 = m.bond.volatility ^ 2 * m.dt / 2 := by
    dsimp [a₁, a₂]; rw [mul_pow, mul_pow, mul_pow, mul_pow, hdt, hρsq]; ring
  simp only [NNReal.coe_mul, m.coe_dtNNReal, ← Real.exp_add]
  congr 1
  calc c + (a₁ ^ 2 / 2 + a₂ ^ 2 / 2) +
        (m.bond.jumpIntensity : ℝ) * m.dt * m.bond.jumpMeanExcess
    _ = c + m.bond.volatility ^ 2 * m.dt / 2 +
          (m.bond.jumpIntensity : ℝ) * m.dt * m.bond.jumpMeanExcess := by rw [ha]
    _ = (m.bond.drift + spread) * m.dt := by dsimp [c]; ring

end Papers.arxiv_2502_16364
