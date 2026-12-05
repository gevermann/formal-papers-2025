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

public import Papers.arxiv_2502_16364.CrspWitness
public import Papers.arxiv_2502_16364.ParetoEquivalence
public import Papers.arxiv_2502_16364.SolventWitness
import TauCeti.Probability.Distributions.CompoundPoisson.Transforms

/-!
# Converse `EW-LS` to `EW-ES` Equivalence, Frontier Identities, and Stabilization

This module establishes the converse equivalence between `EW-LS` and `EW-ES`, the full Pareto
optimal-control frontier identity under shortfall-probability invertibility, calibrated market
witnesses, sharpness of the continuity-in-distribution hypothesis, and extremal stock-bond
selection under terminal wealth stabilization for Peter A. Forsyth and Yuying Li, *Risk Measures
for DC Pension Plan Decumulation* (`arXiv:2502.16364v1`), under standard Lean axioms:

1. **Converse equivalence and frontier identity**: under `AssumptionAlphaInvertibleAt` on
   `restrictedLsDomain` and atomlessness (`NullSingletonClass`) of optimal `EW-ES` wealth laws,
   every optimal `EW-LS` strategy solves `EW-ES` at `(α^*, α^* \hat{κ})`
   (`TwoFundMarket.prop_ew_ls`), yielding `optimalEsControlSet = optimalRestrictedLsControlSet`
   (`TwoFundMarket.corollary_2`).
2. **Calibrated market frontier identities**: instantiation on the borrowing witness
   `crspOneStepMarket` and the solvent selection witness `solventSelectionMarket`, together with
   explicit parameter-domain and control membership/non-membership witnesses.
3. **Atomic sharpness counterexample**: deterministic one-step market `detOneStepMarket` whose
   terminal wealth law is `Measure.dirac 1`, showing `NullSingletonClass` cannot be dropped for
   the `VaR` shortfall identity (`atomic_probShortfall_ne_alpha_counterexample`).
4. **Terminal stabilization**: in a one-step zero-shortfall market with `μ_b < μ_s` and
   `qMin = qMax < W₀⁻`, any `EW-LS` optimizer selects `100%` bonds for `ε < 0` and `100%` stocks
   for `0 < ε` (`TwoFundMarket.stabilization_selects_extremal_stockFrac`), witnessed on
   `highWealthDetMarket`.

## Main declarations (in `namespace Papers.arxiv_2502_16364`)

* `TwoFundMarket.prop_ew_ls`, `TwoFundMarket.corollary_2`
* `crspOneStepMarket_frontier_identity`, `crspOneStepMarket_neg15_30_solvesEwEs`,
  `crspOneStepMarket_bengen40_mem_optimalEsControlSet`
* `solventSelectionMarket_frontier_identity`, `solventSelectionMarket_70_1_solvesEwEs`,
  `solventSelectionMarket_bengen30_mem_optimalEsControlSet`,
  `solventSelectionMarket_bengen40_not_mem_optimalRestrictedLsControlSet`,
  `solventSelectionMarket_bengen40_not_mem_optimalEsControlSet`
* `detOneStepMarket`, `atomic_probShortfall_ne_alpha_counterexample`
* `TwoFundMarket.stabilization_selects_extremal_stockFrac`, `highWealthDetMarket`,
  `highWealthDetMarket_stabilization_neg`, `highWealthDetMarket_stabilization_pos`

## Source correspondence

* `paper.tex` (`arXiv:2502.16364v1`):
  converse `EW-LS` to `EW-ES` equivalence, Pareto optimal-control frontier
  identity, quantile shortfall sharpness, and
  terminal wealth stabilization behavior.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_16364

/-! ### Converse `EW-LS` to `EW-ES` equivalence and Pareto frontier identity -/

/-- Converse equivalence: under `AssumptionAlphaInvertibleAt` at
`(Wbar, κHat) ∈ m.restrictedLsDomain x₀ ε` and `NullSingletonClass` for optimal `EW-ES` wealth
laws at `(α^*, α^* κHat)`, any solution `Pstar` of `EW-LS_{t_0}(Wbar, κHat)` solves
`EW-ES_{t_0}(α^*, α^* κHat)` with `(α^*, α^* κHat) ∈ esParamDomain`. -/
theorem TwoFundMarket.prop_ew_ls
    {m : TwoFundMarket} {x₀ : ℝ × ℝ} {ε Wbar κHat : ℝ}
    (hp : (Wbar, κHat) ∈ m.restrictedLsDomain x₀ ε)
    (hinv : m.AssumptionAlphaInvertibleAt x₀ ε Wbar κHat)
    {Pstar : FeedbackControl m.steps}
    (hP : m.SolvesEwLs x₀ ε Wbar κHat Pstar)
    (hNull : ∀ Q,
      m.SolvesEwEs x₀ ε (m.optimalShortfallProb x₀ ε κHat Wbar)
        (m.optimalShortfallProb x₀ ε κHat Wbar * κHat) Q →
        NullSingletonClass (m.trajectoryMeasure.map (m.terminalWealth Q x₀))) :
    (m.optimalShortfallProb x₀ ε κHat Wbar,
        m.optimalShortfallProb x₀ ε κHat Wbar * κHat) ∈ esParamDomain ∧
      m.SolvesEwEs x₀ ε (m.optimalShortfallProb x₀ ε κHat Wbar)
        (m.optimalShortfallProb x₀ ε κHat Wbar * κHat) Pstar := by
  let αstar := m.optimalShortfallProb x₀ ε κHat Wbar
  rw [m.mem_restrictedLsDomain_iff] at hp
  obtain ⟨hα0, hα1, hκHat⟩ := hp
  have hακ : (αstar, αstar * κHat) ∈ esParamDomain := by
    rw [mem_esParamDomain_iff]
    exact ⟨hα0, hα1, mul_pos hα0 hκHat⟩
  refine ⟨hακ, ?_⟩
  obtain ⟨Wstar, hWstar⟩ := m.exists_solvesOuterVar x₀ ε hακ
  rw [m.assumptionAlphaInvertibleAt_iff] at hinv
  obtain ⟨hwd, hinj⟩ := hinv
  obtain ⟨Q, hQ_ls⟩ := ((m.alphaStarWellDefined_iff x₀ ε κHat).mp hwd Wstar).1
  have hκdiv : αstar * κHat / αstar = κHat := mul_div_cancel_left₀ κHat hα0.ne'
  have hQ_ls' : m.SolvesEwLs x₀ ε Wstar (αstar * κHat / αstar) Q := by rwa [hκdiv]
  have hQ_es : m.SolvesEwEs x₀ ε αstar (αstar * κHat) Q := (m.prop_time_ii hακ hWstar hQ_ls').1
  have hprob : m.probShortfall x₀ Wstar Q = αstar :=
    (m.probShortfall_of_solvesOuterVar_of_solvesEwLs hακ hWstar hQ_ls' (hNull Q hQ_es)).1
  have hopt_eq : m.optimalShortfallProb x₀ ε κHat Wstar = αstar :=
    (m.optimalShortfallProb_eq_of_alphaStarWellDefined hwd hQ_ls).trans hprob
  have hWstar_mem : (Wstar, κHat) ∈ m.restrictedLsDomain x₀ ε := by
    rw [m.mem_restrictedLsDomain_iff]
    exact ⟨hopt_eq.symm ▸ hα0, hopt_eq.symm ▸ hα1, hκHat⟩
  have heq_W : Wstar = Wbar := by
    by_contra hne
    exact hinj Wstar hne hWstar_mem hopt_eq
  have hWbar : m.SolvesOuterVar x₀ ε αstar (αstar * κHat) Wbar := by rwa [heq_W] at hWstar
  have hP' : m.SolvesEwLs x₀ ε Wbar (αstar * κHat / αstar) Pstar := by rwa [hκdiv]
  exact (m.prop_time_ii hακ hWbar hP').1

/-- Frontier set identity: under global `AlphaStarWellDefined`,
invertibility on `restrictedLsDomain`, and `NullSingletonClass` of admissible wealth laws,
the optimal `EW-ES` control set equals the restricted optimal `EW-LS` control set. -/
theorem TwoFundMarket.corollary_2
    {m : TwoFundMarket} {x₀ : ℝ × ℝ} {ε : ℝ}
    (hwd : ∀ κHat : ℝ, 0 < κHat → m.AlphaStarWellDefined x₀ ε κHat)
    (hinv : ∀ p ∈ m.restrictedLsDomain x₀ ε,
      m.AssumptionAlphaInvertibleAt x₀ ε p.1 p.2)
    (hns : ∀ P ∈ m.admissibleControls,
      NullSingletonClass (m.trajectoryMeasure.map (m.terminalWealth P x₀))) :
    m.optimalEsControlSet x₀ ε = m.optimalRestrictedLsControlSet x₀ ε := by
  refine subset_antisymm (m.optimalEsControlSet_subset_optimalRestrictedLsControlSet hwd hns) ?_
  intro P hP
  rw [m.mem_optimalRestrictedLsControlSet_iff] at hP
  obtain ⟨⟨Wbar, κHat⟩, hp, hsol⟩ := hP
  obtain ⟨hακ, hes⟩ := m.prop_ew_ls hp (hinv _ hp) hsol fun Q hQ ↦
    hns Q ((m.solvesEwEs_iff x₀ ε _ _ Q).mp hQ).1
  rw [m.mem_optimalEsControlSet_iff]
  exact ⟨⟨_, _⟩, hακ, hes⟩

/-! ### Calibrated market frontier identities and non-vacuity witnesses -/

/-- Exact `EW-ES` / `EW-LS` optimal-control frontier identity for `crspOneStepMarket` at
insolvent initial holdings `(10, 10)` for every stabilization parameter `ε`. -/
theorem crspOneStepMarket_frontier_identity (ε : ℝ) :
    crspOneStepMarket.optimalEsControlSet (10, 10) ε =
      crspOneStepMarket.optimalRestrictedLsControlSet (10, 10) ε :=
  crspOneStepMarket.corollary_2
    (fun κHat _ ↦ crspOneStepMarket_alphaStarWellDefined ε κHat)
    (fun _ hp ↦ crspOneStepMarket_assumptionAlphaInvertibleAt ε hp)
    (fun _ hP ↦ (crspOneStepMarket_integrable_and_nullSingletonClass_terminalWealth hP).2)

/-- Joint `restrictedLsDomain` and `esParamDomain` witness for `crspOneStepMarket` at `(-15, 30)`
with stabilization `ε = -1e-4` and optimal Bengen control `bengenControl crspOneStepMarket 40`. -/
theorem crspOneStepMarket_neg15_30_solvesEwEs :
    ((-15 : ℝ), (30 : ℝ)) ∈ crspOneStepMarket.restrictedLsDomain (10, 10) (-1e-4) ∧
      (crspOneStepMarket.optimalShortfallProb (10, 10) (-1e-4) 30 (-15),
          crspOneStepMarket.optimalShortfallProb (10, 10) (-1e-4) 30 (-15) * 30) ∈
        esParamDomain ∧
      crspOneStepMarket.SolvesEwEs (10, 10) (-1e-4)
        (crspOneStepMarket.optimalShortfallProb (10, 10) (-1e-4) 30 (-15))
        (crspOneStepMarket.optimalShortfallProb (10, 10) (-1e-4) 30 (-15) * 30)
        (bengenControl crspOneStepMarket 40) := by
  have hp := crspOneStepMarket_neg15_30_mem_restrictedLsDomain
  obtain ⟨hακ, hes⟩ := crspOneStepMarket.prop_ew_ls hp
    (crspOneStepMarket_assumptionAlphaInvertibleAt (-1e-4) hp)
    (crspOneStepMarket_bengen40_solvesEwLs (-1e-4) (-15) 30)
    (fun Q hQ ↦ (crspOneStepMarket_integrable_and_nullSingletonClass_terminalWealth
      ((crspOneStepMarket.solvesEwEs_iff _ _ _ _ Q).mp hQ).1).2)
  exact ⟨hp, hακ, hes⟩

/-- In the borrowing regime `(10, 10)` of `crspOneStepMarket`, `bengenControl crspOneStepMarket
40` belongs to the optimal `EW-ES` control set at `ε = -1e-4`. -/
theorem crspOneStepMarket_bengen40_mem_optimalEsControlSet :
    bengenControl crspOneStepMarket 40 ∈
      crspOneStepMarket.optimalEsControlSet (10, 10) (-1e-4) := by
  rw [crspOneStepMarket_frontier_identity (-1e-4),
    crspOneStepMarket.mem_optimalRestrictedLsControlSet_iff]
  exact ⟨((-15 : ℝ), (30 : ℝ)), crspOneStepMarket_neg15_30_mem_restrictedLsDomain,
    crspOneStepMarket_bengen40_solvesEwLs (-1e-4) (-15) 30⟩

/-- Exact `EW-ES` / `EW-LS` optimal-control frontier identity for `solventSelectionMarket` at
solvent holdings `(50, 50)` and `ε = 1`. -/
theorem solventSelectionMarket_frontier_identity :
    solventSelectionMarket.optimalEsControlSet (50, 50) 1 =
      solventSelectionMarket.optimalRestrictedLsControlSet (50, 50) 1 :=
  solventSelectionMarket.corollary_2
    (fun _ hκ ↦ solventSelectionMarket_alphaStarWellDefined hκ.le)
    (fun _ hp ↦ solventSelectionMarket_assumptionAlphaInvertibleAt hp)
    (fun _ hP ↦ solventSelectionMarket_nullSingletonClass_map_terminalWealth hP)

private theorem solvent_bengen30_solvesEwLs_70_1 :
    solventSelectionMarket.SolvesEwLs (50, 50) 1 70 1
      (bengenControl solventSelectionMarket 30) := by
  rw [solventSelectionMarket_solvesEwLs_iff 70 zero_le_one]
  refine ⟨bengenControl_mem_admissibleControls solventSelectionMarket 30, ?_⟩
  rw [bengenControl_withdraw, portfolioWealth_apply]
  norm_num

/-- Joint `restrictedLsDomain` and `esParamDomain` witness for `solventSelectionMarket` at
`(70, 1)` with `ε = 1` and optimal Bengen control `bengenControl solventSelectionMarket 30`. -/
theorem solventSelectionMarket_70_1_solvesEwEs :
    ((70 : ℝ), (1 : ℝ)) ∈ solventSelectionMarket.restrictedLsDomain (50, 50) 1 ∧
      (solventSelectionMarket.optimalShortfallProb (50, 50) 1 1 70,
          solventSelectionMarket.optimalShortfallProb (50, 50) 1 1 70 * 1) ∈
        esParamDomain ∧
      solventSelectionMarket.SolvesEwEs (50, 50) 1
        (solventSelectionMarket.optimalShortfallProb (50, 50) 1 1 70)
        (solventSelectionMarket.optimalShortfallProb (50, 50) 1 1 70 * 1)
        (bengenControl solventSelectionMarket 30) := by
  have hp := solventSelectionMarket_70_1_mem_restrictedLsDomain
  obtain ⟨hακ, hes⟩ := solventSelectionMarket.prop_ew_ls hp
    (solventSelectionMarket_assumptionAlphaInvertibleAt hp)
    solvent_bengen30_solvesEwLs_70_1
    (fun Q hQ ↦ solventSelectionMarket_nullSingletonClass_map_terminalWealth
      ((solventSelectionMarket.solvesEwEs_iff _ _ _ _ Q).mp hQ).1)
  exact ⟨hp, hακ, hes⟩

/-- In the solvent market `solventSelectionMarket`, `bengenControl solventSelectionMarket 30`
belongs to `optimalEsControlSet (50, 50) 1`. -/
theorem solventSelectionMarket_bengen30_mem_optimalEsControlSet :
    bengenControl solventSelectionMarket 30 ∈
      solventSelectionMarket.optimalEsControlSet (50, 50) 1 := by
  rw [solventSelectionMarket_frontier_identity,
    solventSelectionMarket.mem_optimalRestrictedLsControlSet_iff]
  exact ⟨((70 : ℝ), (1 : ℝ)), solventSelectionMarket_70_1_mem_restrictedLsDomain,
    solvent_bengen30_solvesEwLs_70_1⟩

/-- In `solventSelectionMarket` at `(50, 50)` and `ε = 1`, the over-withdrawing Bengen benchmark
`bengenControl solventSelectionMarket 40` does not lie in `optimalRestrictedLsControlSet`. -/
theorem solventSelectionMarket_bengen40_not_mem_optimalRestrictedLsControlSet :
    bengenControl solventSelectionMarket 40 ∉
      solventSelectionMarket.optimalRestrictedLsControlSet (50, 50) 1 := by
  rw [solventSelectionMarket.mem_optimalRestrictedLsControlSet_iff]
  rintro ⟨⟨Wbar, κHat⟩, hp, hsol⟩
  have hκ : 0 < κHat := (solventSelectionMarket_mem_restrictedLsDomain_iff Wbar κHat).mp hp |>.2
  exact (solventSelectionMarket_bengen40_not_solvesEwLs Wbar hκ.le).2 hsol

/-- By the frontier identity, `bengenControl solventSelectionMarket 40` is excluded from
`optimalEsControlSet (50, 50) 1`. -/
theorem solventSelectionMarket_bengen40_not_mem_optimalEsControlSet :
    bengenControl solventSelectionMarket 40 ∉
      solventSelectionMarket.optimalEsControlSet (50, 50) 1 := by
  rw [solventSelectionMarket_frontier_identity]
  exact solventSelectionMarket_bengen40_not_mem_optimalRestrictedLsControlSet

/-! ### Atomic sharpness counterexample for `NullSingletonClass` -/

private theorem ae_jump_zero_of_jumpIntensity_eq_zero
    {m : TwoFundMarket} (hs : m.stock.jumpIntensity = 0) (hb : m.bond.jumpIntensity = 0) :
    ∀ᵐ ω ∂m.trajectoryMeasure, (ω ⟨0, m.steps_pos⟩).2 = (0, 0) := by
  have hmp : MeasurePreserving (fun ω : Fin m.steps → StepShock ↦ ω ⟨0, m.steps_pos⟩)
      m.trajectoryMeasure m.stepMeasure := by
    rw [m.trajectoryMeasure_def]
    exact measurePreserving_eval (fun _ : Fin m.steps ↦ m.stepMeasure) ⟨0, m.steps_pos⟩
  have hstep : m.stepMeasure {ξ : StepShock | ξ.2 ≠ (0, 0)} = 0 := by
    rw [show {ξ : StepShock | ξ.2 ≠ (0, 0)} = Set.univ ×ˢ ({((0 : ℝ), (0 : ℝ))}ᶜ) by
        ext ⟨_, _⟩; simp,
      m.stepMeasure_def, Measure.prod_prod]
    simp only [hs, hb, zero_mul, TauCeti.Probability.compoundPoissonMeasure_zero,
      Measure.dirac_prod_dirac, Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    simp
  rw [ae_iff]
  have hmeas : MeasurableSet {ξ : StepShock | ξ.2 ≠ (0, 0)} :=
    (measurableSet_singleton (0, 0)).compl.preimage measurable_snd
  have hmap := Measure.map_apply (μ := m.trajectoryMeasure) hmp.measurable hmeas
  rw [hmp.map_eq, hstep] at hmap
  exact hmap.symm

/-- Deterministic one-step market with zero drift, zero volatility, zero jump intensity, and
zero withdrawal bounds, witnessing sharpness of the `NullSingletonClass` continuity hypothesis. -/
@[expose]
noncomputable def detOneStepMarket : TwoFundMarket :=
  { stock :=
      { drift := 0, volatility := 0, jumpIntensity := 0, upProb := 1 / 2, upRate := 2
        downRate := 1, volatility_nonneg := le_rfl, upProb_nonneg := by norm_num
        upProb_le_one := by norm_num, one_lt_upRate := by norm_num, downRate_pos := zero_lt_one }
    bond :=
      { drift := 0, volatility := 0, jumpIntensity := 0, upProb := 1 / 2, upRate := 2
        downRate := 1, volatility_nonneg := le_rfl, upProb_nonneg := by norm_num
        upProb_le_one := by norm_num, one_lt_upRate := by norm_num, downRate_pos := zero_lt_one }
    borrowingSpread := 0, correlation := 0, horizon := 1, steps := 1, qMin := 0, qMax := 0
    neg_one_le_correlation := by norm_num, correlation_le_one := zero_le_one
    horizon_pos := zero_lt_one, steps_pos := zero_lt_one, qMin_le_qMax := le_rfl }

@[simp] theorem detOneStepMarket_steps : detOneStepMarket.steps = 1 := rfl
@[simp] theorem detOneStepMarket_qMin : detOneStepMarket.qMin = 0 := rfl
@[simp] theorem detOneStepMarket_qMax : detOneStepMarket.qMax = 0 := rfl

private theorem detOneStepMarket_terminalWealth_ae :
    detOneStepMarket.terminalWealth (bengenControl detOneStepMarket 0) (0, 1) =ᵐ[
      detOneStepMarket.trajectoryMeasure] fun _ ↦ (1 : ℝ) := by
  have hP := bengenControl_mem_admissibleControls detOneStepMarket 0
  have hq : (bengenControl detOneStepMarket 0).withdraw 0 (0, 1) = 0 := by
    rw [bengenControl_withdraw, portfolioWealth_apply]; norm_num
  have hp : (bengenControl detOneStepMarket 0).stockFrac 0 (0, 1) = 1 / 2 := by
    rw [bengenControl_stockFrac, hq, portfolioWealth_apply]; norm_num
  filter_upwards [ae_jump_zero_of_jumpIntensity_eq_zero rfl rfl] with ω hj
  have hj1 : (ω ⟨0, detOneStepMarket.steps_pos⟩).2.1 = 0 := by rw [hj]
  have hj2 : (ω ⟨0, detOneStepMarket.steps_pos⟩).2.2 = 0 := by rw [hj]
  rw [detOneStepMarket.terminalWealth_of_steps_eq_one rfl hP (0, 1) ω,
    rebalanceHoldings_apply, postWithdrawalWealth_apply, portfolioWealth_apply, hq, hp,
    TwoFundMarket.evolveHoldings_apply, portfolioWealth_apply,
    TwoFundMarket.stockStepMultiplier_apply, TwoFundMarket.bondStepMultiplier_apply, hj1, hj2]
  simp [detOneStepMarket]

private theorem cdf_dirac_eq_ite (a x : ℝ) :
    cdf (Measure.dirac a) x = if a ≤ x then 1 else 0 := by
  rw [cdf_eq_real, measureReal_def]
  split_ifs with h <;> simp [Measure.dirac_apply' _ measurableSet_Iic, h]

private theorem quantile_dirac_one_half (a : ℝ) :
    (Measure.dirac a).quantile (1 / 2) = a := by
  refine le_antisymm ?_ ?_
  · rw [Measure.quantile_le_iff (Measure.dirac a) (by norm_num) (by norm_num),
      cdf_dirac_eq_ite]
    simp; norm_num
  · by_contra! hlt
    have hle := (Measure.quantile_le_iff (Measure.dirac a) (t := 1 / 2)
      (x := (Measure.dirac a).quantile (1 / 2)) (by norm_num) (by norm_num)).mp le_rfl
    rw [cdf_dirac_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt))] at hle
    norm_num at hle

/-- Sharpness of `NullSingletonClass` for `\eqref{PCEE_props_1}`: in `detOneStepMarket` at
`x₀ = (0, 1)` and `P = bengenControl detOneStepMarket 0`, the terminal wealth law is
`Measure.dirac 1`, `NullSingletonClass` fails, `wealthValueAtRisk (0, 1) (1 / 2) P = 1`, and
`probShortfall (0, 1) (wealthValueAtRisk (0, 1) (1 / 2) P) P = 0 ≠ 1 / 2`. -/
theorem atomic_probShortfall_ne_alpha_counterexample :
    detOneStepMarket.trajectoryMeasure.map
        (detOneStepMarket.terminalWealth (bengenControl detOneStepMarket 0) (0, 1)) =
      Measure.dirac 1 ∧
    ¬ NullSingletonClass
      (detOneStepMarket.trajectoryMeasure.map
        (detOneStepMarket.terminalWealth (bengenControl detOneStepMarket 0) (0, 1))) ∧
    detOneStepMarket.wealthValueAtRisk (0, 1) (1 / 2)
      (bengenControl detOneStepMarket 0) = 1 ∧
    detOneStepMarket.probShortfall (0, 1)
      (detOneStepMarket.wealthValueAtRisk (0, 1) (1 / 2)
        (bengenControl detOneStepMarket 0))
      (bengenControl detOneStepMarket 0) = 0 ∧
    detOneStepMarket.probShortfall (0, 1)
      (detOneStepMarket.wealthValueAtRisk (0, 1) (1 / 2)
        (bengenControl detOneStepMarket 0))
      (bengenControl detOneStepMarket 0) ≠ 1 / 2 := by
  let P := bengenControl detOneStepMarket 0
  have hae := detOneStepMarket_terminalWealth_ae
  have hmap : detOneStepMarket.trajectoryMeasure.map (detOneStepMarket.terminalWealth P (0, 1)) =
      Measure.dirac 1 := by
    rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
  have hnot : ¬ NullSingletonClass
      (detOneStepMarket.trajectoryMeasure.map (detOneStepMarket.terminalWealth P (0, 1))) := by
    intro hns
    have : NullSingletonClass (detOneStepMarket.trajectoryMeasure.map
        (detOneStepMarket.terminalWealth P (0, 1))) := hns
    have hs := measure_singleton (1 : ℝ) (μ := detOneStepMarket.trajectoryMeasure.map
        (detOneStepMarket.terminalWealth P (0, 1)))
    rw [hmap, Measure.dirac_apply' _ (measurableSet_singleton _)] at hs
    simp at hs
  have hneg : detOneStepMarket.trajectoryMeasure.map
      (fun ω ↦ -detOneStepMarket.terminalWealth P (0, 1) ω) = Measure.dirac (-1) := by
    have hae_neg : (fun ω ↦ -detOneStepMarket.terminalWealth P (0, 1) ω) =ᵐ[
        detOneStepMarket.trajectoryMeasure] fun _ ↦ (-1 : ℝ) := by
      filter_upwards [hae] with ω hω; rw [hω]
    rw [Measure.map_congr hae_neg, Measure.map_const, measure_univ, one_smul]
  have hvar : detOneStepMarket.wealthValueAtRisk (0, 1) (1 / 2) P = 1 := by
    rw [detOneStepMarket.wealthValueAtRisk_apply, rvValueAtRisk_apply, valueAtRisk_apply, hneg,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, quantile_dirac_one_half]
    norm_num
  have hps : detOneStepMarket.probShortfall (0, 1)
      (detOneStepMarket.wealthValueAtRisk (0, 1) (1 / 2) P) P = 0 := by
    rw [hvar, detOneStepMarket.probShortfall_apply, Measure.real_def]
    have hnull : detOneStepMarket.trajectoryMeasure
        {ω | detOneStepMarket.terminalWealth P (0, 1) ω < 1} = 0 :=
      measure_mono_null (fun ω hlt ↦ ne_of_lt hlt) (ae_iff.mp hae)
    rw [hnull, ENNReal.toReal_zero]
  exact ⟨hmap, hnot, hvar, hps, by rw [hps]; norm_num⟩

/-! ### Appendix stabilization theorem and high-wealth witness -/

private noncomputable def constStockFracControl
    (m : TwoFundMarket) (p : ℝ) : FeedbackControl m.steps where
  withdraw := (bengenControl m m.qMin).withdraw
  stockFrac i x :=
    if i.val = m.steps then 0
    else if 0 < portfolioWealth x - (bengenControl m m.qMin).withdraw i x then p else 0

private theorem constStockFracControl_mem_admissibleControls
    (m : TwoFundMarket) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    constStockFracControl m p ∈ m.admissibleControls := by
  have hB := (m.mem_admissibleControls_iff (bengenControl m m.qMin)).mp
    (bengenControl_mem_admissibleControls m m.qMin)
  rw [m.mem_admissibleControls_iff]
  refine ⟨fun i ↦ ⟨(hB.1 i).1, ?_⟩, fun i x ↦ ?_⟩
  · dsimp only [constStockFracControl]
    have hpw : Measurable portfolioWealth := by rw [portfolioWealth_def]; fun_prop
    by_cases hi : i.val = m.steps
    · simp [hi, measurable_const]
    · simp only [hi, ↓reduceIte]
      exact Measurable.ite
        (measurableSet_Ioi.preimage (hpw.sub (hB.1 i).1))
        measurable_const measurable_const
  · have hval := hB.2 i x
    rw [m.mem_admissibleValueSet_iff, postWithdrawalWealth_apply] at hval ⊢
    refine ⟨hval.1, ?_⟩
    rw [m.mem_admissibleAllocationSet_iff]
    dsimp only [constStockFracControl]
    split_ifs <;> simp [hp.1, hp.2]

private theorem constStockFracControl_stockFrac_zero
    {m : TwoFundMarket} {x₀ : ℝ × ℝ} (hx₀ : m.qMax < portfolioWealth x₀) (p : ℝ) :
    (constStockFracControl m p).stockFrac 0 x₀ = p := by
  have h0ne : (0 : Fin (m.steps + 1)).val ≠ m.steps := Nat.ne_of_lt m.steps_pos
  have hq : (bengenControl m m.qMin).withdraw 0 x₀ = m.qMin := by
    rw [bengenControl_withdraw, ite_eq_right_iff.mpr (fun h ↦ absurd h h0ne),
      ite_eq_left_iff.mpr (fun h ↦ absurd hx₀.le h), max_self, min_eq_left m.qMin_le_qMax]
  have hwPlus : 0 < portfolioWealth x₀ - (bengenControl m m.qMin).withdraw 0 x₀ := by
    rw [hq]; linarith [m.qMin_le_qMax]
  dsimp only [constStockFracControl]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0ne),
    ite_eq_left_iff.mpr (fun h ↦ absurd hwPlus h)]

private theorem stabilization_ewLsObjective_eq
    {m : TwoFundMarket} (hsteps : m.steps = 1) (hq : m.qMin = m.qMax)
    {x₀ : ℝ × ℝ} (hx₀ : m.qMax < portfolioWealth x₀)
    {ε Wbar κHat : ℝ}
    (hzero : κHat = 0 ∨
      ∀ Q ∈ m.admissibleControls, ∀ᵐ ω ∂m.trajectoryMeasure, Wbar ≤ m.terminalWealth Q x₀ ω)
    {Q : FeedbackControl m.steps} (hQ : Q ∈ m.admissibleControls) :
    m.ewLsObjective x₀ ε Wbar κHat Q =
      m.qMax + ε * (portfolioWealth x₀ - m.qMax) *
        (Real.exp (m.bond.drift * m.dt) +
          Q.stockFrac 0 x₀ *
            (Real.exp (m.stock.drift * m.dt) - Real.exp (m.bond.drift * m.dt))) := by
  rw [m.ewLsObjective_eq hQ]
  have hqQ := m.withdraw_mem_Icc_of_lt hQ (i := 0) m.steps_pos x₀
  have hq_eq : Q.withdraw 0 x₀ = m.qMax := le_antisymm hqQ.2 (hq ▸ hqQ.1)
  have hew : m.expectedWithdrawals x₀ Q = m.qMax := by
    rw [m.expectedWithdrawals_apply]
    simp_rw [m.totalWithdrawals_of_steps_eq_one hsteps hQ x₀, hq_eq]
    rw [integral_const, probReal_univ, one_smul]
  have hls : κHat * m.linearShortfall x₀ Wbar Q = 0 := by
    rcases hzero with rfl | hWbar
    · exact zero_mul _
    · have h0 : m.linearShortfall x₀ Wbar Q = 0 := by
        rw [m.linearShortfall_apply]
        exact integral_eq_zero_of_ae (by
          filter_upwards [hWbar Q hQ] with ω hω; exact min_eq_right (sub_nonneg.mpr hω))
      rw [h0, mul_zero]
  let wPlus : ℝ := portfolioWealth x₀ - m.qMax
  let p : ℝ := Q.stockFrac 0 x₀
  have hp := m.stockFrac_mem_Icc hQ 0 x₀
  have hbNonneg : ¬ (1 - p) * wPlus < 0 :=
    not_lt.mpr (mul_nonneg (sub_nonneg.mpr hp.2) (sub_pos.mpr hx₀).le)
  have hmp : MeasurePreserving (fun ω : Fin m.steps → StepShock ↦ ω ⟨0, m.steps_pos⟩)
      m.trajectoryMeasure m.stepMeasure := by
    rw [m.trajectoryMeasure_def]
    exact measurePreserving_eval (fun _ : Fin m.steps ↦ m.stepMeasure) ⟨0, m.steps_pos⟩
  have hmp_int : ∀ {f : StepShock → ℝ}, Integrable f m.stepMeasure →
      ∫ ω, f (ω ⟨0, m.steps_pos⟩) ∂m.trajectoryMeasure = ∫ ξ, f ξ ∂m.stepMeasure := by
    intro f hf
    have h := integral_map hmp.aemeasurable (hmp.map_eq ▸ hf.aestronglyMeasurable)
    rw [hmp.map_eq] at h; exact h.symm
  have htw : m.terminalWealth Q x₀ = fun ω ↦
      (p * wPlus) * m.stockStepMultiplier (ω ⟨0, m.steps_pos⟩) +
        ((1 - p) * wPlus) * m.bondStepMultiplier ((1 - p) * wPlus) (ω ⟨0, m.steps_pos⟩) := by
    ext ω
    rw [m.terminalWealth_of_steps_eq_one hsteps hQ x₀ ω, rebalanceHoldings_apply,
      postWithdrawalWealth_apply, hq_eq, m.evolveHoldings_apply, portfolioWealth_apply]
  have hs_exp : ∫ ω, m.stockStepMultiplier (ω ⟨0, m.steps_pos⟩) ∂m.trajectoryMeasure =
      Real.exp (m.stock.drift * m.dt) :=
    (hmp_int m.integrable_stockStepMultiplier).trans m.integral_stockStepMultiplier
  have hb_exp : ∫ ω, m.bondStepMultiplier ((1 - p) * wPlus) (ω ⟨0, m.steps_pos⟩)
      ∂m.trajectoryMeasure = Real.exp (m.bond.drift * m.dt) := by
    rw [hmp_int (m.integrable_bondStepMultiplier _), m.integral_bondStepMultiplier,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hbNonneg), add_zero]
  have hs_int : Integrable (fun ω ↦ (p * wPlus) * m.stockStepMultiplier (ω ⟨0, m.steps_pos⟩))
      m.trajectoryMeasure :=
    (hmp.integrable_comp_of_integrable m.integrable_stockStepMultiplier).const_mul (p * wPlus)
  have hb_int : Integrable
      (fun ω ↦ ((1 - p) * wPlus) * m.bondStepMultiplier ((1 - p) * wPlus) (ω ⟨0, m.steps_pos⟩))
      m.trajectoryMeasure :=
    (hmp.integrable_comp_of_integrable
      (m.integrable_bondStepMultiplier ((1 - p) * wPlus))).const_mul ((1 - p) * wPlus)
  have hwt : ∫ ω, m.terminalWealth Q x₀ ω ∂m.trajectoryMeasure =
      wPlus * (Real.exp (m.bond.drift * m.dt) +
        p * (Real.exp (m.stock.drift * m.dt) - Real.exp (m.bond.drift * m.dt))) := by
    rw [htw, integral_add hs_int hb_int, integral_const_mul, integral_const_mul, hs_exp, hb_exp]
    ring
  rw [hew, hls, add_zero, hwt]
  dsimp [p, wPlus]; ring

/-- Terminal stabilization theorem: in a one-step market with
`m.bond.drift < m.stock.drift` and `m.qMin = m.qMax < portfolioWealth x₀` in the zero-shortfall
regime (or `κHat = 0`), any `EW-LS` optimizer allocates `0` to stocks when `ε < 0` and `1` to
stocks when `0 < ε`. -/
theorem TwoFundMarket.stabilization_selects_extremal_stockFrac
    {m : TwoFundMarket} (hsteps : m.steps = 1) (hdrift : m.bond.drift < m.stock.drift)
    (hq : m.qMin = m.qMax) {x₀ : ℝ × ℝ} (hx₀ : m.qMax < portfolioWealth x₀)
    {ε Wbar κHat : ℝ}
    (hzero : κHat = 0 ∨
      ∀ Q ∈ m.admissibleControls, ∀ᵐ ω ∂m.trajectoryMeasure, Wbar ≤ m.terminalWealth Q x₀ ω)
    {P : FeedbackControl m.steps} (hP : m.SolvesEwLs x₀ ε Wbar κHat P) :
    (ε < 0 → P.stockFrac 0 x₀ = 0) ∧ (0 < ε → P.stockFrac 0 x₀ = 1) := by
  rw [m.solvesEwLs_iff, isMaxOn_iff] at hP
  obtain ⟨hP_adm, hP_max⟩ := hP
  have hp_mem := m.stockFrac_mem_Icc hP_adm 0 x₀
  have hΔ : 0 < Real.exp (m.stock.drift * m.dt) - Real.exp (m.bond.drift * m.dt) :=
    sub_pos.mpr (Real.exp_strictMono (mul_lt_mul_of_pos_right hdrift m.dt_pos))
  let c : ℝ := (portfolioWealth x₀ - m.qMax) *
    (Real.exp (m.stock.drift * m.dt) - Real.exp (m.bond.drift * m.dt))
  have hc : 0 < c := mul_pos (sub_pos.mpr hx₀) hΔ
  refine ⟨fun hε ↦ ?_, fun hε ↦ ?_⟩
  · have hQ₀ := constStockFracControl_mem_admissibleControls m ⟨le_rfl, zero_le_one⟩
    have hle := hP_max _ hQ₀
    rw [stabilization_ewLsObjective_eq hsteps hq hx₀ hzero hQ₀,
      stabilization_ewLsObjective_eq hsteps hq hx₀ hzero hP_adm,
      constStockFracControl_stockFrac_zero hx₀ 0] at hle
    have hεc : ε * c < 0 := mul_neg_of_neg_of_pos hε hc
    have hprod : 0 ≤ (ε * c) * P.stockFrac 0 x₀ := by dsimp [c]; linarith
    exact le_antisymm (by nlinarith) hp_mem.1
  · have hQ₁ := constStockFracControl_mem_admissibleControls m ⟨zero_le_one, le_rfl⟩
    have hle := hP_max _ hQ₁
    rw [stabilization_ewLsObjective_eq hsteps hq hx₀ hzero hQ₁,
      stabilization_ewLsObjective_eq hsteps hq hx₀ hzero hP_adm,
      constStockFracControl_stockFrac_zero hx₀ 1] at hle
    have hεc : 0 < ε * c := mul_pos hε hc
    have hprod : (ε * c) * 1 ≤ (ε * c) * P.stockFrac 0 x₀ := by dsimp [c]; linarith
    exact le_antisymm hp_mem.2 (by nlinarith)

private theorem stabilization_exists_solvesEwLs
    {m : TwoFundMarket} (hsteps : m.steps = 1) (hdrift : m.bond.drift < m.stock.drift)
    (hq : m.qMin = m.qMax) {x₀ : ℝ × ℝ} (hx₀ : m.qMax < portfolioWealth x₀)
    {ε Wbar κHat : ℝ}
    (hzero : κHat = 0 ∨
      ∀ Q ∈ m.admissibleControls, ∀ᵐ ω ∂m.trajectoryMeasure, Wbar ≤ m.terminalWealth Q x₀ ω)
    (hε : ε < 0 ∨ 0 < ε) :
    ∃ P, m.SolvesEwLs x₀ ε Wbar κHat P := by
  have hΔ : 0 < Real.exp (m.stock.drift * m.dt) - Real.exp (m.bond.drift * m.dt) :=
    sub_pos.mpr (Real.exp_strictMono (mul_lt_mul_of_pos_right hdrift m.dt_pos))
  let c : ℝ := (portfolioWealth x₀ - m.qMax) *
    (Real.exp (m.stock.drift * m.dt) - Real.exp (m.bond.drift * m.dt))
  have hc : 0 < c := mul_pos (sub_pos.mpr hx₀) hΔ
  rcases hε with hneg | hpos
  · have hP₀ := constStockFracControl_mem_admissibleControls m ⟨le_rfl, zero_le_one⟩
    refine ⟨_, (m.solvesEwLs_iff _ _ _ _ _).mpr ⟨hP₀, isMaxOn_iff.mpr fun Q hQ ↦ ?_⟩⟩
    rw [stabilization_ewLsObjective_eq hsteps hq hx₀ hzero hQ,
      stabilization_ewLsObjective_eq hsteps hq hx₀ hzero hP₀,
      constStockFracControl_stockFrac_zero hx₀ 0]
    have hprod : (ε * c) * Q.stockFrac 0 x₀ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_neg_of_pos hneg hc).le
        (m.stockFrac_mem_Icc hQ 0 x₀).1
    dsimp [c] at hprod; linarith
  · have hP₁ := constStockFracControl_mem_admissibleControls m ⟨zero_le_one, le_rfl⟩
    refine ⟨_, (m.solvesEwLs_iff _ _ _ _ _).mpr ⟨hP₁, isMaxOn_iff.mpr fun Q hQ ↦ ?_⟩⟩
    rw [stabilization_ewLsObjective_eq hsteps hq hx₀ hzero hQ,
      stabilization_ewLsObjective_eq hsteps hq hx₀ hzero hP₁,
      constStockFracControl_stockFrac_zero hx₀ 1]
    have hprod : (ε * c) * Q.stockFrac 0 x₀ ≤ (ε * c) * 1 :=
      mul_le_mul_of_nonneg_left (m.stockFrac_mem_Icc hQ 0 x₀).2 (mul_pos hpos hc).le
    dsimp [c] at hprod; linarith

/-- Deterministic high-wealth one-step market with `μ_s = 0.08`, `μ_b = 0.02`, zero volatility
and jump intensity, and fixed withdrawal `qMin = qMax = 40`. -/
@[expose]
noncomputable def highWealthDetMarket : TwoFundMarket :=
  { stock :=
      { drift := 0.08, volatility := 0, jumpIntensity := 0, upProb := 1 / 2, upRate := 2
        downRate := 1, volatility_nonneg := le_rfl, upProb_nonneg := by norm_num
        upProb_le_one := by norm_num, one_lt_upRate := by norm_num, downRate_pos := zero_lt_one }
    bond :=
      { drift := 0.02, volatility := 0, jumpIntensity := 0, upProb := 1 / 2, upRate := 2
        downRate := 1, volatility_nonneg := le_rfl, upProb_nonneg := by norm_num
        upProb_le_one := by norm_num, one_lt_upRate := by norm_num, downRate_pos := zero_lt_one }
    borrowingSpread := 0, correlation := 0, horizon := 1, steps := 1, qMin := 40, qMax := 40
    neg_one_le_correlation := by norm_num, correlation_le_one := zero_le_one
    horizon_pos := zero_lt_one, steps_pos := zero_lt_one, qMin_le_qMax := le_rfl }

@[simp] theorem highWealthDetMarket_steps : highWealthDetMarket.steps = 1 := rfl
@[simp] theorem highWealthDetMarket_qMin : highWealthDetMarket.qMin = 40 := rfl
@[simp] theorem highWealthDetMarket_qMax : highWealthDetMarket.qMax = 40 := rfl

private theorem highWealthDetMarket_terminalWealth_nonneg
    {Q : FeedbackControl highWealthDetMarket.steps}
    (hQ : Q ∈ highWealthDetMarket.admissibleControls) :
    ∀ᵐ ω ∂highWealthDetMarket.trajectoryMeasure,
      0 ≤ highWealthDetMarket.terminalWealth Q (50, 50) ω := by
  have hqQ := highWealthDetMarket.withdraw_mem_Icc_of_lt hQ (i := 0)
    highWealthDetMarket.steps_pos (50, 50)
  have hq_eq : Q.withdraw 0 (50, 50) = 40 := le_antisymm hqQ.2 hqQ.1
  have hp := highWealthDetMarket.stockFrac_mem_Icc hQ 0 (50, 50)
  filter_upwards with ω
  rw [highWealthDetMarket.terminalWealth_of_steps_eq_one rfl hQ (50, 50) ω,
    rebalanceHoldings_apply, postWithdrawalWealth_apply, portfolioWealth_apply, hq_eq,
    highWealthDetMarket.evolveHoldings_apply, portfolioWealth_apply]
  exact add_nonneg
    (mul_nonneg (mul_nonneg hp.1 (by norm_num))
      (highWealthDetMarket.stockStepMultiplier_pos _).le)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) (by norm_num))
      (highWealthDetMarket.bondStepMultiplier_pos _ _).le)

private theorem highWealthDetMarket_zero_shortfall :
    (30 : ℝ) = 0 ∨ ∀ Q ∈ highWealthDetMarket.admissibleControls,
      ∀ᵐ ω ∂highWealthDetMarket.trajectoryMeasure,
        (0 : ℝ) ≤ highWealthDetMarket.terminalWealth Q (50, 50) ω :=
  Or.inr fun _ hQ ↦ highWealthDetMarket_terminalWealth_nonneg hQ

/-- In `highWealthDetMarket` at `(50, 50)`, `Wbar = 0`, `κHat = 30`, and `ε = -1e-4`, an `EW-LS`
optimizer exists and every optimizer allocates `0%` to stocks (`100%` bonds). -/
theorem highWealthDetMarket_stabilization_neg :
    (∃ P, highWealthDetMarket.SolvesEwLs (50, 50) (-1e-4) 0 30 P) ∧
      ∀ P, highWealthDetMarket.SolvesEwLs (50, 50) (-1e-4) 0 30 P →
        P.stockFrac 0 (50, 50) = 0 := by
  have hx₀ : highWealthDetMarket.qMax < portfolioWealth ((50 : ℝ), (50 : ℝ)) := by
    rw [portfolioWealth_apply]; norm_num
  have hdrift : highWealthDetMarket.bond.drift < highWealthDetMarket.stock.drift := by
    dsimp [highWealthDetMarket]; norm_num
  exact ⟨stabilization_exists_solvesEwLs rfl hdrift rfl hx₀
      highWealthDetMarket_zero_shortfall (Or.inl (by norm_num)),
    fun _ hP ↦ (highWealthDetMarket.stabilization_selects_extremal_stockFrac rfl hdrift rfl hx₀
      highWealthDetMarket_zero_shortfall hP).1 (by norm_num)⟩

/-- In `highWealthDetMarket` at `(50, 50)`, `Wbar = 0`, `κHat = 30`, and `ε = 1e-4`, an `EW-LS`
optimizer exists and every optimizer allocates `100%` to stocks. -/
theorem highWealthDetMarket_stabilization_pos :
    (∃ P, highWealthDetMarket.SolvesEwLs (50, 50) (1e-4) 0 30 P) ∧
      ∀ P, highWealthDetMarket.SolvesEwLs (50, 50) (1e-4) 0 30 P →
        P.stockFrac 0 (50, 50) = 1 := by
  have hx₀ : highWealthDetMarket.qMax < portfolioWealth ((50 : ℝ), (50 : ℝ)) := by
    rw [portfolioWealth_apply]; norm_num
  have hdrift : highWealthDetMarket.bond.drift < highWealthDetMarket.stock.drift := by
    dsimp [highWealthDetMarket]; norm_num
  exact ⟨stabilization_exists_solvesEwLs rfl hdrift rfl hx₀
      highWealthDetMarket_zero_shortfall (Or.inr (by norm_num)),
    fun _ hP ↦ (highWealthDetMarket.stabilization_selects_extremal_stockFrac rfl hdrift rfl hx₀
      highWealthDetMarket_zero_shortfall hP).2 (by norm_num)⟩

/-- Concrete counterexample for `\eqref{EW_ES_0}` on `solventSelectionMarket` at `(50, 50)`: the
literal inner-supremum expression is independent of confidence level `α ∈ (0, 1)` and strictly
exceeds the true outer-supremum `EW-ES` objective (`\eqref{EW_ES_1}`). -/
theorem solventSelectionMarket_ewEs0_erratum_counterexample :
    solventSelectionMarket.ewEsLiteralInnerSupObjective (50, 50) 1 (1 / 2) 1
        (bengenControl solventSelectionMarket 30) =
      solventSelectionMarket.ewEsLiteralInnerSupObjective (50, 50) 1 (1 / 4) 1
        (bengenControl solventSelectionMarket 30) ∧
    solventSelectionMarket.ewEsObjective (50, 50) 1 (1 / 2) 1
        (bengenControl solventSelectionMarket 30) <
      solventSelectionMarket.ewEsLiteralInnerSupObjective (50, 50) 1 (1 / 2) 1
        (bengenControl solventSelectionMarket 30) := by
  have hB := bengenControl_mem_admissibleControls solventSelectionMarket 30
  have hns := solventSelectionMarket_nullSingletonClass_map_terminalWealth hB
  refine ⟨?_, solventSelectionMarket.ewEsObjective_lt_ewEsLiteralInnerSupObjective hB (50, 50) 1
    (by norm_num) (by norm_num) one_pos hns⟩
  rw [solventSelectionMarket.ewEsLiteralInnerSupObjective_eq hB (50, 50) 1
      (by norm_num) (by norm_num) 1,
    solventSelectionMarket.ewEsLiteralInnerSupObjective_eq hB (50, 50) 1
      (by norm_num) (by norm_num) 1]

end Papers.arxiv_2502_16364
