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

/-!
# One-Step Jump-Diffusion Laws and Atomlessness of Controlled Terminal Wealth

This module establishes single-period controlled trajectory formulas and atomlessness
(`NullSingletonClass`, i.e. continuous cumulative distribution functions) of terminal wealth
under Kou jump-diffusion dynamics in the two-fund Defined Contribution decumulation model of
Peter A. Forsyth and Yuying Li, *Risk Measures for DC Pension Plan Decumulation*
(`arXiv:2502.16364v1`), under standard Lean axioms:

1. **One-step trajectory simplifications**: when `steps = 1`, total withdrawals of any
   admissible control equal its initial withdrawal at `t_0` (`totalWithdrawals_of_steps_eq_one`),
   and terminal wealth equals the rebalanced portfolio evolved over the single period
   (`terminalWealth_of_steps_eq_one`).
2. **Solvent one-step atomlessness**: when `steps = 1`, `σ_s > 0`, `σ_b > 0`, and initial wealth
   is solvent (`qMax < portfolioWealth x₀`), `trajectoryMeasure.map (terminalWealth P x₀)` has
   no atoms for every admissible control `P`, both for `0 ≤ ρ < 1`
   (`nullSingletonClass_map_terminalWealth_of_steps_eq_one_solvent`) and for `ρ = 1`
   (`nullSingletonClass_map_terminalWealth_of_steps_eq_one_corr_one`).
3. **Insolvent borrowing regime (`portfolioWealth x₀ < qMin`)**: every admissible control must
   withdraw `qMin` (`withdraw_zero_eq_qMin_of_lt_qMin`) and allocate `0` to stocks
   (`stockFrac_zero_eq_zero_of_lt_qMin`), yielding a unique bond-financed terminal debt formula
   (`terminalWealth_of_steps_eq_one_insolvent`) whose law is atomless whenever `σ_b > 0`
   (`nullSingletonClass_map_terminalWealth_of_steps_eq_one_insolvent`).

## Main declarations (in `namespace Papers.arxiv_2502_16364`)

* `TwoFundMarket.totalWithdrawals_of_steps_eq_one`
* `TwoFundMarket.terminalWealth_of_steps_eq_one`
* `TwoFundMarket.nullSingletonClass_map_terminalWealth_of_steps_eq_one_solvent`
* `TwoFundMarket.nullSingletonClass_map_terminalWealth_of_steps_eq_one_corr_one`
* `TwoFundMarket.withdraw_zero_eq_qMin_of_lt_qMin`
* `TwoFundMarket.stockFrac_zero_eq_zero_of_lt_qMin`
* `TwoFundMarket.terminalWealth_of_steps_eq_one_insolvent`
* `TwoFundMarket.nullSingletonClass_map_terminalWealth_of_steps_eq_one_insolvent`

## Source correspondence

* `paper.tex` (`arXiv:2502.16364v1`):
  Section 4.3, Section 4.5 (`\label{alphaK}`,
  Assumption `\label{as:inverse}`), and Appendix A.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2502_16364

/-! ### Internal probability, measurability, and fiber-atomlessness helpers -/

private theorem isProb_logJumpLaw_aux (a : KouAsset) : IsProbabilityMeasure a.logJumpLaw := by
  rw [a.logJumpLaw_apply]
  exact isProbabilityMeasure_kouDoubleExpMeasure a.upProb_nonneg a.upProb_le_one
    a.upRate_pos a.downRate_pos

private theorem isProb_stepMeasure_aux (m : TwoFundMarket) :
    IsProbabilityMeasure m.stepMeasure := by
  have := isProb_logJumpLaw_aux m.stock; have := isProb_logJumpLaw_aux m.bond
  rw [m.stepMeasure_def]; infer_instance

private theorem isProb_trajMeasure_aux (m : TwoFundMarket) :
    IsProbabilityMeasure m.trajectoryMeasure := by
  have := isProb_stepMeasure_aux m; rw [m.trajectoryMeasure_def]; infer_instance

private theorem mp_eval_step_aux (m : TwoFundMarket) (i : Fin m.steps) :
    MeasurePreserving (fun ω : Fin m.steps → StepShock ↦ ω i)
      m.trajectoryMeasure m.stepMeasure := by
  have := isProb_stepMeasure_aux m
  rw [m.trajectoryMeasure_def]
  exact measurePreserving_eval (fun _ : Fin m.steps ↦ m.stepMeasure) i

private theorem measurable_stockStepMultiplier_aux (m : TwoFundMarket) :
    Measurable m.stockStepMultiplier := by
  rw [m.stockStepMultiplier_def, m.stockWienerInc_def]; fun_prop

private theorem measurable_bondStepMultiplier_aux (m : TwoFundMarket) (bPost : ℝ) :
    Measurable (m.bondStepMultiplier bPost) := by
  rw [m.bondStepMultiplier_def, m.bondWienerInc_def]; fun_prop

private theorem gaussianReal_subsingleton_zero_aux {s : Set ℝ} (hs : s.Subsingleton) :
    gaussianReal 0 1 s = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rcases hs.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · simp
  · exact measure_singleton x

private theorem nullSingleton_step_of_inj_fst_aux
    (m : TwoFundMarket) {F : StepShock → ℝ} (hF : Measurable F)
    (hinj : ∀ (g₂ : ℝ) (j : ℝ × ℝ), Function.Injective (fun g₁ : ℝ ↦ F ((g₁, g₂), j))) :
    NullSingletonClass (m.stepMeasure.map F) := by
  have := isProb_logJumpLaw_aux m.stock; have := isProb_logJumpLaw_aux m.bond
  refine ⟨fun z ↦ ?_⟩
  rw [Measure.map_apply hF (measurableSet_singleton z), m.stepMeasure_def,
    Measure.prod_apply_symm (hF (measurableSet_singleton z))]
  have hinner : ∀ j : ℝ × ℝ,
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
        ((fun g ↦ (g, j)) ⁻¹' (F ⁻¹' {z})) = 0 := by
    intro j
    have hmj : MeasurableSet ((fun g : ℝ × ℝ ↦ (g, j)) ⁻¹' (F ⁻¹' {z})) :=
      (measurable_id.prodMk measurable_const) (hF (measurableSet_singleton z))
    rw [Measure.prod_apply_symm hmj]
    have hg : ∀ g₂ : ℝ, gaussianReal 0 1 {g₁ : ℝ | F ((g₁, g₂), j) = z} = 0 := fun g₂ ↦
      gaussianReal_subsingleton_zero_aux fun a ha b hb ↦ hinj g₂ j (ha.trans hb.symm)
    simp_rw [show ∀ g₂ : ℝ,
      ((fun g₁ : ℝ ↦ (g₁, g₂)) ⁻¹' ((fun g ↦ (g, j)) ⁻¹' (F ⁻¹' {z}))) =
        {g₁ : ℝ | F ((g₁, g₂), j) = z} from fun _ ↦ rfl, hg, lintegral_zero]
  simp_rw [hinner, lintegral_zero]

private theorem nullSingleton_step_of_inj_snd_aux
    (m : TwoFundMarket) {F : StepShock → ℝ} (hF : Measurable F)
    (hinj : ∀ (g₁ : ℝ) (j : ℝ × ℝ), Function.Injective (fun g₂ : ℝ ↦ F ((g₁, g₂), j))) :
    NullSingletonClass (m.stepMeasure.map F) := by
  have := isProb_logJumpLaw_aux m.stock; have := isProb_logJumpLaw_aux m.bond
  refine ⟨fun z ↦ ?_⟩
  rw [Measure.map_apply hF (measurableSet_singleton z), m.stepMeasure_def,
    Measure.prod_apply_symm (hF (measurableSet_singleton z))]
  have hinner : ∀ j : ℝ × ℝ,
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
        ((fun g ↦ (g, j)) ⁻¹' (F ⁻¹' {z})) = 0 := by
    intro j
    have hmj : MeasurableSet ((fun g : ℝ × ℝ ↦ (g, j)) ⁻¹' (F ⁻¹' {z})) :=
      (measurable_id.prodMk measurable_const) (hF (measurableSet_singleton z))
    rw [Measure.prod_apply hmj]
    have hg : ∀ g₁ : ℝ, gaussianReal 0 1 {g₂ : ℝ | F ((g₁, g₂), j) = z} = 0 := fun g₁ ↦
      gaussianReal_subsingleton_zero_aux fun a ha b hb ↦ hinj g₁ j (ha.trans hb.symm)
    simp_rw [show ∀ g₁ : ℝ, (Prod.mk g₁ ⁻¹' ((fun g ↦ (g, j)) ⁻¹' (F ⁻¹' {z}))) =
      {g₂ : ℝ | F ((g₁, g₂), j) = z} from fun _ ↦ rfl, hg, lintegral_zero]
  simp_rw [hinner, lintegral_zero]

/-! ### One-step controlled trajectories and atomlessness (`NullSingletonClass`) -/

private theorem withdraw_last_zero_aux {m : TwoFundMarket} {P : FeedbackControl m.steps}
    (hP : P ∈ m.admissibleControls) (x : ℝ × ℝ) : P.withdraw (Fin.last m.steps) x = 0 := by
  have hmem := ((m.mem_admissibleControls_iff P).mp hP).2 (Fin.last m.steps) x
  rw [m.mem_admissibleValueSet_iff, m.mem_admissibleWithdrawalSet_iff] at hmem
  simpa using hmem.1

/-- For a one-step market (`steps = 1`), total withdrawals of any admissible control equal its
initial withdrawal at `t_0` since terminal liquidation at `t_M` withdraws `0`. -/
theorem TwoFundMarket.totalWithdrawals_of_steps_eq_one
    {m : TwoFundMarket} (hsteps : m.steps = 1) {P : FeedbackControl m.steps}
    (hP : P ∈ m.admissibleControls) (x₀ : ℝ × ℝ) (ω : Fin m.steps → StepShock) :
    m.totalWithdrawals P x₀ ω = P.withdraw 0 x₀ := by
  rw [m.totalWithdrawals_apply, Fin.sum_univ_castSucc,
    withdraw_last_zero_aux hP (m.preHoldings P x₀ (Fin.last m.steps) ω), add_zero]
  let i₀ : Fin m.steps := ⟨0, m.steps_pos⟩
  have huniv : (Finset.univ : Finset (Fin m.steps)) = {i₀} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
    omega
  have hc : i₀.castSucc = (0 : Fin (m.steps + 1)) := by ext; rfl
  rw [huniv, Finset.sum_singleton, hc, m.preHoldings_zero]

/-- For a one-step market (`steps = 1`), terminal wealth of any admissible control equals the
portfolio wealth obtained after rebalancing `x₀` at `t_0` and evolving over `ω ⟨0, m.steps_pos⟩`.
-/
theorem TwoFundMarket.terminalWealth_of_steps_eq_one
    {m : TwoFundMarket} (hsteps : m.steps = 1) {P : FeedbackControl m.steps}
    (hP : P ∈ m.admissibleControls) (x₀ : ℝ × ℝ) (ω : Fin m.steps → StepShock) :
    m.terminalWealth P x₀ ω =
      portfolioWealth (m.evolveHoldings (rebalanceHoldings P 0 x₀) (ω ⟨0, m.steps_pos⟩)) := by
  rw [m.terminalWealth_apply, postWithdrawalWealth_apply,
    withdraw_last_zero_aux hP (m.preHoldings P x₀ (Fin.last m.steps) ω), sub_zero]
  let i₀ : Fin m.steps := ⟨0, m.steps_pos⟩
  have hlast : Fin.last m.steps = i₀.succ := by
    rw [Fin.ext_iff, Fin.val_last, Fin.val_succ]
    dsimp [i₀]
    omega
  have hc : i₀.castSucc = (0 : Fin (m.steps + 1)) := by ext; rfl
  rw [hlast, m.preHoldings_succ, hc, m.preHoldings_zero]

private theorem map_terminalWealth_eq_step_aux
    {m : TwoFundMarket} {P : FeedbackControl m.steps} {x₀ : ℝ × ℝ}
    {F : StepShock → ℝ} (hF : Measurable F)
    (hEq : ∀ ω : Fin m.steps → StepShock, m.terminalWealth P x₀ ω = F (ω ⟨0, m.steps_pos⟩)) :
    m.trajectoryMeasure.map (m.terminalWealth P x₀) = m.stepMeasure.map F := by
  have hmp := mp_eval_step_aux m ⟨0, m.steps_pos⟩
  have hcomp :
      m.trajectoryMeasure.map (fun ω : Fin m.steps → StepShock ↦ F (ω ⟨0, m.steps_pos⟩)) =
        (m.trajectoryMeasure.map (fun ω : Fin m.steps → StepShock ↦ ω ⟨0, m.steps_pos⟩)).map F :=
    (Measure.map_map hF (measurable_pi_apply _)).symm
  rw [funext hEq, hcomp, hmp.map_eq]

private theorem post_rebalance_bounds_aux
    {m : TwoFundMarket} {x₀ : ℝ × ℝ} (hw : m.qMax < portfolioWealth x₀)
    {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls) :
    0 ≤ (rebalanceHoldings P 0 x₀).1 ∧ 0 ≤ (rebalanceHoldings P 0 x₀).2 ∧
      0 < (rebalanceHoldings P 0 x₀).1 + (rebalanceHoldings P 0 x₀).2 := by
  have hmem := ((m.mem_admissibleControls_iff P).mp hP).2 0 x₀
  rw [m.mem_admissibleValueSet_iff, m.mem_admissibleWithdrawalSet_iff,
    m.mem_admissibleAllocationSet_iff, postWithdrawalWealth_apply] at hmem
  have h0ne : (0 : Fin (m.steps + 1)).val ≠ m.steps := Nat.ne_of_lt m.steps_pos
  have hwle : m.qMax ≤ portfolioWealth x₀ := hw.le
  have hq : m.qMin ≤ P.withdraw 0 x₀ ∧ P.withdraw 0 x₀ ≤ m.qMax := by
    have h1 := hmem.1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0ne,
      ite_eq_left_iff.mpr fun h ↦ absurd hwle h] at h1
    exact h1
  have hwPlus : 0 < portfolioWealth x₀ - P.withdraw 0 x₀ := by linarith
  have hp : 0 ≤ P.stockFrac 0 x₀ ∧ P.stockFrac 0 x₀ ≤ 1 := by
    have h2 := hmem.2
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0ne,
      ite_eq_left_iff.mpr fun h ↦ absurd hwPlus h] at h2
    exact h2
  rw [rebalanceHoldings_apply, postWithdrawalWealth_apply]
  exact ⟨mul_nonneg hp.1 hwPlus.le, mul_nonneg (sub_nonneg.mpr hp.2) hwPlus.le, by linarith⟩

/-- In a one-step market with positive stock and bond volatilities, correlation `ρ ∈ [0, 1)`, and
solvent initial wealth `qMax < portfolioWealth x₀`, the terminal wealth law of every admissible
control has no atoms (`NullSingletonClass`). -/
theorem TwoFundMarket.nullSingletonClass_map_terminalWealth_of_steps_eq_one_solvent
    {m : TwoFundMarket} (hsteps : m.steps = 1) (hσs : 0 < m.stock.volatility)
    (hσb : 0 < m.bond.volatility) (hρ0 : 0 ≤ m.correlation) (hρ1 : m.correlation < 1)
    {x₀ : ℝ × ℝ} (hw : m.qMax < portfolioWealth x₀)
    {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls) :
    NullSingletonClass (m.trajectoryMeasure.map (m.terminalWealth P x₀)) := by
  obtain ⟨hs0, hb0, hsum⟩ := post_rebalance_bounds_aux hw hP
  let sP := (rebalanceHoldings P 0 x₀).1
  let bP := (rebalanceHoldings P 0 x₀).2
  let F : StepShock → ℝ := fun ξ ↦ sP * m.stockStepMultiplier ξ + bP * m.bondStepMultiplier bP ξ
  have hF : Measurable F := ((measurable_stockStepMultiplier_aux m).const_mul sP).add
    ((measurable_bondStepMultiplier_aux m bP).const_mul bP)
  have hEq : ∀ ω, m.terminalWealth P x₀ ω = F (ω ⟨0, m.steps_pos⟩) := fun ω ↦ by
    rw [m.terminalWealth_of_steps_eq_one hsteps hP x₀ ω,
      ← Prod.mk.eta (p := rebalanceHoldings P 0 x₀),
      m.evolveHoldings_apply, portfolioWealth_apply]
  rw [map_terminalWealth_eq_step_aux hF hEq]
  have hdt := Real.sqrt_pos.mpr m.dt_pos
  by_cases hsPos : 0 < sP
  · refine nullSingleton_step_of_inj_fst_aux m hF fun g₂ j ↦
        StrictMono.injective fun a b hab ↦ ?_
    dsimp only [F]
    have h1 : m.stockStepMultiplier ((a, g₂), j) < m.stockStepMultiplier ((b, g₂), j) := by
      rw [m.stockStepMultiplier_apply, m.stockStepMultiplier_apply,
        m.stockWienerInc_apply, m.stockWienerInc_apply]
      exact Real.exp_strictMono (by have := mul_pos hσs hdt; nlinarith)
    have h2 : m.bondStepMultiplier bP ((a, g₂), j) ≤ m.bondStepMultiplier bP ((b, g₂), j) := by
      rw [m.bondStepMultiplier_apply, m.bondStepMultiplier_apply,
        m.bondWienerInc_apply, m.bondWienerInc_apply]
      exact Real.exp_monotone
        (by have := mul_nonneg (mul_nonneg m.bond.volatility_nonneg hdt.le) hρ0; nlinarith)
    linarith [mul_lt_mul_of_pos_left h1 hsPos, mul_le_mul_of_nonneg_left h2 hb0]
  · have hsEq : sP = 0 := le_antisymm (not_lt.mp hsPos) hs0
    have hbPos : 0 < bP := by linarith
    have hρsq : 0 < Real.sqrt (1 - m.correlation ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    refine nullSingleton_step_of_inj_snd_aux m hF fun g₁ j ↦
        StrictMono.injective fun a b hab ↦ ?_
    dsimp only [F]
    simp only [hsEq, zero_mul, zero_add]
    refine mul_lt_mul_of_pos_left ?_ hbPos
    rw [m.bondStepMultiplier_apply, m.bondStepMultiplier_apply,
      m.bondWienerInc_apply, m.bondWienerInc_apply]
    exact Real.exp_strictMono (by have := mul_pos (mul_pos hσb hdt) hρsq; nlinarith)

/-- In a one-step market with positive stock and bond volatilities, unit correlation `ρ = 1`, and
solvent initial wealth `qMax < portfolioWealth x₀`, the terminal wealth law of every admissible
control has no atoms (`NullSingletonClass`). -/
theorem TwoFundMarket.nullSingletonClass_map_terminalWealth_of_steps_eq_one_corr_one
    {m : TwoFundMarket} (hsteps : m.steps = 1) (hσs : 0 < m.stock.volatility)
    (hσb : 0 < m.bond.volatility) (hρ : m.correlation = 1)
    {x₀ : ℝ × ℝ} (hw : m.qMax < portfolioWealth x₀)
    {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls) :
    NullSingletonClass (m.trajectoryMeasure.map (m.terminalWealth P x₀)) := by
  obtain ⟨hs0, hb0, hsum⟩ := post_rebalance_bounds_aux hw hP
  let sP := (rebalanceHoldings P 0 x₀).1
  let bP := (rebalanceHoldings P 0 x₀).2
  let F : StepShock → ℝ := fun ξ ↦ sP * m.stockStepMultiplier ξ + bP * m.bondStepMultiplier bP ξ
  have hF : Measurable F := ((measurable_stockStepMultiplier_aux m).const_mul sP).add
    ((measurable_bondStepMultiplier_aux m bP).const_mul bP)
  have hEq : ∀ ω, m.terminalWealth P x₀ ω = F (ω ⟨0, m.steps_pos⟩) := fun ω ↦ by
    rw [m.terminalWealth_of_steps_eq_one hsteps hP x₀ ω,
      ← Prod.mk.eta (p := rebalanceHoldings P 0 x₀),
      m.evolveHoldings_apply, portfolioWealth_apply]
  rw [map_terminalWealth_eq_step_aux hF hEq]
  have hdt := Real.sqrt_pos.mpr m.dt_pos
  refine nullSingleton_step_of_inj_fst_aux m hF fun g₂ j ↦
      StrictMono.injective fun a b hab ↦ ?_
  dsimp only [F]
  have h1 : m.stockStepMultiplier ((a, g₂), j) < m.stockStepMultiplier ((b, g₂), j) := by
    rw [m.stockStepMultiplier_apply, m.stockStepMultiplier_apply,
      m.stockWienerInc_apply, m.stockWienerInc_apply]
    exact Real.exp_strictMono (by have := mul_pos hσs hdt; nlinarith)
  have h2 : m.bondStepMultiplier bP ((a, g₂), j) < m.bondStepMultiplier bP ((b, g₂), j) := by
    rw [m.bondStepMultiplier_apply, m.bondStepMultiplier_apply,
      m.bondWienerInc_apply, m.bondWienerInc_apply, hρ]
    exact Real.exp_strictMono (by have := mul_pos hσb hdt; nlinarith)
  by_cases hsPos : 0 < sP
  · linarith [mul_lt_mul_of_pos_left h1 hsPos, mul_le_mul_of_nonneg_left h2.le hb0]
  · have hsEq : sP = 0 := le_antisymm (not_lt.mp hsPos) hs0
    have hbPos : 0 < bP := by linarith
    nlinarith [mul_lt_mul_of_pos_left h2 hbPos]

/-- When initial wealth lies strictly below `qMin`, every admissible control withdraws `qMin` at
`t_0`. -/
theorem TwoFundMarket.withdraw_zero_eq_qMin_of_lt_qMin
    {m : TwoFundMarket} {x₀ : ℝ × ℝ} (hw : portfolioWealth x₀ < m.qMin)
    {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls) :
    P.withdraw 0 x₀ = m.qMin := by
  have hmem := ((m.mem_admissibleControls_iff P).mp hP).2 0 x₀
  rw [m.mem_admissibleValueSet_iff, m.mem_admissibleWithdrawalSet_iff] at hmem
  have h0ne : (0 : Fin (m.steps + 1)).val ≠ m.steps := Nat.ne_of_lt m.steps_pos
  have hnotMax : ¬ m.qMax ≤ portfolioWealth x₀ := not_le.mpr (hw.trans_le m.qMin_le_qMax)
  have h1 := hmem.1
  simp only [h0ne, hnotMax, ↓reduceIte, max_eq_left hw.le] at h1
  exact le_antisymm h1.2 h1.1

/-- When initial wealth lies strictly below `qMin`, every admissible control allocates `0`
fraction to stocks at `t_0`. -/
theorem TwoFundMarket.stockFrac_zero_eq_zero_of_lt_qMin
    {m : TwoFundMarket} {x₀ : ℝ × ℝ} (hw : portfolioWealth x₀ < m.qMin)
    {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls) :
    P.stockFrac 0 x₀ = 0 := by
  have hq := m.withdraw_zero_eq_qMin_of_lt_qMin hw hP
  have hmem := ((m.mem_admissibleControls_iff P).mp hP).2 0 x₀
  rw [m.mem_admissibleValueSet_iff, m.mem_admissibleAllocationSet_iff,
    postWithdrawalWealth_apply, hq] at hmem
  have h0ne : (0 : Fin (m.steps + 1)).val ≠ m.steps := Nat.ne_of_lt m.steps_pos
  have hnotPos : ¬ 0 < portfolioWealth x₀ - m.qMin := by linarith
  have h2 := hmem.2
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0ne,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnotPos] at h2
  exact h2

/-- In a one-step market with `portfolioWealth x₀ < qMin`, every admissible control produces the
same bond-financed terminal debt `(portfolioWealth x₀ - qMin) * bondStepMultiplier ...`. -/
theorem TwoFundMarket.terminalWealth_of_steps_eq_one_insolvent
    {m : TwoFundMarket} (hsteps : m.steps = 1) {x₀ : ℝ × ℝ} (hw : portfolioWealth x₀ < m.qMin)
    {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls)
    (ω : Fin m.steps → StepShock) :
    m.terminalWealth P x₀ ω =
      (portfolioWealth x₀ - m.qMin) *
        m.bondStepMultiplier (portfolioWealth x₀ - m.qMin) (ω ⟨0, m.steps_pos⟩) := by
  rw [m.terminalWealth_of_steps_eq_one hsteps hP x₀ ω, rebalanceHoldings_apply,
    postWithdrawalWealth_apply, m.withdraw_zero_eq_qMin_of_lt_qMin hw hP,
    m.stockFrac_zero_eq_zero_of_lt_qMin hw hP]
  simp

/-- In a one-step market with positive bond volatility and insolvent initial wealth
`portfolioWealth x₀ < qMin`, the terminal wealth law of every admissible control has no atoms
(`NullSingletonClass`). -/
theorem TwoFundMarket.nullSingletonClass_map_terminalWealth_of_steps_eq_one_insolvent
    {m : TwoFundMarket} (hsteps : m.steps = 1) (hσb : 0 < m.bond.volatility)
    {x₀ : ℝ × ℝ} (hw : portfolioWealth x₀ < m.qMin)
    {P : FeedbackControl m.steps} (hP : P ∈ m.admissibleControls) :
    NullSingletonClass (m.trajectoryMeasure.map (m.terminalWealth P x₀)) := by
  let c : ℝ := portfolioWealth x₀ - m.qMin
  have hc : c ≠ 0 := sub_ne_zero.mpr hw.ne
  let F : StepShock → ℝ := fun ξ ↦ c * m.bondStepMultiplier c ξ
  have hF : Measurable F := (measurable_bondStepMultiplier_aux m c).const_mul c
  rw [map_terminalWealth_eq_step_aux hF
    (m.terminalWealth_of_steps_eq_one_insolvent hsteps hw hP)]
  have hdt : Real.sqrt m.dt ≠ 0 := (Real.sqrt_pos.mpr m.dt_pos).ne'
  by_cases hρ : m.correlation = 0
  · refine nullSingleton_step_of_inj_snd_aux m hF fun g₁ j a b hab ↦ ?_
    have hexp : m.bondStepMultiplier c ((g₁, a), j) = m.bondStepMultiplier c ((g₁, b), j) :=
      mul_left_cancel₀ hc hab
    rw [m.bondStepMultiplier_apply, m.bondStepMultiplier_apply,
      m.bondWienerInc_apply, m.bondWienerInc_apply, hρ] at hexp
    have hlin := Real.exp_injective hexp
    simp only [zero_mul, zero_add, zero_pow (by decide : 2 ≠ 0), sub_zero, Real.sqrt_one,
      one_mul] at hlin
    exact mul_left_cancel₀ hdt (mul_left_cancel₀ hσb.ne' (by linarith))
  · refine nullSingleton_step_of_inj_fst_aux m hF fun g₂ j a b hab ↦ ?_
    have hexp : m.bondStepMultiplier c ((a, g₂), j) = m.bondStepMultiplier c ((b, g₂), j) :=
      mul_left_cancel₀ hc hab
    rw [m.bondStepMultiplier_apply, m.bondStepMultiplier_apply,
      m.bondWienerInc_apply, m.bondWienerInc_apply] at hexp
    have hlin := Real.exp_injective hexp
    have hmul : m.bond.volatility * (Real.sqrt m.dt * (m.correlation * a)) =
        m.bond.volatility * (Real.sqrt m.dt * (m.correlation * b)) := by linarith
    exact mul_left_cancel₀ hρ (mul_left_cancel₀ hdt (mul_left_cancel₀ hσb.ne' hmul))

end Papers.arxiv_2502_16364
