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

public import PaperLib.Probability.Decision.RiskMeasure
public import Papers.arxiv_2502_16364.Defs

/-!
# Reward, Tail-Risk Measures, and Scalarized Pareto Control Formulations

This module formalizes the Section 3 reward and tail-risk measures and the Section 4 scalarized
Pareto control problems of Peter A. Forsyth and Yuying Li, *Risk Measures for DC Pension Plan
Decumulation* (`arXiv:2502.16364v1`), under standard Lean axioms:

1. **Reward and risk measures**: expected total withdrawals (`expectedWithdrawals`), probability of
   shortfall (`probShortfall`), linear shortfall (`linearShortfall`), left-tail expected shortfall
   of terminal wealth (`expectedShortfallWealth` via canonical
   `ProbabilityTheory.rvExpectedShortfall`), and left-tail Value-at-Risk (`wealthValueAtRisk` via
   canonical `ProbabilityTheory.rvValueAtRisk`).
2. **Scalarized Pareto control problems**: `EW-PS`, `EW-LS`, `EW-ES` (both the Rockafellar–Uryasev
   outer-supremum objective `ewEsObjective` and the literal inner-supremum expression
   `ewEsLiteralInnerSupObjective`), the outer threshold objective `ewEsOuterObjective`, and the
   subgame `EW-LS_{t_n}` objective `ewLsTailObjective`.
3. **Optimality predicates, parameter domains, invertibility, and optimal control sets**:
   `SolvesEwPs`, `SolvesEwLs`, `SolvesEwEs`, `SolvesOuterVar`, `SolvesEwLsTail`, parameter domains
   `esParamDomain`, `lsParamDomain`, `restrictedLsDomain`, induced shortfall probability
   `optimalShortfallProb`, `AlphaStarWellDefined`, `AssumptionAlphaInvertibleAt`, and optimal
   control sets `optimalEsControlSet`, `optimalLsControlSet`, `optimalRestrictedLsControlSet`.

## Main declarations

* `Papers.arxiv_2502_16364.TwoFundMarket.expectedWithdrawals`,
  `Papers.arxiv_2502_16364.TwoFundMarket.probShortfall`,
  `Papers.arxiv_2502_16364.TwoFundMarket.linearShortfall`,
  `Papers.arxiv_2502_16364.TwoFundMarket.expectedShortfallWealth`,
  `Papers.arxiv_2502_16364.TwoFundMarket.wealthValueAtRisk`
* `Papers.arxiv_2502_16364.TwoFundMarket.ewPsObjective`,
  `Papers.arxiv_2502_16364.TwoFundMarket.ewLsObjective`,
  `Papers.arxiv_2502_16364.TwoFundMarket.ewEsAuxObjective`,
  `Papers.arxiv_2502_16364.TwoFundMarket.ewEsObjective`,
  `Papers.arxiv_2502_16364.TwoFundMarket.ewEsOuterObjective`,
  `Papers.arxiv_2502_16364.TwoFundMarket.ewLsTailObjective`
* `Papers.arxiv_2502_16364.TwoFundMarket.SolvesEwPs`,
  `Papers.arxiv_2502_16364.TwoFundMarket.SolvesEwLs`,
  `Papers.arxiv_2502_16364.TwoFundMarket.SolvesEwEs`,
  `Papers.arxiv_2502_16364.TwoFundMarket.SolvesOuterVar`,
  `Papers.arxiv_2502_16364.TwoFundMarket.SolvesEwLsTail`
* `Papers.arxiv_2502_16364.TwoFundMarket.AlphaStarWellDefined`,
  `Papers.arxiv_2502_16364.TwoFundMarket.optimalShortfallProb`,
  `Papers.arxiv_2502_16364.TwoFundMarket.AssumptionAlphaInvertibleAt`,
  `Papers.arxiv_2502_16364.TwoFundMarket.optimalEsControlSet`,
  `Papers.arxiv_2502_16364.TwoFundMarket.optimalLsControlSet`,
  `Papers.arxiv_2502_16364.TwoFundMarket.optimalRestrictedLsControlSet`

## Source correspondence

* `paper.tex` (`arXiv:2502.16364v1`):
  Section 3 (`\label{def:ES}`, Table `\label{acro_def}`), Section 4.

## Formalization Notes

In `paper.tex` equation `\eqref{EW_ES_0}` (lines 764–775), `\sup_{W'}` is printed inside the
expectation brackets `E[...]`, whereas line 758, Rockafellar–Uryasev (2000), and the interchanged
formulation `\eqref{EW_ES_1}` (lines 783–795) place `\sup_{W'}` outside `E[...]`. Here
`ewEsObjective` formalizes `\sup_{W'} E[...]` and `ewEsLiteralInnerSupObjective` records the
literal inner-supremum expression for comparison; see `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2502_16364

/-! ### Reward and tail-risk measures -/

/-- Expected total real withdrawals `\mathrm{EW}(\mathcal{X}_0^-, t_0^-) = E[\sum_{i=0}^M
\mathfrak{q}_i]`. -/
noncomputable def TwoFundMarket.expectedWithdrawals
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (P : FeedbackControl m.steps) : ℝ :=
  ∫ ω, m.totalWithdrawals P x₀ ω ∂m.trajectoryMeasure

theorem TwoFundMarket.expectedWithdrawals_def (m : TwoFundMarket) (x₀ : ℝ × ℝ) :
    m.expectedWithdrawals x₀ = fun P ↦ ∫ ω, m.totalWithdrawals P x₀ ω ∂m.trajectoryMeasure := by rfl

@[simp, grind =] theorem TwoFundMarket.expectedWithdrawals_apply
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (P : FeedbackControl m.steps) :
    m.expectedWithdrawals x₀ P = ∫ ω, m.totalWithdrawals P x₀ ω ∂m.trajectoryMeasure := by rfl

/-- Probability of shortfall `\mathrm{PS}(\mathcal{X}_0^-, t_0^-) = P(W_T < \mathbb{W})` below
target wealth `Wbar`. -/
noncomputable def TwoFundMarket.probShortfall
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (Wbar : ℝ) (P : FeedbackControl m.steps) : ℝ :=
  m.trajectoryMeasure.real {ω | m.terminalWealth P x₀ ω < Wbar}

theorem TwoFundMarket.probShortfall_def (m : TwoFundMarket) (x₀ : ℝ × ℝ) (Wbar : ℝ) :
    m.probShortfall x₀ Wbar =
      fun P ↦ m.trajectoryMeasure.real {ω | m.terminalWealth P x₀ ω < Wbar} := by rfl

@[simp, grind =] theorem TwoFundMarket.probShortfall_apply
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (Wbar : ℝ) (P : FeedbackControl m.steps) :
    m.probShortfall x₀ Wbar P =
      m.trajectoryMeasure.real {ω | m.terminalWealth P x₀ ω < Wbar} := by rfl

/-- Linear shortfall `\mathrm{LS}(\mathcal{X}_0^-, t_0^-) = E[\min(W_T - \mathbb{W}, 0)]` relative
to target wealth `Wbar`. -/
noncomputable def TwoFundMarket.linearShortfall
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (Wbar : ℝ) (P : FeedbackControl m.steps) : ℝ :=
  ∫ ω, min (m.terminalWealth P x₀ ω - Wbar) 0 ∂m.trajectoryMeasure

theorem TwoFundMarket.linearShortfall_def (m : TwoFundMarket) (x₀ : ℝ × ℝ) (Wbar : ℝ) :
    m.linearShortfall x₀ Wbar =
      fun P ↦ ∫ ω, min (m.terminalWealth P x₀ ω - Wbar) 0 ∂m.trajectoryMeasure := by rfl

@[simp, grind =] theorem TwoFundMarket.linearShortfall_apply
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (Wbar : ℝ) (P : FeedbackControl m.steps) :
    m.linearShortfall x₀ Wbar P =
      ∫ ω, min (m.terminalWealth P x₀ ω - Wbar) 0 ∂m.trajectoryMeasure := by rfl

/-- Left-tail Expected Shortfall `\mathrm{ES}(\mathcal{X}_0^-, t_0^-)` of terminal wealth `W_T` at
tail probability `α ∈ (0, 1)`, expressed on canonical `ProbabilityTheory.rvExpectedShortfall` via
`-ES_{1 - α}(-W_T)`. -/
noncomputable def TwoFundMarket.expectedShortfallWealth
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (α : ℝ) (P : FeedbackControl m.steps) : ℝ :=
  -rvExpectedShortfall m.trajectoryMeasure (1 - α) (fun ω ↦ -m.terminalWealth P x₀ ω)

theorem TwoFundMarket.expectedShortfallWealth_def (m : TwoFundMarket) (x₀ : ℝ × ℝ) (α : ℝ) :
    m.expectedShortfallWealth x₀ α =
      fun P ↦
        -rvExpectedShortfall m.trajectoryMeasure (1 - α) (fun ω ↦ -m.terminalWealth P x₀ ω) := by
  rfl

@[simp, grind =] theorem TwoFundMarket.expectedShortfallWealth_apply
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (α : ℝ) (P : FeedbackControl m.steps) :
    m.expectedShortfallWealth x₀ α P =
      -rvExpectedShortfall m.trajectoryMeasure (1 - α) (fun ω ↦ -m.terminalWealth P x₀ ω) := by rfl

/-- Left-tail `α`-Value-at-Risk of terminal wealth `W_T`, expressed via canonical
`ProbabilityTheory.rvValueAtRisk` as `-VaR_{1 - α}(-W_T)`. -/
noncomputable def TwoFundMarket.wealthValueAtRisk
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (α : ℝ) (P : FeedbackControl m.steps) : ℝ :=
  -rvValueAtRisk m.trajectoryMeasure (1 - α) (fun ω ↦ -m.terminalWealth P x₀ ω)

theorem TwoFundMarket.wealthValueAtRisk_def (m : TwoFundMarket) (x₀ : ℝ × ℝ) (α : ℝ) :
    m.wealthValueAtRisk x₀ α =
      fun P ↦
        -rvValueAtRisk m.trajectoryMeasure (1 - α) (fun ω ↦ -m.terminalWealth P x₀ ω) := by rfl

@[simp, grind =] theorem TwoFundMarket.wealthValueAtRisk_apply
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (α : ℝ) (P : FeedbackControl m.steps) :
    m.wealthValueAtRisk x₀ α P =
      -rvValueAtRisk m.trajectoryMeasure (1 - α) (fun ω ↦ -m.terminalWealth P x₀ ω) := by rfl

/-! ### Shortfall payoffs and scalarized Pareto objectives -/

/-- Indicator shortfall payoff `G_{PS}(W_T, \mathbb{W}) = -1_{W_T < \mathbb{W}}`. -/
noncomputable def payoffPS (Wbar wT : ℝ) : ℝ :=
  -({w : ℝ | w < Wbar}.indicator (1 : ℝ → ℝ) wT)

theorem payoffPS_def (Wbar : ℝ) :
    payoffPS Wbar = fun wT ↦ -({w : ℝ | w < Wbar}.indicator (1 : ℝ → ℝ) wT) := by rfl

@[simp, grind =] theorem payoffPS_apply (Wbar wT : ℝ) :
    payoffPS Wbar wT = -({w : ℝ | w < Wbar}.indicator (1 : ℝ → ℝ) wT) := by rfl

/-- Piecewise-linear shortfall payoff `G_{LS}(W_T, \mathbb{W}) = \min(W_T - \mathbb{W}, 0)`. -/
noncomputable def payoffLS (Wbar wT : ℝ) : ℝ :=
  min (wT - Wbar) 0

theorem payoffLS_def (Wbar : ℝ) : payoffLS Wbar = fun wT ↦ min (wT - Wbar) 0 := by rfl

@[simp, grind =]
theorem payoffLS_apply (Wbar wT : ℝ) : payoffLS Wbar wT = min (wT - Wbar) 0 := by rfl

/-- Scalarized `EW-PS_{t_0}(\mathbb{W}, κ)` objective with terminal stabilization term `ε W_T`. -/
noncomputable def TwoFundMarket.ewPsObjective
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε Wbar κ : ℝ) (P : FeedbackControl m.steps) : ℝ :=
  ∫ ω, (m.totalWithdrawals P x₀ ω + κ * payoffPS Wbar (m.terminalWealth P x₀ ω) +
      ε * m.terminalWealth P x₀ ω) ∂m.trajectoryMeasure

theorem TwoFundMarket.ewPsObjective_def
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε Wbar κ : ℝ) :
    m.ewPsObjective x₀ ε Wbar κ = fun P ↦
      ∫ ω, (m.totalWithdrawals P x₀ ω + κ * payoffPS Wbar (m.terminalWealth P x₀ ω) +
          ε * m.terminalWealth P x₀ ω) ∂m.trajectoryMeasure := by rfl

@[simp, grind =] theorem TwoFundMarket.ewPsObjective_apply
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε Wbar κ : ℝ) (P : FeedbackControl m.steps) :
    m.ewPsObjective x₀ ε Wbar κ P =
      ∫ ω, (m.totalWithdrawals P x₀ ω + κ * payoffPS Wbar (m.terminalWealth P x₀ ω) +
          ε * m.terminalWealth P x₀ ω) ∂m.trajectoryMeasure := by rfl

/-- Scalarized `EW-LS_{t_0}(\mathbb{W}, \hat{κ})` objective with terminal stabilization term
`ε W_T`. -/
noncomputable def TwoFundMarket.ewLsObjective
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ) (P : FeedbackControl m.steps) : ℝ :=
  ∫ ω, (m.totalWithdrawals P x₀ ω + κHat * payoffLS Wbar (m.terminalWealth P x₀ ω) +
      ε * m.terminalWealth P x₀ ω) ∂m.trajectoryMeasure

theorem TwoFundMarket.ewLsObjective_def
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ) :
    m.ewLsObjective x₀ ε Wbar κHat = fun P ↦
      ∫ ω, (m.totalWithdrawals P x₀ ω + κHat * payoffLS Wbar (m.terminalWealth P x₀ ω) +
          ε * m.terminalWealth P x₀ ω) ∂m.trajectoryMeasure := by rfl

@[simp, grind =] theorem TwoFundMarket.ewLsObjective_apply
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ) (P : FeedbackControl m.steps) :
    m.ewLsObjective x₀ ε Wbar κHat P =
      ∫ ω, (m.totalWithdrawals P x₀ ω + κHat * payoffLS Wbar (m.terminalWealth P x₀ ω) +
          ε * m.terminalWealth P x₀ ω) ∂m.trajectoryMeasure := by rfl

/-- Joint Rockafellar–Uryasev `EW-ES` auxiliary objective
`E[\sum q_i + κ(W' + α⁻¹ \min(W_T - W', 0)) + ε W_T]`. -/
noncomputable def TwoFundMarket.ewEsAuxObjective
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε α κ Wprime : ℝ) (P : FeedbackControl m.steps) : ℝ :=
  ∫ ω, (m.totalWithdrawals P x₀ ω +
      κ * (Wprime + α⁻¹ * min (m.terminalWealth P x₀ ω - Wprime) 0) +
      ε * m.terminalWealth P x₀ ω) ∂m.trajectoryMeasure

theorem TwoFundMarket.ewEsAuxObjective_def
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε α κ Wprime : ℝ) :
    m.ewEsAuxObjective x₀ ε α κ Wprime = fun P ↦
      ∫ ω, (m.totalWithdrawals P x₀ ω +
          κ * (Wprime + α⁻¹ * min (m.terminalWealth P x₀ ω - Wprime) 0) +
          ε * m.terminalWealth P x₀ ω) ∂m.trajectoryMeasure := by rfl

@[simp, grind =] theorem TwoFundMarket.ewEsAuxObjective_apply
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε α κ Wprime : ℝ) (P : FeedbackControl m.steps) :
    m.ewEsAuxObjective x₀ ε α κ Wprime P =
      ∫ ω, (m.totalWithdrawals P x₀ ω +
          κ * (Wprime + α⁻¹ * min (m.terminalWealth P x₀ ω - Wprime) 0) +
          ε * m.terminalWealth P x₀ ω) ∂m.trajectoryMeasure := by rfl

/-- Pre-commitment `EW-ES_{t_0}(α, κ)` objective
`\sup_{W' ∈ ℝ} E[\sum q_i + κ(W' + α⁻¹ \min(W_T - W', 0)) + ε W_T]`. -/
noncomputable def TwoFundMarket.ewEsObjective
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε α κ : ℝ) (P : FeedbackControl m.steps) : ℝ :=
  sSup (Set.range fun Wprime : ℝ ↦ m.ewEsAuxObjective x₀ ε α κ Wprime P)

theorem TwoFundMarket.ewEsObjective_def (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε α κ : ℝ) :
    m.ewEsObjective x₀ ε α κ =
      fun P ↦ sSup (Set.range fun Wprime : ℝ ↦ m.ewEsAuxObjective x₀ ε α κ Wprime P) := by rfl

@[simp, grind =] theorem TwoFundMarket.ewEsObjective_apply
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε α κ : ℝ) (P : FeedbackControl m.steps) :
    m.ewEsObjective x₀ ε α κ P =
      sSup (Set.range fun Wprime : ℝ ↦ m.ewEsAuxObjective x₀ ε α κ Wprime P) := by rfl

/-- Literal inner-supremum expression
`E[\sum q_i + κ \sup_{W' ∈ ℝ}(W' + α⁻¹ \min(W_T - W', 0)) + ε W_T]` with the supremum placed
inside the expectation operator. -/
noncomputable def TwoFundMarket.ewEsLiteralInnerSupObjective
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε α κ : ℝ) (P : FeedbackControl m.steps) : ℝ :=
  ∫ ω, (m.totalWithdrawals P x₀ ω +
      κ * sSup (Set.range fun Wprime : ℝ ↦
        Wprime + α⁻¹ * min (m.terminalWealth P x₀ ω - Wprime) 0) +
      ε * m.terminalWealth P x₀ ω) ∂m.trajectoryMeasure

theorem TwoFundMarket.ewEsLiteralInnerSupObjective_def
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε α κ : ℝ) :
    m.ewEsLiteralInnerSupObjective x₀ ε α κ = fun P ↦
      ∫ ω, (m.totalWithdrawals P x₀ ω +
          κ * sSup (Set.range fun Wprime : ℝ ↦
            Wprime + α⁻¹ * min (m.terminalWealth P x₀ ω - Wprime) 0) +
          ε * m.terminalWealth P x₀ ω) ∂m.trajectoryMeasure := by rfl

@[simp, grind =] theorem TwoFundMarket.ewEsLiteralInnerSupObjective_apply
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε α κ : ℝ) (P : FeedbackControl m.steps) :
    m.ewEsLiteralInnerSupObjective x₀ ε α κ P =
      ∫ ω, (m.totalWithdrawals P x₀ ω +
          κ * sSup (Set.range fun Wprime : ℝ ↦
            Wprime + α⁻¹ * min (m.terminalWealth P x₀ ω - Wprime) 0) +
          ε * m.terminalWealth P x₀ ω) ∂m.trajectoryMeasure := by rfl

/-- Outer threshold value function `W' ↦ \sup_{\mathcal{P}_0 ∈ \mathcal{A}} J_{α,κ}(W',
\mathcal{P}_0)` obtained by interchanging the order of suprema in `EW-ES`. -/
noncomputable def TwoFundMarket.ewEsOuterObjective
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε α κ Wprime : ℝ) : ℝ :=
  sSup (m.ewEsAuxObjective x₀ ε α κ Wprime '' m.admissibleControls)

theorem TwoFundMarket.ewEsOuterObjective_def
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε α κ : ℝ) :
    m.ewEsOuterObjective x₀ ε α κ =
      fun Wprime ↦ sSup (m.ewEsAuxObjective x₀ ε α κ Wprime '' m.admissibleControls) := by rfl

@[simp, grind =] theorem TwoFundMarket.ewEsOuterObjective_apply
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε α κ Wprime : ℝ) :
    m.ewEsOuterObjective x₀ ε α κ Wprime =
      sSup (m.ewEsAuxObjective x₀ ε α κ Wprime '' m.admissibleControls) := by rfl

/-- Tail `EW-LS_{t_n}(\mathbb{W}, \hat{κ})` objective starting from state `x_n = (s, b)` at date
`t_n`. -/
noncomputable def TwoFundMarket.ewLsTailObjective
    (m : TwoFundMarket) (n : ℕ) (x_n : ℝ × ℝ) (ε Wbar κHat : ℝ)
    (Pn : TailControl m.steps n) : ℝ :=
  ∫ ω, (m.tailTotalWithdrawals n Pn x_n ω +
      κHat * payoffLS Wbar (m.tailTerminalWealth n Pn x_n ω) +
      ε * m.tailTerminalWealth n Pn x_n ω) ∂m.tailTrajectoryMeasure n

theorem TwoFundMarket.ewLsTailObjective_def
    (m : TwoFundMarket) (n : ℕ) (x_n : ℝ × ℝ) (ε Wbar κHat : ℝ) :
    m.ewLsTailObjective n x_n ε Wbar κHat = fun Pn ↦
      ∫ ω, (m.tailTotalWithdrawals n Pn x_n ω +
          κHat * payoffLS Wbar (m.tailTerminalWealth n Pn x_n ω) +
          ε * m.tailTerminalWealth n Pn x_n ω) ∂m.tailTrajectoryMeasure n := by rfl

@[simp, grind =] theorem TwoFundMarket.ewLsTailObjective_apply
    (m : TwoFundMarket) (n : ℕ) (x_n : ℝ × ℝ) (ε Wbar κHat : ℝ)
    (Pn : TailControl m.steps n) :
    m.ewLsTailObjective n x_n ε Wbar κHat Pn =
      ∫ ω, (m.tailTotalWithdrawals n Pn x_n ω +
          κHat * payoffLS Wbar (m.tailTerminalWealth n Pn x_n ω) +
          ε * m.tailTerminalWealth n Pn x_n ω) ∂m.tailTrajectoryMeasure n := by rfl

/-! ### Optimality predicates, parameter domains, invertibility, and optimal control sets -/

/-- Control `P` solves `EW-PS_{t_0}(\mathbb{W}, κ)`. -/
def TwoFundMarket.SolvesEwPs
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε Wbar κ : ℝ) (P : FeedbackControl m.steps) : Prop :=
  P ∈ m.admissibleControls ∧ IsMaxOn (m.ewPsObjective x₀ ε Wbar κ) m.admissibleControls P

theorem TwoFundMarket.solvesEwPs_def
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε Wbar κ : ℝ) (P : FeedbackControl m.steps) :
    m.SolvesEwPs x₀ ε Wbar κ P =
      (P ∈ m.admissibleControls ∧
        IsMaxOn (m.ewPsObjective x₀ ε Wbar κ) m.admissibleControls P) := by rfl

@[simp, grind =] theorem TwoFundMarket.solvesEwPs_iff
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε Wbar κ : ℝ) (P : FeedbackControl m.steps) :
    m.SolvesEwPs x₀ ε Wbar κ P ↔
      P ∈ m.admissibleControls ∧ IsMaxOn (m.ewPsObjective x₀ ε Wbar κ) m.admissibleControls P := by
  rfl

/-- Control `P` solves `EW-LS_{t_0}(\mathbb{W}, \hat{κ})`. -/
def TwoFundMarket.SolvesEwLs
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ) (P : FeedbackControl m.steps) : Prop :=
  P ∈ m.admissibleControls ∧ IsMaxOn (m.ewLsObjective x₀ ε Wbar κHat) m.admissibleControls P

theorem TwoFundMarket.solvesEwLs_def
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ) (P : FeedbackControl m.steps) :
    m.SolvesEwLs x₀ ε Wbar κHat P =
      (P ∈ m.admissibleControls ∧
        IsMaxOn (m.ewLsObjective x₀ ε Wbar κHat) m.admissibleControls P) := by rfl

@[simp, grind =] theorem TwoFundMarket.solvesEwLs_iff
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ) (P : FeedbackControl m.steps) :
    m.SolvesEwLs x₀ ε Wbar κHat P ↔
      P ∈ m.admissibleControls ∧
        IsMaxOn (m.ewLsObjective x₀ ε Wbar κHat) m.admissibleControls P := by rfl

/-- Control `P` solves `EW-ES_{t_0}(α, κ)`. -/
def TwoFundMarket.SolvesEwEs
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε α κ : ℝ) (P : FeedbackControl m.steps) : Prop :=
  P ∈ m.admissibleControls ∧ IsMaxOn (m.ewEsObjective x₀ ε α κ) m.admissibleControls P

theorem TwoFundMarket.solvesEwEs_def
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε α κ : ℝ) (P : FeedbackControl m.steps) :
    m.SolvesEwEs x₀ ε α κ P =
      (P ∈ m.admissibleControls ∧
        IsMaxOn (m.ewEsObjective x₀ ε α κ) m.admissibleControls P) := by rfl

@[simp, grind =] theorem TwoFundMarket.solvesEwEs_iff
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε α κ : ℝ) (P : FeedbackControl m.steps) :
    m.SolvesEwEs x₀ ε α κ P ↔
      P ∈ m.admissibleControls ∧ IsMaxOn (m.ewEsObjective x₀ ε α κ) m.admissibleControls P := by
  rfl

/-- Threshold `Wstar` is a global maximizer of the outer `EW-ES` optimization objective
`ewEsOuterObjective` on `ℝ`. -/
def TwoFundMarket.SolvesOuterVar
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε α κ Wstar : ℝ) : Prop :=
  IsMaxOn (m.ewEsOuterObjective x₀ ε α κ) Set.univ Wstar

theorem TwoFundMarket.solvesOuterVar_def
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε α κ Wstar : ℝ) :
    m.SolvesOuterVar x₀ ε α κ Wstar =
      IsMaxOn (m.ewEsOuterObjective x₀ ε α κ) Set.univ Wstar := by rfl

@[simp, grind =] theorem TwoFundMarket.solvesOuterVar_iff
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε α κ Wstar : ℝ) :
    m.SolvesOuterVar x₀ ε α κ Wstar ↔ IsMaxOn (m.ewEsOuterObjective x₀ ε α κ) Set.univ Wstar := by
  rfl

/-- Tail control `Pn` solves the subgame problem `EW-LS_{t_n}(\mathbb{W}, \hat{κ})` at state
`x_n`. -/
def TwoFundMarket.SolvesEwLsTail
    (m : TwoFundMarket) {n : ℕ} (hn : n ≤ m.steps) (x_n : ℝ × ℝ) (ε Wbar κHat : ℝ)
    (Pn : TailControl m.steps n) : Prop :=
  Pn ∈ m.admissibleTailControls hn ∧
    IsMaxOn (m.ewLsTailObjective n x_n ε Wbar κHat) (m.admissibleTailControls hn) Pn

theorem TwoFundMarket.solvesEwLsTail_def
    (m : TwoFundMarket) {n : ℕ} (hn : n ≤ m.steps) (x_n : ℝ × ℝ) (ε Wbar κHat : ℝ)
    (Pn : TailControl m.steps n) :
    m.SolvesEwLsTail hn x_n ε Wbar κHat Pn =
      (Pn ∈ m.admissibleTailControls hn ∧
        IsMaxOn (m.ewLsTailObjective n x_n ε Wbar κHat) (m.admissibleTailControls hn) Pn) := by rfl

@[simp, grind =] theorem TwoFundMarket.solvesEwLsTail_iff
    (m : TwoFundMarket) {n : ℕ} (hn : n ≤ m.steps) (x_n : ℝ × ℝ) (ε Wbar κHat : ℝ)
    (Pn : TailControl m.steps n) :
    m.SolvesEwLsTail hn x_n ε Wbar κHat Pn ↔
      Pn ∈ m.admissibleTailControls hn ∧
        IsMaxOn (m.ewLsTailObjective n x_n ε Wbar κHat) (m.admissibleTailControls hn) Pn := by rfl

/-- Parameter domain `\mathcal{D}_{ES} = \{(α, κ) \mid 0 < α < 1 ∧ κ > 0\}`. -/
def esParamDomain : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2}

theorem esParamDomain_def : esParamDomain = {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2} := by rfl

@[simp, grind =] theorem mem_esParamDomain_iff (p : ℝ × ℝ) :
    p ∈ esParamDomain ↔ 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 := by rfl

/-- Parameter domain `\mathcal{D}_{LS} = \{(\mathbb{W}, \hat{κ}) \mid \hat{κ} > 0\}`. -/
def lsParamDomain : Set (ℝ × ℝ) :=
  {p | 0 < p.2}

theorem lsParamDomain_def : lsParamDomain = {p | 0 < p.2} := by rfl

@[simp, grind =] theorem mem_lsParamDomain_iff (p : ℝ × ℝ) : p ∈ lsParamDomain ↔ 0 < p.2 := by rfl

/-- Set `\mathcal{H}_{ES}^*` of all optimal `EW-ES_{t_0}` controls across
`(α, κ) ∈ \mathcal{D}_{ES}`. -/
def TwoFundMarket.optimalEsControlSet
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε : ℝ) : Set (FeedbackControl m.steps) :=
  {P | ∃ p ∈ esParamDomain, m.SolvesEwEs x₀ ε p.1 p.2 P}

theorem TwoFundMarket.optimalEsControlSet_def
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε : ℝ) :
    m.optimalEsControlSet x₀ ε = {P | ∃ p ∈ esParamDomain, m.SolvesEwEs x₀ ε p.1 p.2 P} := by rfl

@[simp, grind =] theorem TwoFundMarket.mem_optimalEsControlSet_iff
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε : ℝ) (P : FeedbackControl m.steps) :
    P ∈ m.optimalEsControlSet x₀ ε ↔ ∃ p ∈ esParamDomain, m.SolvesEwEs x₀ ε p.1 p.2 P := by rfl

/-- Set `\mathcal{H}_{LS}^*` of all optimal `EW-LS_{t_0}` controls across
`(\mathbb{W}, \hat{κ}) ∈ \mathcal{D}_{LS}`. -/
def TwoFundMarket.optimalLsControlSet
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε : ℝ) : Set (FeedbackControl m.steps) :=
  {P | ∃ p ∈ lsParamDomain, m.SolvesEwLs x₀ ε p.1 p.2 P}

theorem TwoFundMarket.optimalLsControlSet_def
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε : ℝ) :
    m.optimalLsControlSet x₀ ε = {P | ∃ p ∈ lsParamDomain, m.SolvesEwLs x₀ ε p.1 p.2 P} := by rfl

@[simp, grind =] theorem TwoFundMarket.mem_optimalLsControlSet_iff
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε : ℝ) (P : FeedbackControl m.steps) :
    P ∈ m.optimalLsControlSet x₀ ε ↔ ∃ p ∈ lsParamDomain, m.SolvesEwLs x₀ ε p.1 p.2 P := by rfl

/-- Well-definedness of `\mathbb{W} ↦ α_{\hat{κ}}^*(\mathbb{W})`: for each target wealth
`\mathbb{W}`, `EW-LS_{t_0}(\mathbb{W}, \hat{κ})` admits at least one optimal control and all
optimal controls yield the same shortfall probability `P(W_T^* < \mathbb{W})`. -/
def TwoFundMarket.AlphaStarWellDefined
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε κHat : ℝ) : Prop :=
  ∀ Wbar : ℝ, (∃ P, m.SolvesEwLs x₀ ε Wbar κHat P) ∧
    ∀ P₁ P₂, m.SolvesEwLs x₀ ε Wbar κHat P₁ → m.SolvesEwLs x₀ ε Wbar κHat P₂ →
      m.probShortfall x₀ Wbar P₁ = m.probShortfall x₀ Wbar P₂

theorem TwoFundMarket.alphaStarWellDefined_def
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε κHat : ℝ) :
    m.AlphaStarWellDefined x₀ ε κHat =
      (∀ Wbar : ℝ, (∃ P, m.SolvesEwLs x₀ ε Wbar κHat P) ∧
        ∀ P₁ P₂, m.SolvesEwLs x₀ ε Wbar κHat P₁ → m.SolvesEwLs x₀ ε Wbar κHat P₂ →
          m.probShortfall x₀ Wbar P₁ = m.probShortfall x₀ Wbar P₂) := by rfl

@[simp, grind =] theorem TwoFundMarket.alphaStarWellDefined_iff
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε κHat : ℝ) :
    m.AlphaStarWellDefined x₀ ε κHat ↔
      ∀ Wbar : ℝ, (∃ P, m.SolvesEwLs x₀ ε Wbar κHat P) ∧
        ∀ P₁ P₂, m.SolvesEwLs x₀ ε Wbar κHat P₁ → m.SolvesEwLs x₀ ε Wbar κHat P₂ →
          m.probShortfall x₀ Wbar P₁ = m.probShortfall x₀ Wbar P₂ := by rfl

/-- Induced shortfall probability `α_{\hat{κ}}^*(\mathbb{W}) = P(W_T^* < \mathbb{W})` of an
optimal `EW-LS_{t_0}(\mathbb{W}, \hat{κ})` control, defaulting to `0` if no optimal control exists.
Under `AlphaStarWellDefined`, this value is independent of the choice of optimal control. -/
noncomputable def TwoFundMarket.optimalShortfallProb
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε κHat Wbar : ℝ) : ℝ := by
  classical
  exact if h : ∃ P, m.SolvesEwLs x₀ ε Wbar κHat P then m.probShortfall x₀ Wbar h.choose else 0

/-- Whenever `EW-LS_{t_0}(\mathbb{W}, \hat{κ})` has at least one optimal control, there exists an
optimal control whose shortfall probability realizes `optimalShortfallProb`. -/
theorem TwoFundMarket.exists_solvesEwLs_and_optimalShortfallProb_eq
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε κHat Wbar : ℝ)
    (hex : ∃ P, m.SolvesEwLs x₀ ε Wbar κHat P) :
    ∃ P, m.SolvesEwLs x₀ ε Wbar κHat P ∧
      m.optimalShortfallProb x₀ ε κHat Wbar = m.probShortfall x₀ Wbar P := by
  classical
  refine ⟨hex.choose, hex.choose_spec, ?_⟩
  change (if h : ∃ P, m.SolvesEwLs x₀ ε Wbar κHat P then m.probShortfall x₀ Wbar h.choose
    else 0) = _
  exact dite_eq_left hex

/-- Under `AlphaStarWellDefined`, `optimalShortfallProb` equals `probShortfall` of any optimal
`EW-LS_{t_0}(\mathbb{W}, \hat{κ})` control `P`. -/
theorem TwoFundMarket.optimalShortfallProb_eq_of_alphaStarWellDefined
    {m : TwoFundMarket} {x₀ : ℝ × ℝ} {ε κHat Wbar : ℝ} {P : FeedbackControl m.steps}
    (hwd : m.AlphaStarWellDefined x₀ ε κHat) (hP : m.SolvesEwLs x₀ ε Wbar κHat P) :
    m.optimalShortfallProb x₀ ε κHat Wbar = m.probShortfall x₀ Wbar P := by
  obtain ⟨P₀, hP₀, heq⟩ := m.exists_solvesEwLs_and_optimalShortfallProb_eq x₀ ε κHat Wbar ⟨P, hP⟩
  exact heq.trans ((hwd Wbar).2 P₀ P hP₀ hP)

/-- If all optimal controls of `EW-LS_{t_0}(\mathbb{W}, \hat{κ})` have shortfall probability `α`
and `P` solves `EW-LS_{t_0}(\mathbb{W}, \hat{κ})`, then `optimalShortfallProb` equals `α`. -/
theorem TwoFundMarket.optimalShortfallProb_eq_of_forall_solvesEwLs
    {m : TwoFundMarket} {x₀ : ℝ × ℝ} {ε κHat Wbar α : ℝ} {P : FeedbackControl m.steps}
    (hP : m.SolvesEwLs x₀ ε Wbar κHat P)
    (hall : ∀ Q, m.SolvesEwLs x₀ ε Wbar κHat Q → m.probShortfall x₀ Wbar Q = α) :
    m.optimalShortfallProb x₀ ε κHat Wbar = α := by
  obtain ⟨Q, hQ, heq⟩ := m.exists_solvesEwLs_and_optimalShortfallProb_eq x₀ ε κHat Wbar ⟨P, hP⟩
  exact heq.trans (hall Q hQ)

/-- Restricted `EW-LS` parameter domain
`\mathcal{D}_{LS}^+ = \{(\mathbb{W}, \hat{κ}) \mid 0 < α_{\hat{κ}}^*(\mathbb{W}) < 1 ∧
\hat{κ} > 0\}`. -/
def TwoFundMarket.restrictedLsDomain
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < m.optimalShortfallProb x₀ ε p.2 p.1 ∧
    m.optimalShortfallProb x₀ ε p.2 p.1 < 1 ∧ 0 < p.2}

theorem TwoFundMarket.restrictedLsDomain_def
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε : ℝ) :
    m.restrictedLsDomain x₀ ε =
      {p | 0 < m.optimalShortfallProb x₀ ε p.2 p.1 ∧
        m.optimalShortfallProb x₀ ε p.2 p.1 < 1 ∧ 0 < p.2} := by rfl

@[simp, grind =] theorem TwoFundMarket.mem_restrictedLsDomain_iff
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε : ℝ) (p : ℝ × ℝ) :
    p ∈ m.restrictedLsDomain x₀ ε ↔
      0 < m.optimalShortfallProb x₀ ε p.2 p.1 ∧
        m.optimalShortfallProb x₀ ε p.2 p.1 < 1 ∧ 0 < p.2 := by rfl

/-- Pointwise invertibility condition on `α_{\hat{κ}}^*(\cdot)` at
`(\mathbb{W}, \hat{κ}) ∈ \mathcal{D}_{LS}^+` across all `(\mathbb{W}', \hat{κ}) ∈
\mathcal{D}_{LS}^+`. -/
def TwoFundMarket.AssumptionAlphaInvertibleAt
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ) : Prop :=
  m.AlphaStarWellDefined x₀ ε κHat ∧
    ∀ Wbar' : ℝ, Wbar' ≠ Wbar → (Wbar', κHat) ∈ m.restrictedLsDomain x₀ ε →
      m.optimalShortfallProb x₀ ε κHat Wbar' ≠ m.optimalShortfallProb x₀ ε κHat Wbar

theorem TwoFundMarket.assumptionAlphaInvertibleAt_def
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ) :
    m.AssumptionAlphaInvertibleAt x₀ ε Wbar κHat =
      (m.AlphaStarWellDefined x₀ ε κHat ∧
        ∀ Wbar' : ℝ, Wbar' ≠ Wbar → (Wbar', κHat) ∈ m.restrictedLsDomain x₀ ε →
          m.optimalShortfallProb x₀ ε κHat Wbar' ≠ m.optimalShortfallProb x₀ ε κHat Wbar) := by rfl

@[simp, grind =] theorem TwoFundMarket.assumptionAlphaInvertibleAt_iff
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε Wbar κHat : ℝ) :
    m.AssumptionAlphaInvertibleAt x₀ ε Wbar κHat ↔
      m.AlphaStarWellDefined x₀ ε κHat ∧
        ∀ Wbar' : ℝ, Wbar' ≠ Wbar → (Wbar', κHat) ∈ m.restrictedLsDomain x₀ ε →
          m.optimalShortfallProb x₀ ε κHat Wbar' ≠ m.optimalShortfallProb x₀ ε κHat Wbar := by rfl

/-- Set `\mathcal{H}_{LS}^{*+}` of optimal `EW-LS_{t_0}` controls over
`(\mathbb{W}, \hat{κ}) ∈ \mathcal{D}_{LS}^+`. -/
def TwoFundMarket.optimalRestrictedLsControlSet
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε : ℝ) : Set (FeedbackControl m.steps) :=
  {P | ∃ p ∈ m.restrictedLsDomain x₀ ε, m.SolvesEwLs x₀ ε p.1 p.2 P}

theorem TwoFundMarket.optimalRestrictedLsControlSet_def
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε : ℝ) :
    m.optimalRestrictedLsControlSet x₀ ε =
      {P | ∃ p ∈ m.restrictedLsDomain x₀ ε, m.SolvesEwLs x₀ ε p.1 p.2 P} := by rfl

@[simp, grind =] theorem TwoFundMarket.mem_optimalRestrictedLsControlSet_iff
    (m : TwoFundMarket) (x₀ : ℝ × ℝ) (ε : ℝ) (P : FeedbackControl m.steps) :
    P ∈ m.optimalRestrictedLsControlSet x₀ ε ↔
      ∃ p ∈ m.restrictedLsDomain x₀ ε, m.SolvesEwLs x₀ ε p.1 p.2 P := by rfl

end Papers.arxiv_2502_16364
