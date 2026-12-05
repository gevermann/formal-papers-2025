module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alexander Konrad, Robert Gaugl, Christoph Maier, and Sonja Wogrin, "Implementing Dynamic Power
   Feed-In Limitations of Photovoltaic Systems in Distribution Grids for Generation Expansion
   Planning", arXiv:2503.20619v1, https://arxiv.org/abs/2503.20619v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2503_20619.FeedInLimitation

import PaperLib.Optimization.PiecewiseLinear.BoxMinCost

/-!
# Mixed-Integer Linear Formulation of Dynamic PV Feed-In Limitation

Formalization of the system-cost minimization objective, algorithm cost parameters, and mixed-
integer Big-$M$ active-power regulation constraints for photovoltaic (PV) dynamic feed-in
limitation in distribution grids, adapted from Alexander Konrad, Robert Gaugl, Christoph Maier, and
Sonja Wogrin, *Implementing Dynamic Power Feed-In Limitations of Photovoltaic Systems in
Distribution Grids for Generation Expansion Planning* (`arXiv:2503.20619v1`), in Lean with standard
Lean axioms.

We formalize the trade-plus-slack objective function, prove slack-penalty dominance at the paper's
cost parameters (`500 : 1` and `1000 : 1` penalty ratios) and reduction to weighted PV generation
maximization along slack-free unit-power-factor active-power balances, model both the literal and
repaired Big-$M$ constraint systems, establish standing-assumption-compliant counterexamples for two
formulation discrepancies in the literal indicator constraint, and prove soundness and multi-unit
completeness of the repaired Big-$M$ MIP system relative to `dynamicGeneration` and
`dynamicCurtailment`.

## Main declarations

- **System-cost objective and PV maximization reduction**:
  `Papers.arxiv_2503_20619.costImportTable1`, `Papers.arxiv_2503_20619.costExportTable1`,
  `Papers.arxiv_2503_20619.costPNSTable1`, `Papers.arxiv_2503_20619.costEPSTable1`,
  `Papers.arxiv_2503_20619.table1_penalty_ratios`,
  `Papers.arxiv_2503_20619.systemCostObjective`,
  `Papers.arxiv_2503_20619.systemCostObjectiveIndex`,
  `Papers.arxiv_2503_20619.systemCostObjective_eq_trade_add_slack`,
  `Papers.arxiv_2503_20619.systemCostObjective_table1_lt_of_slack`,
  `Papers.arxiv_2503_20619.systemCostObjective_eq_of_activePowerBalance`,
  `Papers.arxiv_2503_20619.systemCostObjective_lt_iff_pvGen_gt`.
- **Generator-bus aggregations and Big-$M$ MIP constraints**:
  `Papers.arxiv_2503_20619.giOfBus`, `Papers.arxiv_2503_20619.unitAvailGen`,
  `Papers.arxiv_2503_20619.nodalAvailGen`, `Papers.arxiv_2503_20619.nodalInstalledCap`,
  `Papers.arxiv_2503_20619.nodalFeedInCap`, `Papers.arxiv_2503_20619.nodalPVGen`,
  `Papers.arxiv_2503_20619.nodalPVCurt`, `Papers.arxiv_2503_20619.IsMaxProdBound`,
  `Papers.arxiv_2503_20619.IsGenCurtBalance`, `Papers.arxiv_2503_20619.IsDetBinLiteral`,
  `Papers.arxiv_2503_20619.IsDetBinEps`, `Papers.arxiv_2503_20619.IsDetBinRepaired`,
  `Papers.arxiv_2503_20619.IsRegulationUpper`, `Papers.arxiv_2503_20619.IsRegulationLower`,
  `Papers.arxiv_2503_20619.IsRegulationCurtBound`,
  `Papers.arxiv_2503_20619.IsDynamicFeedInMIPLiteral`,
  `Papers.arxiv_2503_20619.IsDynamicFeedInMIPEps`,
  `Papers.arxiv_2503_20619.IsDynamicFeedInMIPRepaired`.
- **Formulation discrepancy counterexamples, repaired exactness, and multi-unit completeness**:
  `Papers.arxiv_2503_20619.erratum1_literal_detBin_multiUnit_infeasible`,
  `Papers.arxiv_2503_20619.erratum2_positive_eps_strip_infeasible`,
  `Papers.arxiv_2503_20619.alpha_eq_one_of_surplus`,
  `Papers.arxiv_2503_20619.alpha_eq_zero_of_lt_cap`,
  `Papers.arxiv_2503_20619.sp_eq_zero_of_le_cap`,
  `Papers.arxiv_2503_20619.nodalPVGen_eq_dynamicGeneration`,
  `Papers.arxiv_2503_20619.nodalPVCurt_eq_dynamicCurtailment`,
  `Papers.arxiv_2503_20619.exists_isDynamicFeedInMIPEps_iff`,
  `Papers.arxiv_2503_20619.exists_isDynamicFeedInMIPRepaired`,
  `Papers.arxiv_2503_20619.mip_multiUnit_twoHour_witness`.

## Source correspondence

Corresponds to
`_Implementing_Dynamic_Power_Feed-In_Limitations-um.tex`
(`arXiv:2503.20619v1`, Section 2.2): Equation (1), Table 1, and Equations (2)–(7).

## Formalization notes

Two formulation discrepancies in the indicator constraint Equation (4) of
`arXiv:2503.20619v1` are recorded and repaired:

1. **Unbound generator index on the right-hand side of Equation (4)**: the left-hand side of
   Equation (4) and Equations (5)–(6) sum over all PV units `gi(pv, i)` at bus `i`, whereas the
   right-hand side of Equation (4) omits `\sum_{gi(pv, i)}` on `FL · P̄_{pv} · scal`. When two PV
   units share a bus and net available feed-in lies strictly between a single unit's cap and the
   nodal cap, the literal system is infeasible for every `M`, every `eps ≥ 0`, and every reference
   unit (`erratum1_literal_detBin_multiUnit_infeasible`). Restoring `\sum_{gi(pv, i)}` yields
   `nodalFeedInCap` (`IsDetBinEps` / `IsDetBinRepaired`).
2. **Open-strip infeasibility for strictly positive `eps > 0` in Equation (4)**: for any `eps > 0`
   and any `M`, capacity factors placing nodal available generation in
   `(nodalFeedInCap + D - eps, nodalFeedInCap + D)` exclude both `α_{h,i} = 0` and `α_{h,i} = 1`
   (`erratum2_positive_eps_strip_infeasible`, `exists_isDynamicFeedInMIPEps_iff`). Setting
   `eps = 0` (`IsDetBinRepaired`) removes the infeasible strip while preserving exactness across
   all regimes (`nodalPVGen_eq_dynamicGeneration`, `exists_isDynamicFeedInMIPRepaired`).
-/

@[expose] public section

namespace Papers.arxiv_2503_20619

/-! ### Objective function, Table 1 cost parameters, and PV maximization reduction -/

/-- Import cost parameter `C^{Imp} = 200` (EUR/MWh or EUR/MVArh). -/
noncomputable def costImportTable1 : ℝ := 200
theorem costImportTable1_def : costImportTable1 = 200 := rfl
@[simp, grind =] theorem costImportTable1_eq : costImportTable1 = 200 := rfl

/-- Export price parameter `C^{Exp} = 200` (EUR/MWh or EUR/MVArh). -/
noncomputable def costExportTable1 : ℝ := 200
theorem costExportTable1_def : costExportTable1 = 200 := rfl
@[simp, grind =] theorem costExportTable1_eq : costExportTable1 = 200 := rfl

/-- Penalty cost `C^{PNS/QNS} = 100000` (EUR/MWh or EUR/MVArh) for power non-served. -/
noncomputable def costPNSTable1 : ℝ := 100000
theorem costPNSTable1_def : costPNSTable1 = 100000 := rfl
@[simp, grind =] theorem costPNSTable1_eq : costPNSTable1 = 100000 := rfl

/-- Penalty cost `C^{EPS/EQS} = 200000` (EUR/MWh or EUR/MVArh) for excess power served. -/
noncomputable def costEPSTable1 : ℝ := 200000
theorem costEPSTable1_def : costEPSTable1 = 200000 := rfl
@[simp, grind =] theorem costEPSTable1_eq : costEPSTable1 = 200000 := rfl

/-- Exact penalty ratios of the cost parameters (`500 : 1` and `1000 : 1` relative to trade). -/
theorem table1_penalty_ratios :
    costPNSTable1 / costImportTable1 = 500 ∧ costEPSTable1 / costImportTable1 = 1000 ∧
      costImportTable1 = costExportTable1 := by norm_num

section Objective

variable {H V : Type*} [Fintype H] [Fintype V]

/-- Total system cost objective over finite time periods `H` (with step durations `dt`) and buses
`V`, combining higher-grid active/reactive import costs minus export revenues and nodal penalty
terms for non-served (`pns`, `qns`) and excess-served (`epsSlack`, `eqsSlack`) power. -/
noncomputable def systemCostObjective (dt : H → ℝ) (cImp cExp cPNS cEPS : ℝ)
    (pImp qImp pExp qExp : H → ℝ) (pns qns epsSlack eqsSlack : H → V → ℝ) : ℝ :=
  (∑ h : H, (pImp h + qImp h) * dt h * cImp) - (∑ h : H, (pExp h + qExp h) * dt h * cExp) +
    (∑ h : H, ∑ i : V, (pns h i + qns h i) * dt h * cPNS) +
    (∑ h : H, ∑ i : V, (epsSlack h i + eqsSlack h i) * dt h * cEPS)

theorem systemCostObjective_def (dt : H → ℝ) (cImp cExp cPNS cEPS : ℝ)
    (pImp qImp pExp qExp : H → ℝ) (pns qns epsSlack eqsSlack : H → V → ℝ) :
    systemCostObjective dt cImp cExp cPNS cEPS pImp qImp pExp qExp pns qns epsSlack eqsSlack =
      (∑ h : H, (pImp h + qImp h) * dt h * cImp) - (∑ h : H, (pExp h + qExp h) * dt h * cExp) +
        (∑ h : H, ∑ i : V, (pns h i + qns h i) * dt h * cPNS) +
        (∑ h : H, ∑ i : V, (epsSlack h i + eqsSlack h i) * dt h * cEPS) := rfl

@[simp, grind =]
theorem systemCostObjective_apply (dt : H → ℝ) (cImp cExp cPNS cEPS : ℝ)
    (pImp qImp pExp qExp : H → ℝ) (pns qns epsSlack eqsSlack : H → V → ℝ) :
    systemCostObjective dt cImp cExp cPNS cEPS pImp qImp pExp qExp pns qns epsSlack eqsSlack =
      (∑ h : H, (pImp h + qImp h) * dt h * cImp) - (∑ h : H, (pExp h + qExp h) * dt h * cExp) +
        (∑ h : H, ∑ i : V, (pns h i + qns h i) * dt h * cPNS) +
        (∑ h : H, ∑ i : V, (epsSlack h i + eqsSlack h i) * dt h * cEPS) := rfl

private lemma sum_nodal_slack_mul (dt : H → ℝ) (c : ℝ) (u w : H → V → ℝ) :
    (∑ h : H, ∑ i : V, (u h i + w h i) * dt h * c) =
      c * ∑ h : H, dt h * ∑ i : V, (u h i + w h i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← mul_assoc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact decomposition of `systemCostObjective` into its slack-free higher-grid trade part plus
weighted non-served and excess-served slack penalties. -/
theorem systemCostObjective_eq_trade_add_slack (dt : H → ℝ) (cImp cExp cPNS cEPS : ℝ)
    (pImp qImp pExp qExp : H → ℝ) (pns qns epsSlack eqsSlack : H → V → ℝ) :
    systemCostObjective dt cImp cExp cPNS cEPS pImp qImp pExp qExp pns qns epsSlack eqsSlack =
      systemCostObjective dt cImp cExp cPNS cEPS pImp qImp pExp qExp (0 : H → V → ℝ) 0 0 0 +
        (cPNS * (∑ h : H, dt h * ∑ i : V, (pns h i + qns h i)) +
          cEPS * (∑ h : H, dt h * ∑ i : V, (epsSlack h i + eqsSlack h i))) := by
  simp only [systemCostObjective_apply, Pi.zero_apply, add_zero, zero_mul, Finset.sum_const_zero]
  linarith [sum_nodal_slack_mul dt cPNS pns qns, sum_nodal_slack_mul dt cEPS epsSlack eqsSlack]

/-- Sharp slack-free dominance at the algorithm's cost parameters: a slack-free dispatch
`(pImp₀, qImp₀, pExp₀, qExp₀)` strictly beats any dispatch `(pImp, qImp, pExp, qExp)` with slack
`(pns, qns, epsSlack, eqsSlack)` if and only if its excess net higher-grid import energy over the
candidate is strictly below `500` times total non-served slack plus `1000` times total
excess-served slack. -/
theorem systemCostObjective_table1_lt_of_slack (dt : H → ℝ)
    (pImp₀ qImp₀ pExp₀ qExp₀ pImp qImp pExp qExp : H → ℝ)
    (pns qns epsSlack eqsSlack : H → V → ℝ) :
    systemCostObjective dt costImportTable1 costExportTable1 costPNSTable1 costEPSTable1
        pImp₀ qImp₀ pExp₀ qExp₀ (0 : H → V → ℝ) 0 0 0 <
      systemCostObjective dt costImportTable1 costExportTable1 costPNSTable1 costEPSTable1
        pImp qImp pExp qExp pns qns epsSlack eqsSlack ↔
      (∑ h : H, dt h * ((pImp₀ h + qImp₀ h - pExp₀ h - qExp₀ h) -
          (pImp h + qImp h - pExp h - qExp h))) <
        500 * (∑ h : H, dt h * ∑ i : V, (pns h i + qns h i)) +
          1000 * (∑ h : H, dt h * ∑ i : V, (epsSlack h i + eqsSlack h i)) := by
  rw [systemCostObjective_eq_trade_add_slack dt costImportTable1 costExportTable1
    costPNSTable1 costEPSTable1 pImp qImp pExp qExp pns qns epsSlack eqsSlack]
  simp only [systemCostObjective_apply, costImportTable1_eq, costExportTable1_eq,
    costPNSTable1_eq, costEPSTable1_eq, Pi.zero_apply, add_zero, zero_mul, Finset.sum_const_zero]
  have hdiff :
      ((∑ h : H, (pImp₀ h + qImp₀ h) * dt h * 200) - (∑ h : H, (pExp₀ h + qExp₀ h) * dt h * 200)) -
        ((∑ h : H, (pImp h + qImp h) * dt h * 200) - (∑ h : H, (pExp h + qExp h) * dt h * 200)) =
        200 * ∑ h : H, dt h * ((pImp₀ h + qImp₀ h - pExp₀ h - qExp₀ h) -
          (pImp h + qImp h - pExp h - qExp h)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun h _ ↦ by ring
  constructor <;> intro h <;> linarith [hdiff]

end Objective

section ObjectiveIndex

variable {T : ℕ} {V : Type*} [Fintype V]

/-- Literal index-weighted specialization of `systemCostObjective` on `Fin T`, where the factor
`h` in the displayed objective is read literally as `((h : ℕ) : ℝ)`. -/
noncomputable def systemCostObjectiveIndex (cImp cExp cPNS cEPS : ℝ)
    (pImp qImp pExp qExp : Fin T → ℝ) (pns qns epsSlack eqsSlack : Fin T → V → ℝ) : ℝ :=
  systemCostObjective (fun h : Fin T ↦ ((h : ℕ) : ℝ)) cImp cExp cPNS cEPS
    pImp qImp pExp qExp pns qns epsSlack eqsSlack

theorem systemCostObjectiveIndex_def (cImp cExp cPNS cEPS : ℝ)
    (pImp qImp pExp qExp : Fin T → ℝ) (pns qns epsSlack eqsSlack : Fin T → V → ℝ) :
    systemCostObjectiveIndex cImp cExp cPNS cEPS pImp qImp pExp qExp pns qns epsSlack eqsSlack =
      systemCostObjective (fun h : Fin T ↦ ((h : ℕ) : ℝ)) cImp cExp cPNS cEPS
        pImp qImp pExp qExp pns qns epsSlack eqsSlack := rfl

@[simp, grind =]
theorem systemCostObjectiveIndex_apply (cImp cExp cPNS cEPS : ℝ)
    (pImp qImp pExp qExp : Fin T → ℝ) (pns qns epsSlack eqsSlack : Fin T → V → ℝ) :
    systemCostObjectiveIndex cImp cExp cPNS cEPS pImp qImp pExp qExp pns qns epsSlack eqsSlack =
      systemCostObjective (fun h : Fin T ↦ ((h : ℕ) : ℝ)) cImp cExp cPNS cEPS
        pImp qImp pExp qExp pns qns epsSlack eqsSlack := rfl

/-- For dispatches supported on period `h = ⟨1, hT⟩`, `systemCostObjectiveIndex` agrees with the
unit-duration (`dt = 1`) objective `systemCostObjective (fun _ ↦ 1)`. -/
theorem systemCostObjectiveIndex_eq_unit_of_support_one (cImp cExp cPNS cEPS : ℝ)
    {pImp qImp pExp qExp : Fin T → ℝ} {pns qns epsSlack eqsSlack : Fin T → V → ℝ}
    (hvanish : ∀ h : Fin T, (h : ℕ) ≠ 1 →
      pImp h = 0 ∧ qImp h = 0 ∧ pExp h = 0 ∧ qExp h = 0 ∧
        (∀ i, pns h i = 0 ∧ qns h i = 0 ∧ epsSlack h i = 0 ∧ eqsSlack h i = 0)) :
    systemCostObjectiveIndex cImp cExp cPNS cEPS pImp qImp pExp qExp pns qns epsSlack eqsSlack =
      systemCostObjective (fun _ ↦ 1) cImp cExp cPNS cEPS
        pImp qImp pExp qExp pns qns epsSlack eqsSlack := by
  simp only [systemCostObjectiveIndex_apply, systemCostObjective_apply]
  have h1 : ∀ f : Fin T → ℝ, (∀ h : Fin T, (h : ℕ) ≠ 1 → f h = 0) →
      ∀ c : ℝ, (∑ h : Fin T, f h * ((h : ℕ) : ℝ) * c) = ∑ h : Fin T, f h * 1 * c := fun f hf c ↦
    Finset.sum_congr rfl fun h _ ↦ by
      by_cases hh : (h : ℕ) = 1 <;> [rw [hh, Nat.cast_one]; simp [hf h hh]]
  have h2 : ∀ g : Fin T → V → ℝ, (∀ h : Fin T, (h : ℕ) ≠ 1 → ∀ i, g h i = 0) →
      ∀ c : ℝ, (∑ h : Fin T, ∑ i : V, g h i * ((h : ℕ) : ℝ) * c) =
        ∑ h : Fin T, ∑ i : V, g h i * 1 * c := fun g hg c ↦
    Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      by_cases hh : (h : ℕ) = 1 <;> [rw [hh, Nat.cast_one]; simp [hg h hh i]]
  rw [h1 (fun h ↦ pImp h + qImp h) (fun h hh ↦ by simp [(hvanish h hh).1, (hvanish h hh).2.1]),
    h1 (fun h ↦ pExp h + qExp h)
      (fun h hh ↦ by simp [(hvanish h hh).2.2.1, (hvanish h hh).2.2.2.1]),
    h2 (fun h i ↦ pns h i + qns h i)
      (fun h hh i ↦ by simp [((hvanish h hh).2.2.2.2 i).1, ((hvanish h hh).2.2.2.2 i).2.1]),
    h2 (fun h i ↦ epsSlack h i + eqsSlack h i)
      (fun h hh i ↦ by simp [((hvanish h hh).2.2.2.2 i).2.2.1, ((hvanish h hh).2.2.2.2 i).2.2.2])]

end ObjectiveIndex

section ObjectiveBalance

variable {H V PV : Type*} [Fintype H] [Fintype V] [Fintype PV]

/-- Along slack-free (`pns = qns = epsSlack = eqsSlack = 0`), unit-power-factor
(`qImp = qExp = 0`) dispatches satisfying active-power balance
`pImp h - pExp h = ∑ i, d h i - (pNonPV h + ∑ pv, p h pv)` at equal import/export price `c`, the
system cost objective equals residual load cost minus `c` times weighted PV generation. -/
theorem systemCostObjective_eq_of_activePowerBalance (dt : H → ℝ) (c cPNS cEPS : ℝ)
    (d : H → V → ℝ) (pNonPV pImp pExp : H → ℝ) (p : H → PV → ℝ)
    (hbal : ∀ h, pImp h - pExp h = (∑ i : V, d h i) - (pNonPV h + ∑ pv : PV, p h pv)) :
    systemCostObjective dt c c cPNS cEPS pImp 0 pExp 0 (0 : H → V → ℝ) 0 0 0 =
      c * (∑ h : H, dt h * ((∑ i : V, d h i) - pNonPV h)) -
        c * (∑ h : H, dt h * ∑ pv : PV, p h pv) := by
  simp only [systemCostObjective_apply, Pi.zero_apply, add_zero, zero_mul, Finset.sum_const_zero]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  calc
    pImp h * dt h * c - pExp h * dt h * c = (pImp h - pExp h) * dt h * c := by ring
    _ = ((∑ i : V, d h i) - (pNonPV h + ∑ pv : PV, p h pv)) * dt h * c := by rw [hbal h]
    _ = c * (dt h * ((∑ i : V, d h i) - pNonPV h)) - c * (dt h * ∑ pv : PV, p h pv) := by ring

/-- For positive equal import/export price `0 < c`, comparing two slack-free unit-power-factor
dispatches satisfying the same active-power balance reduces strictly to maximizing weighted PV
generation `∑ h, dt h * ∑ pv, p h pv`. -/
theorem systemCostObjective_lt_iff_pvGen_gt (dt : H → ℝ) {c : ℝ} (hc : 0 < c) (cPNS cEPS : ℝ)
    (d : H → V → ℝ) (pNonPV pImp₁ pExp₁ pImp₂ pExp₂ : H → ℝ) (p₁ p₂ : H → PV → ℝ)
    (hbal₁ : ∀ h, pImp₁ h - pExp₁ h = (∑ i : V, d h i) - (pNonPV h + ∑ pv : PV, p₁ h pv))
    (hbal₂ : ∀ h, pImp₂ h - pExp₂ h = (∑ i : V, d h i) - (pNonPV h + ∑ pv : PV, p₂ h pv)) :
    systemCostObjective dt c c cPNS cEPS pImp₂ 0 pExp₂ 0 (0 : H → V → ℝ) 0 0 0 <
        systemCostObjective dt c c cPNS cEPS pImp₁ 0 pExp₁ 0 (0 : H → V → ℝ) 0 0 0 ↔
      (∑ h : H, dt h * ∑ pv : PV, p₁ h pv) < ∑ h : H, dt h * ∑ pv : PV, p₂ h pv := by
  rw [systemCostObjective_eq_of_activePowerBalance dt c cPNS cEPS d pNonPV pImp₁ pExp₁ p₁ hbal₁,
    systemCostObjective_eq_of_activePowerBalance dt c cPNS cEPS d pNonPV pImp₂ pExp₂ p₂ hbal₂]
  exact ⟨fun hlt ↦ lt_of_mul_lt_mul_left (by linarith) hc.le,
    fun hlt ↦ by linarith [mul_lt_mul_of_pos_left hlt hc]⟩

end ObjectiveBalance

/-! ### Generator-bus incidence, nodal aggregations, and Big-$M$ MIP constraints -/

/-- Functional generator-to-bus incidence relation `gi(pv, i)` assigning each PV unit `pv` to its
unique connection bus `busOf pv`. -/
def giOfBus {PV V : Type*} [DecidableEq V] (busOf : PV → V) : PV → V → Bool :=
  fun pv i ↦ decide (busOf pv = i)

theorem giOfBus_def {PV V : Type*} [DecidableEq V] (busOf : PV → V) (pv : PV) (i : V) :
    giOfBus busOf pv i = decide (busOf pv = i) := rfl

@[simp, grind =]
theorem giOfBus_apply {PV V : Type*} [DecidableEq V] (busOf : PV → V) (pv : PV) (i : V) :
    giOfBus busOf pv i = decide (busOf pv = i) := rfl

section UnitLevel

variable {H V PV : Type*} [Fintype V]

/-- Available active power `∑_{gi(pv,i)} P̄_{pv} · CF_{h,i,pv} · scal` of PV unit `pv` at step
`h`. -/
noncomputable def unitAvailGen (gi : PV → V → Bool) (pBar : PV → ℝ) (cf : H → V → PV → ℝ)
    (scal : ℝ) (h : H) (pv : PV) : ℝ :=
  ∑ i : V, if gi pv i then pBar pv * cf h i pv * scal else 0

/-- Unit PV generation box bounds `0 ≤ p_{h,pv} ≤ unitAvailGen`. -/
def IsMaxProdBound (gi : PV → V → Bool) (pBar : PV → ℝ) (cf : H → V → PV → ℝ) (scal : ℝ)
    (p : H → PV → ℝ) : Prop :=
  ∀ h pv, 0 ≤ p h pv ∧ p h pv ≤ unitAvailGen gi pBar cf scal h pv

/-- Unit generation-plus-curtailment balance `p_{h,pv} + sp_{h,pv} = unitAvailGen`. -/
def IsGenCurtBalance (gi : PV → V → Bool) (pBar : PV → ℝ) (cf : H → V → PV → ℝ) (scal : ℝ)
    (p sp : H → PV → ℝ) : Prop :=
  ∀ h pv, p h pv + sp h pv = unitAvailGen gi pBar cf scal h pv

theorem unitAvailGen_def (gi : PV → V → Bool) (pBar : PV → ℝ) (cf : H → V → PV → ℝ) (scal : ℝ)
    (h : H) (pv : PV) :
    unitAvailGen gi pBar cf scal h pv =
      ∑ i : V, if gi pv i then pBar pv * cf h i pv * scal else 0 := rfl

@[simp, grind =]
theorem unitAvailGen_giOfBus [DecidableEq V] (busOf : PV → V) (pBar : PV → ℝ)
    (cf : H → V → PV → ℝ) (scal : ℝ) (h : H) (pv : PV) :
    unitAvailGen (giOfBus busOf) pBar cf scal h pv = pBar pv * cf h (busOf pv) pv * scal := by
  simp [unitAvailGen_def]

section UnitAPI
variable (gi : PV → V → Bool) (pBar : PV → ℝ) (cf : H → V → PV → ℝ) (scal : ℝ)
  (p sp : H → PV → ℝ)

theorem isMaxProdBound_def :
    IsMaxProdBound gi pBar cf scal p =
      (∀ h pv, 0 ≤ p h pv ∧ p h pv ≤ unitAvailGen gi pBar cf scal h pv) := rfl

@[simp, grind =]
theorem isMaxProdBound_iff :
    IsMaxProdBound gi pBar cf scal p ↔
      ∀ h pv, 0 ≤ p h pv ∧ p h pv ≤ unitAvailGen gi pBar cf scal h pv := Iff.rfl

theorem isGenCurtBalance_def :
    IsGenCurtBalance gi pBar cf scal p sp =
      (∀ h pv, p h pv + sp h pv = unitAvailGen gi pBar cf scal h pv) := rfl

@[simp, grind =]
theorem isGenCurtBalance_iff :
    IsGenCurtBalance gi pBar cf scal p sp ↔
      ∀ h pv, p h pv + sp h pv = unitAvailGen gi pBar cf scal h pv := Iff.rfl
end UnitAPI

end UnitLevel

section NodalLevel

variable {H V PV : Type*} [Fintype PV]

/-- Nodal available PV power `∑_{gi(pv,i)} P̄_{pv} · CF_{h,i,pv} · scal` at bus `i` and step `h`. -/
noncomputable def nodalAvailGen (gi : PV → V → Bool) (pBar : PV → ℝ) (cf : H → V → PV → ℝ)
    (scal : ℝ) (h : H) (i : V) : ℝ :=
  ∑ pv : PV, if gi pv i then pBar pv * cf h i pv * scal else 0

/-- Total scaled installed PV capacity `∑_{gi(pv,i)} P̄_{pv} · scal` connected to bus `i`. -/
noncomputable def nodalInstalledCap (gi : PV → V → Bool) (pBar : PV → ℝ) (scal : ℝ) (i : V) : ℝ :=
  ∑ pv : PV, if gi pv i then pBar pv * scal else 0

/-- Nodal active feed-in cap `∑_{gi(pv,i)} FL · P̄_{pv} · scal` at bus `i`. -/
noncomputable def nodalFeedInCap (gi : PV → V → Bool) (fl : ℝ) (pBar : PV → ℝ) (scal : ℝ)
    (i : V) : ℝ :=
  ∑ pv : PV, if gi pv i then fl * pBar pv * scal else 0

/-- Nodal active PV generation `∑_{gi(pv,i)} p_{h,pv}` at bus `i` and step `h`. -/
noncomputable def nodalPVGen (gi : PV → V → Bool) (p : H → PV → ℝ) (h : H) (i : V) : ℝ :=
  ∑ pv : PV, if gi pv i then p h pv else 0

/-- Nodal active PV curtailment `∑_{gi(pv,i)} sp_{h,pv}` at bus `i` and step `h`. -/
noncomputable def nodalPVCurt (gi : PV → V → Bool) (sp : H → PV → ℝ) (h : H) (i : V) : ℝ :=
  ∑ pv : PV, if gi pv i then sp h pv else 0

/-- Literal binary-activation inequality with an unsummated reference unit `pvRef i` on the
right-hand side `FL · P̄_{pvRef i} · scal - eps + (M + eps) · α_{h,i}`. -/
def IsDetBinLiteral (gi : PV → V → Bool) (pvRef : V → PV) (fl : ℝ) (pBar : PV → ℝ)
    (cf : H → V → PV → ℝ) (d : H → V → ℝ) (scal eps bigM : ℝ) (α : H → V → ℝ) : Prop :=
  ∀ h i, nodalAvailGen gi pBar cf scal h i - d h i ≤
    fl * pBar (pvRef i) * scal - eps + (bigM + eps) * α h i

/-- Nodal-summed binary-activation inequality with tolerance parameter `eps`:
`nodalAvailGen - D ≤ nodalFeedInCap - eps + (M + eps) · α`. -/
def IsDetBinEps (gi : PV → V → Bool) (fl : ℝ) (pBar : PV → ℝ)
    (cf : H → V → PV → ℝ) (d : H → V → ℝ) (scal eps bigM : ℝ) (α : H → V → ℝ) : Prop :=
  ∀ h i, nodalAvailGen gi pBar cf scal h i - d h i ≤
    nodalFeedInCap gi fl pBar scal i - eps + (bigM + eps) * α h i

/-- Repaired nodal binary-activation inequality (`eps = 0`):
`nodalAvailGen - D ≤ nodalFeedInCap + M · α`. -/
def IsDetBinRepaired (gi : PV → V → Bool) (fl : ℝ) (pBar : PV → ℝ)
    (cf : H → V → PV → ℝ) (d : H → V → ℝ) (scal bigM : ℝ) (α : H → V → ℝ) : Prop :=
  ∀ h i, nodalAvailGen gi pBar cf scal h i - d h i ≤
    nodalFeedInCap gi fl pBar scal i + bigM * α h i

/-- Upper active-power regulation constraint `nodalPVGen - nodalFeedInCap - D ≤ M · (1 - α)`. -/
def IsRegulationUpper (gi : PV → V → Bool) (fl : ℝ) (pBar : PV → ℝ) (d : H → V → ℝ)
    (scal bigM : ℝ) (p : H → PV → ℝ) (α : H → V → ℝ) : Prop :=
  ∀ h i, nodalPVGen gi p h i - nodalFeedInCap gi fl pBar scal i - d h i ≤ bigM * (1 - α h i)

/-- Lower active-power regulation constraint `-M · (1 - α) ≤ nodalPVGen - nodalFeedInCap - D`. -/
def IsRegulationLower (gi : PV → V → Bool) (fl : ℝ) (pBar : PV → ℝ) (d : H → V → ℝ)
    (scal bigM : ℝ) (p : H → PV → ℝ) (α : H → V → ℝ) : Prop :=
  ∀ h i, -bigM * (1 - α h i) ≤ nodalPVGen gi p h i - nodalFeedInCap gi fl pBar scal i - d h i

/-- Nodal curtailment gating inequality `nodalPVCurt ≤ M · α`. -/
def IsRegulationCurtBound (gi : PV → V → Bool) (bigM : ℝ) (sp : H → PV → ℝ)
    (α : H → V → ℝ) : Prop :=
  ∀ h i, nodalPVCurt gi sp h i ≤ bigM * α h i

section NodalAPI
variable (gi : PV → V → Bool) (pvRef : V → PV) (fl : ℝ) (pBar : PV → ℝ) (cf : H → V → PV → ℝ)
  (d : H → V → ℝ) (scal eps bigM : ℝ) (p sp : H → PV → ℝ) (α : H → V → ℝ) (h : H) (i : V)

theorem nodalAvailGen_def :
    nodalAvailGen gi pBar cf scal h i =
      ∑ pv : PV, if gi pv i then pBar pv * cf h i pv * scal else 0 := rfl

@[simp, grind =] theorem nodalAvailGen_zero_scal : nodalAvailGen gi pBar cf 0 h i = 0 := by
  simp [nodalAvailGen_def]

theorem nodalInstalledCap_def :
    nodalInstalledCap gi pBar scal i = ∑ pv : PV, if gi pv i then pBar pv * scal else 0 := rfl

@[simp, grind =] theorem nodalInstalledCap_zero_scal : nodalInstalledCap gi pBar 0 i = 0 := by
  simp [nodalInstalledCap_def]

theorem nodalFeedInCap_def :
    nodalFeedInCap gi fl pBar scal i = ∑ pv : PV, if gi pv i then fl * pBar pv * scal else 0 := rfl

@[simp, grind =] theorem nodalFeedInCap_eq_fl_mul :
    nodalFeedInCap gi fl pBar scal i = fl * nodalInstalledCap gi pBar scal i := by
  rw [nodalFeedInCap_def, nodalInstalledCap_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun pv _ ↦ by split_ifs <;> ring

theorem nodalPVGen_def : nodalPVGen gi p h i = ∑ pv : PV, if gi pv i then p h pv else 0 := rfl

@[simp, grind =] theorem nodalPVGen_zero : nodalPVGen gi (0 : H → PV → ℝ) h i = 0 := by
  simp [nodalPVGen_def]

theorem nodalPVCurt_def : nodalPVCurt gi sp h i = ∑ pv : PV, if gi pv i then sp h pv else 0 := rfl

@[simp, grind =] theorem nodalPVCurt_zero : nodalPVCurt gi (0 : H → PV → ℝ) h i = 0 := by
  simp [nodalPVCurt_def]

theorem isDetBinLiteral_def :
    IsDetBinLiteral gi pvRef fl pBar cf d scal eps bigM α =
      (∀ h i, nodalAvailGen gi pBar cf scal h i - d h i ≤
        fl * pBar (pvRef i) * scal - eps + (bigM + eps) * α h i) := rfl

@[simp, grind =] theorem isDetBinLiteral_iff :
    IsDetBinLiteral gi pvRef fl pBar cf d scal eps bigM α ↔
      ∀ h i, nodalAvailGen gi pBar cf scal h i - d h i ≤
        fl * pBar (pvRef i) * scal - eps + (bigM + eps) * α h i := Iff.rfl

theorem isDetBinEps_def :
    IsDetBinEps gi fl pBar cf d scal eps bigM α =
      (∀ h i, nodalAvailGen gi pBar cf scal h i - d h i ≤
        nodalFeedInCap gi fl pBar scal i - eps + (bigM + eps) * α h i) := rfl

@[simp, grind =] theorem isDetBinEps_iff :
    IsDetBinEps gi fl pBar cf d scal eps bigM α ↔
      ∀ h i, nodalAvailGen gi pBar cf scal h i - d h i ≤
        nodalFeedInCap gi fl pBar scal i - eps + (bigM + eps) * α h i := Iff.rfl

theorem isDetBinRepaired_def :
    IsDetBinRepaired gi fl pBar cf d scal bigM α =
      (∀ h i, nodalAvailGen gi pBar cf scal h i - d h i ≤
        nodalFeedInCap gi fl pBar scal i + bigM * α h i) := rfl

@[simp, grind =] theorem isDetBinRepaired_iff :
    IsDetBinRepaired gi fl pBar cf d scal bigM α ↔
      ∀ h i, nodalAvailGen gi pBar cf scal h i - d h i ≤
        nodalFeedInCap gi fl pBar scal i + bigM * α h i := Iff.rfl

theorem isRegulationUpper_def :
    IsRegulationUpper gi fl pBar d scal bigM p α =
      (∀ h i, nodalPVGen gi p h i - nodalFeedInCap gi fl pBar scal i - d h i ≤
        bigM * (1 - α h i)) := rfl

@[simp, grind =] theorem isRegulationUpper_iff :
    IsRegulationUpper gi fl pBar d scal bigM p α ↔
      ∀ h i, nodalPVGen gi p h i - nodalFeedInCap gi fl pBar scal i - d h i ≤
        bigM * (1 - α h i) := Iff.rfl

theorem isRegulationLower_def :
    IsRegulationLower gi fl pBar d scal bigM p α =
      (∀ h i, -bigM * (1 - α h i) ≤
        nodalPVGen gi p h i - nodalFeedInCap gi fl pBar scal i - d h i) := rfl

@[simp, grind =] theorem isRegulationLower_iff :
    IsRegulationLower gi fl pBar d scal bigM p α ↔
      ∀ h i, -bigM * (1 - α h i) ≤
        nodalPVGen gi p h i - nodalFeedInCap gi fl pBar scal i - d h i := Iff.rfl

theorem isRegulationCurtBound_def :
    IsRegulationCurtBound gi bigM sp α = (∀ h i, nodalPVCurt gi sp h i ≤ bigM * α h i) := rfl

@[simp, grind =] theorem isRegulationCurtBound_iff :
    IsRegulationCurtBound gi bigM sp α ↔ ∀ h i, nodalPVCurt gi sp h i ≤ bigM * α h i := Iff.rfl
end NodalAPI

end NodalLevel

section BundledMIP

variable {H V PV : Type*} [Fintype V] [Fintype PV]

/-- Complete literal MIP constraint predicate with `IsDetBinLiteral`. -/
def IsDynamicFeedInMIPLiteral (gi : PV → V → Bool) (pvRef : V → PV) (fl : ℝ) (pBar : PV → ℝ)
    (cf : H → V → PV → ℝ) (d : H → V → ℝ) (scal eps bigM : ℝ)
    (p sp : H → PV → ℝ) (α : H → V → ℝ) : Prop :=
  (∀ h i, Optimization.IsBinary (α h i)) ∧ IsMaxProdBound gi pBar cf scal p ∧
    IsGenCurtBalance gi pBar cf scal p sp ∧ IsDetBinLiteral gi pvRef fl pBar cf d scal eps bigM α ∧
    IsRegulationUpper gi fl pBar d scal bigM p α ∧ IsRegulationLower gi fl pBar d scal bigM p α ∧
    IsRegulationCurtBound gi bigM sp α

/-- Nodal-summed MIP constraint predicate with tolerance `eps` (`IsDetBinEps`). -/
def IsDynamicFeedInMIPEps (gi : PV → V → Bool) (fl : ℝ) (pBar : PV → ℝ)
    (cf : H → V → PV → ℝ) (d : H → V → ℝ) (scal eps bigM : ℝ)
    (p sp : H → PV → ℝ) (α : H → V → ℝ) : Prop :=
  (∀ h i, Optimization.IsBinary (α h i)) ∧ IsMaxProdBound gi pBar cf scal p ∧
    IsGenCurtBalance gi pBar cf scal p sp ∧ IsDetBinEps gi fl pBar cf d scal eps bigM α ∧
    IsRegulationUpper gi fl pBar d scal bigM p α ∧ IsRegulationLower gi fl pBar d scal bigM p α ∧
    IsRegulationCurtBound gi bigM sp α

/-- Repaired nodal-summed MIP constraint predicate (`eps = 0`, `IsDetBinRepaired`). -/
def IsDynamicFeedInMIPRepaired (gi : PV → V → Bool) (fl : ℝ) (pBar : PV → ℝ)
    (cf : H → V → PV → ℝ) (d : H → V → ℝ) (scal bigM : ℝ)
    (p sp : H → PV → ℝ) (α : H → V → ℝ) : Prop :=
  (∀ h i, Optimization.IsBinary (α h i)) ∧ IsMaxProdBound gi pBar cf scal p ∧
    IsGenCurtBalance gi pBar cf scal p sp ∧ IsDetBinRepaired gi fl pBar cf d scal bigM α ∧
    IsRegulationUpper gi fl pBar d scal bigM p α ∧ IsRegulationLower gi fl pBar d scal bigM p α ∧
    IsRegulationCurtBound gi bigM sp α

section BundledAPI
variable (gi : PV → V → Bool) (pvRef : V → PV) (fl : ℝ) (pBar : PV → ℝ) (cf : H → V → PV → ℝ)
  (d : H → V → ℝ) (scal eps bigM : ℝ) (p sp : H → PV → ℝ) (α : H → V → ℝ)

theorem isDynamicFeedInMIPLiteral_def :
    IsDynamicFeedInMIPLiteral gi pvRef fl pBar cf d scal eps bigM p sp α =
      ((∀ h i, Optimization.IsBinary (α h i)) ∧ IsMaxProdBound gi pBar cf scal p ∧
        IsGenCurtBalance gi pBar cf scal p sp ∧
        IsDetBinLiteral gi pvRef fl pBar cf d scal eps bigM α ∧
        IsRegulationUpper gi fl pBar d scal bigM p α ∧
        IsRegulationLower gi fl pBar d scal bigM p α ∧ IsRegulationCurtBound gi bigM sp α) := rfl

@[simp, grind =] theorem isDynamicFeedInMIPLiteral_iff :
    IsDynamicFeedInMIPLiteral gi pvRef fl pBar cf d scal eps bigM p sp α ↔
      (∀ h i, Optimization.IsBinary (α h i)) ∧ IsMaxProdBound gi pBar cf scal p ∧
        IsGenCurtBalance gi pBar cf scal p sp ∧
        IsDetBinLiteral gi pvRef fl pBar cf d scal eps bigM α ∧
        IsRegulationUpper gi fl pBar d scal bigM p α ∧
        IsRegulationLower gi fl pBar d scal bigM p α ∧ IsRegulationCurtBound gi bigM sp α := Iff.rfl

theorem isDynamicFeedInMIPEps_def :
    IsDynamicFeedInMIPEps gi fl pBar cf d scal eps bigM p sp α =
      ((∀ h i, Optimization.IsBinary (α h i)) ∧ IsMaxProdBound gi pBar cf scal p ∧
        IsGenCurtBalance gi pBar cf scal p sp ∧ IsDetBinEps gi fl pBar cf d scal eps bigM α ∧
        IsRegulationUpper gi fl pBar d scal bigM p α ∧
        IsRegulationLower gi fl pBar d scal bigM p α ∧ IsRegulationCurtBound gi bigM sp α) := rfl

@[simp, grind =] theorem isDynamicFeedInMIPEps_iff :
    IsDynamicFeedInMIPEps gi fl pBar cf d scal eps bigM p sp α ↔
      (∀ h i, Optimization.IsBinary (α h i)) ∧ IsMaxProdBound gi pBar cf scal p ∧
        IsGenCurtBalance gi pBar cf scal p sp ∧ IsDetBinEps gi fl pBar cf d scal eps bigM α ∧
        IsRegulationUpper gi fl pBar d scal bigM p α ∧
        IsRegulationLower gi fl pBar d scal bigM p α ∧ IsRegulationCurtBound gi bigM sp α := Iff.rfl

theorem isDynamicFeedInMIPRepaired_def :
    IsDynamicFeedInMIPRepaired gi fl pBar cf d scal bigM p sp α =
      ((∀ h i, Optimization.IsBinary (α h i)) ∧ IsMaxProdBound gi pBar cf scal p ∧
        IsGenCurtBalance gi pBar cf scal p sp ∧ IsDetBinRepaired gi fl pBar cf d scal bigM α ∧
        IsRegulationUpper gi fl pBar d scal bigM p α ∧
        IsRegulationLower gi fl pBar d scal bigM p α ∧ IsRegulationCurtBound gi bigM sp α) := rfl

@[simp, grind =] theorem isDynamicFeedInMIPRepaired_iff :
    IsDynamicFeedInMIPRepaired gi fl pBar cf d scal bigM p sp α ↔
      (∀ h i, Optimization.IsBinary (α h i)) ∧ IsMaxProdBound gi pBar cf scal p ∧
        IsGenCurtBalance gi pBar cf scal p sp ∧ IsDetBinRepaired gi fl pBar cf d scal bigM α ∧
        IsRegulationUpper gi fl pBar d scal bigM p α ∧
        IsRegulationLower gi fl pBar d scal bigM p α ∧ IsRegulationCurtBound gi bigM sp α := Iff.rfl

/-- At `eps = 0`, `IsDynamicFeedInMIPEps` coincides with `IsDynamicFeedInMIPRepaired`. -/
theorem isDynamicFeedInMIPEps_zero_iff :
    IsDynamicFeedInMIPEps gi fl pBar cf d scal 0 bigM p sp α ↔
      IsDynamicFeedInMIPRepaired gi fl pBar cf d scal bigM p sp α := by
  simp only [isDynamicFeedInMIPEps_iff, isDynamicFeedInMIPRepaired_iff, isDetBinEps_iff,
    isDetBinRepaired_iff, sub_zero, add_zero]
end BundledAPI

end BundledMIP

/-! ### Standing-assumption-compliant counterexamples for literal indicator discrepancies -/

/-- First formulation discrepancy counterexample: when two `4` MW PV units are connected to the
same bus (`PV = Fin 2`, `V = Fin 1`, `H = Fin 1`) with `fl = 7 / 10`, `d = 1`, `scal = 1`, and
`cf = 3 / 4`, all physical standing assumptions hold (`0 < pBar`, `fl ∈ (0, 1)`, `0 < d`,
`0 < scal`, `cf ∈ (0, 1)`), yet `IsDynamicFeedInMIPLiteral` is infeasible for every reference unit
`pvRef`, every `0 ≤ eps`, every `bigM : ℝ`, and every `(p, sp, α)`. -/
theorem erratum1_literal_detBin_multiUnit_infeasible :
    let gi := giOfBus (fun _ : Fin 2 ↦ (0 : Fin 1))
    let pBar : Fin 2 → ℝ := fun _ ↦ 4
    let fl : ℝ := 7 / 10
    let d : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let scal : ℝ := 1
    let cf : Fin 1 → Fin 1 → Fin 2 → ℝ := fun _ _ _ ↦ 3 / 4
    (∀ pv, 0 < pBar pv) ∧ fl ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ h i, 0 < d h i) ∧
      0 < scal ∧ (∀ h i pv, cf h i pv ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ (pvRef : Fin 1 → Fin 2) {eps : ℝ}, 0 ≤ eps → ∀ (bigM : ℝ)
        (p sp : Fin 1 → Fin 2 → ℝ) (α : Fin 1 → Fin 1 → ℝ),
        ¬ IsDynamicFeedInMIPLiteral gi pvRef fl pBar cf d scal eps bigM p sp α := by
  refine ⟨fun _ ↦ by norm_num, by constructor <;> norm_num, fun _ _ ↦ by norm_num,
    by norm_num, fun _ _ _ ↦ by constructor <;> norm_num, ?_⟩
  intro pvRef eps heps bigM p sp α ⟨hbin, hmax, _, hdet, _, hregL, _⟩
  have hp0 := (hmax 0 0).2; have hp1 := (hmax 0 1).2
  simp only [unitAvailGen_giOfBus] at hp0 hp1
  have hd0 := hdet 0 0; have hrL := hregL 0 0
  simp only [nodalAvailGen_def, nodalPVGen_def, nodalFeedInCap_eq_fl_mul, nodalInstalledCap_def,
    giOfBus_apply, decide_true, ite_true, Fin.sum_univ_two] at hd0 hrL
  rcases (Optimization.isBinary_iff (α 0 0)).mp (hbin 0 0) with h0 | h1
  · rw [h0] at hd0; linarith
  · rw [h1] at hrL; linarith

/-- Second formulation discrepancy counterexample: on the single-bus, single-unit `7` kWp benchmark
(`pBar = 7`, `fl = 7 / 10`, `d = 7 / 5`, `scal = 1`), for every strictly positive tolerance
`0 < eps` and every `bigM : ℝ`, there exists a physical capacity factor `cf₀ ∈ (0, 1)` such that
`IsDynamicFeedInMIPEps` has no solution `(p, sp, α)`. -/
theorem erratum2_positive_eps_strip_infeasible {eps : ℝ} (heps : 0 < eps) (bigM : ℝ) :
    let gi := giOfBus (fun _ : Fin 1 ↦ (0 : Fin 1))
    let pBar : Fin 1 → ℝ := fun _ ↦ 7
    let fl : ℝ := 7 / 10
    let d : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 7 / 5
    let scal : ℝ := 1
    ∃ cf₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (p sp : Fin 1 → Fin 1 → ℝ) (α : Fin 1 → Fin 1 → ℝ),
        ¬ IsDynamicFeedInMIPEps gi fl pBar (fun _ _ _ ↦ cf₀) d scal eps bigM p sp α := by
  set δ : ℝ := min (eps / 14) (1 / 20)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le1 : δ ≤ eps / 14 := min_le_left _ _
  have hδ_le2 : δ ≤ 1 / 20 := min_le_right _ _
  refine ⟨9 / 10 - δ, ⟨by linarith, by linarith⟩, ?_⟩
  intro p sp α ⟨hbin, hmax, _, hdet, _, hregL, _⟩
  have hp0 := (hmax 0 0).2; simp only [unitAvailGen_giOfBus] at hp0
  have hd0 := hdet 0 0; have hrL := hregL 0 0
  simp only [nodalAvailGen_def, nodalPVGen_def, nodalFeedInCap_eq_fl_mul, nodalInstalledCap_def,
    giOfBus_apply, decide_true, ite_true, Fin.sum_univ_one] at hd0 hrL
  rcases (Optimization.isBinary_iff (α 0 0)).mp (hbin 0 0) with h0 | h1
  · rw [h0] at hd0; linarith
  · rw [h1] at hrL; linarith

/-! ### Repaired Big-$M$ soundness, exactness, and multi-unit completeness -/

section RepairedExactness

variable {H V PV : Type*} [Fintype V] [Fintype PV] [DecidableEq V]

private lemma nodal_conservation_and_bounds {busOf : PV → V} {pBar : PV → ℝ}
    {cf : H → V → PV → ℝ} {scal : ℝ} {p sp : H → PV → ℝ}
    (hmax : IsMaxProdBound (giOfBus busOf) pBar cf scal p)
    (hbal : IsGenCurtBalance (giOfBus busOf) pBar cf scal p sp) (h : H) (i : V) :
    nodalPVGen (giOfBus busOf) p h i + nodalPVCurt (giOfBus busOf) sp h i =
        nodalAvailGen (giOfBus busOf) pBar cf scal h i ∧
      nodalPVGen (giOfBus busOf) p h i ≤ nodalAvailGen (giOfBus busOf) pBar cf scal h i ∧
      0 ≤ nodalPVCurt (giOfBus busOf) sp h i ∧ (∀ pv, 0 ≤ sp h pv) := by
  have hsp_nn : ∀ pv, 0 ≤ sp h pv := fun pv ↦ by linarith [(hmax h pv).2, hbal h pv]
  have hsum : nodalPVGen (giOfBus busOf) p h i + nodalPVCurt (giOfBus busOf) sp h i =
      nodalAvailGen (giOfBus busOf) pBar cf scal h i := by
    rw [nodalPVGen_def, nodalPVCurt_def, nodalAvailGen_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun pv _ ↦ ?_
    simp only [giOfBus_apply]
    by_cases hbus : busOf pv = i
    · simp only [hbus, decide_true, ite_true]
      have hb := hbal h pv; rw [unitAvailGen_giOfBus, hbus] at hb; exact hb
    · simp [hbus]
  have hcurt_nn : 0 ≤ nodalPVCurt (giOfBus busOf) sp h i := by
    rw [nodalPVCurt_def]
    exact Finset.sum_nonneg fun pv _ ↦ by split_ifs <;> [exact hsp_nn pv; exact le_rfl]
  exact ⟨hsum, by linarith, hcurt_nn, hsp_nn⟩

/-- Surplus regime: whenever `nodalFeedInCap + d h i < nodalAvailGen`, `IsDetBinRepaired` and
binarity force `α h i = 1` and the regulation bounds pin `nodalPVGen = nodalFeedInCap + d h i`. -/
theorem alpha_eq_one_of_surplus {busOf : PV → V} {fl : ℝ} {pBar : PV → ℝ}
    {cf : H → V → PV → ℝ} {d : H → V → ℝ} {scal bigM : ℝ}
    {p sp : H → PV → ℝ} {α : H → V → ℝ}
    (hmip : IsDynamicFeedInMIPRepaired (giOfBus busOf) fl pBar cf d scal bigM p sp α) {h : H}
    {i : V} (hsurp : nodalFeedInCap (giOfBus busOf) fl pBar scal i + d h i <
      nodalAvailGen (giOfBus busOf) pBar cf scal h i) :
    α h i = 1 ∧
      nodalPVGen (giOfBus busOf) p h i = nodalFeedInCap (giOfBus busOf) fl pBar scal i + d h i := by
  rcases hmip with ⟨hbin, _, _, hdet, hregU, hregL, _⟩
  have hα1 : α h i = 1 := by
    rcases (Optimization.isBinary_iff (α h i)).mp (hbin h i) with h0 | h1
    · have hd := hdet h i; rw [h0, mul_zero, add_zero] at hd; linarith
    · exact h1
  have hU := hregU h i; have hL := hregL h i
  rw [hα1, sub_self, mul_zero] at hU hL
  exact ⟨hα1, by linarith⟩

/-- Strict non-surplus regime: whenever `nodalAvailGen < nodalFeedInCap + d h i`, `IsMaxProdBound`
and `IsRegulationLower` force `α h i = 0`. -/
theorem alpha_eq_zero_of_lt_cap {busOf : PV → V} {fl : ℝ} {pBar : PV → ℝ}
    {cf : H → V → PV → ℝ} {d : H → V → ℝ} {scal bigM : ℝ}
    {p sp : H → PV → ℝ} {α : H → V → ℝ}
    (hmip : IsDynamicFeedInMIPRepaired (giOfBus busOf) fl pBar cf d scal bigM p sp α) {h : H}
    {i : V} (hlt : nodalAvailGen (giOfBus busOf) pBar cf scal h i <
      nodalFeedInCap (giOfBus busOf) fl pBar scal i + d h i) :
    α h i = 0 := by
  rcases hmip with ⟨hbin, hmax, hbal, _, _, hregL, _⟩
  have hle := (nodal_conservation_and_bounds hmax hbal h i).2.1
  rcases (Optimization.isBinary_iff (α h i)).mp (hbin h i) with h0 | h1
  · exact h0
  · have hL := hregL h i; rw [h1, sub_self, mul_zero] at hL; linarith

/-- Non-surplus and boundary regimes (`nodalAvailGen ≤ nodalFeedInCap + d h i`): for both
`α h i = 0` and `α h i = 1`, nodal generation equals `nodalAvailGen`, nodal curtailment vanishes,
and every unit at bus `i` has `sp h pv = 0` and `p h pv = pBar pv * cf h i pv * scal`. -/
theorem sp_eq_zero_of_le_cap {busOf : PV → V} {fl : ℝ} {pBar : PV → ℝ}
    {cf : H → V → PV → ℝ} {d : H → V → ℝ} {scal bigM : ℝ}
    {p sp : H → PV → ℝ} {α : H → V → ℝ}
    (hmip : IsDynamicFeedInMIPRepaired (giOfBus busOf) fl pBar cf d scal bigM p sp α) {h : H}
    {i : V} (hle : nodalAvailGen (giOfBus busOf) pBar cf scal h i ≤
      nodalFeedInCap (giOfBus busOf) fl pBar scal i + d h i) :
    nodalPVGen (giOfBus busOf) p h i = nodalAvailGen (giOfBus busOf) pBar cf scal h i ∧
      nodalPVCurt (giOfBus busOf) sp h i = 0 ∧
      ∀ pv, busOf pv = i → sp h pv = 0 ∧ p h pv = pBar pv * cf h i pv * scal := by
  rcases hmip with ⟨hbin, hmax, hbal, _, _, hregL, hcurt⟩
  rcases nodal_conservation_and_bounds hmax hbal h i with ⟨hsum, hgen_le, hcurt_nn, hsp_nn⟩
  have hcurt0 : nodalPVCurt (giOfBus busOf) sp h i = 0 := by
    rcases (Optimization.isBinary_iff (α h i)).mp (hbin h i) with h0 | h1
    · have hc := hcurt h i; rw [h0, mul_zero] at hc; linarith
    · have hL := hregL h i; rw [h1, sub_self, mul_zero] at hL; linarith
  refine ⟨by linarith, hcurt0, fun pv hbus ↦ ?_⟩
  have hsum_zero : ∑ q : PV, (if giOfBus busOf q i then sp h q else 0) = 0 := hcurt0
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ by
    split_ifs <;> [exact hsp_nn q; exact le_rfl]).mp hsum_zero pv (Finset.mem_univ pv)
  simp only [giOfBus_apply, hbus, decide_true, ite_true] at hterm0
  have hb := hbal h pv; rw [unitAvailGen_giOfBus, hbus, hterm0, add_zero] at hb
  exact ⟨hterm0, hb⟩

/-- Main nodal generation exactness theorem: for every solution `(p, sp, α)` of
`IsDynamicFeedInMIPRepaired` (for any `bigM : ℝ`), nodal PV generation at bus `i` and step `h`
equals `dynamicGeneration` applied to nodal installed capacity, demand, and nodal available PV
power. -/
theorem nodalPVGen_eq_dynamicGeneration {busOf : PV → V} {fl : ℝ} {pBar : PV → ℝ}
    {cf : H → V → PV → ℝ} {d : H → V → ℝ} {scal bigM : ℝ}
    {p sp : H → PV → ℝ} {α : H → V → ℝ}
    (hmip : IsDynamicFeedInMIPRepaired (giOfBus busOf) fl pBar cf d scal bigM p sp α)
    (h : H) (i : V) :
    nodalPVGen (giOfBus busOf) p h i =
      dynamicGeneration fl (nodalInstalledCap (giOfBus busOf) pBar scal i) (d h i)
        (nodalAvailGen (giOfBus busOf) pBar cf scal h i) := by
  rw [dynamicGeneration_apply, ← nodalFeedInCap_eq_fl_mul]
  rcases lt_or_ge (nodalFeedInCap (giOfBus busOf) fl pBar scal i + d h i)
    (nodalAvailGen (giOfBus busOf) pBar cf scal h i) with hsurp | hle
  · rw [(alpha_eq_one_of_surplus hmip hsurp).2, min_eq_right hsurp.le]
  · rw [(sp_eq_zero_of_le_cap hmip hle).1, min_eq_left hle]

/-- Main nodal curtailment exactness theorem: for every solution `(p, sp, α)` of
`IsDynamicFeedInMIPRepaired` (for any `bigM : ℝ`), nodal PV curtailment at bus `i` and step `h`
equals `dynamicCurtailment` applied to nodal installed capacity, demand, and nodal available PV
power. -/
theorem nodalPVCurt_eq_dynamicCurtailment {busOf : PV → V} {fl : ℝ} {pBar : PV → ℝ}
    {cf : H → V → PV → ℝ} {d : H → V → ℝ} {scal bigM : ℝ}
    {p sp : H → PV → ℝ} {α : H → V → ℝ}
    (hmip : IsDynamicFeedInMIPRepaired (giOfBus busOf) fl pBar cf d scal bigM p sp α)
    (h : H) (i : V) :
    nodalPVCurt (giOfBus busOf) sp h i =
      dynamicCurtailment fl (nodalInstalledCap (giOfBus busOf) pBar scal i) (d h i)
        (nodalAvailGen (giOfBus busOf) pBar cf scal h i) := by
  linarith [nodalPVGen_eq_dynamicGeneration hmip h i,
    (nodal_conservation_and_bounds hmip.2.1 hmip.2.2.1 h i).1,
    dynamicGeneration_add_dynamicCurtailment fl
      (nodalInstalledCap (giOfBus busOf) pBar scal i) (d h i)
      (nodalAvailGen (giOfBus busOf) pBar cf scal h i)]

private lemma exists_multiUnit_dispatch {busOf : PV → V} {fl : ℝ} {pBar : PV → ℝ}
    {cf : H → V → PV → ℝ} {d : H → V → ℝ} {scal : ℝ}
    (hfl : 0 ≤ fl) (hscal : 0 ≤ scal) (hpBar : ∀ pv, 0 ≤ pBar pv)
    (hcf : ∀ h i pv, 0 ≤ cf h i pv) (hd : ∀ h i, 0 ≤ d h i) :
    ∃ p sp : H → PV → ℝ,
      IsMaxProdBound (giOfBus busOf) pBar cf scal p ∧
        IsGenCurtBalance (giOfBus busOf) pBar cf scal p sp ∧
        (∀ h i, nodalPVGen (giOfBus busOf) p h i =
          dynamicGeneration fl (nodalInstalledCap (giOfBus busOf) pBar scal i) (d h i)
            (nodalAvailGen (giOfBus busOf) pBar cf scal h i)) ∧
        (∀ h i, nodalPVCurt (giOfBus busOf) sp h i =
          dynamicCurtailment fl (nodalInstalledCap (giOfBus busOf) pBar scal i) (d h i)
            (nodalAvailGen (giOfBus busOf) pBar cf scal h i)) := by
  classical
  let fiber (i : V) : Finset PV := Finset.univ.filter fun pv ↦ busOf pv = i
  let cap (h : H) (pv : PV) : ℝ := pBar pv * cf h (busOf pv) pv * scal
  let target (h : H) (i : V) : ℝ :=
    dynamicGeneration fl (nodalInstalledCap (giOfBus busOf) pBar scal i) (d h i)
      (nodalAvailGen (giOfBus busOf) pBar cf scal h i)
  have hcap_nn : ∀ h pv, 0 ≤ cap h pv := fun h pv ↦
    mul_nonneg (mul_nonneg (hpBar pv) (hcf h (busOf pv) pv)) hscal
  have hsum_cap : ∀ h i, ∑ pv ∈ fiber i, cap h pv =
      nodalAvailGen (giOfBus busOf) pBar cf scal h i := by
    intro h i; rw [nodalAvailGen_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun pv _ ↦ ?_
    simp only [giOfBus_apply]; by_cases hb : busOf pv = i <;> simp [hb, cap]
  have hex_box : ∀ h i, ∃ φ : PV → ℝ,
      Optimization.IsBoxSumFeasible (fiber i) (cap h) (target h i) φ := by
    intro h i
    rw [Optimization.exists_isBoxSumFeasible_iff (fun pv _ ↦ hcap_nn h pv)]
    have hinst_nn : 0 ≤ nodalInstalledCap (giOfBus busOf) pBar scal i := by
      rw [nodalInstalledCap_def]
      exact Finset.sum_nonneg fun pv _ ↦ by
        split_ifs <;> [exact mul_nonneg (hpBar pv) hscal; exact le_rfl]
    have havail_nn : 0 ≤ nodalAvailGen (giOfBus busOf) pBar cf scal h i :=
      hsum_cap h i ▸ Finset.sum_nonneg fun pv _ ↦ hcap_nn h pv
    exact ⟨dynamicGeneration_nonneg hfl hinst_nn (hd h i) havail_nn,
      (hsum_cap h i).symm ▸ dynamicGeneration_le_avail _ _ _ _⟩
  let φChoice : H → V → PV → ℝ := fun h i ↦ (hex_box h i).choose
  let p : H → PV → ℝ := fun h pv ↦ φChoice h (busOf pv) pv
  let sp : H → PV → ℝ := fun h pv ↦ cap h pv - p h pv
  have hp_box : ∀ h i, Optimization.IsBoxSumFeasible (fiber i) (cap h) (target h i) (φChoice h i) :=
    fun h i ↦ (hex_box h i).choose_spec
  have hmax : IsMaxProdBound (giOfBus busOf) pBar cf scal p := by
    intro h pv
    have hmem : pv ∈ fiber (busOf pv) := Finset.mem_filter.mpr ⟨Finset.mem_univ pv, rfl⟩
    rw [unitAvailGen_giOfBus]
    exact ⟨(hp_box h (busOf pv)).nonneg hmem, (hp_box h (busOf pv)).le_cap hmem⟩
  have hbal : IsGenCurtBalance (giOfBus busOf) pBar cf scal p sp := by
    intro h pv; rw [unitAvailGen_giOfBus]; dsimp [sp, cap]; ring
  have hnodal_gen : ∀ h i, nodalPVGen (giOfBus busOf) p h i = target h i := by
    intro h i; rw [nodalPVGen_def]
    have hfilt : (∑ pv : PV, if giOfBus busOf pv i then p h pv else 0) =
        ∑ pv ∈ fiber i, φChoice h i pv := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun pv _ ↦ ?_
      simp only [giOfBus_apply]
      by_cases hb : busOf pv = i <;> [simp only [hb, decide_true, ite_true, p]; simp [hb]]
    rw [hfilt, (hp_box h i).sum_eq]
  refine ⟨p, sp, hmax, hbal, hnodal_gen, fun h i ↦ ?_⟩
  linarith [(nodal_conservation_and_bounds hmax hbal h i).1, hnodal_gen h i,
    dynamicGeneration_add_dynamicCurtailment fl
      (nodalInstalledCap (giOfBus busOf) pBar scal i) (d h i)
      (nodalAvailGen (giOfBus busOf) pBar cf scal h i)]

/-- Exact feasibility characterization of `IsDynamicFeedInMIPEps`: under nonnegative physical
parameters and `|nodalAvailGen - (nodalFeedInCap + d)| ≤ bigM`, a solution `(p, sp, α)` exists if
and only if no `(h, i)` falls in the open strip
`nodalFeedInCap + d - eps < nodalAvailGen < nodalFeedInCap + d`. -/
theorem exists_isDynamicFeedInMIPEps_iff {busOf : PV → V} {fl : ℝ} {pBar : PV → ℝ}
    {cf : H → V → PV → ℝ} {d : H → V → ℝ} {scal eps bigM : ℝ}
    (hfl : 0 ≤ fl) (hscal : 0 ≤ scal) (hpBar : ∀ pv, 0 ≤ pBar pv)
    (hcf : ∀ h i pv, 0 ≤ cf h i pv) (hd : ∀ h i, 0 ≤ d h i)
    (hM : ∀ h i, |nodalAvailGen (giOfBus busOf) pBar cf scal h i -
      (nodalFeedInCap (giOfBus busOf) fl pBar scal i + d h i)| ≤ bigM) :
    (∃ (p sp : H → PV → ℝ) (α : H → V → ℝ),
        IsDynamicFeedInMIPEps (giOfBus busOf) fl pBar cf d scal eps bigM p sp α) ↔
      ∀ h i, ¬ (nodalFeedInCap (giOfBus busOf) fl pBar scal i + d h i - eps <
          nodalAvailGen (giOfBus busOf) pBar cf scal h i ∧
        nodalAvailGen (giOfBus busOf) pBar cf scal h i <
          nodalFeedInCap (giOfBus busOf) fl pBar scal i + d h i) := by
  constructor
  · rintro ⟨p, sp, α, hbin, hmax, hbal, hdet, _, hregL, _⟩ h i ⟨hlow, hhigh⟩
    have hgen_le := (nodal_conservation_and_bounds hmax hbal h i).2.1
    rcases (Optimization.isBinary_iff (α h i)).mp (hbin h i) with h0 | h1
    · have hd0 := hdet h i; rw [h0, mul_zero, add_zero] at hd0; linarith
    · have hrL := hregL h i; rw [h1, sub_self, mul_zero] at hrL; linarith
  · intro hnostrip
    classical
    rcases exists_multiUnit_dispatch (busOf := busOf) hfl hscal hpBar hcf hd with
      ⟨p, sp, hmax, hbal, hp_eq, hsp_eq⟩
    let α : H → V → ℝ := fun h i ↦
      if nodalFeedInCap (giOfBus busOf) fl pBar scal i + d h i ≤
          nodalAvailGen (giOfBus busOf) pBar cf scal h i then 1 else 0
    refine ⟨p, sp, α, fun h i ↦ Optimization.isBinary_ite _, hmax, hbal, ?_, ?_, ?_, ?_⟩
    · intro h i; have habs := abs_le.mp (hM h i); have hns := hnostrip h i
      dsimp [α]; split_ifs with hge
      · linarith [habs.2]
      · push Not at hge
        have hle_eps : nodalAvailGen (giOfBus busOf) pBar cf scal h i ≤
            nodalFeedInCap (giOfBus busOf) fl pBar scal i + d h i - eps := by
          by_contra hgt; push Not at hgt; exact hns ⟨hgt, hge⟩
        linarith
    · intro h i; have hM0 : 0 ≤ bigM := (abs_nonneg _).trans (hM h i)
      rw [hp_eq h i, dynamicGeneration_apply, ← nodalFeedInCap_eq_fl_mul]
      dsimp [α]; split_ifs with hge
      · rw [min_eq_right hge]; linarith
      · push Not at hge; rw [min_eq_left hge.le]; linarith
    · intro h i; have habs := abs_le.mp (hM h i)
      rw [hp_eq h i, dynamicGeneration_apply, ← nodalFeedInCap_eq_fl_mul]
      dsimp [α]; split_ifs with hge
      · rw [min_eq_right hge]; linarith
      · push Not at hge; rw [min_eq_left hge.le]; linarith [habs.1]
    · intro h i; have habs := abs_le.mp (hM h i)
      rw [hsp_eq h i, dynamicCurtailment_apply, ← nodalFeedInCap_eq_fl_mul]
      dsimp [α]; split_ifs with hge
      · rw [max_eq_right (by linarith)]; linarith [habs.2]
      · push Not at hge; rw [max_eq_left (by linarith)]; linarith

/-- Multi-unit completeness (existence) for `IsDynamicFeedInMIPRepaired`: under nonnegative
physical parameters and valid Big-$M$ bound
`|nodalAvailGen - (nodalFeedInCap + d)| ≤ bigM`, there exists a unit-level dispatch and binary
schedule `(p, sp, α)` satisfying `IsDynamicFeedInMIPRepaired`. -/
theorem exists_isDynamicFeedInMIPRepaired {busOf : PV → V} {fl : ℝ} {pBar : PV → ℝ}
    {cf : H → V → PV → ℝ} {d : H → V → ℝ} {scal bigM : ℝ}
    (hfl : 0 ≤ fl) (hscal : 0 ≤ scal) (hpBar : ∀ pv, 0 ≤ pBar pv)
    (hcf : ∀ h i pv, 0 ≤ cf h i pv) (hd : ∀ h i, 0 ≤ d h i)
    (hM : ∀ h i, |nodalAvailGen (giOfBus busOf) pBar cf scal h i -
      (nodalFeedInCap (giOfBus busOf) fl pBar scal i + d h i)| ≤ bigM) :
    ∃ (p sp : H → PV → ℝ) (α : H → V → ℝ),
      IsDynamicFeedInMIPRepaired (giOfBus busOf) fl pBar cf d scal bigM p sp α := by
  simp_rw [← isDynamicFeedInMIPEps_zero_iff]
  rw [exists_isDynamicFeedInMIPEps_iff hfl hscal hpBar hcf hd hM]
  intro h i ⟨hlow, hhigh⟩
  linarith

end RepairedExactness

/-! ### Concrete multi-bus, multi-unit, two-hour MIP witness -/

/-- Bus assignment for the three-unit, two-bus benchmark (`PV = Fin 3`, `V = Fin 2`): units `0` and
`1` share bus `0`, while unit `2` connects to bus `1`. -/
def witnessBusOf : Fin 3 → Fin 2
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

/-- Concrete two-hour (`H = Fin 2`), two-bus (`V = Fin 2`), three-unit (`PV = Fin 3`) witness
satisfying `IsDynamicFeedInMIPRepaired` with `fl = 7 / 10`, `scal = 1`, and `bigM = 10`, exhibiting
uncurtailed operation at both buses in hour `0` (`cf = 1 / 2`) and active multi-unit curtailment
sharing at bus `0` (`4` MW + `6` MW capped at `8` MW) and bus `1` in hour `1` (`cf = 9 / 10`). -/
theorem mip_multiUnit_twoHour_witness :
    let gi := giOfBus witnessBusOf
    let pBar : Fin 3 → ℝ := fun pv ↦
      match pv with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 5
    let cf : Fin 2 → Fin 2 → Fin 3 → ℝ := fun h _ _ ↦
      match h with | ⟨0, _⟩ => 1 / 2 | ⟨1, _⟩ => 9 / 10
    let d : Fin 2 → Fin 2 → ℝ := fun h i ↦
      match h, i with | ⟨0, _⟩, _ => 1 | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 1 / 2
    let p : Fin 2 → Fin 3 → ℝ := fun h pv ↦
      match h, pv with
      | ⟨0, _⟩, ⟨0, _⟩ => 2 | ⟨0, _⟩, ⟨1, _⟩ => 3 | ⟨0, _⟩, ⟨2, _⟩ => 5 / 2
      | ⟨1, _⟩, ⟨0, _⟩ => 16 / 5 | ⟨1, _⟩, ⟨1, _⟩ => 24 / 5 | ⟨1, _⟩, ⟨2, _⟩ => 4
    let sp : Fin 2 → Fin 3 → ℝ := fun h pv ↦
      match h, pv with
      | ⟨0, _⟩, _ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => 2 / 5 | ⟨1, _⟩, ⟨1, _⟩ => 3 / 5 | ⟨1, _⟩, ⟨2, _⟩ => 1 / 2
    let α : Fin 2 → Fin 2 → ℝ := fun h _ ↦ match h with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
    IsDynamicFeedInMIPRepaired gi (7 / 10) pBar cf d 1 10 p sp α ∧
      nodalPVCurt gi sp 0 0 = 0 ∧ nodalPVCurt gi sp 0 1 = 0 ∧
      nodalPVGen gi p 1 0 = 8 ∧ nodalPVCurt gi sp 1 0 = 1 ∧
      nodalPVGen gi p 1 1 = 4 ∧ nodalPVCurt gi sp 1 1 = 1 / 2 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h i; fin_cases h <;> fin_cases i <;> simp [Optimization.isBinary_iff]
  · intro h pv; fin_cases h <;> fin_cases pv <;> norm_num [unitAvailGen_giOfBus, witnessBusOf]
  · intro h pv; fin_cases h <;> fin_cases pv <;> norm_num [unitAvailGen_giOfBus, witnessBusOf]
  · intro h i; fin_cases h <;> fin_cases i <;>
      norm_num [nodalAvailGen_def, nodalFeedInCap_eq_fl_mul, nodalInstalledCap_def,
        giOfBus_apply, witnessBusOf, Fin.sum_univ_three]
  · intro h i; fin_cases h <;> fin_cases i <;>
      norm_num [nodalPVGen_def, nodalFeedInCap_eq_fl_mul, nodalInstalledCap_def,
        giOfBus_apply, witnessBusOf, Fin.sum_univ_three]
  · intro h i; fin_cases h <;> fin_cases i <;>
      norm_num [nodalPVGen_def, nodalFeedInCap_eq_fl_mul, nodalInstalledCap_def,
        giOfBus_apply, witnessBusOf, Fin.sum_univ_three]
  · intro h i; fin_cases h <;> fin_cases i <;>
      norm_num [nodalPVCurt_def, giOfBus_apply, witnessBusOf, Fin.sum_univ_three]
  all_goals
    norm_num [nodalPVGen_def, nodalPVCurt_def, giOfBus_apply, witnessBusOf, Fin.sum_univ_three]

end Papers.arxiv_2503_20619
