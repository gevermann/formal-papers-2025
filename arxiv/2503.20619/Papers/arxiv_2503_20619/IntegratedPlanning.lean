module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alexander Konrad, Robert Gaugl, Christoph Maier, and Sonja Wogrin, "Implementing Dynamic Power
   Feed-In Limitations of Photovoltaic Systems in Distribution Grids for Generation Expansion
   Planning", arXiv:2503.20619v1, https://arxiv.org/abs/2503.20619v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.BranchFlow.Basic
public import Papers.arxiv_2503_20619.MipFormulation

/-!
# Integrated Generation Expansion Planning with Dynamic PV Feed-In and Branch-Flow OPF

End-to-end coupling of the mixed-integer active-power dynamic feed-in limitation model
(`IsDynamicFeedInMIPRepaired`, `systemCostObjective`) with second-order cone programming
(`IsSOCPDistFlowFeasible`), exact nonlinear AC branch relations (`IsBranchACExact`), and lossless
linearized (`IsLinDistFlowFeasible`) distribution-grid optimal power flow constraints, adapted from
Alexander Konrad, Robert Gaugl, Christoph Maier, and Sonja Wogrin, *Implementing Dynamic Power
Feed-In Limitations of Photovoltaic Systems in Distribution Grids for Generation Expansion Planning*
(`arXiv:2503.20619v1`), under standard Lean axioms.

## Main declarations

- **Coupled MIP + SOCP / LinDistFlow dispatch predicates**:
  `Papers.arxiv_2503_20619.coupledActiveInj`,
  `Papers.arxiv_2503_20619.closedFormDynamicInj`,
  `Papers.arxiv_2503_20619.coupledActiveInj_eq_closedFormDynamicInj`,
  `Papers.arxiv_2503_20619.IsCoupledSOCPFeedInDispatch`,
  `Papers.arxiv_2503_20619.IsCoupledLinDistFlowFeedInDispatch`.
- **Global conservation, closed-form OPF reduction, and expansion cost monotonicity**:
  `Papers.arxiv_2503_20619.coupled_socp_import_sub_export_eq`,
  `Papers.arxiv_2503_20619.coupled_socp_slackFree_import_sub_export_eq`,
  `Papers.arxiv_2503_20619.coupled_linDistFlow_import_sub_export_eq`,
  `Papers.arxiv_2503_20619.exists_slackFree_coupledSOCP_iff`,
  `Papers.arxiv_2503_20619.exists_slackFree_coupledLinDistFlow_iff`,
  `Papers.arxiv_2503_20619.systemCostObjective_coupledSOCP_slackFree_eq`,
  `Papers.arxiv_2503_20619.systemCostObjective_coupledLinDistFlow_slackFree_eq`,
  `Papers.arxiv_2503_20619.systemCostObjective_coupledLinDistFlow_anti_scal`,
  `Papers.arxiv_2503_20619.systemCostObjective_coupledLinDistFlow_strictAnti_scal`.
- **Joint AC-exact SOCP + Big-$M$ MIP three-bus, two-hour master witness**:
  `Papers.arxiv_2503_20619.coupled_socp_mip_threeBus_twoHour_witness`.

## Source correspondence

Corresponds to
`_Implementing_Dynamic_Power_Feed-In_Limitations-um.tex`
(`arXiv:2503.20619v1`): Section 2.2 (Equations (1)–(7), Table 1), Section 3.1, and Section 3.2
(second-order cone AC-OPF coupling in LEGO, upstream slack transformer exchange, uniform PV
capacity scaling `scal`, and medium-voltage `[0.95, 1.03]` p.u. voltage limits).
-/

@[expose] public section

open Matrix Optimization

namespace Papers.arxiv_2503_20619

/-! ### 1. Coupled Multi-Period MIP + SOCP / LinDistFlow Dispatch Predicates -/

section CoupledDefs

variable {H V E PV : Type*} [Fintype PV] [DecidableEq V]

/-- Net nodal active-power injection into bus `i` at period `h`, combining nodal PV generation,
non-PV generation `pNonPV`, active demand `d`, non-served active slack `pns`, and excess-served
active slack `epsSlack`. -/
noncomputable def coupledActiveInj (busOf : PV → V) (pNonPV d : H → V → ℝ) (p : H → PV → ℝ)
    (pns epsSlack : H → V → ℝ) (h : H) (i : V) : ℝ :=
  nodalPVGen (giOfBus busOf) p h i + pNonPV h i - d h i + pns h i - epsSlack h i

theorem coupledActiveInj_def (busOf : PV → V) (pNonPV d : H → V → ℝ) (p : H → PV → ℝ)
    (pns epsSlack : H → V → ℝ) (h : H) (i : V) :
    coupledActiveInj busOf pNonPV d p pns epsSlack h i =
      nodalPVGen (giOfBus busOf) p h i + pNonPV h i - d h i + pns h i - epsSlack h i := rfl

@[simp, grind =]
theorem coupledActiveInj_apply (busOf : PV → V) (pNonPV d : H → V → ℝ) (p : H → PV → ℝ)
    (pns epsSlack : H → V → ℝ) (h : H) (i : V) :
    coupledActiveInj busOf pNonPV d p pns epsSlack h i =
      nodalPVGen (giOfBus busOf) p h i + pNonPV h i - d h i + pns h i - epsSlack h i := rfl

/-- Closed-form slack-free nodal active-power injection under dynamic PV feed-in limitation at
uniform PV scaling factor `scal`. -/
noncomputable def closedFormDynamicInj (busOf : PV → V) (fl : ℝ) (pBar : PV → ℝ)
    (cf : H → V → PV → ℝ) (pNonPV d : H → V → ℝ) (scal : ℝ) (h : H) (i : V) : ℝ :=
  dynamicGeneration fl (nodalInstalledCap (giOfBus busOf) pBar scal i) (d h i)
    (nodalAvailGen (giOfBus busOf) pBar cf scal h i) + pNonPV h i - d h i

theorem closedFormDynamicInj_def (busOf : PV → V) (fl : ℝ) (pBar : PV → ℝ)
    (cf : H → V → PV → ℝ) (pNonPV d : H → V → ℝ) (scal : ℝ) (h : H) (i : V) :
    closedFormDynamicInj busOf fl pBar cf pNonPV d scal h i =
      dynamicGeneration fl (nodalInstalledCap (giOfBus busOf) pBar scal i) (d h i)
        (nodalAvailGen (giOfBus busOf) pBar cf scal h i) + pNonPV h i - d h i := rfl

@[simp, grind =]
theorem closedFormDynamicInj_apply (busOf : PV → V) (fl : ℝ) (pBar : PV → ℝ)
    (cf : H → V → PV → ℝ) (pNonPV d : H → V → ℝ) (scal : ℝ) (h : H) (i : V) :
    closedFormDynamicInj busOf fl pBar cf pNonPV d scal h i =
      dynamicGeneration fl (nodalInstalledCap (giOfBus busOf) pBar scal i) (d h i)
        (nodalAvailGen (giOfBus busOf) pBar cf scal h i) + pNonPV h i - d h i := rfl

/-- For any solution of `IsDynamicFeedInMIPRepaired`, slack-free `coupledActiveInj` coincides
pointwise with `closedFormDynamicInj`. -/
theorem coupledActiveInj_eq_closedFormDynamicInj [Fintype V] {busOf : PV → V} {fl : ℝ}
    {pBar : PV → ℝ} {cf : H → V → PV → ℝ} {pNonPV d : H → V → ℝ} {scal bigM : ℝ}
    {p sp : H → PV → ℝ} {α : H → V → ℝ}
    (hmip : IsDynamicFeedInMIPRepaired (giOfBus busOf) fl pBar cf d scal bigM p sp α)
    (h : H) (i : V) :
    coupledActiveInj busOf pNonPV d p 0 0 h i =
      closedFormDynamicInj busOf fl pBar cf pNonPV d scal h i := by
  simp only [coupledActiveInj_apply, closedFormDynamicInj_apply, Pi.zero_apply, add_zero, sub_zero,
    nodalPVGen_eq_dynamicGeneration hmip h i]

/-- Coupled multi-period MIP + SOCP-DistFlow dispatch feasibility predicate joining
`IsDynamicFeedInMIPRepaired`, period-by-period `IsSOCPDistFlowFeasible` on `coupledActiveInj`, and
upstream transformer active-power exchange balance at the slack bus `i₀`. -/
def IsCoupledSOCPFeedInDispatch [Fintype V] [Fintype E]
    (fromNode toNode : E → V) (i₀ : V) (v₀ : ℝ) (r x sMax : E → ℝ) (vMin vMax : V → ℝ)
    (busOf : PV → V) (fl : ℝ) (pBar : PV → ℝ) (cf : H → V → PV → ℝ)
    (pNonPV d qInj : H → V → ℝ) (scal bigM : ℝ)
    (p sp : H → PV → ℝ) (α pns epsSlack : H → V → ℝ)
    (P Q : H → E → ℝ) (v : H → V → ℝ) (l : H → E → ℝ) (pImp pExp : H → ℝ) : Prop :=
  IsDynamicFeedInMIPRepaired (giOfBus busOf) fl pBar cf d scal bigM p sp α ∧
    (∀ h : H, IsSOCPDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax
      (coupledActiveInj busOf pNonPV d p pns epsSlack h) (qInj h) (P h) (Q h) (v h) (l h)) ∧
    ∀ h : H, pImp h - pExp h =
      -nodalNetBranchFlow fromNode toNode r (P h) (l h) i₀ -
        coupledActiveInj busOf pNonPV d p pns epsSlack h i₀

/-- Lossless counterpart coupling `IsDynamicFeedInMIPRepaired` with `IsLinDistFlowFeasible` and
lossless slack-bus transformer exchange balance at `i₀`. -/
def IsCoupledLinDistFlowFeedInDispatch [Fintype V] [Fintype E]
    (fromNode toNode : E → V) (i₀ : V) (v₀ : ℝ) (r x sMax : E → ℝ) (vMin vMax : V → ℝ)
    (busOf : PV → V) (fl : ℝ) (pBar : PV → ℝ) (cf : H → V → PV → ℝ)
    (pNonPV d qInj : H → V → ℝ) (scal bigM : ℝ)
    (p sp : H → PV → ℝ) (α pns epsSlack : H → V → ℝ)
    (P Q : H → E → ℝ) (v : H → V → ℝ) (pImp pExp : H → ℝ) : Prop :=
  IsDynamicFeedInMIPRepaired (giOfBus busOf) fl pBar cf d scal bigM p sp α ∧
    (∀ h : H, IsLinDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax
      (coupledActiveInj busOf pNonPV d p pns epsSlack h) (qInj h) (P h) (Q h) (v h)) ∧
    ∀ h : H, pImp h - pExp h =
      -(ElectricalNetwork.directedIncidenceMatrix fromNode toNode *ᵥ P h) i₀ -
        coupledActiveInj busOf pNonPV d p pns epsSlack h i₀

section CoupledAPI
variable [Fintype V] [Fintype E]
  (fromNode toNode : E → V) (i₀ : V) (v₀ : ℝ) (r x sMax : E → ℝ) (vMin vMax : V → ℝ)
  (busOf : PV → V) (fl : ℝ) (pBar : PV → ℝ) (cf : H → V → PV → ℝ)
  (pNonPV d qInj : H → V → ℝ) (scal bigM : ℝ)
  (p sp : H → PV → ℝ) (α pns epsSlack : H → V → ℝ)
  (P Q : H → E → ℝ) (v : H → V → ℝ) (l : H → E → ℝ) (pImp pExp : H → ℝ)

theorem isCoupledSOCPFeedInDispatch_def :
    IsCoupledSOCPFeedInDispatch fromNode toNode i₀ v₀ r x sMax vMin vMax
        busOf fl pBar cf pNonPV d qInj scal bigM p sp α pns epsSlack P Q v l pImp pExp =
      (IsDynamicFeedInMIPRepaired (giOfBus busOf) fl pBar cf d scal bigM p sp α ∧
        (∀ h : H, IsSOCPDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax
          (coupledActiveInj busOf pNonPV d p pns epsSlack h) (qInj h) (P h) (Q h) (v h) (l h)) ∧
        ∀ h : H, pImp h - pExp h =
          -nodalNetBranchFlow fromNode toNode r (P h) (l h) i₀ -
            coupledActiveInj busOf pNonPV d p pns epsSlack h i₀) := rfl

@[simp, grind =] theorem isCoupledSOCPFeedInDispatch_iff :
    IsCoupledSOCPFeedInDispatch fromNode toNode i₀ v₀ r x sMax vMin vMax
        busOf fl pBar cf pNonPV d qInj scal bigM p sp α pns epsSlack P Q v l pImp pExp ↔
      IsDynamicFeedInMIPRepaired (giOfBus busOf) fl pBar cf d scal bigM p sp α ∧
        (∀ h : H, IsSOCPDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax
          (coupledActiveInj busOf pNonPV d p pns epsSlack h) (qInj h) (P h) (Q h) (v h) (l h)) ∧
        ∀ h : H, pImp h - pExp h =
          -nodalNetBranchFlow fromNode toNode r (P h) (l h) i₀ -
            coupledActiveInj busOf pNonPV d p pns epsSlack h i₀ := Iff.rfl

theorem isCoupledLinDistFlowFeedInDispatch_def :
    IsCoupledLinDistFlowFeedInDispatch fromNode toNode i₀ v₀ r x sMax vMin vMax
        busOf fl pBar cf pNonPV d qInj scal bigM p sp α pns epsSlack P Q v pImp pExp =
      (IsDynamicFeedInMIPRepaired (giOfBus busOf) fl pBar cf d scal bigM p sp α ∧
        (∀ h : H, IsLinDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax
          (coupledActiveInj busOf pNonPV d p pns epsSlack h) (qInj h) (P h) (Q h) (v h)) ∧
        ∀ h : H, pImp h - pExp h =
          -(ElectricalNetwork.directedIncidenceMatrix fromNode toNode *ᵥ P h) i₀ -
            coupledActiveInj busOf pNonPV d p pns epsSlack h i₀) := rfl

@[simp, grind =] theorem isCoupledLinDistFlowFeedInDispatch_iff :
    IsCoupledLinDistFlowFeedInDispatch fromNode toNode i₀ v₀ r x sMax vMin vMax
        busOf fl pBar cf pNonPV d qInj scal bigM p sp α pns epsSlack P Q v pImp pExp ↔
      IsDynamicFeedInMIPRepaired (giOfBus busOf) fl pBar cf d scal bigM p sp α ∧
        (∀ h : H, IsLinDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax
          (coupledActiveInj busOf pNonPV d p pns epsSlack h) (qInj h) (P h) (Q h) (v h)) ∧
        ∀ h : H, pImp h - pExp h =
          -(ElectricalNetwork.directedIncidenceMatrix fromNode toNode *ᵥ P h) i₀ -
            coupledActiveInj busOf pNonPV d p pns epsSlack h i₀ := Iff.rfl
end CoupledAPI

end CoupledDefs

/-! ### 2. Global Conservation, Closed-Form OPF Reduction, and Expansion Monotonicity -/

private lemma nodal_dynamicGen_mono_scal {H V PV : Type*} [Fintype PV] [DecidableEq V]
    {busOf : PV → V} {fl scal₁ scal₂ : ℝ} {pBar : PV → ℝ} {cf : H → V → PV → ℝ}
    (d : H → V → ℝ) (hfl : 0 ≤ fl) (hpBar : ∀ pv, 0 ≤ pBar pv)
    (hcf : ∀ h i pv, 0 ≤ cf h i pv) (hscal : scal₁ ≤ scal₂) (h : H) (i : V) :
    dynamicGeneration fl (nodalInstalledCap (giOfBus busOf) pBar scal₁ i) (d h i)
        (nodalAvailGen (giOfBus busOf) pBar cf scal₁ h i) ≤
      dynamicGeneration fl (nodalInstalledCap (giOfBus busOf) pBar scal₂ i) (d h i)
        (nodalAvailGen (giOfBus busOf) pBar cf scal₂ h i) := by
  have hcap : nodalInstalledCap (giOfBus busOf) pBar scal₁ i ≤
      nodalInstalledCap (giOfBus busOf) pBar scal₂ i := by
    rw [nodalInstalledCap_def, nodalInstalledCap_def]
    exact Finset.sum_le_sum fun pv _ ↦ by
      split_ifs <;> [exact mul_le_mul_of_nonneg_left hscal (hpBar pv); exact le_rfl]
  have havail : nodalAvailGen (giOfBus busOf) pBar cf scal₁ h i ≤
      nodalAvailGen (giOfBus busOf) pBar cf scal₂ h i := by
    rw [nodalAvailGen_def, nodalAvailGen_def]
    exact Finset.sum_le_sum fun pv _ ↦ by
      split_ifs
      · exact mul_le_mul_of_nonneg_left hscal (mul_nonneg (hpBar pv) (hcf h i pv))
      · exact le_rfl
  exact (dynamicGeneration_mono_pBar hfl hcap).trans (dynamicGeneration_mono_avail havail)

section CoupledTheorems

variable {H V E PV : Type*} [Fintype V] [Fintype E] [Fintype PV] [DecidableEq V]

/-- Global active-power conservation with resistive losses: under `IsCoupledSOCPFeedInDispatch`,
higher-grid net active import `pImp h - pExp h` equals total net nodal residual demand across `V`
plus total resistive branch losses `∑ e, r e * l h e`. -/
theorem coupled_socp_import_sub_export_eq
    {fromNode toNode : E → V} {i₀ : V} {v₀ : ℝ} {r x sMax : E → ℝ} {vMin vMax : V → ℝ}
    {busOf : PV → V} {fl : ℝ} {pBar : PV → ℝ} {cf : H → V → PV → ℝ}
    {pNonPV d qInj : H → V → ℝ} {scal bigM : ℝ}
    {p sp : H → PV → ℝ} {α pns epsSlack : H → V → ℝ}
    {P Q : H → E → ℝ} {v : H → V → ℝ} {l : H → E → ℝ} {pImp pExp : H → ℝ}
    (hc : IsCoupledSOCPFeedInDispatch fromNode toNode i₀ v₀ r x sMax vMin vMax
      busOf fl pBar cf pNonPV d qInj scal bigM p sp α pns epsSlack P Q v l pImp pExp) (h : H) :
    pImp h - pExp h =
      (∑ i : V, (d h i - pNonPV h i - nodalPVGen (giOfBus busOf) p h i - pns h i +
        epsSlack h i)) + ∑ e : E, r e * l h e := by
  have hslack := (hc.2.1 h).slack_active_flow
  have hex := hc.2.2 h
  have herase := Finset.add_sum_erase Finset.univ
    (coupledActiveInj busOf pNonPV d p pns epsSlack h) (Finset.mem_univ i₀)
  have hneg : -(∑ i : V, coupledActiveInj busOf pNonPV d p pns epsSlack h i) =
      ∑ i : V, (d h i - pNonPV h i - nodalPVGen (giOfBus busOf) p h i - pns h i +
        epsSlack h i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [coupledActiveInj_apply]; ring
  linarith

/-- Slack-free global active conservation under `IsCoupledSOCPFeedInDispatch`: replaces nodal PV
generation directly by closed-form `dynamicGeneration`. -/
theorem coupled_socp_slackFree_import_sub_export_eq
    {fromNode toNode : E → V} {i₀ : V} {v₀ : ℝ} {r x sMax : E → ℝ} {vMin vMax : V → ℝ}
    {busOf : PV → V} {fl : ℝ} {pBar : PV → ℝ} {cf : H → V → PV → ℝ}
    {pNonPV d qInj : H → V → ℝ} {scal bigM : ℝ}
    {p sp : H → PV → ℝ} {α : H → V → ℝ}
    {P Q : H → E → ℝ} {v : H → V → ℝ} {l : H → E → ℝ} {pImp pExp : H → ℝ}
    (hc : IsCoupledSOCPFeedInDispatch fromNode toNode i₀ v₀ r x sMax vMin vMax
      busOf fl pBar cf pNonPV d qInj scal bigM p sp α 0 0 P Q v l pImp pExp) (h : H) :
    pImp h - pExp h =
      (∑ i : V, (d h i - pNonPV h i)) -
        (∑ i : V, dynamicGeneration fl (nodalInstalledCap (giOfBus busOf) pBar scal i) (d h i)
          (nodalAvailGen (giOfBus busOf) pBar cf scal h i)) +
        ∑ e : E, r e * l h e := by
  rw [coupled_socp_import_sub_export_eq hc h]
  have hsum : (∑ i : V, (d h i - pNonPV h i - nodalPVGen (giOfBus busOf) p h i -
      (0 : H → V → ℝ) h i + (0 : H → V → ℝ) h i)) =
      (∑ i : V, (d h i - pNonPV h i)) -
        ∑ i : V, dynamicGeneration fl (nodalInstalledCap (giOfBus busOf) pBar scal i) (d h i)
          (nodalAvailGen (giOfBus busOf) pBar cf scal h i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.zero_apply, nodalPVGen_eq_dynamicGeneration hc.1 h i]; ring
  rw [hsum]

/-- Lossless global active-power conservation under `IsCoupledLinDistFlowFeedInDispatch`. -/
theorem coupled_linDistFlow_import_sub_export_eq
    {fromNode toNode : E → V} {i₀ : V} {v₀ : ℝ} {r x sMax : E → ℝ} {vMin vMax : V → ℝ}
    {busOf : PV → V} {fl : ℝ} {pBar : PV → ℝ} {cf : H → V → PV → ℝ}
    {pNonPV d qInj : H → V → ℝ} {scal bigM : ℝ}
    {p sp : H → PV → ℝ} {α pns epsSlack : H → V → ℝ}
    {P Q : H → E → ℝ} {v : H → V → ℝ} {pImp pExp : H → ℝ}
    (hc : IsCoupledLinDistFlowFeedInDispatch fromNode toNode i₀ v₀ r x sMax vMin vMax
      busOf fl pBar cf pNonPV d qInj scal bigM p sp α pns epsSlack P Q v pImp pExp) (h : H) :
    pImp h - pExp h =
      ∑ i : V, (d h i - pNonPV h i - nodalPVGen (giOfBus busOf) p h i - pns h i +
        epsSlack h i) := by
  have hslack := (hc.2.1 h).slack_active_flow
  have hex := hc.2.2 h
  have herase := Finset.add_sum_erase Finset.univ
    (coupledActiveInj busOf pNonPV d p pns epsSlack h) (Finset.mem_univ i₀)
  have hneg : -(∑ i : V, coupledActiveInj busOf pNonPV d p pns epsSlack h i) =
      ∑ i : V, (d h i - pNonPV h i - nodalPVGen (giOfBus busOf) p h i - pns h i +
        epsSlack h i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [coupledActiveInj_apply]; ring
  linarith

/-- End-to-end closed-form SOCP reduction theorem: under nonnegative physical parameters and valid
Big-$M$ bound `|nodalAvailGen - (nodalFeedInCap + d)| ≤ bigM`, a PV scaling factor `scal` admits a
slack-free coupled MIP+SOCP dispatch if and only if each period `h` is SOCP-DistFlow feasible under
the closed-form injection `closedFormDynamicInj`. -/
theorem exists_slackFree_coupledSOCP_iff
    {fromNode toNode : E → V} {i₀ : V} {v₀ : ℝ} {r x sMax : E → ℝ} {vMin vMax : V → ℝ}
    {busOf : PV → V} {fl : ℝ} {pBar : PV → ℝ} {cf : H → V → PV → ℝ}
    {pNonPV d qInj : H → V → ℝ} {scal bigM : ℝ}
    (hfl : 0 ≤ fl) (hscal : 0 ≤ scal) (hpBar : ∀ pv, 0 ≤ pBar pv)
    (hcf : ∀ h i pv, 0 ≤ cf h i pv) (hd : ∀ h i, 0 ≤ d h i)
    (hM : ∀ h i, |nodalAvailGen (giOfBus busOf) pBar cf scal h i -
      (nodalFeedInCap (giOfBus busOf) fl pBar scal i + d h i)| ≤ bigM) :
    (∃ (p sp : H → PV → ℝ) (α : H → V → ℝ) (P Q : H → E → ℝ) (v : H → V → ℝ)
        (l : H → E → ℝ) (pImp pExp : H → ℝ),
        IsCoupledSOCPFeedInDispatch fromNode toNode i₀ v₀ r x sMax vMin vMax
          busOf fl pBar cf pNonPV d qInj scal bigM p sp α 0 0 P Q v l pImp pExp) ↔
      ∀ h : H, ∃ (P_h Q_h : E → ℝ) (v_h : V → ℝ) (l_h : E → ℝ),
        IsSOCPDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax
          (closedFormDynamicInj busOf fl pBar cf pNonPV d scal h) (qInj h) P_h Q_h v_h l_h := by
  constructor
  · rintro ⟨p, sp, α, P, Q, v, l, pImp, pExp, hmip, hsocp, _⟩ h
    have hinj : coupledActiveInj busOf pNonPV d p 0 0 h =
        closedFormDynamicInj busOf fl pBar cf pNonPV d scal h :=
      funext (coupledActiveInj_eq_closedFormDynamicInj hmip h)
    exact ⟨P h, Q h, v h, l h, hinj ▸ hsocp h⟩
  · intro hnet
    classical
    rcases exists_isDynamicFeedInMIPRepaired hfl hscal hpBar hcf hd hM with ⟨p, sp, α, hmip⟩
    choose P Q v l hsocp using hnet
    have hinj : ∀ h, coupledActiveInj busOf pNonPV d p 0 0 h =
        closedFormDynamicInj busOf fl pBar cf pNonPV d scal h :=
      fun h ↦ funext (coupledActiveInj_eq_closedFormDynamicInj hmip h)
    let net (h : H) : ℝ :=
      -nodalNetBranchFlow fromNode toNode r (P h) (l h) i₀ -
        coupledActiveInj busOf pNonPV d p 0 0 h i₀
    refine ⟨p, sp, α, P, Q, v, l, net, 0, hmip, fun h ↦ (hinj h).symm ▸ hsocp h, fun h ↦ ?_⟩
    simp [net]

/-- End-to-end closed-form `LinDistFlow` reduction theorem: under nonnegative physical parameters
and valid Big-$M$ bound, `scal` admits a slack-free coupled MIP+LinDistFlow dispatch if and only if
each period `h` is `LinDistFlow` feasible under `closedFormDynamicInj`. -/
theorem exists_slackFree_coupledLinDistFlow_iff
    {fromNode toNode : E → V} {i₀ : V} {v₀ : ℝ} {r x sMax : E → ℝ} {vMin vMax : V → ℝ}
    {busOf : PV → V} {fl : ℝ} {pBar : PV → ℝ} {cf : H → V → PV → ℝ}
    {pNonPV d qInj : H → V → ℝ} {scal bigM : ℝ}
    (hfl : 0 ≤ fl) (hscal : 0 ≤ scal) (hpBar : ∀ pv, 0 ≤ pBar pv)
    (hcf : ∀ h i pv, 0 ≤ cf h i pv) (hd : ∀ h i, 0 ≤ d h i)
    (hM : ∀ h i, |nodalAvailGen (giOfBus busOf) pBar cf scal h i -
      (nodalFeedInCap (giOfBus busOf) fl pBar scal i + d h i)| ≤ bigM) :
    (∃ (p sp : H → PV → ℝ) (α : H → V → ℝ) (P Q : H → E → ℝ) (v : H → V → ℝ)
        (pImp pExp : H → ℝ),
        IsCoupledLinDistFlowFeedInDispatch fromNode toNode i₀ v₀ r x sMax vMin vMax
          busOf fl pBar cf pNonPV d qInj scal bigM p sp α 0 0 P Q v pImp pExp) ↔
      ∀ h : H, ∃ (P_h Q_h : E → ℝ) (v_h : V → ℝ),
        IsLinDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax
          (closedFormDynamicInj busOf fl pBar cf pNonPV d scal h) (qInj h) P_h Q_h v_h := by
  constructor
  · rintro ⟨p, sp, α, P, Q, v, pImp, pExp, hmip, hlin, _⟩ h
    have hinj : coupledActiveInj busOf pNonPV d p 0 0 h =
        closedFormDynamicInj busOf fl pBar cf pNonPV d scal h :=
      funext (coupledActiveInj_eq_closedFormDynamicInj hmip h)
    exact ⟨P h, Q h, v h, hinj ▸ hlin h⟩
  · intro hnet
    classical
    rcases exists_isDynamicFeedInMIPRepaired hfl hscal hpBar hcf hd hM with ⟨p, sp, α, hmip⟩
    choose P Q v hlin using hnet
    have hinj : ∀ h, coupledActiveInj busOf pNonPV d p 0 0 h =
        closedFormDynamicInj busOf fl pBar cf pNonPV d scal h :=
      fun h ↦ funext (coupledActiveInj_eq_closedFormDynamicInj hmip h)
    let net (h : H) : ℝ :=
      -(ElectricalNetwork.directedIncidenceMatrix fromNode toNode *ᵥ P h) i₀ -
        coupledActiveInj busOf pNonPV d p 0 0 h i₀
    refine ⟨p, sp, α, P, Q, v, net, 0, hmip, fun h ↦ (hinj h).symm ▸ hlin h, fun h ↦ ?_⟩
    simp [net]

section ObjectiveCoupled

variable [Fintype H]

/-- Exact coupled system-cost formula along slack-free (`pns = qns = epsSlack = eqsSlack = 0`),
unit-power-factor (`qImp = qExp = 0`) `IsCoupledSOCPFeedInDispatch` solutions at equal import/export
price `c`: cost equals residual load minus closed-form dynamic PV generation plus resistive branch
losses, weighted by `c * dt h`. -/
theorem systemCostObjective_coupledSOCP_slackFree_eq
    {fromNode toNode : E → V} {i₀ : V} {v₀ : ℝ} {r x sMax : E → ℝ} {vMin vMax : V → ℝ}
    {busOf : PV → V} {fl : ℝ} {pBar : PV → ℝ} {cf : H → V → PV → ℝ}
    {pNonPV d qInj : H → V → ℝ} {scal bigM : ℝ}
    {p sp : H → PV → ℝ} {α : H → V → ℝ}
    {P Q : H → E → ℝ} {v : H → V → ℝ} {l : H → E → ℝ} {pImp pExp : H → ℝ}
    (dt : H → ℝ) (c cPNS cEPS : ℝ)
    (hc : IsCoupledSOCPFeedInDispatch fromNode toNode i₀ v₀ r x sMax vMin vMax
      busOf fl pBar cf pNonPV d qInj scal bigM p sp α 0 0 P Q v l pImp pExp) :
    systemCostObjective dt c c cPNS cEPS pImp 0 pExp 0 (0 : H → V → ℝ) 0 0 0 =
      c * ∑ h : H, dt h *
        ((∑ i : V, (d h i - pNonPV h i)) -
          (∑ i : V, dynamicGeneration fl (nodalInstalledCap (giOfBus busOf) pBar scal i) (d h i)
            (nodalAvailGen (giOfBus busOf) pBar cf scal h i)) +
          ∑ e : E, r e * l h e) := by
  simp only [systemCostObjective_apply, Pi.zero_apply, add_zero, zero_mul, Finset.sum_const_zero]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hex := coupled_socp_slackFree_import_sub_export_eq hc h
  calc
    pImp h * dt h * c - pExp h * dt h * c = (pImp h - pExp h) * dt h * c := by ring
    _ = _ := by rw [hex]; ring

/-- Lossless coupled system-cost formula along slack-free, unit-power-factor
`IsCoupledLinDistFlowFeedInDispatch` solutions at equal import/export price `c`. -/
theorem systemCostObjective_coupledLinDistFlow_slackFree_eq
    {fromNode toNode : E → V} {i₀ : V} {v₀ : ℝ} {r x sMax : E → ℝ} {vMin vMax : V → ℝ}
    {busOf : PV → V} {fl : ℝ} {pBar : PV → ℝ} {cf : H → V → PV → ℝ}
    {pNonPV d qInj : H → V → ℝ} {scal bigM : ℝ}
    {p sp : H → PV → ℝ} {α : H → V → ℝ}
    {P Q : H → E → ℝ} {v : H → V → ℝ} {pImp pExp : H → ℝ}
    (dt : H → ℝ) (c cPNS cEPS : ℝ)
    (hc : IsCoupledLinDistFlowFeedInDispatch fromNode toNode i₀ v₀ r x sMax vMin vMax
      busOf fl pBar cf pNonPV d qInj scal bigM p sp α 0 0 P Q v pImp pExp) :
    systemCostObjective dt c c cPNS cEPS pImp 0 pExp 0 (0 : H → V → ℝ) 0 0 0 =
      c * ∑ h : H, dt h *
        ((∑ i : V, (d h i - pNonPV h i)) -
          ∑ i : V, dynamicGeneration fl (nodalInstalledCap (giOfBus busOf) pBar scal i) (d h i)
            (nodalAvailGen (giOfBus busOf) pBar cf scal h i)) := by
  simp only [systemCostObjective_apply, Pi.zero_apply, add_zero, zero_mul, Finset.sum_const_zero]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hex := coupled_linDistFlow_import_sub_export_eq hc h
  have hsum : (∑ i : V, (d h i - pNonPV h i - nodalPVGen (giOfBus busOf) p h i -
      (0 : H → V → ℝ) h i + (0 : H → V → ℝ) h i)) =
      (∑ i : V, (d h i - pNonPV h i)) -
        ∑ i : V, dynamicGeneration fl (nodalInstalledCap (giOfBus busOf) pBar scal i) (d h i)
          (nodalAvailGen (giOfBus busOf) pBar cf scal h i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.zero_apply, nodalPVGen_eq_dynamicGeneration hc.1 h i]; ring
  calc
    pImp h * dt h * c - pExp h * dt h * c = (pImp h - pExp h) * dt h * c := by ring
    _ = _ := by rw [hex, hsum]; ring

/-- Expansion cost antitonicity along lossless `IsCoupledLinDistFlowFeedInDispatch` solutions: for
`0 ≤ c`, `0 ≤ dt h`, `0 ≤ fl`, `0 ≤ pBar pv`, and `0 ≤ cf h i pv`, increasing `scal₁ ≤ scal₂`
monotonically decreases `systemCostObjective`. -/
theorem systemCostObjective_coupledLinDistFlow_anti_scal
    {fromNode toNode : E → V} {i₀ : V} {v₀ : ℝ} {r x sMax : E → ℝ} {vMin vMax : V → ℝ}
    {busOf : PV → V} {fl : ℝ} {pBar : PV → ℝ} {cf : H → V → PV → ℝ}
    {pNonPV d qInj : H → V → ℝ} {scal₁ scal₂ bigM₁ bigM₂ : ℝ}
    {p₁ sp₁ p₂ sp₂ : H → PV → ℝ} {α₁ α₂ : H → V → ℝ}
    {P₁ Q₁ P₂ Q₂ : H → E → ℝ} {v₁ v₂ : H → V → ℝ} {pImp₁ pExp₁ pImp₂ pExp₂ : H → ℝ}
    {dt : H → ℝ} {c : ℝ} (hc : 0 ≤ c) (cPNS cEPS : ℝ)
    (hdt : ∀ h, 0 ≤ dt h) (hfl : 0 ≤ fl) (hpBar : ∀ pv, 0 ≤ pBar pv)
    (hcf : ∀ h i pv, 0 ≤ cf h i pv) (hscal : scal₁ ≤ scal₂)
    (hd₁ : IsCoupledLinDistFlowFeedInDispatch fromNode toNode i₀ v₀ r x sMax vMin vMax
      busOf fl pBar cf pNonPV d qInj scal₁ bigM₁ p₁ sp₁ α₁ 0 0 P₁ Q₁ v₁ pImp₁ pExp₁)
    (hd₂ : IsCoupledLinDistFlowFeedInDispatch fromNode toNode i₀ v₀ r x sMax vMin vMax
      busOf fl pBar cf pNonPV d qInj scal₂ bigM₂ p₂ sp₂ α₂ 0 0 P₂ Q₂ v₂ pImp₂ pExp₂) :
    systemCostObjective dt c c cPNS cEPS pImp₂ 0 pExp₂ 0 (0 : H → V → ℝ) 0 0 0 ≤
      systemCostObjective dt c c cPNS cEPS pImp₁ 0 pExp₁ 0 (0 : H → V → ℝ) 0 0 0 := by
  rw [systemCostObjective_coupledLinDistFlow_slackFree_eq dt c cPNS cEPS hd₁,
    systemCostObjective_coupledLinDistFlow_slackFree_eq dt c cPNS cEPS hd₂]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ ?_) hc
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left (Finset.sum_le_sum fun i _ ↦ ?_) _) (hdt h)
  exact nodal_dynamicGen_mono_scal d hfl hpBar hcf hscal h i

/-- Strict expansion cost decrease along lossless `IsCoupledLinDistFlowFeedInDispatch` solutions:
when `0 < c`, `scal₁ < scal₂`, and some `(h₀, i₁)` with `0 < dt h₀` has
`0 < nodalAvailGen ... scal₂ h₀ i₁` and
`nodalAvailGen ... scal₁ h₀ i₁ < nodalFeedInCap ... scal₂ i₁ + d h₀ i₁`, the expanded dispatch
achieves a strictly smaller `systemCostObjective`. -/
theorem systemCostObjective_coupledLinDistFlow_strictAnti_scal
    {fromNode toNode : E → V} {i₀ : V} {v₀ : ℝ} {r x sMax : E → ℝ} {vMin vMax : V → ℝ}
    {busOf : PV → V} {fl : ℝ} {pBar : PV → ℝ} {cf : H → V → PV → ℝ}
    {pNonPV d qInj : H → V → ℝ} {scal₁ scal₂ bigM₁ bigM₂ : ℝ}
    {p₁ sp₁ p₂ sp₂ : H → PV → ℝ} {α₁ α₂ : H → V → ℝ}
    {P₁ Q₁ P₂ Q₂ : H → E → ℝ} {v₁ v₂ : H → V → ℝ} {pImp₁ pExp₁ pImp₂ pExp₂ : H → ℝ}
    {dt : H → ℝ} {c : ℝ} (hc : 0 < c) (cPNS cEPS : ℝ)
    (hdt : ∀ h, 0 ≤ dt h) (hfl : 0 ≤ fl) (hpBar : ∀ pv, 0 ≤ pBar pv)
    (hcf : ∀ h i pv, 0 ≤ cf h i pv) (hscal : scal₁ < scal₂)
    (hd₁ : IsCoupledLinDistFlowFeedInDispatch fromNode toNode i₀ v₀ r x sMax vMin vMax
      busOf fl pBar cf pNonPV d qInj scal₁ bigM₁ p₁ sp₁ α₁ 0 0 P₁ Q₁ v₁ pImp₁ pExp₁)
    (hd₂ : IsCoupledLinDistFlowFeedInDispatch fromNode toNode i₀ v₀ r x sMax vMin vMax
      busOf fl pBar cf pNonPV d qInj scal₂ bigM₂ p₂ sp₂ α₂ 0 0 P₂ Q₂ v₂ pImp₂ pExp₂)
    (hex : ∃ (h₀ : H) (i₁ : V), 0 < dt h₀ ∧
      0 < nodalAvailGen (giOfBus busOf) pBar cf scal₂ h₀ i₁ ∧
      nodalAvailGen (giOfBus busOf) pBar cf scal₁ h₀ i₁ <
        nodalFeedInCap (giOfBus busOf) fl pBar scal₂ i₁ + d h₀ i₁) :
    systemCostObjective dt c c cPNS cEPS pImp₂ 0 pExp₂ 0 (0 : H → V → ℝ) 0 0 0 <
      systemCostObjective dt c c cPNS cEPS pImp₁ 0 pExp₁ 0 (0 : H → V → ℝ) 0 0 0 := by
  rcases hex with ⟨h₀, i₁, hdt₀, havail₂_pos, hstrict⟩
  rw [systemCostObjective_coupledLinDistFlow_slackFree_eq dt c cPNS cEPS hd₁,
    systemCostObjective_coupledLinDistFlow_slackFree_eq dt c cPNS cEPS hd₂]
  refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun h _ ↦ ?_) ⟨h₀, Finset.mem_univ h₀, ?_⟩) hc
  · exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Finset.sum_le_sum fun i _ ↦
        nodal_dynamicGen_mono_scal d hfl hpBar hcf hscal.le h i) _) (hdt h)
  · refine mul_lt_mul_of_pos_left (sub_lt_sub_left (Finset.sum_lt_sum
      (fun i _ ↦ nodal_dynamicGen_mono_scal d hfl hpBar hcf hscal.le h₀ i)
      ⟨i₁, Finset.mem_univ i₁, ?_⟩) _) hdt₀
    have hmul : ∀ s : ℝ, nodalAvailGen (giOfBus busOf) pBar cf s h₀ i₁ =
        s * nodalAvailGen (giOfBus busOf) pBar cf 1 h₀ i₁ := fun s ↦ by
      rw [nodalAvailGen_def, nodalAvailGen_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun pv _ ↦ by split_ifs <;> ring
    have havail₁_nn : 0 ≤ nodalAvailGen (giOfBus busOf) pBar cf 1 h₀ i₁ := by
      rw [nodalAvailGen_def]
      exact Finset.sum_nonneg fun pv _ ↦ by
        split_ifs
        · exact mul_nonneg (mul_nonneg (hpBar pv) (hcf h₀ i₁ pv)) zero_le_one
        · exact le_rfl
    have havail₁_pos : 0 < nodalAvailGen (giOfBus busOf) pBar cf 1 h₀ i₁ := by
      rcases eq_or_lt_of_le havail₁_nn with h0 | hpos
      · exfalso; rw [hmul scal₂, ← h0, mul_zero] at havail₂_pos
        exact lt_irrefl 0 havail₂_pos
      · exact hpos
    have havail_lt : nodalAvailGen (giOfBus busOf) pBar cf scal₁ h₀ i₁ <
        nodalAvailGen (giOfBus busOf) pBar cf scal₂ h₀ i₁ := by
      rw [hmul scal₁, hmul scal₂]
      exact mul_lt_mul_of_pos_right hscal havail₁_pos
    rw [nodalFeedInCap_eq_fl_mul] at hstrict
    rw [dynamicGeneration_apply, dynamicGeneration_apply]
    exact lt_of_le_of_lt (min_le_left _ _) (lt_min havail_lt hstrict)

end ObjectiveCoupled

end CoupledTheorems

/-! ### 3. Joint AC-Exact SOCP + Big-$M$ MIP Three-Bus, Two-Hour Master Witness -/

/-- Bus connection map placing PV unit `0` at bus `1` and PV unit `1` at bus `2` of the three-bus
radial feeder `0 → 1 → 2`. -/
def threeBusPVMap : Fin 2 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2

/-- Joint non-degenerate three-bus (`Fin 3`, radial edges `Fin 2`), two-hour (`Fin 2`), two-unit
(`Fin 2`) master witness with positive line resistances `r = 1 / 10 > 0`, thermal limits
`sMax = 1 > 0`, medium-voltage bounds `[(95 / 100)^2, (103 / 100)^2]`, `fl = 7 / 10`, `bigM = 10`,
and Table 1 cost parameters (`200, 200, 100000, 200000`), simultaneously establishing:
1. Slack-free `IsCoupledSOCPFeedInDispatch` for both the expanded (`scal = 1`) and baseline
   (`scal = 0`) dispatches on the exact same network and load.
2. Exact nonlinear AC branch power-current relation `IsBranchACExact` with strictly positive
   branch currents `l h e > 0` in every hour and on every branch.
3. Uncurtailed off-peak operation in hour `0` (`α 0 1 = 0`, `nodalPVCurt = 0`) and active dynamic
   curtailment in solar-noon peak hour `1` (`α 1 1 = 1`, `0 < nodalPVCurt`).
4. Strictly lower Table 1 `systemCostObjective` at `scal = 1` (`-60`) than at `scal = 0` (`20`). -/
theorem coupled_socp_mip_threeBus_twoHour_witness :
    let r : Fin 2 → ℝ := fun _ ↦ 1 / 10
    let x : Fin 2 → ℝ := fun _ ↦ 0
    let sMax : Fin 2 → ℝ := fun _ ↦ 1
    let vMin : Fin 3 → ℝ := fun _ ↦ (95 / 100) ^ 2
    let vMax : Fin 3 → ℝ := fun _ ↦ (103 / 100) ^ 2
    let pBar : Fin 2 → ℝ := fun pv ↦ match pv with | ⟨0, _⟩ => 51 / 250 | ⟨1, _⟩ => 1 / 5
    let cf : Fin 2 → Fin 3 → Fin 2 → ℝ := fun h _ pv ↦
      match h, pv with
      | ⟨0, _⟩, ⟨0, _⟩ => 199 / 1632
      | ⟨0, _⟩, ⟨1, _⟩ => 2029 / 3200
      | ⟨1, _⟩, ⟨0, _⟩ => 9 / 10
      | ⟨1, _⟩, ⟨1, _⟩ => 34549 / 80000
    let d : Fin 2 → Fin 3 → ℝ := fun _ i ↦
      match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 199 / 8000 | ⟨2, _⟩ => 397 / 16000
    let p : Fin 2 → Fin 2 → ℝ := fun h pv ↦
      match h, pv with
      | ⟨0, _⟩, ⟨0, _⟩ => 199 / 8000
      | ⟨0, _⟩, ⟨1, _⟩ => 2029 / 16000
      | ⟨1, _⟩, ⟨0, _⟩ => 6707 / 40000
      | ⟨1, _⟩, ⟨1, _⟩ => 34549 / 400000
    let sp : Fin 2 → Fin 2 → ℝ := fun h pv ↦
      match h, pv with
      | ⟨0, _⟩, _ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => 637 / 40000 | ⟨1, _⟩, ⟨1, _⟩ => 0
    let α : Fin 2 → Fin 3 → ℝ := fun h i ↦
      match h, i with
      | ⟨0, _⟩, _ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨2, _⟩ => 0
    let P : Fin 2 → Fin 2 → ℝ := fun h e ↦
      match h, e with
      | ⟨0, _⟩, ⟨0, _⟩ => -(1 / 10) | ⟨0, _⟩, ⟨1, _⟩ => -(101 / 1000)
      | ⟨1, _⟩, ⟨0, _⟩ => -(1 / 5) | ⟨1, _⟩, ⟨1, _⟩ => -(153 / 2500)
    let v : Fin 2 → Fin 3 → ℝ := fun h i ↦
      match h, i with
      | _, ⟨0, _⟩ => 1
      | ⟨0, _⟩, ⟨1, _⟩ => (101 / 100) ^ 2 | ⟨0, _⟩, ⟨2, _⟩ => (102 / 100) ^ 2
      | ⟨1, _⟩, ⟨1, _⟩ => (51 / 50) ^ 2 | ⟨1, _⟩, ⟨2, _⟩ => (513 / 500) ^ 2
    let l : Fin 2 → Fin 2 → ℝ := fun h e ↦
      match h, e with
      | ⟨0, _⟩, _ => 1 / 100
      | ⟨1, _⟩, ⟨0, _⟩ => 1 / 25 | ⟨1, _⟩, ⟨1, _⟩ => 9 / 2500
    let pExp : Fin 2 → ℝ := fun h ↦ match h with | ⟨0, _⟩ => 1 / 10 | ⟨1, _⟩ => 1 / 5
    let P₀ : Fin 2 → Fin 2 → ℝ := fun _ e ↦
      match e with | ⟨0, _⟩ => 1 / 20 | ⟨1, _⟩ => 199 / 8000
    let v₀Vec : Fin 2 → Fin 3 → ℝ := fun _ i ↦
      match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => (199 / 200) ^ 2 | ⟨2, _⟩ => (397 / 400) ^ 2
    let l₀Vec : Fin 2 → Fin 2 → ℝ := fun _ e ↦
      match e with | ⟨0, _⟩ => 1 / 400 | ⟨1, _⟩ => 1 / 1600
    let pImp₀ : Fin 2 → ℝ := fun _ ↦ 1 / 20
    IsCoupledSOCPFeedInDispatch (radialFrom 2) (radialTo 2) 0 1 r x sMax vMin vMax
        threeBusPVMap (7 / 10) pBar cf 0 d 0 1 10 p sp α 0 0 P 0 v l 0 pExp ∧
      IsCoupledSOCPFeedInDispatch (radialFrom 2) (radialTo 2) 0 1 r x sMax vMin vMax
        threeBusPVMap (7 / 10) pBar cf 0 d 0 0 10 0 0 0 0 0 P₀ 0 v₀Vec l₀Vec pImp₀ 0 ∧
      (∀ h : Fin 2, IsBranchACExact (radialFrom 2) (P h) 0 (v h) (l h) ∧
        ∀ e : Fin 2, 0 < l h e) ∧
      α 0 1 = 0 ∧ nodalPVCurt (giOfBus threeBusPVMap) sp 0 1 = 0 ∧
      α 1 1 = 1 ∧ 0 < nodalPVCurt (giOfBus threeBusPVMap) sp 1 1 ∧
      systemCostObjective (fun _ ↦ 1) costImportTable1 costExportTable1
          costPNSTable1 costEPSTable1 0 0 pExp 0 (0 : Fin 2 → Fin 3 → ℝ) 0 0 0 <
        systemCostObjective (fun _ ↦ 1) costImportTable1 costExportTable1
          costPNSTable1 costEPSTable1 pImp₀ 0 0 0 (0 : Fin 2 → Fin 3 → ℝ) 0 0 0 := by
  intro r x sMax vMin vMax pBar cf d p sp α P v l pExp P₀ v₀Vec l₀Vec pImp₀
  have hac : ∀ h : Fin 2, IsBranchACExact (radialFrom 2) (P h) 0 (v h) (l h) := fun h ↦ by
    rw [isBranchACExact_iff]
    refine ⟨fun i ↦ by fin_cases h <;> fin_cases i <;> norm_num [v],
      fun e ↦ by fin_cases h <;> fin_cases e <;> norm_num [radialFrom_apply, P, v, l]⟩
  have hac₀ : ∀ h : Fin 2, IsBranchACExact (radialFrom 2) (P₀ h) 0 (v₀Vec h) (l₀Vec h) :=
    fun h ↦ by
      rw [isBranchACExact_iff]
      refine ⟨fun i ↦ by fin_cases i <;> norm_num [v₀Vec],
        fun e ↦ by fin_cases e <;> norm_num [radialFrom_apply, P₀, v₀Vec, l₀Vec]⟩
  refine ⟨?_, ?_, fun h ↦ ⟨hac h, fun e ↦ by fin_cases h <;> fin_cases e <;> norm_num [l]⟩,
    rfl, ?_, rfl, ?_, ?_⟩
  · rw [isCoupledSOCPFeedInDispatch_iff, isDynamicFeedInMIPRepaired_iff]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro h i; fin_cases h <;> fin_cases i <;> simp [Optimization.isBinary_iff, α]
    · rw [isMaxProdBound_iff]; intro h pv
      fin_cases h <;> fin_cases pv <;> norm_num [unitAvailGen_giOfBus, threeBusPVMap, pBar, cf, p]
    · rw [isGenCurtBalance_iff]; intro h pv
      fin_cases h <;> fin_cases pv <;>
        norm_num [unitAvailGen_giOfBus, threeBusPVMap, pBar, cf, p, sp]
    · rw [isDetBinRepaired_iff]; intro h i
      fin_cases h <;> fin_cases i <;>
        norm_num [nodalAvailGen_def, nodalFeedInCap_eq_fl_mul, nodalInstalledCap_def,
          giOfBus_apply, threeBusPVMap, Fin.sum_univ_two, pBar, cf, d, α]
    · rw [isRegulationUpper_iff]; intro h i
      fin_cases h <;> fin_cases i <;>
        norm_num [nodalPVGen_def, nodalFeedInCap_eq_fl_mul, nodalInstalledCap_def,
          giOfBus_apply, threeBusPVMap, Fin.sum_univ_two, pBar, d, p, α]
    · rw [isRegulationLower_iff]; intro h i
      fin_cases h <;> fin_cases i <;>
        norm_num [nodalPVGen_def, nodalFeedInCap_eq_fl_mul, nodalInstalledCap_def,
          giOfBus_apply, threeBusPVMap, Fin.sum_univ_two, pBar, d, p, α]
    · rw [isRegulationCurtBound_iff]; intro h i
      fin_cases h <;> fin_cases i <;>
        norm_num [nodalPVCurt_def, giOfBus_apply, threeBusPVMap, Fin.sum_univ_two, sp, α]
    · intro h; rw [isSOCPDistFlowFeasible_iff]
      refine ⟨by fin_cases h <;> rfl, ?_, ?_, ?_, (hac h).isBranchSOCPRelaxed, ?_, ?_⟩
      · intro i hi; fin_cases h <;> fin_cases i <;>
          try exact absurd rfl hi
        all_goals
          norm_num [nodalNetBranchFlow_apply, radialFrom_apply, radialTo_apply,
            coupledActiveInj_apply, nodalPVGen_def, giOfBus_apply, threeBusPVMap,
            Fin.sum_univ_two, r, P, l, d, p]
      · intro i _; fin_cases h <;> fin_cases i <;>
          norm_num [nodalNetBranchFlow_apply, Fin.sum_univ_two, x]
      · rw [isDistFlowOhm_iff]; intro e
        fin_cases h <;> fin_cases e <;>
          norm_num [radialFrom_apply, radialTo_apply, r, x, P, v, l]
      · rw [isVoltageBounded_iff]; intro i
        fin_cases h <;> fin_cases i <;> norm_num [vMin, vMax, v]
      · rw [isBranchThermalBounded_iff]; intro e
        fin_cases h <;> fin_cases e <;> norm_num [sMax, P]
    · intro h; fin_cases h <;>
        norm_num [nodalNetBranchFlow_apply, radialFrom_apply, radialTo_apply,
          coupledActiveInj_apply, nodalPVGen_def, giOfBus_apply, threeBusPVMap,
          Fin.sum_univ_two, r, P, l, d, p, pExp]
  · rw [isCoupledSOCPFeedInDispatch_iff, isDynamicFeedInMIPRepaired_iff]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro _ _; simp [Optimization.isBinary_iff]
    · rw [isMaxProdBound_iff]; intro _ _; simp [unitAvailGen_giOfBus]
    · rw [isGenCurtBalance_iff]; intro _ _; simp [unitAvailGen_giOfBus]
    · rw [isDetBinRepaired_iff]; intro h i
      fin_cases h <;> fin_cases i <;> simp [nodalAvailGen_zero_scal, nodalInstalledCap_zero_scal, d]
      all_goals norm_num
    · rw [isRegulationUpper_iff]; intro h i
      fin_cases h <;> fin_cases i <;> simp [nodalPVGen_zero, nodalInstalledCap_zero_scal, d]
      all_goals norm_num
    · rw [isRegulationLower_iff]; intro h i
      fin_cases h <;> fin_cases i <;> simp [nodalPVGen_zero, nodalInstalledCap_zero_scal, d]
      all_goals norm_num
    · rw [isRegulationCurtBound_iff]; intro _ _; simp [nodalPVCurt_zero]
    · intro h; rw [isSOCPDistFlowFeasible_iff]
      refine ⟨rfl, ?_, ?_, ?_, (hac₀ h).isBranchSOCPRelaxed, ?_, ?_⟩
      · intro i hi; fin_cases i
        · exact absurd rfl hi
        all_goals
          norm_num [nodalNetBranchFlow_apply, radialFrom_apply, radialTo_apply,
            coupledActiveInj_apply, nodalPVGen_zero, Fin.sum_univ_two, r, P₀, l₀Vec, d]
      · intro i _; fin_cases i <;> norm_num [nodalNetBranchFlow_apply, Fin.sum_univ_two, x]
      · rw [isDistFlowOhm_iff]; intro e
        fin_cases e <;> norm_num [radialFrom_apply, radialTo_apply, r, x, P₀, v₀Vec, l₀Vec]
      · rw [isVoltageBounded_iff]; intro i; fin_cases i <;> norm_num [vMin, vMax, v₀Vec]
      · rw [isBranchThermalBounded_iff]; intro e; fin_cases e <;> norm_num [sMax, P₀]
    · intro h; fin_cases h <;>
        norm_num [nodalNetBranchFlow_apply, radialFrom_apply, radialTo_apply,
          coupledActiveInj_apply, nodalPVGen_zero, Fin.sum_univ_two, r, P₀, l₀Vec, d, pImp₀]
  · norm_num [nodalPVCurt_def, giOfBus_apply, threeBusPVMap, Fin.sum_univ_two, sp]
  · norm_num [nodalPVCurt_def, giOfBus_apply, threeBusPVMap, Fin.sum_univ_two, sp]
  · norm_num [systemCostObjective_apply, costImportTable1_eq, costExportTable1_eq,
      costPNSTable1_eq, costEPSTable1_eq, Fin.sum_univ_two, Fin.sum_univ_three, pExp, pImp₀]

end Papers.arxiv_2503_20619
