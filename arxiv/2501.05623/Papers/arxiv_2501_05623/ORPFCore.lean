module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo E. Constante-Flores, Can Li, "A
   Quadratically-Constrained Convex Approximation for the AC Optimal Power Flow",
   arXiv:2501.05623, https://arxiv.org/abs/2501.05623. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05623.QCACApproximation
public import Papers.arxiv_2501_05623.DispatchMetrics

import Mathlib.Topology.Order.Compact

/-!
# ORPF Network Parameters, Lifted State Space, Compactness, and Relaxation Bounds

This module formalizes the cross-section QCAC–AC–SOC sandwich synthesis and the core network
parameters, lifted state space, constraint system, compactness, global attainment, continuous
relaxation lower bound, and baseline AC-OPF cost-savings embedding for Section IV.A (Optimal
Reactive Power Flow with Discrete Controllers) of Constante-Flores and Li (2026) under standard
Lean axioms:

1. **Unified QCAC–AC–SOC sandwich**: connects the zero-slack QCAC inner approximation
   `zeroSlackQCACFeasibleSet` and Jabr's second-order conic outer relaxation `socFeasibleSet` via
   `zeroSlackQCACFeasibleSet_subset_socFeasibleSet`, proves the two-sided optimal objective
   sandwich `acObjective_soc_le_ac_le_zeroSlackQCAC`, establishes global sandwich attainment
   `exists_isSOCOptimal_isACOptimal_isZeroSlackQCACOptimal_sandwich`, and certifies concrete
   SOC tightness and simultaneous sandwich optimality on `incompGrid` via
   `incompACOpt_isSOCOptimal` and `incompACOpt_soc_ac_zeroSlackQCAC_sandwich`.
2. **ORPF network parameters, lifted state space, and mixed-integer nonconvex formulation**:
   `ORPFGrid`, `ORPFState` equipped with its real topological vector space structure
   (`ORPFState.coordEquiv`, `ORPFState.linearEquiv`, `ORPFState.homeomorph`), production cost
   `orpfObjective`, nodal reactive balance `IsORPFReactiveBalance`, bilinear shunt injection
   `IsShuntReactiveInjection`, affine step susceptance `shuntStepSusceptance` /
   `IsShuntStepSusceptance`, discrete vs. continuous step bounds `IsDiscreteShuntStep` /
   `IsContinuousShuntStep`, `orpfFeasibleSet`, and `orpfContRelaxFeasibleSet`.
3. **Compactness, global attainment, continuous-relaxation lower bound, and baseline AC-OPF
   embedding**: unconditional closedness and compactness of both `orpfContRelaxFeasibleSet` and
   `orpfFeasibleSet`, global existence of optimal solutions under continuous generator costs,
   lower-bound validity `orpfObjective_contRelax_le_exact` of the continuous relaxation, and
   nonnegative cost savings relative to baseline AC-OPF when baseline susceptance corresponds to a
   realizable discrete step.

## Main declarations

- `Papers.«arxiv-2501.05623».zeroSlackQCACFeasibleSet_subset_socFeasibleSet`,
  `Papers.«arxiv-2501.05623».acObjective_soc_le_ac_le_zeroSlackQCAC`,
  `Papers.«arxiv-2501.05623».acObjective_soc_le_zeroSlackQCAC`,
  `Papers.«arxiv-2501.05623».exists_isSOCOptimal_isACOptimal_isZeroSlackQCACOptimal_sandwich`,
  `Papers.«arxiv-2501.05623».incompACOpt_isSOCOptimal`,
  `Papers.«arxiv-2501.05623».incompACOpt_soc_ac_zeroSlackQCAC_sandwich`.
- `Papers.«arxiv-2501.05623».ORPFGrid`, `Papers.«arxiv-2501.05623».ORPFState`,
  `Papers.«arxiv-2501.05623».ORPFStateCoord`, `Papers.«arxiv-2501.05623».ORPFState.coordEquiv`,
  `Papers.«arxiv-2501.05623».ORPFState.linearEquiv`,
  `Papers.«arxiv-2501.05623».ORPFState.homeomorph`.
- `Papers.«arxiv-2501.05623».orpfObjective`, `Papers.«arxiv-2501.05623».IsORPFReactiveBalance`,
  `Papers.«arxiv-2501.05623».IsShuntReactiveInjection`,
  `Papers.«arxiv-2501.05623».shuntStepSusceptance`,
  `Papers.«arxiv-2501.05623».IsShuntStepSusceptance`,
  `Papers.«arxiv-2501.05623».IsDiscreteShuntStep`,
  `Papers.«arxiv-2501.05623».IsContinuousShuntStep`, `Papers.«arxiv-2501.05623».IsORPFFeasible`,
  `Papers.«arxiv-2501.05623».orpfFeasibleSet`, `Papers.«arxiv-2501.05623».IsORPFOptimal`,
  `Papers.«arxiv-2501.05623».IsORPFContRelaxFeasible`,
  `Papers.«arxiv-2501.05623».orpfContRelaxFeasibleSet`,
  `Papers.«arxiv-2501.05623».IsORPFContRelaxOptimal`.
- `Papers.«arxiv-2501.05623».isClosed_orpfContRelaxFeasibleSet`,
  `Papers.«arxiv-2501.05623».isCompact_orpfContRelaxFeasibleSet`,
  `Papers.«arxiv-2501.05623».isClosed_orpfFeasibleSet`,
  `Papers.«arxiv-2501.05623».isCompact_orpfFeasibleSet`,
  `Papers.«arxiv-2501.05623».exists_isORPFOptimal_of_nonempty`,
  `Papers.«arxiv-2501.05623».exists_isORPFContRelaxOptimal_of_nonempty`,
  `Papers.«arxiv-2501.05623».orpfFeasibleSet_subset_orpfContRelaxFeasibleSet`,
  `Papers.«arxiv-2501.05623».orpfObjective_contRelax_le_exact`,
  `Papers.«arxiv-2501.05623».orpfRelaxationGapPct`,
  `Papers.«arxiv-2501.05623».orpfRelaxationGapPct_eq_optimalityGapPct`,
  `Papers.«arxiv-2501.05623».isQCACVoltageApprox_minimalQCACSlack_of_orpfContRelax`,
  `Papers.«arxiv-2501.05623».embedBaselineACState`,
  `Papers.«arxiv-2501.05623».exists_mem_orpfFeasibleSet_of_mem_acFeasibleSet`,
  `Papers.«arxiv-2501.05623».orpfObjective_le_acObjective_of_baseline_step`.

## Source correspondence

Formalizes the cross-section QCAC–AC–SOC comparison (Sections II.B and III.A) and the core ORPF
formulation and continuous-relaxation theory of Section IV.A (lines 516–578) of
`main.tex`:
- Cross-section QCAC–AC–SOC sandwich (Section II.B, line 251; Section III.A, line 338):
  `zeroSlackQCACFeasibleSet_subset_socFeasibleSet`, `acObjective_soc_le_ac_le_zeroSlackQCAC`,
  `exists_isSOCOptimal_isACOptimal_isZeroSlackQCACOptimal_sandwich`,
  `incompACOpt_isSOCOptimal`, `incompACOpt_soc_ac_zeroSlackQCAC_sandwich`.
- ORPF problem `\label{eq:orpd}`, objective `\label{eq:orpd_a}`, reactive balance
  `\label{eq:orpd_b}`, shunt injection `\label{eq:orpd_c}`, step susceptance `\label{eq:orpd_d}`,
  discrete steps `\label{eq:orpd_e}`, and decision vector `\Xi^{\rm ORPF}` (lines 520–540):
  `ORPFGrid`, `ORPFState`, `orpfObjective`, `IsORPFReactiveBalance`, `IsShuntReactiveInjection`,
  `shuntStepSusceptance`, `IsShuntStepSusceptance`, `IsDiscreteShuntStep`, `IsORPFFeasible`,
  `orpfFeasibleSet`, `IsORPFOptimal`.
- Continuous relaxation lower bound and baseline AC-OPF cost comparison (lines 545, 556, Table II
  `\label{tab:orpd_results}` footnote `†`): `IsContinuousShuntStep`, `IsORPFContRelaxFeasible`,
  `orpfContRelaxFeasibleSet`, `IsORPFContRelaxOptimal`,
  `orpfFeasibleSet_subset_orpfContRelaxFeasibleSet`, `orpfObjective_contRelax_le_exact`,
  `orpfObjective_le_acObjective_of_baseline_step`.
-/

@[expose] public section

namespace Papers.arxiv_2501_05623

/-! ### 1. Unified QCAC–AC–SOC Sandwich -/

section QCACACSOCSandwich

variable {N G E : Type*}

/-- Every zero-slack QCAC-feasible operating point satisfies Jabr's second-order conic
relaxation. -/
theorem IsZeroSlackQCACFeasible.isSOCFeasible [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {vBaseRe vBaseIm : N → ℝ} {x : ACState N G E}
    (hx : IsZeroSlackQCACFeasible grid vBaseRe vBaseIm x) :
    IsSOCFeasible grid x :=
  hx.isACFeasible.isSOCFeasible

/-- Inclusion chain `zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm ⊆ socFeasibleSet grid` mediated
by `acFeasibleSet grid`. -/
theorem zeroSlackQCACFeasibleSet_subset_socFeasibleSet [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm ⊆ socFeasibleSet grid :=
  (zeroSlackQCACFeasibleSet_subset_acFeasibleSet grid vBaseRe vBaseIm).trans
    (acFeasibleSet_subset_socFeasibleSet grid)

/-- **Two-Sided Optimal Objective Sandwich Theorem**: any optimal Jabr SOC solution lower-bounds the
globally optimal AC-OPF cost, which in turn is upper-bounded by every zero-slack QCAC-feasible
operating point. -/
theorem acObjective_soc_le_ac_le_zeroSlackQCAC [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {vBaseRe vBaseIm : N → ℝ} {xSOC xAC xQC0 : ACState N G E}
    (hSOC : IsSOCOptimal grid xSOC) (hAC : IsACOptimal grid xAC)
    (hQC0 : xQC0 ∈ zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm) :
    acObjective grid xSOC ≤ acObjective grid xAC ∧
      acObjective grid xAC ≤ acObjective grid xQC0 :=
  ⟨acObjective_isSOCOptimal_le_isACOptimal hSOC hAC,
   acObjective_le_of_isZeroSlackQCACFeasible hAC hQC0⟩

/-- Direct objective comparison between an optimal Jabr SOC solution and any zero-slack
QCAC-feasible operating point. -/
theorem acObjective_soc_le_zeroSlackQCAC [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {vBaseRe vBaseIm : N → ℝ} {xSOC xQC0 : ACState N G E}
    (hSOC : IsSOCOptimal grid xSOC)
    (hQC0 : xQC0 ∈ zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm) :
    acObjective grid xSOC ≤ acObjective grid xQC0 :=
  hSOC.2 xQC0 (zeroSlackQCACFeasibleSet_subset_socFeasibleSet grid vBaseRe vBaseIm hQC0)

/-- **Global Attainment for the Two-Sided QCAC–AC–SOC Sandwich**: whenever
`zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm` is nonempty and generator costs are continuous on
`[pMin k, pMax k]`, global minimizers `xSOC`, `xAC`, and `xQC0` exist for Jabr's SOC relaxation,
the exact AC-OPF problem, and the zero-slack QCAC inner approximation, and satisfy
`acObjective grid xSOC ≤ acObjective grid xAC ≤ acObjective grid xQC0`. -/
theorem exists_isSOCOptimal_isACOptimal_isZeroSlackQCACOptimal_sandwich [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {vBaseRe vBaseIm : N → ℝ}
    (hne : (zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm).Nonempty)
    (hcost : ∀ k : G, ContinuousOn (grid.genCost k) (Set.Icc (grid.pMin k) (grid.pMax k))) :
    ∃ xSOC xAC xQC0 : ACState N G E,
      IsSOCOptimal grid xSOC ∧ IsACOptimal grid xAC ∧
        IsZeroSlackQCACOptimal grid vBaseRe vBaseIm xQC0 ∧
        acObjective grid xSOC ≤ acObjective grid xAC ∧
        acObjective grid xAC ≤ acObjective grid xQC0 := by
  obtain ⟨x0, hx0⟩ := hne
  have hne_soc : (socFeasibleSet grid).Nonempty :=
    ⟨x0, zeroSlackQCACFeasibleSet_subset_socFeasibleSet grid vBaseRe vBaseIm hx0⟩
  have hne_ac : (acFeasibleSet grid).Nonempty :=
    ⟨x0, zeroSlackQCACFeasibleSet_subset_acFeasibleSet grid vBaseRe vBaseIm hx0⟩
  obtain ⟨xSOC, hSOC⟩ := exists_isSOCOptimal_of_nonempty hne_soc hcost
  obtain ⟨xAC, hAC⟩ := exists_isACOptimal_of_nonempty hne_ac hcost
  obtain ⟨xQC0, hQC0⟩ := exists_isZeroSlackQCACOptimal_of_nonempty ⟨x0, hx0⟩ hcost
  exact ⟨xSOC, xAC, xQC0, hSOC, hAC, hQC0,
    acObjective_soc_le_ac_le_zeroSlackQCAC hSOC hAC hQC0.1⟩

/-- `incompACOpt` is globally optimal for Jabr's SOC relaxation on `incompGrid`, witnessing exact
SOC tightness with optimal cost `1 / 5`. -/
theorem incompACOpt_isSOCOptimal : IsSOCOptimal incompGrid incompACOpt := by
  refine ⟨acFeasibleSet_subset_socFeasibleSet incompGrid incompACOpt_mem_acFeasibleSet,
    fun x hx ↦ ?_⟩
  obtain ⟨⟨hbal, _, hflow, _, hvmag, _, _⟩, hsoc⟩ := hx
  have hgenBus : ∀ u : Unit, incompGrid.genBus u = 0 := fun _ ↦ rfl
  have hbusFrom : ∀ u : Unit, incompGrid.busFrom u = 0 := fun _ ↦ rfl
  have hbusTo : ∀ u : Unit, incompGrid.busTo u = 1 := fun _ ↦ rfl
  have hgSh : ∀ i : Fin 2, incompGrid.gSh i = 0 := fun _ ↦ rfl
  have hpDem : ∀ i : Fin 2, incompGrid.pDemand i = if i = 0 then 0 else 4 / 25 := fun _ ↦ rfl
  have hvMin : ∀ i : Fin 2, incompGrid.vMin i = 4 / 5 := fun _ ↦ rfl
  have hvMax : ∀ i : Fin 2, incompGrid.vMax i = 1 := fun _ ↦ rfl
  have hgSer : ∀ u : Unit, incompGrid.gSeries u = 1 := fun _ ↦ rfl
  have hbSer : ∀ u : Unit, incompGrid.bSeries u = 0 := fun _ ↦ rfl
  have htap : ∀ u : Unit, incompGrid.tap u = 1 := fun _ ↦ rfl
  have hgenCost : ∀ u : Unit, ∀ p : ℝ, incompGrid.genCost u p = p := fun _ _ ↦ rfl
  have hoptPGen : ∀ u : Unit, incompACOpt.pGen u = 1 / 5 := fun _ ↦ rfl
  have h0 := hbal 0
  have h1 := hbal 1
  rw [nodalGenActive_eq_sum_filter, nodalBranchActiveOut_eq_sum_filter] at h0 h1
  simp only [hgenBus, hbusFrom, hbusTo, hgSh, hpDem, Fin.isValue, ↓reduceIte, zero_mul, sub_zero,
    Fin.reduceEq, Finset.sum_filter, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton] at h0 h1
  have hpFr : x.pFr () = x.cDiag 0 - x.cBranch () := by
    have hfl := hflow.1 ()
    rw [branchActiveFromVal_apply, hbusFrom, hgSer, hbSer, htap] at hfl
    norm_num at hfl
    linarith
  have hpTo : x.pTo () = x.cDiag 1 - x.cBranch () := by
    have hfl := hflow.2.1 ()
    rw [branchActiveToVal_apply, hbusTo, hgSer, hbSer, htap] at hfl
    norm_num at hfl
    linarith
  have hp0 : x.pGen () = x.cDiag 0 - x.cBranch () := by linarith
  have hp1 : -(4 / 25 : ℝ) = x.cDiag 1 - x.cBranch () := by linarith
  have hc0 : 16 / 25 ≤ x.cDiag 0 ∧ x.cDiag 0 ≤ 1 := by
    have hm := hvmag 0
    rw [hvMin, hvMax] at hm
    norm_num at hm
    exact hm
  have hc1 : 16 / 25 ≤ x.cDiag 1 ∧ x.cDiag 1 ≤ 1 := by
    have hm := hvmag 1
    rw [hvMin, hvMax] at hm
    norm_num at hm
    exact hm
  have hc_prod : x.cBranch () ^ 2 ≤ x.cDiag 0 * x.cDiag 1 := by
    have hcs := hsoc.2 ()
    rw [hbusFrom, hbusTo] at hcs
    nlinarith [sq_nonneg (x.sBranch ())]
  have hc_le : x.cBranch () ^ 2 ≤ x.cDiag 1 := by nlinarith [hc0.2, hc1.1]
  have hc1_eq : x.cDiag 1 = 16 / 25 := by
    have hquad : (x.cDiag 1 - 16 / 25) * (x.cDiag 1 - 1 / 25) ≤ 0 := by nlinarith
    nlinarith [hc1.1]
  have hcB_eq : x.cBranch () = 4 / 5 := by linarith
  have hc0_eq : x.cDiag 0 = 1 := by
    have hmul : (4 / 5 : ℝ) ^ 2 ≤ x.cDiag 0 * (16 / 25) := by
      rw [← hcB_eq, ← hc1_eq]; exact hc_prod
    nlinarith [hc0.2]
  have hp_eq : x.pGen () = 1 / 5 := by linarith
  simp only [acObjective_apply, Finset.univ_unique, Finset.sum_singleton, hgenCost, hoptPGen]
  exact hp_eq.ge

/-- Concrete simultaneous optimality witness on `incompGrid`: `incompACOpt` attains the global
minimum across Jabr's SOC relaxation, exact AC-OPF, and zero-slack QCAC around its own voltages. -/
theorem incompACOpt_soc_ac_zeroSlackQCAC_sandwich :
    IsSOCOptimal incompGrid incompACOpt ∧
      IsACOptimal incompGrid incompACOpt ∧
      IsZeroSlackQCACOptimal incompGrid incompACOpt.vRe incompACOpt.vIm incompACOpt :=
  ⟨incompACOpt_isSOCOptimal, incompACOpt_isACOptimal, incompACOpt_isZeroSlackQCACOptimal⟩

end QCACACSOCSandwich

/-! ### 2. ORPF Network Parameters, State Space, and Constraint Predicates -/

/-- Electric power network equipped with discrete switchable nodal shunt compensation parameters
over bus index type `N`, generator index type `G`, and directed branch index type `E`. -/
@[ext] structure ORPFGrid (N G E : Type*) where
  /-- Underlying electric power transmission network parameters. -/
  baseGrid : PowerGrid N G E
  /-- Minimum nodal shunt susceptance bound at bus `i`. -/
  bShMin : N → ℝ
  /-- Maximum nodal shunt susceptance bound at bus `i`. -/
  bShMax : N → ℝ
  /-- Maximum integer step count of switchable shunt compensation at bus `i`. -/
  nShMax : N → ℕ

/-- Decision variable vector for the optimal reactive power flow problem in lifted rectangular
coordinates with nodal shunt reactive power, susceptance, and step variables. -/
@[ext] structure ORPFState (N G E : Type*) where
  /-- Underlying lifted rectangular AC optimal power flow state vector. -/
  ac : ACState N G E
  /-- Nodal reactive power injected by switchable shunt compensation at bus `i`. -/
  qSh : N → ℝ
  /-- Variable nodal shunt susceptance at bus `i`. -/
  bShVar : N → ℝ
  /-- Nodal shunt step variable at bus `i` (real-valued to host both discrete and relaxed steps). -/
  nSh : N → ℝ

/-- Ambient product of `ACState N G E` with three nodal real function spaces canonically isomorphic
to `ORPFState N G E`. -/
abbrev ORPFStateCoord (N G E : Type*) : Type _ :=
  ACState N G E × (N → ℝ) × (N → ℝ) × (N → ℝ)

namespace ORPFState

section AlgebraAndTopology

variable {N G E : Type*}

/-- Canonical bijection between `ORPFState N G E` and `ORPFStateCoord N G E`. -/
def coordEquiv (N G E : Type*) : ORPFState N G E ≃ ORPFStateCoord N G E where
  toFun y := (y.ac, y.qSh, y.bShVar, y.nSh)
  invFun c := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma coordEquiv_apply (y : ORPFState N G E) :
    coordEquiv N G E y = (y.ac, y.qSh, y.bShVar, y.nSh) := rfl
@[simp, grind =] lemma coordEquiv_symm_apply (c : ORPFStateCoord N G E) :
    (coordEquiv N G E).symm c = ⟨c.1, c.2.1, c.2.2.1, c.2.2.2⟩ := rfl

/-- Zero state vector in `ORPFState N G E`. -/
instance : Zero (ORPFState N G E) where zero := ⟨0, 0, 0, 0⟩
/-- Default inhabited state vector in `ORPFState N G E`. -/
instance : Inhabited (ORPFState N G E) := ⟨0⟩
/-- Coordinatewise addition on `ORPFState N G E`. -/
instance : Add (ORPFState N G E) where
  add x y := ⟨x.ac + y.ac, x.qSh + y.qSh, x.bShVar + y.bShVar, x.nSh + y.nSh⟩
/-- Coordinatewise negation on `ORPFState N G E`. -/
instance : Neg (ORPFState N G E) where
  neg x := ⟨-x.ac, -x.qSh, -x.bShVar, -x.nSh⟩
/-- Coordinatewise subtraction on `ORPFState N G E`. -/
instance : Sub (ORPFState N G E) where
  sub x y := ⟨x.ac - y.ac, x.qSh - y.qSh, x.bShVar - y.bShVar, x.nSh - y.nSh⟩
/-- Coordinatewise scalar multiplication on `ORPFState N G E`. -/
instance {M : Type*} [SMul M ℝ] : SMul M (ORPFState N G E) where
  smul c x := ⟨c • x.ac, c • x.qSh, c • x.bShVar, c • x.nSh⟩

@[simp, grind =] lemma zero_ac : (0 : ORPFState N G E).ac = 0 := rfl
@[simp, grind =] lemma zero_qSh : (0 : ORPFState N G E).qSh = 0 := rfl
@[simp, grind =] lemma zero_bShVar : (0 : ORPFState N G E).bShVar = 0 := rfl
@[simp, grind =] lemma zero_nSh : (0 : ORPFState N G E).nSh = 0 := rfl
@[simp, grind =] lemma add_ac (x y : ORPFState N G E) : (x + y).ac = x.ac + y.ac := rfl
@[simp, grind =] lemma add_qSh (x y : ORPFState N G E) : (x + y).qSh = x.qSh + y.qSh := rfl
@[simp, grind =] lemma add_bShVar (x y : ORPFState N G E) :
    (x + y).bShVar = x.bShVar + y.bShVar := rfl
@[simp, grind =] lemma add_nSh (x y : ORPFState N G E) : (x + y).nSh = x.nSh + y.nSh := rfl
@[simp, grind =] lemma neg_ac (x : ORPFState N G E) : (-x).ac = -x.ac := rfl
@[simp, grind =] lemma neg_qSh (x : ORPFState N G E) : (-x).qSh = -x.qSh := rfl
@[simp, grind =] lemma neg_bShVar (x : ORPFState N G E) : (-x).bShVar = -x.bShVar := rfl
@[simp, grind =] lemma neg_nSh (x : ORPFState N G E) : (-x).nSh = -x.nSh := rfl
@[simp, grind =] lemma sub_ac (x y : ORPFState N G E) : (x - y).ac = x.ac - y.ac := rfl
@[simp, grind =] lemma sub_qSh (x y : ORPFState N G E) : (x - y).qSh = x.qSh - y.qSh := rfl
@[simp, grind =] lemma sub_bShVar (x y : ORPFState N G E) :
    (x - y).bShVar = x.bShVar - y.bShVar := rfl
@[simp, grind =] lemma sub_nSh (x y : ORPFState N G E) : (x - y).nSh = x.nSh - y.nSh := rfl
@[simp, grind =] lemma smul_ac {M : Type*} [SMul M ℝ] (c : M) (x : ORPFState N G E) :
    (c • x).ac = c • x.ac := rfl
@[simp, grind =] lemma smul_qSh {M : Type*} [SMul M ℝ] (c : M) (x : ORPFState N G E) :
    (c • x).qSh = c • x.qSh := rfl
@[simp, grind =] lemma smul_bShVar {M : Type*} [SMul M ℝ] (c : M) (x : ORPFState N G E) :
    (c • x).bShVar = c • x.bShVar := rfl
@[simp, grind =] lemma smul_nSh {M : Type*} [SMul M ℝ] (c : M) (x : ORPFState N G E) :
    (c • x).nSh = c • x.nSh := rfl

/-- Additive commutative group structure on `ORPFState N G E`. -/
instance : AddCommGroup (ORPFState N G E) :=
  (coordEquiv N G E).injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive group isomorphism between `ORPFState N G E` and `ORPFStateCoord N G E`. -/
def addEquiv (N G E : Type*) : ORPFState N G E ≃+ ORPFStateCoord N G E :=
  { coordEquiv N G E with map_add' := fun _ _ ↦ rfl }

/-- Real vector space structure on `ORPFState N G E`. -/
instance : Module ℝ (ORPFState N G E) :=
  (coordEquiv N G E).injective.module ℝ (addEquiv N G E).toAddMonoidHom (fun _ _ ↦ rfl)

/-- Canonical real linear isomorphism between `ORPFState N G E` and `ORPFStateCoord N G E`. -/
def linearEquiv (N G E : Type*) : ORPFState N G E ≃ₗ[ℝ] ORPFStateCoord N G E :=
  { coordEquiv N G E with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] lemma linearEquiv_apply (y : ORPFState N G E) :
    linearEquiv N G E y = coordEquiv N G E y := rfl
@[simp, grind =] lemma linearEquiv_symm_apply (c : ORPFStateCoord N G E) :
    (linearEquiv N G E).symm c = (coordEquiv N G E).symm c := rfl

/-- Product topology on `ORPFState N G E` induced from `ORPFStateCoord N G E` via `coordEquiv`. -/
instance : TopologicalSpace (ORPFState N G E) :=
  TopologicalSpace.induced (coordEquiv N G E) inferInstance

/-- `ORPFState.coordEquiv` is topologically inducing by definition of the induced topology. -/
theorem isInducing_coordEquiv : Topology.IsInducing (coordEquiv N G E) := ⟨rfl⟩

/-- Canonical homeomorphism between `ORPFState N G E` and `ORPFStateCoord N G E`. -/
def homeomorph (N G E : Type*) : ORPFState N G E ≃ₜ ORPFStateCoord N G E where
  toEquiv := coordEquiv N G E
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp, grind =] lemma homeomorph_apply (y : ORPFState N G E) :
    homeomorph N G E y = coordEquiv N G E y := rfl
@[simp, grind =] lemma homeomorph_symm_apply (c : ORPFStateCoord N G E) :
    (homeomorph N G E).symm c = (coordEquiv N G E).symm c := rfl

/-- Hausdorff separation on `ORPFState N G E`. -/
instance : T2Space (ORPFState N G E) := (homeomorph N G E).isEmbedding.t2Space
/-- Topological additive group structure on `ORPFState N G E`. -/
instance : IsTopologicalAddGroup (ORPFState N G E) :=
  Topology.IsInducing.isTopologicalAddGroup (addEquiv N G E).toAddMonoidHom isInducing_coordEquiv
/-- Continuous real scalar multiplication on `ORPFState N G E`. -/
instance : ContinuousSMul ℝ (ORPFState N G E) :=
  Topology.IsInducing.continuousSMul isInducing_coordEquiv continuous_id fun {_ _} ↦ rfl

/-- Continuity criterion for maps into `ORPFState N G E` via coordinatewise continuity. -/
theorem continuous_mk {X : Type*} [TopologicalSpace X]
    {ac : X → ACState N G E} {qSh bShVar nSh : X → N → ℝ}
    (hac : Continuous ac) (hqSh : Continuous qSh)
    (hbSh : Continuous bShVar) (hnSh : Continuous nSh) :
    Continuous (fun a ↦ ORPFState.mk (ac a) (qSh a) (bShVar a) (nSh a)) := by
  rw [continuous_induced_rng]
  exact hac.prodMk (hqSh.prodMk (hbSh.prodMk hnSh))

private theorem continuous_coordEquiv : Continuous (coordEquiv N G E) :=
  (homeomorph N G E).continuous

/-- Continuity of the underlying AC-state projection `ORPFState.ac`. -/
@[fun_prop] theorem continuous_ac : Continuous (ORPFState.ac (N := N) (G := G) (E := E)) :=
  continuous_fst.comp continuous_coordEquiv
/-- Continuity of the shunt reactive injection projection `ORPFState.qSh`. -/
@[fun_prop] theorem continuous_qSh : Continuous (ORPFState.qSh (N := N) (G := G) (E := E)) :=
  (continuous_fst.comp continuous_snd).comp continuous_coordEquiv
/-- Continuity of the variable shunt susceptance projection `ORPFState.bShVar`. -/
@[fun_prop] theorem continuous_bShVar : Continuous (ORPFState.bShVar (N := N) (G := G) (E := E)) :=
  (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp continuous_coordEquiv
/-- Continuity of the shunt step projection `ORPFState.nSh`. -/
@[fun_prop] theorem continuous_nSh : Continuous (ORPFState.nSh (N := N) (G := G) (E := E)) :=
  (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp continuous_coordEquiv
/-- Continuity of `y ↦ y.qSh i` at bus `i`. -/
@[fun_prop] theorem continuous_qSh_apply (i : N) :
    Continuous (fun y : ORPFState N G E ↦ y.qSh i) := (continuous_apply i).comp continuous_qSh
/-- Continuity of `y ↦ y.bShVar i` at bus `i`. -/
@[fun_prop] theorem continuous_bShVar_apply (i : N) :
    Continuous (fun y : ORPFState N G E ↦ y.bShVar i) :=
  (continuous_apply i).comp continuous_bShVar
/-- Continuity of `y ↦ y.nSh i` at bus `i`. -/
@[fun_prop] theorem continuous_nSh_apply (i : N) :
    Continuous (fun y : ORPFState N G E ↦ y.nSh i) := (continuous_apply i).comp continuous_nSh

/-- Linear coordinate projection onto `ac`. -/
def acLM : ORPFState N G E →ₗ[ℝ] ACState N G E := ⟨⟨ORPFState.ac, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Linear coordinate projection onto `qSh`. -/
def qShLM : ORPFState N G E →ₗ[ℝ] (N → ℝ) := ⟨⟨ORPFState.qSh, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Linear coordinate projection onto `bShVar`. -/
def bShVarLM : ORPFState N G E →ₗ[ℝ] (N → ℝ) := ⟨⟨ORPFState.bShVar, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Linear coordinate projection onto `nSh`. -/
def nShLM : ORPFState N G E →ₗ[ℝ] (N → ℝ) := ⟨⟨ORPFState.nSh, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] lemma acLM_apply (y : ORPFState N G E) : acLM y = y.ac := rfl
@[simp, grind =] lemma qShLM_apply (y : ORPFState N G E) : qShLM y = y.qSh := rfl
@[simp, grind =] lemma bShVarLM_apply (y : ORPFState N G E) : bShVarLM y = y.bShVar := rfl
@[simp, grind =] lemma nShLM_apply (y : ORPFState N G E) : nShLM y = y.nSh := rfl

end AlgebraAndTopology

end ORPFState

/-! #### ORPF objective and constraint predicates -/

section ORPFConstraints

variable {N G E : Type*}

/-- Total active power generation cost `acObjective grid.baseGrid y.ac` for an ORPF state `y`. -/
def orpfObjective [Fintype G] (grid : ORPFGrid N G E) (y : ORPFState N G E) : ℝ :=
  acObjective grid.baseGrid y.ac
lemma orpfObjective_def [Fintype G] (grid : ORPFGrid N G E) :
    orpfObjective grid = fun y : ORPFState N G E ↦ acObjective grid.baseGrid y.ac := rfl
@[simp, grind =] lemma orpfObjective_apply [Fintype G] (grid : ORPFGrid N G E)
    (y : ORPFState N G E) : orpfObjective grid y = acObjective grid.baseGrid y.ac := rfl

/-- Nodal reactive power balance with variable shunt reactive injection `y.qSh i` at every bus. -/
def IsORPFReactiveBalance [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (y : ORPFState N G E) : Prop :=
  ∀ i : N, nodalGenReactive grid.baseGrid y.ac.qGen i - grid.baseGrid.qDemand i + y.qSh i =
    nodalBranchReactiveOut grid.baseGrid y.ac.qFr y.ac.qTo i
lemma isORPFReactiveBalance_def [Fintype G] [Fintype E] (grid : ORPFGrid N G E) :
    IsORPFReactiveBalance grid = fun y : ORPFState N G E ↦
      ∀ i : N, nodalGenReactive grid.baseGrid y.ac.qGen i - grid.baseGrid.qDemand i + y.qSh i =
        nodalBranchReactiveOut grid.baseGrid y.ac.qFr y.ac.qTo i := rfl
@[simp, grind =] lemma isORPFReactiveBalance_iff [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (y : ORPFState N G E) :
    IsORPFReactiveBalance grid y ↔
      ∀ i : N, nodalGenReactive grid.baseGrid y.ac.qGen i - grid.baseGrid.qDemand i + y.qSh i =
        nodalBranchReactiveOut grid.baseGrid y.ac.qFr y.ac.qTo i := Iff.rfl

/-- Bilinear nodal shunt reactive power injection relation `q_i^sh = b_i^sh * c_{ii}`. -/
def IsShuntReactiveInjection (y : ORPFState N G E) : Prop :=
  ∀ i : N, y.qSh i = y.bShVar i * y.ac.cDiag i
lemma isShuntReactiveInjection_def :
    IsShuntReactiveInjection (N := N) (G := G) (E := E) = fun y ↦
      ∀ i : N, y.qSh i = y.bShVar i * y.ac.cDiag i := rfl
@[simp, grind =] lemma isShuntReactiveInjection_iff (y : ORPFState N G E) :
    IsShuntReactiveInjection y ↔ ∀ i : N, y.qSh i = y.bShVar i * y.ac.cDiag i := Iff.rfl

/-- Nodal shunt susceptance `b̲_i^sh + (b̅_i^sh - b̲_i^sh) * (n / n̅_i^sh)` as an affine function of
the step variable `n : ℝ` at bus `i`. -/
noncomputable def shuntStepSusceptance (grid : ORPFGrid N G E) (i : N) (n : ℝ) : ℝ :=
  grid.bShMin i + (grid.bShMax i - grid.bShMin i) * (n / (grid.nShMax i : ℝ))
lemma shuntStepSusceptance_def (grid : ORPFGrid N G E) (i : N) (n : ℝ) :
    shuntStepSusceptance grid i n =
      grid.bShMin i + (grid.bShMax i - grid.bShMin i) * (n / (grid.nShMax i : ℝ)) := rfl
@[simp, grind =] lemma shuntStepSusceptance_apply (grid : ORPFGrid N G E) (i : N) (n : ℝ) :
    shuntStepSusceptance grid i n =
      grid.bShMin i + (grid.bShMax i - grid.bShMin i) * (n / (grid.nShMax i : ℝ)) := rfl

/-- At step `0`, `shuntStepSusceptance` evaluates to `grid.bShMin i`. -/
theorem shuntStepSusceptance_zero (grid : ORPFGrid N G E) (i : N) :
    shuntStepSusceptance grid i 0 = grid.bShMin i := by
  simp [shuntStepSusceptance_apply]

/-- At maximum step `grid.nShMax i > 0`, `shuntStepSusceptance` evaluates to `grid.bShMax i`. -/
theorem shuntStepSusceptance_nShMax {grid : ORPFGrid N G E} {i : N} (hpos : 0 < grid.nShMax i) :
    shuntStepSusceptance grid i (grid.nShMax i : ℝ) = grid.bShMax i := by
  have hne : (grid.nShMax i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [shuntStepSusceptance_apply, div_self hne]
  ring

/-- Nodal step-susceptance constraint `y.bShVar i = shuntStepSusceptance grid i (y.nSh i)`. -/
def IsShuntStepSusceptance (grid : ORPFGrid N G E) (y : ORPFState N G E) : Prop :=
  ∀ i : N, y.bShVar i = shuntStepSusceptance grid i (y.nSh i)
lemma isShuntStepSusceptance_def (grid : ORPFGrid N G E) :
    IsShuntStepSusceptance grid = fun y : ORPFState N G E ↦
      ∀ i : N, y.bShVar i = shuntStepSusceptance grid i (y.nSh i) := rfl
@[simp, grind =] lemma isShuntStepSusceptance_iff (grid : ORPFGrid N G E) (y : ORPFState N G E) :
    IsShuntStepSusceptance grid y ↔
      ∀ i : N, y.bShVar i = shuntStepSusceptance grid i (y.nSh i) := Iff.rfl

/-- Discrete integer shunt step constraint `n_i^sh ∈ {0, 1, ..., n̅_i^sh}` at every bus `i`. -/
def IsDiscreteShuntStep (grid : ORPFGrid N G E) (y : ORPFState N G E) : Prop :=
  ∀ i : N, ∃ m : ℕ, m ≤ grid.nShMax i ∧ y.nSh i = (m : ℝ)
lemma isDiscreteShuntStep_def (grid : ORPFGrid N G E) :
    IsDiscreteShuntStep grid = fun y : ORPFState N G E ↦
      ∀ i : N, ∃ m : ℕ, m ≤ grid.nShMax i ∧ y.nSh i = (m : ℝ) := rfl
@[simp, grind =] lemma isDiscreteShuntStep_iff (grid : ORPFGrid N G E) (y : ORPFState N G E) :
    IsDiscreteShuntStep grid y ↔
      ∀ i : N, ∃ m : ℕ, m ≤ grid.nShMax i ∧ y.nSh i = (m : ℝ) := Iff.rfl

/-- Continuous-relaxation shunt step box constraint `0 ≤ n_i^sh ≤ n̅_i^sh` at every bus `i`. -/
def IsContinuousShuntStep (grid : ORPFGrid N G E) (y : ORPFState N G E) : Prop :=
  ∀ i : N, 0 ≤ y.nSh i ∧ y.nSh i ≤ (grid.nShMax i : ℝ)
lemma isContinuousShuntStep_def (grid : ORPFGrid N G E) :
    IsContinuousShuntStep grid = fun y : ORPFState N G E ↦
      ∀ i : N, 0 ≤ y.nSh i ∧ y.nSh i ≤ (grid.nShMax i : ℝ) := rfl
@[simp, grind =] lemma isContinuousShuntStep_iff (grid : ORPFGrid N G E) (y : ORPFState N G E) :
    IsContinuousShuntStep grid y ↔
      ∀ i : N, 0 ≤ y.nSh i ∧ y.nSh i ≤ (grid.nShMax i : ℝ) := Iff.rfl

/-- Complete feasibility predicate for the mixed-integer nonconvex ORPF problem. -/
def IsORPFFeasible [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (y : ORPFState N G E) : Prop :=
  IsActiveOperationalCore grid.baseGrid y.ac ∧ IsExactVoltageLift grid.baseGrid y.ac ∧
    IsORPFReactiveBalance grid y ∧ IsShuntReactiveInjection y ∧
    IsShuntStepSusceptance grid y ∧ IsDiscreteShuntStep grid y
lemma isORPFFeasible_def [Fintype G] [Fintype E] (grid : ORPFGrid N G E) :
    IsORPFFeasible grid = fun y : ORPFState N G E ↦
      IsActiveOperationalCore grid.baseGrid y.ac ∧ IsExactVoltageLift grid.baseGrid y.ac ∧
        IsORPFReactiveBalance grid y ∧ IsShuntReactiveInjection y ∧
        IsShuntStepSusceptance grid y ∧ IsDiscreteShuntStep grid y := rfl
@[simp, grind =] lemma isORPFFeasible_iff [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (y : ORPFState N G E) :
    IsORPFFeasible grid y ↔
      IsActiveOperationalCore grid.baseGrid y.ac ∧ IsExactVoltageLift grid.baseGrid y.ac ∧
        IsORPFReactiveBalance grid y ∧ IsShuntReactiveInjection y ∧
        IsShuntStepSusceptance grid y ∧ IsDiscreteShuntStep grid y := Iff.rfl

/-- Feasible region of the mixed-integer nonconvex ORPF problem. -/
def orpfFeasibleSet [Fintype G] [Fintype E] (grid : ORPFGrid N G E) : Set (ORPFState N G E) :=
  {y | IsORPFFeasible grid y}
lemma orpfFeasibleSet_def [Fintype G] [Fintype E] (grid : ORPFGrid N G E) :
    orpfFeasibleSet grid = {y | IsORPFFeasible grid y} := rfl
@[simp, grind =] lemma mem_orpfFeasibleSet_iff [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (y : ORPFState N G E) :
    y ∈ orpfFeasibleSet grid ↔ IsORPFFeasible grid y := Iff.rfl

/-- Global optimality predicate for the mixed-integer nonconvex ORPF problem. -/
def IsORPFOptimal [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (yStar : ORPFState N G E) : Prop :=
  yStar ∈ orpfFeasibleSet grid ∧
    ∀ y ∈ orpfFeasibleSet grid, orpfObjective grid yStar ≤ orpfObjective grid y
lemma isORPFOptimal_def [Fintype G] [Fintype E] (grid : ORPFGrid N G E) :
    IsORPFOptimal grid = fun yStar : ORPFState N G E ↦
      yStar ∈ orpfFeasibleSet grid ∧
        ∀ y ∈ orpfFeasibleSet grid, orpfObjective grid yStar ≤ orpfObjective grid y := rfl
@[simp, grind =] lemma isORPFOptimal_iff [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (yStar : ORPFState N G E) :
    IsORPFOptimal grid yStar ↔
      yStar ∈ orpfFeasibleSet grid ∧
        ∀ y ∈ orpfFeasibleSet grid, orpfObjective grid yStar ≤ orpfObjective grid y := Iff.rfl

/-- Feasibility predicate for the continuous relaxation of the ORPF problem replacing discrete
integer steps by `IsContinuousShuntStep`. -/
def IsORPFContRelaxFeasible [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (y : ORPFState N G E) : Prop :=
  IsActiveOperationalCore grid.baseGrid y.ac ∧ IsExactVoltageLift grid.baseGrid y.ac ∧
    IsORPFReactiveBalance grid y ∧ IsShuntReactiveInjection y ∧
    IsShuntStepSusceptance grid y ∧ IsContinuousShuntStep grid y
lemma isORPFContRelaxFeasible_def [Fintype G] [Fintype E] (grid : ORPFGrid N G E) :
    IsORPFContRelaxFeasible grid = fun y : ORPFState N G E ↦
      IsActiveOperationalCore grid.baseGrid y.ac ∧ IsExactVoltageLift grid.baseGrid y.ac ∧
        IsORPFReactiveBalance grid y ∧ IsShuntReactiveInjection y ∧
        IsShuntStepSusceptance grid y ∧ IsContinuousShuntStep grid y := rfl
@[simp, grind =] lemma isORPFContRelaxFeasible_iff [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (y : ORPFState N G E) :
    IsORPFContRelaxFeasible grid y ↔
      IsActiveOperationalCore grid.baseGrid y.ac ∧ IsExactVoltageLift grid.baseGrid y.ac ∧
        IsORPFReactiveBalance grid y ∧ IsShuntReactiveInjection y ∧
        IsShuntStepSusceptance grid y ∧ IsContinuousShuntStep grid y := Iff.rfl

/-- Feasible region of the continuous relaxation of the ORPF problem. -/
def orpfContRelaxFeasibleSet [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) : Set (ORPFState N G E) :=
  {y | IsORPFContRelaxFeasible grid y}
lemma orpfContRelaxFeasibleSet_def [Fintype G] [Fintype E] (grid : ORPFGrid N G E) :
    orpfContRelaxFeasibleSet grid = {y | IsORPFContRelaxFeasible grid y} := rfl
@[simp, grind =] lemma mem_orpfContRelaxFeasibleSet_iff [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (y : ORPFState N G E) :
    y ∈ orpfContRelaxFeasibleSet grid ↔ IsORPFContRelaxFeasible grid y := Iff.rfl

/-- Global optimality predicate for the continuous relaxation of the ORPF problem. -/
def IsORPFContRelaxOptimal [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (yRel : ORPFState N G E) : Prop :=
  yRel ∈ orpfContRelaxFeasibleSet grid ∧
    ∀ y ∈ orpfContRelaxFeasibleSet grid, orpfObjective grid yRel ≤ orpfObjective grid y
lemma isORPFContRelaxOptimal_def [Fintype G] [Fintype E] (grid : ORPFGrid N G E) :
    IsORPFContRelaxOptimal grid = fun yRel : ORPFState N G E ↦
      yRel ∈ orpfContRelaxFeasibleSet grid ∧
        ∀ y ∈ orpfContRelaxFeasibleSet grid, orpfObjective grid yRel ≤ orpfObjective grid y := rfl
@[simp, grind =] lemma isORPFContRelaxOptimal_iff [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) (yRel : ORPFState N G E) :
    IsORPFContRelaxOptimal grid yRel ↔
      yRel ∈ orpfContRelaxFeasibleSet grid ∧
        ∀ y ∈ orpfContRelaxFeasibleSet grid, orpfObjective grid yRel ≤ orpfObjective grid y :=
  Iff.rfl

end ORPFConstraints

/-! ### 3. Compactness, Global Attainment, Relaxation Lower Bound, and Baseline AC-OPF Embedding -/

section CompactnessAndBounds

variable {N G E : Type*}

/-- Every discrete integer shunt step satisfies the continuous box relaxation
`0 ≤ n_i^sh ≤ n̅_i^sh`. -/
theorem IsDiscreteShuntStep.isContinuousShuntStep {grid : ORPFGrid N G E} {y : ORPFState N G E}
    (h : IsDiscreteShuntStep grid y) : IsContinuousShuntStep grid y := by
  intro i
  obtain ⟨m, hm, heq⟩ := h i
  rw [heq]
  exact ⟨Nat.cast_nonneg m, by exact_mod_cast hm⟩

/-- Every mixed-integer ORPF-feasible state belongs to the continuous relaxation. -/
theorem IsORPFFeasible.isORPFContRelaxFeasible [Fintype G] [Fintype E]
    {grid : ORPFGrid N G E} {y : ORPFState N G E} (hy : IsORPFFeasible grid y) :
    IsORPFContRelaxFeasible grid y :=
  ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2.isContinuousShuntStep⟩

/-- Inclusion `orpfFeasibleSet grid ⊆ orpfContRelaxFeasibleSet grid`. -/
theorem orpfFeasibleSet_subset_orpfContRelaxFeasibleSet [Fintype G] [Fintype E]
    (grid : ORPFGrid N G E) :
    orpfFeasibleSet grid ⊆ orpfContRelaxFeasibleSet grid :=
  fun _ hy ↦ hy.isORPFContRelaxFeasible

/-- **Continuous Relaxation Valid Lower Bound**: any globally optimal solution of the continuous
ORPF relaxation lower-bounds the production cost of every mixed-integer feasible ORPF state. -/
theorem orpfObjective_contRelax_le_exact [Fintype G] [Fintype E]
    {grid : ORPFGrid N G E} {yRel yEx : ORPFState N G E}
    (hRel : IsORPFContRelaxOptimal grid yRel) (hEx : yEx ∈ orpfFeasibleSet grid) :
    orpfObjective grid yRel ≤ orpfObjective grid yEx :=
  hRel.2 yEx (orpfFeasibleSet_subset_orpfContRelaxFeasibleSet grid hEx)

/-- Optimal objective comparison between `IsORPFContRelaxOptimal` and `IsORPFOptimal`. -/
theorem orpfObjective_isORPFContRelaxOptimal_le_isORPFOptimal [Fintype G] [Fintype E]
    {grid : ORPFGrid N G E} {yRel yStar : ORPFState N G E}
    (hRel : IsORPFContRelaxOptimal grid yRel) (hStar : IsORPFOptimal grid yStar) :
    orpfObjective grid yRel ≤ orpfObjective grid yStar :=
  orpfObjective_contRelax_le_exact hRel hStar.1

/-- Convexity of the nodal ORPF reactive balance hyperplane intersection. -/
theorem convex_orpfReactiveBalance [Fintype G] [Fintype E] (grid : ORPFGrid N G E) :
    Convex ℝ {y : ORPFState N G E | IsORPFReactiveBalance grid y} := by
  intro x hx y hy a b _ _ hab i
  have hxi := hx i
  have hyi := hy i
  simp only [ORPFState.add_ac, ORPFState.smul_ac, ORPFState.add_qSh, ORPFState.smul_qSh,
    ACState.add_qGen, ACState.smul_qGen, ACState.add_qFr, ACState.smul_qFr, ACState.add_qTo,
    ACState.smul_qTo, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nodalGenReactive_add,
    nodalGenReactive_smul, nodalBranchReactiveOut_add, nodalBranchReactiveOut_smul]
  calc
    a * nodalGenReactive grid.baseGrid x.ac.qGen i +
        b * nodalGenReactive grid.baseGrid y.ac.qGen i - grid.baseGrid.qDemand i +
        (a * x.qSh i + b * y.qSh i)
      = a * (nodalGenReactive grid.baseGrid x.ac.qGen i - grid.baseGrid.qDemand i + x.qSh i) +
          b * (nodalGenReactive grid.baseGrid y.ac.qGen i - grid.baseGrid.qDemand i + y.qSh i) +
          (a + b - 1) * grid.baseGrid.qDemand i := by ring
    _ = a * nodalBranchReactiveOut grid.baseGrid x.ac.qFr x.ac.qTo i +
          b * nodalBranchReactiveOut grid.baseGrid y.ac.qFr y.ac.qTo i := by
        rw [hxi, hyi, hab]; ring

/-- Closedness of the nodal ORPF reactive balance constraint set. -/
theorem isClosed_orpfReactiveBalance [Fintype G] [Fintype E] (grid : ORPFGrid N G E) :
    IsClosed {y : ORPFState N G E | IsORPFReactiveBalance grid y} := by
  have hset : {y : ORPFState N G E | IsORPFReactiveBalance grid y} =
      ⋂ i : N, {y : ORPFState N G E |
        nodalGenReactive grid.baseGrid y.ac.qGen i - grid.baseGrid.qDemand i + y.qSh i =
          nodalBranchReactiveOut grid.baseGrid y.ac.qFr y.ac.qTo i} := by ext y; simp
  rw [hset]
  refine isClosed_iInter fun i ↦ isClosed_eq ?_
    ((continuous_nodalBranchReactiveOut grid.baseGrid i).comp ORPFState.continuous_ac)
  exact ((((continuous_nodalGenReactive grid.baseGrid i).comp
    (ACState.continuous_qGen.comp ORPFState.continuous_ac)).sub continuous_const).add
      (ORPFState.continuous_qSh_apply i))

private lemma isClosed_shuntReactiveInjection :
    IsClosed {y : ORPFState N G E | IsShuntReactiveInjection y} := by
  have hset : {y : ORPFState N G E | IsShuntReactiveInjection y} =
      ⋂ i : N, {y : ORPFState N G E | y.qSh i = y.bShVar i * y.ac.cDiag i} := by ext y; simp
  rw [hset]
  exact isClosed_iInter fun i ↦ isClosed_eq (ORPFState.continuous_qSh_apply i)
    ((ORPFState.continuous_bShVar_apply i).mul
      ((ACState.continuous_cDiag_apply i).comp ORPFState.continuous_ac))

private lemma isClosed_shuntStepSusceptance (grid : ORPFGrid N G E) :
    IsClosed {y : ORPFState N G E | IsShuntStepSusceptance grid y} := by
  have hset : {y : ORPFState N G E | IsShuntStepSusceptance grid y} =
      ⋂ i : N, {y : ORPFState N G E |
        y.bShVar i = shuntStepSusceptance grid i (y.nSh i)} := by ext y; simp
  rw [hset]
  refine isClosed_iInter fun i ↦ isClosed_eq (ORPFState.continuous_bShVar_apply i) ?_
  simp only [shuntStepSusceptance_apply]
  exact continuous_const.add (continuous_const.mul
    ((ORPFState.continuous_nSh_apply i).div_const _))

private lemma isClosed_continuousShuntStep (grid : ORPFGrid N G E) :
    IsClosed {y : ORPFState N G E | IsContinuousShuntStep grid y} := by
  have hset : {y : ORPFState N G E | IsContinuousShuntStep grid y} =
      ⋂ i : N, (fun y : ORPFState N G E ↦ y.nSh i) ⁻¹'
        Set.Icc 0 (grid.nShMax i : ℝ) := by ext y; simp
  rw [hset]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (ORPFState.continuous_nSh_apply i)

private lemma isClosed_discreteShuntStep (grid : ORPFGrid N G E) :
    IsClosed {y : ORPFState N G E | IsDiscreteShuntStep grid y} := by
  have hset : {y : ORPFState N G E | IsDiscreteShuntStep grid y} =
      ⋂ i : N, (fun y : ORPFState N G E ↦ y.nSh i) ⁻¹'
        ((Nat.cast : ℕ → ℝ) '' (Finset.range (grid.nShMax i + 1) : Set ℕ)) := by
    ext y
    simp only [Set.mem_ofPred_eq, isDiscreteShuntStep_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_image, Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    exact forall_congr' fun i ↦ ⟨fun ⟨m, hm, heq⟩ ↦ ⟨m, hm, heq.symm⟩,
      fun ⟨m, hm, heq⟩ ↦ ⟨m, hm, heq.symm⟩⟩
  rw [hset]
  refine isClosed_iInter fun i ↦ ?_
  have hfin : (((Finset.range (grid.nShMax i + 1) : Set ℕ)).image (Nat.cast : ℕ → ℝ)).Finite :=
    (Finset.finite_toSet _).image _
  exact hfin.isClosed.preimage (ORPFState.continuous_nSh_apply i)

/-- **Unconditional closedness of `orpfContRelaxFeasibleSet grid`**. -/
theorem isClosed_orpfContRelaxFeasibleSet [Fintype G] [Fintype E] (grid : ORPFGrid N G E) :
    IsClosed (orpfContRelaxFeasibleSet grid) := by
  have hset : orpfContRelaxFeasibleSet grid =
      (ORPFState.ac ⁻¹' activeOperationalCoreSet grid.baseGrid) ∩
      ((ORPFState.ac ⁻¹' {x | IsExactVoltageLift grid.baseGrid x}) ∩
      ({y | IsORPFReactiveBalance grid y} ∩
      ({y | IsShuntReactiveInjection y} ∩
      ({y | IsShuntStepSusceptance grid y} ∩ {y | IsContinuousShuntStep grid y})))) := by
    ext y; simp
  rw [hset]
  exact ((isClosed_activeOperationalCoreSet grid.baseGrid).preimage
      ORPFState.continuous_ac).inter
    (((isClosed_exactVoltageLift grid.baseGrid).preimage ORPFState.continuous_ac).inter
      ((isClosed_orpfReactiveBalance grid).inter
        (isClosed_shuntReactiveInjection.inter
          ((isClosed_shuntStepSusceptance grid).inter (isClosed_continuousShuntStep grid)))))

/-- **Unconditional closedness of `orpfFeasibleSet grid`**. -/
theorem isClosed_orpfFeasibleSet [Fintype G] [Fintype E] (grid : ORPFGrid N G E) :
    IsClosed (orpfFeasibleSet grid) := by
  have hset : orpfFeasibleSet grid =
      (ORPFState.ac ⁻¹' activeOperationalCoreSet grid.baseGrid) ∩
      ((ORPFState.ac ⁻¹' {x | IsExactVoltageLift grid.baseGrid x}) ∩
      ({y | IsORPFReactiveBalance grid y} ∩
      ({y | IsShuntReactiveInjection y} ∩
      ({y | IsShuntStepSusceptance grid y} ∩ {y | IsDiscreteShuntStep grid y})))) := by
    ext y; simp
  rw [hset]
  exact ((isClosed_activeOperationalCoreSet grid.baseGrid).preimage
      ORPFState.continuous_ac).inter
    (((isClosed_exactVoltageLift grid.baseGrid).preimage ORPFState.continuous_ac).inter
      ((isClosed_orpfReactiveBalance grid).inter
        (isClosed_shuntReactiveInjection.inter
          ((isClosed_shuntStepSusceptance grid).inter (isClosed_discreteShuntStep grid)))))

private lemma div_nShMax_mem_Icc {n : ℝ} {nMax : ℕ} (h0 : 0 ≤ n) (hle : n ≤ (nMax : ℝ)) :
    0 ≤ n / (nMax : ℝ) ∧ n / (nMax : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos nMax with rfl | hpos
  · simp only [Nat.cast_zero] at hle ⊢
    have hn : n = 0 := le_antisymm hle h0
    simp [hn]
  · refine ⟨div_nonneg h0 (Nat.cast_nonneg nMax), ?_⟩
    exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr hle

private lemma shuntStepSusceptance_mem_Icc {grid : ORPFGrid N G E} {i : N} {n : ℝ}
    (h0 : 0 ≤ n) (hle : n ≤ (grid.nShMax i : ℝ)) :
    shuntStepSusceptance grid i n ∈
      Set.Icc (min (grid.bShMin i) (grid.bShMax i)) (max (grid.bShMin i) (grid.bShMax i)) := by
  obtain ⟨ht0, ht1⟩ := div_nShMax_mem_Icc h0 hle
  set t := n / (grid.nShMax i : ℝ)
  have hconv : shuntStepSusceptance grid i n =
      (1 - t) * grid.bShMin i + t * grid.bShMax i := by
    rw [shuntStepSusceptance_apply]; ring
  rw [hconv]
  have hmin1 := min_le_left (grid.bShMin i) (grid.bShMax i)
  have hmin2 := min_le_right (grid.bShMin i) (grid.bShMax i)
  have hmax1 := le_max_left (grid.bShMin i) (grid.bShMax i)
  have hmax2 := le_max_right (grid.bShMin i) (grid.bShMax i)
  refine ⟨?_, ?_⟩
  · nlinarith [sub_nonneg.mpr ht1]
  · nlinarith [sub_nonneg.mpr ht1]

private lemma mem_Icc_neg_abs_of_sq_add_sq_le' {a b r : ℝ} (h : a ^ 2 + b ^ 2 ≤ r ^ 2) :
    a ∈ Set.Icc (-|r|) |r| ∧ b ∈ Set.Icc (-|r|) |r| :=
  ⟨abs_le.mp (sq_le_sq.mp (by linarith [sq_nonneg b])),
   abs_le.mp (sq_le_sq.mp (by linarith [sq_nonneg a]))⟩

/-- **Unconditional compactness of `orpfContRelaxFeasibleSet grid`**. -/
theorem isCompact_orpfContRelaxFeasibleSet [Fintype G] [Fintype E] (grid : ORPFGrid N G E) :
    IsCompact (orpfContRelaxFeasibleSet grid) := by
  let bg := grid.baseGrid
  let cBnd : E → ℝ := fun e ↦ |bg.vMax (bg.busFrom e) * bg.vMax (bg.busTo e)|
  let bLo : N → ℝ := fun i ↦ min (grid.bShMin i) (grid.bShMax i)
  let bHi : N → ℝ := fun i ↦ max (grid.bShMin i) (grid.bShMax i)
  let qBnd : N → ℝ := fun i ↦ max |grid.bShMin i| |grid.bShMax i| * bg.vMax i ^ 2
  let acBox : Set (ACStateCoord N G E) :=
    (Set.univ.pi fun k : G ↦ Set.Icc (bg.pMin k) (bg.pMax k)) ×ˢ
    ((Set.univ.pi fun k : G ↦ Set.Icc (bg.qMin k) (bg.qMax k)) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-|bg.sMax e|) |bg.sMax e|) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-|bg.sMax e|) |bg.sMax e|) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-|bg.sMax e|) |bg.sMax e|) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-|bg.sMax e|) |bg.sMax e|) ×ˢ
    ((Set.univ.pi fun i : N ↦ Set.Icc (bg.vMin i ^ 2) (bg.vMax i ^ 2)) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-cBnd e) (cBnd e)) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-cBnd e) (cBnd e)) ×ˢ
    ((Set.univ.pi fun i : N ↦ Set.Icc (-|bg.vMax i|) |bg.vMax i|) ×ˢ
      (Set.univ.pi fun i : N ↦ Set.Icc (-|bg.vMax i|) |bg.vMax i|))))))))))
  have hacBox_compact : IsCompact ((ACState.homeomorph N G E).symm '' acBox) :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc))))))))))).image
      (ACState.homeomorph N G E).symm.continuous
  let fullBox : Set (ORPFStateCoord N G E) :=
    ((ACState.homeomorph N G E).symm '' acBox) ×ˢ
    ((Set.univ.pi fun i : N ↦ Set.Icc (-qBnd i) (qBnd i)) ×ˢ
    ((Set.univ.pi fun i : N ↦ Set.Icc (bLo i) (bHi i)) ×ˢ
      (Set.univ.pi fun i : N ↦ Set.Icc 0 (grid.nShMax i : ℝ))))
  have hfull_compact : IsCompact ((ORPFState.homeomorph N G E).symm '' fullBox) :=
    (hacBox_compact.prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
          (isCompact_univ_pi fun _ ↦ isCompact_Icc)))).image
      (ORPFState.homeomorph N G E).symm.continuous
  refine hfull_compact.of_isClosed_subset (isClosed_orpfContRelaxFeasibleSet grid) fun y hy ↦ ?_
  refine ⟨ORPFState.homeomorph N G E y, ?_, (ORPFState.homeomorph N G E).symm_apply_apply y⟩
  obtain ⟨⟨_, _, htherm, hvmag, hpgen, hqgen⟩, hlift, _, hqsh, hbsh, hnsh⟩ := hy
  have hv_bnd : ∀ i : N, y.ac.vRe i ∈ Set.Icc (-|bg.vMax i|) |bg.vMax i| ∧
      y.ac.vIm i ∈ Set.Icc (-|bg.vMax i|) |bg.vMax i| := fun i ↦
    mem_Icc_neg_abs_of_sq_add_sq_le' (by linarith [hlift.1 i, (hvmag i).2])
  have hcs_bnd : ∀ e : E, y.ac.cBranch e ∈ Set.Icc (-cBnd e) (cBnd e) ∧
      y.ac.sBranch e ∈ Set.Icc (-cBnd e) (cBnd e) := by
    intro e
    refine mem_Icc_neg_abs_of_sq_add_sq_le' ?_
    rw [cBranch_sq_add_sBranch_sq_of_isExactVoltageLift hlift e]
    have hc2 := cDiag_nonneg_of_isDiagVoltageLift hlift.1 (bg.busTo e)
    have hmul : y.ac.cDiag (bg.busFrom e) * y.ac.cDiag (bg.busTo e) ≤
        bg.vMax (bg.busFrom e) ^ 2 * bg.vMax (bg.busTo e) ^ 2 :=
      mul_le_mul (hvmag (bg.busFrom e)).2 (hvmag (bg.busTo e)).2 hc2 (sq_nonneg _)
    have hcb : cBnd e ^ 2 = bg.vMax (bg.busFrom e) ^ 2 * bg.vMax (bg.busTo e) ^ 2 := by
      dsimp only [cBnd]; rw [sq_abs, mul_pow]
    linarith [hmul, hcb]
  have hb_bnd : ∀ i : N, y.bShVar i ∈ Set.Icc (bLo i) (bHi i) := by
    intro i
    rw [hbsh i]
    exact shuntStepSusceptance_mem_Icc (hnsh i).1 (hnsh i).2
  have hq_bnd : ∀ i : N, y.qSh i ∈ Set.Icc (-qBnd i) (qBnd i) := by
    intro i
    refine Set.mem_Icc.mpr (abs_le.mp ?_)
    rw [hqsh i, abs_mul]
    have hc_nn : 0 ≤ y.ac.cDiag i := cDiag_nonneg_of_isDiagVoltageLift hlift.1 i
    have hc_abs : |y.ac.cDiag i| ≤ bg.vMax i ^ 2 := by
      rw [abs_of_nonneg hc_nn]; exact (hvmag i).2
    have hb_abs : |y.bShVar i| ≤ max |grid.bShMin i| |grid.bShMax i| := by
      have hbi := hb_bnd i
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have h1 : -max |grid.bShMin i| |grid.bShMax i| ≤ -|grid.bShMin i| :=
          neg_le_neg (le_max_left _ _)
        have h2 : -max |grid.bShMin i| |grid.bShMax i| ≤ -|grid.bShMax i| :=
          neg_le_neg (le_max_right _ _)
        exact (le_min (h1.trans (neg_abs_le _)) (h2.trans (neg_abs_le _))).trans hbi.1
      · exact hbi.2.trans (max_le ((le_abs_self _).trans (le_max_left _ _))
          ((le_abs_self _).trans (le_max_right _ _)))
    exact mul_le_mul hb_abs hc_abs (abs_nonneg _) (le_max_of_le_left (abs_nonneg _))
  refine ⟨⟨ACState.homeomorph N G E y.ac, ?_, (ACState.homeomorph N G E).symm_apply_apply y.ac⟩,
    fun i _ ↦ hq_bnd i, fun i _ ↦ hb_bnd i, fun i _ ↦ hnsh i⟩
  exact ⟨fun k _ ↦ hpgen k, fun k _ ↦ hqgen k,
    fun e _ ↦ (mem_Icc_neg_abs_of_sq_add_sq_le' (htherm e).1).1,
    fun e _ ↦ (mem_Icc_neg_abs_of_sq_add_sq_le' (htherm e).1).2,
    fun e _ ↦ (mem_Icc_neg_abs_of_sq_add_sq_le' (htherm e).2).1,
    fun e _ ↦ (mem_Icc_neg_abs_of_sq_add_sq_le' (htherm e).2).2,
    fun i _ ↦ hvmag i,
    fun e _ ↦ (hcs_bnd e).1, fun e _ ↦ (hcs_bnd e).2,
    fun i _ ↦ (hv_bnd i).1, fun i _ ↦ (hv_bnd i).2⟩

/-- **Unconditional compactness of `orpfFeasibleSet grid`**. -/
theorem isCompact_orpfFeasibleSet [Fintype G] [Fintype E] (grid : ORPFGrid N G E) :
    IsCompact (orpfFeasibleSet grid) :=
  (isCompact_orpfContRelaxFeasibleSet grid).of_isClosed_subset
    (isClosed_orpfFeasibleSet grid) (orpfFeasibleSet_subset_orpfContRelaxFeasibleSet grid)

/-- Continuity of `orpfObjective grid` on `orpfContRelaxFeasibleSet grid` when generator costs are
continuous on `[pMin k, pMax k]`. -/
theorem continuousOn_orpfObjective_contRelax [Fintype G] [Fintype E]
    {grid : ORPFGrid N G E}
    (hcost : ∀ k : G, ContinuousOn (grid.baseGrid.genCost k)
      (Set.Icc (grid.baseGrid.pMin k) (grid.baseGrid.pMax k))) :
    ContinuousOn (orpfObjective grid) (orpfContRelaxFeasibleSet grid) := by
  rw [orpfObjective_def]
  refine continuousOn_finsetSum Finset.univ fun k _ ↦ ?_
  exact (hcost k).comp ((ACState.continuous_pGen_apply k).comp ORPFState.continuous_ac).continuousOn
    fun y hy ↦ hy.1.2.2.2.2.1 k

/-- **Global attainment for the continuous ORPF relaxation**. -/
theorem exists_isORPFContRelaxOptimal_of_nonempty [Fintype G] [Fintype E]
    {grid : ORPFGrid N G E} (hne : (orpfContRelaxFeasibleSet grid).Nonempty)
    (hcost : ∀ k : G, ContinuousOn (grid.baseGrid.genCost k)
      (Set.Icc (grid.baseGrid.pMin k) (grid.baseGrid.pMax k))) :
    ∃ yRel : ORPFState N G E, IsORPFContRelaxOptimal grid yRel := by
  obtain ⟨yRel, hyRel, hmin⟩ :=
    (isCompact_orpfContRelaxFeasibleSet grid).exists_isMinOn hne
      (continuousOn_orpfObjective_contRelax hcost)
  exact ⟨yRel, hyRel, fun y hy ↦ hmin hy⟩

/-- **Global attainment for the mixed-integer nonconvex ORPF problem**. -/
theorem exists_isORPFOptimal_of_nonempty [Fintype G] [Fintype E]
    {grid : ORPFGrid N G E} (hne : (orpfFeasibleSet grid).Nonempty)
    (hcost : ∀ k : G, ContinuousOn (grid.baseGrid.genCost k)
      (Set.Icc (grid.baseGrid.pMin k) (grid.baseGrid.pMax k))) :
    ∃ yStar : ORPFState N G E, IsORPFOptimal grid yStar := by
  obtain ⟨yStar, hyStar, hmin⟩ :=
    (isCompact_orpfFeasibleSet grid).exists_isMinOn hne
      ((continuousOn_orpfObjective_contRelax hcost).mono
        (orpfFeasibleSet_subset_orpfContRelaxFeasibleSet grid))
  exact ⟨yStar, hyStar, fun y hy ↦ hmin hy⟩

/-- Canonical embedding of a baseline `ACState` into `ORPFState` when `grid.baseGrid.bSh` is
realized by discrete step assignments. -/
noncomputable def embedBaselineACState (grid : ORPFGrid N G E) (steps : N → ℕ)
    (x : ACState N G E) : ORPFState N G E where
  ac := x
  qSh i := shuntStepSusceptance grid i (steps i : ℝ) * x.cDiag i
  bShVar i := shuntStepSusceptance grid i (steps i : ℝ)
  nSh i := (steps i : ℝ)

/-- Objective preservation of `embedBaselineACState`. -/
@[grind =] theorem orpfObjective_embedBaselineACState [Fintype G]
    (grid : ORPFGrid N G E) (steps : N → ℕ) (x : ACState N G E) :
    orpfObjective grid (embedBaselineACState grid steps x) = acObjective grid.baseGrid x := rfl

/-- When the baseline shunt susceptance `grid.baseGrid.bSh i` equals a valid discrete step
`shuntStepSusceptance grid i (m : ℝ)` at every bus `i`, every AC-OPF feasible state embeds into
`orpfFeasibleSet grid` with identical generation cost. -/
theorem exists_mem_orpfFeasibleSet_of_mem_acFeasibleSet [Fintype G] [Fintype E]
    {grid : ORPFGrid N G E}
    (hbase : ∀ i : N, ∃ m : ℕ, m ≤ grid.nShMax i ∧
      grid.baseGrid.bSh i = shuntStepSusceptance grid i (m : ℝ))
    {x : ACState N G E} (hx : x ∈ acFeasibleSet grid.baseGrid) :
    ∃ y ∈ orpfFeasibleSet grid, y.ac = x ∧ orpfObjective grid y = acObjective grid.baseGrid x := by
  classical
  let steps : N → ℕ := fun i ↦ (hbase i).choose
  have hle : ∀ i : N, steps i ≤ grid.nShMax i := fun i ↦ (hbase i).choose_spec.1
  have hb : ∀ i : N, grid.baseGrid.bSh i = shuntStepSusceptance grid i (steps i : ℝ) :=
    fun i ↦ (hbase i).choose_spec.2
  refine ⟨embedBaselineACState grid steps x, ?_, rfl, rfl⟩
  obtain ⟨⟨hact, hreact, hbr⟩, hlift⟩ := hx
  refine ⟨⟨hact, hbr⟩, hlift, ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun i ↦ ⟨steps i, hle i, rfl⟩⟩
  intro i
  dsimp only [embedBaselineACState]
  rw [← hb i]
  exact hreact i

/-- **Nonnegative ORPF Cost Savings Theorem**: whenever baseline shunt susceptances correspond to
realizable discrete steps, the optimal ORPF cost never exceeds the optimal baseline AC-OPF cost. -/
theorem orpfObjective_le_acObjective_of_baseline_step [Fintype G] [Fintype E]
    {grid : ORPFGrid N G E}
    (hbase : ∀ i : N, ∃ m : ℕ, m ≤ grid.nShMax i ∧
      grid.baseGrid.bSh i = shuntStepSusceptance grid i (m : ℝ))
    {yStar : ORPFState N G E} {xStar : ACState N G E}
    (hyStar : IsORPFOptimal grid yStar) (hxStar : IsACOptimal grid.baseGrid xStar) :
    orpfObjective grid yStar ≤ acObjective grid.baseGrid xStar := by
  obtain ⟨y, hy, _, hobj⟩ := exists_mem_orpfFeasibleSet_of_mem_acFeasibleSet hbase hxStar.1
  exact (hyStar.2 y hy).trans hobj.le

/-- Percentage relative gap `100 * (orpfObjective grid y - orpfObjective grid yRel) /
orpfObjective grid yRel` comparing a candidate ORPF state `y` against a continuous-relaxation
lower-bound reference `yRel`. -/
noncomputable def orpfRelaxationGapPct [Fintype G]
    (grid : ORPFGrid N G E) (yRel y : ORPFState N G E) : ℝ :=
  100 * (orpfObjective grid y - orpfObjective grid yRel) / orpfObjective grid yRel
lemma orpfRelaxationGapPct_def [Fintype G] (grid : ORPFGrid N G E) :
    orpfRelaxationGapPct grid = fun yRel y ↦
      100 * (orpfObjective grid y - orpfObjective grid yRel) / orpfObjective grid yRel := rfl
@[simp, grind =] lemma orpfRelaxationGapPct_apply [Fintype G]
    (grid : ORPFGrid N G E) (yRel y : ORPFState N G E) :
    orpfRelaxationGapPct grid yRel y =
      100 * (orpfObjective grid y - orpfObjective grid yRel) / orpfObjective grid yRel := rfl

/-- On any exact ORPF-feasible state `yEx`, `orpfRelaxationGapPct grid yRel yEx` against a
continuous-relaxation optimizer `yRel` coincides with `optimalityGapPct grid.baseGrid yEx.ac.pGen
yRel.ac.pGen` and is nonnegative when `0 < orpfObjective grid yRel`. -/
theorem orpfRelaxationGapPct_eq_optimalityGapPct [Fintype G] [Fintype E]
    {grid : ORPFGrid N G E} {yRel yEx : ORPFState N G E}
    (hRel : IsORPFContRelaxOptimal grid yRel) (hEx : yEx ∈ orpfFeasibleSet grid) :
    orpfRelaxationGapPct grid yRel yEx =
      optimalityGapPct grid.baseGrid yEx.ac.pGen yRel.ac.pGen := by
  have hle : acObjective grid.baseGrid yRel.ac ≤ acObjective grid.baseGrid yEx.ac :=
    orpfObjective_contRelax_le_exact hRel hEx
  rw [orpfRelaxationGapPct_apply, optimalityGapPct_apply, totalGenCost_pGen, totalGenCost_pGen,
    orpfObjective_apply, orpfObjective_apply, abs_of_nonneg (sub_nonneg.mpr hle)]

/-- Every state `y ∈ orpfContRelaxFeasibleSet grid` lifts its underlying AC state via
`minimalQCACSlack` to satisfy `IsQCACVoltageApprox` around any `(vBaseRe, vBaseIm)`. -/
theorem isQCACVoltageApprox_minimalQCACSlack_of_orpfContRelax [Fintype G] [Fintype E]
    {grid : ORPFGrid N G E} (vBaseRe vBaseIm : N → ℝ) {y : ORPFState N G E}
    (hy : y ∈ orpfContRelaxFeasibleSet grid) :
    IsQCACVoltageApprox grid.baseGrid vBaseRe vBaseIm y.ac
      (minimalQCACSlack grid.baseGrid vBaseRe vBaseIm y.ac) :=
  isQCACVoltageApprox_minimalQCACSlack grid.baseGrid vBaseRe vBaseIm
    (fun i ↦ (hy.2.1.1 i).ge)

end CompactnessAndBounds

end Papers.arxiv_2501_05623

