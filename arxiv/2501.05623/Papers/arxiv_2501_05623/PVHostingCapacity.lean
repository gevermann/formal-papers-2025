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

public import Papers.arxiv_2501_05623.PVHostingCapacityCore
public import Papers.arxiv_2501_05623.QCACApproximation
public import Papers.arxiv_2501_05623.PowerFlow

import Mathlib.Data.Finset.Fold
import Mathlib.Topology.Order.Compact

/-!
# Photovoltaic Hosting Capacity: QCAC Approximation, Penalty Frontier, and Radial Witness

This module formalizes the convexification, relaxation hierarchy, penalty trade-off frontier, and
radial distribution feeder separation witness for the photovoltaic (PV) hosting capacity problem
under standard Lean axioms, building on `Papers.«arxiv-2501.05623».PVHostingCapacityCore`:

1. **QCAC-approximated PVHC and Jabr SOC relaxation benchmark**: penalized QCAC objective
   `pvhcQCACObjective`, joint convexity/closedness of `pvhcQCACFeasibleSet` and
   `zeroSlackPVHCQCACFeasibleSet`, Jabr SOC relaxation `IsPVHCSOCFeasible` / `pvhcSOCFeasibleSet` /
   `IsPVHCSOCOptimal`, exact zero-slack inner approximation characterization
   `isQCACVoltageApprox_zero_iff` / `isZeroSlackPVHCQCACFeasible_iff` and lower-bound guarantees,
   canonical slack lifting `pvhcFeasibleSet_lifts_to_pvhcQCACFeasibleSet`, unconditional global
   attainment of penalized QCAC-PVHC (`0 < rho`) via bilinear voltage-slack envelopes, and
   unconditional global attainment + upper-bound/tightness certificates for SOC-PVHC.
2. **Flat-voltage specialization and penalty trade-off frontier**: closed-form `(4b)`–`(4g)`
   equivalences at `(1, 0)` (`flatVoltageRe`, `flatVoltageIm`), `slackSupNorm ≤ totalSlack` bounds,
   and cross-optimality monotonicity theorems showing `totalSlack` and `totalPVHostingCapacity` are
   antitone while `pvhcQCACObjective` is monotone in the penalty parameter `rho`.
3. **Concrete radial distribution feeder witness and strict SOC overestimation**: two-bus radial
   feeder `radialPVHCGrid` where exact nonconvex AC PVHC and flat-voltage QCAC (zero-slack and
   penalized with `1 / 2 < rho`) attain exact hosting capacity `0` at `radialNominalPVHCState`,
   whereas Jabr's SOC relaxation attains hosting capacity `1 > 0` at `radialSOCPVHCState ∉
   pvhcFeasibleSet radialPVHCGrid`.

## Main declarations

- `Papers.«arxiv-2501.05623».pvhcQCACObjective`, `Papers.«arxiv-2501.05623».IsPVHCQCACFeasible`,
  `Papers.«arxiv-2501.05623».pvhcQCACFeasibleSet`, `Papers.«arxiv-2501.05623».IsPVHCQCACOptimal`,
  `Papers.«arxiv-2501.05623».IsZeroSlackPVHCQCACFeasible`,
  `Papers.«arxiv-2501.05623».zeroSlackPVHCQCACFeasibleSet`,
  `Papers.«arxiv-2501.05623».IsZeroSlackPVHCQCACOptimal`,
  `Papers.«arxiv-2501.05623».IsPVHCSOCFeasible`, `Papers.«arxiv-2501.05623».pvhcSOCFeasibleSet`,
  `Papers.«arxiv-2501.05623».IsPVHCSOCOptimal`.
- `Papers.«arxiv-2501.05623».convex_pvhcQCACFeasibleSet`,
  `Papers.«arxiv-2501.05623».zeroSlackPVHCQCACFeasibleSet_subset_pvhcFeasibleSet`,
  `Papers.«arxiv-2501.05623».pvhcFeasibleSet_lifts_to_pvhcQCACFeasibleSet`,
  `Papers.«arxiv-2501.05623».pvhcFeasibleSet_subset_pvhcSOCFeasibleSet`,
  `Papers.«arxiv-2501.05623».exists_isPVHCSOCOptimal_of_nonempty`,
  `Papers.«arxiv-2501.05623».exists_isPVHCQCACOptimal_of_nonempty`.
- `Papers.«arxiv-2501.05623».flatVoltageRe`, `Papers.«arxiv-2501.05623».flatVoltageIm`,
  `Papers.«arxiv-2501.05623».isQCACVoltageApprox_flatVoltage_iff`,
  `Papers.«arxiv-2501.05623».slackSupNorm`,
  `Papers.«arxiv-2501.05623».totalSlack_antitone_of_isPVHCQCACOptimal`,
  `Papers.«arxiv-2501.05623».totalPVHostingCapacity_antitone_of_isPVHCQCACOptimal`.
- `Papers.«arxiv-2501.05623».radialFeederBaseGrid`, `Papers.«arxiv-2501.05623».radialPVHCGrid`,
  `Papers.«arxiv-2501.05623».radialNominalPVHCState`,
  `Papers.«arxiv-2501.05623».radialSOCPVHCState`,
  `Papers.«arxiv-2501.05623».strict_soc_overestimation_radialPVHCGrid`.

## Source correspondence

Formalizes Section IV.B (`\label{eq:pvhc_qcac}`, `\label{eq:pvhost_qcac_a}`, Figure 5
`\label{fig:pv_frontier}`, and Table III `\label{tab:pvhc_results}`, lines 601–648) together with
the flat-voltage `(4c)`–`(4g)` specializations of Section II.B (lines 216–250) in
`main.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2501_05623

/-! ### 1. QCAC-Approximated PV Hosting Capacity and Jabr SOC Relaxation Benchmark -/

section QCACAndSOCPVHC

variable {N G E : Type*}

/-- Penalized QCAC objective `pvhcObjective y + rho * totalSlack xi` for the approximated PV
hosting capacity problem. -/
def pvhcQCACObjective [Fintype N] [Fintype E]
    (rho : ℝ) (y : PVHCState N G E) (xi : QCACSlack N E) : ℝ :=
  pvhcObjective y + rho * totalSlack xi
lemma pvhcQCACObjective_def [Fintype N] [Fintype E] (rho : ℝ) :
    pvhcQCACObjective (N := N) (G := G) (E := E) rho =
      fun y xi ↦ pvhcObjective y + rho * totalSlack xi := rfl
@[simp, grind =] lemma pvhcQCACObjective_apply [Fintype N] [Fintype E]
    (rho : ℝ) (y : PVHCState N G E) (xi : QCACSlack N E) :
    pvhcQCACObjective rho y xi = pvhcObjective y + rho * totalSlack xi := rfl

/-- Real linear functional on `PVHCState N G E × QCACSlack N E` evaluating `pvhcQCACObjective`. -/
def pvhcQCACObjectiveLM [Fintype N] [Fintype E] (rho : ℝ) :
    (PVHCState N G E × QCACSlack N E) →ₗ[ℝ] ℝ where
  toFun p := pvhcQCACObjective rho p.1 p.2
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, pvhcQCACObjective_apply,
      pvhcObjective_eq_neg_totalPVHostingCapacity, totalPVHostingCapacity_add, totalSlack_add]
    ring
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, pvhcQCACObjective_apply,
      pvhcObjective_eq_neg_totalPVHostingCapacity, totalPVHostingCapacity_smul, totalSlack_smul,
      RingHom.id_apply, smul_eq_mul]
    ring
@[simp, grind =] lemma pvhcQCACObjectiveLM_apply [Fintype N] [Fintype E] (rho : ℝ)
    (p : PVHCState N G E × QCACSlack N E) :
    pvhcQCACObjectiveLM rho p = pvhcObjective p.1 + rho * totalSlack p.2 := rfl

/-- Joint continuity of `pvhcQCACObjective` on `PVHCState N G E × QCACSlack N E`. -/
@[fun_prop] theorem continuous_pvhcQCACObjective [Fintype N] [Fintype E] (rho : ℝ) :
    Continuous (fun p : PVHCState N G E × QCACSlack N E ↦ pvhcQCACObjective rho p.1 p.2) :=
  (continuous_pvhcObjective.comp continuous_fst).add
    (continuous_const.mul (continuous_totalSlack.comp continuous_snd))

/-- **Unconditional convexity of `pvhcQCACObjective` on `Set.univ`**: because `pvhcQCACObjective`
is a real linear functional of `(y, xi)`, it is convex on the entire ambient space for every
`rho : ℝ`. -/
theorem convexOn_univ_pvhcQCACObjective [Fintype N] [Fintype E] (rho : ℝ) :
    ConvexOn ℝ Set.univ
      (fun p : PVHCState N G E × QCACSlack N E ↦ pvhcQCACObjective rho p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b _ _ _ ↦ ?_⟩
  have hlin := (pvhcQCACObjectiveLM rho).map_add (a • p) (b • q)
  rw [(pvhcQCACObjectiveLM rho).map_smul, (pvhcQCACObjectiveLM rho).map_smul] at hlin
  simpa only [pvhcQCACObjectiveLM_apply, pvhcQCACObjective_apply, smul_eq_mul] using hlin.le

/-- Joint convexity of `pvhcQCACObjective` on any convex subset `S`. -/
theorem convexOn_pvhcQCACObjective [Fintype N] [Fintype E] (rho : ℝ)
    {S : Set (PVHCState N G E × QCACSlack N E)} (hS : Convex ℝ S) :
    ConvexOn ℝ S (fun p : PVHCState N G E × QCACSlack N E ↦ pvhcQCACObjective rho p.1 p.2) :=
  (convexOn_univ_pvhcQCACObjective rho).subset (Set.subset_univ S) hS

/-- Feasibility predicate for the QCAC-approximated PV hosting capacity problem around base nodal
voltages `(vBaseRe, vBaseIm)`. -/
def IsPVHCQCACFeasible [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (y : PVHCState N G E) (xi : QCACSlack N E) : Prop :=
  IsPVHCOperationalCore grid y ∧ IsQCACVoltageApprox grid.baseGrid vBaseRe vBaseIm y.ac xi
lemma isPVHCQCACFeasible_def [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsPVHCQCACFeasible grid vBaseRe vBaseIm = fun y xi ↦
      IsPVHCOperationalCore grid y ∧ IsQCACVoltageApprox grid.baseGrid vBaseRe vBaseIm y.ac xi :=
  rfl
@[simp, grind =] lemma isPVHCQCACFeasible_iff [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (y : PVHCState N G E) (xi : QCACSlack N E) :
    IsPVHCQCACFeasible grid vBaseRe vBaseIm y xi ↔
      IsPVHCOperationalCore grid y ∧ IsQCACVoltageApprox grid.baseGrid vBaseRe vBaseIm y.ac xi :=
  Iff.rfl

/-- Joint feasible region of the penalized QCAC PV hosting capacity problem. -/
def pvhcQCACFeasibleSet [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    Set (PVHCState N G E × QCACSlack N E) :=
  {p | IsPVHCQCACFeasible grid vBaseRe vBaseIm p.1 p.2}
lemma pvhcQCACFeasibleSet_def [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    pvhcQCACFeasibleSet grid vBaseRe vBaseIm =
      {p | IsPVHCQCACFeasible grid vBaseRe vBaseIm p.1 p.2} := rfl
@[simp, grind =] lemma mem_pvhcQCACFeasibleSet_iff [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (p : PVHCState N G E × QCACSlack N E) :
    p ∈ pvhcQCACFeasibleSet grid vBaseRe vBaseIm ↔
      IsPVHCQCACFeasible grid vBaseRe vBaseIm p.1 p.2 := Iff.rfl

/-- Global optimality predicate for the penalized QCAC PV hosting capacity problem. -/
def IsPVHCQCACOptimal [Fintype N] [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) (rho : ℝ)
    (yStar : PVHCState N G E) (xiStar : QCACSlack N E) : Prop :=
  (yStar, xiStar) ∈ pvhcQCACFeasibleSet grid vBaseRe vBaseIm ∧
    ∀ p ∈ pvhcQCACFeasibleSet grid vBaseRe vBaseIm,
      pvhcQCACObjective rho yStar xiStar ≤ pvhcQCACObjective rho p.1 p.2
lemma isPVHCQCACOptimal_def [Fintype N] [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) (rho : ℝ) :
    IsPVHCQCACOptimal grid vBaseRe vBaseIm rho = fun yStar xiStar ↦
      (yStar, xiStar) ∈ pvhcQCACFeasibleSet grid vBaseRe vBaseIm ∧
        ∀ p ∈ pvhcQCACFeasibleSet grid vBaseRe vBaseIm,
          pvhcQCACObjective rho yStar xiStar ≤ pvhcQCACObjective rho p.1 p.2 := rfl
@[simp, grind =] lemma isPVHCQCACOptimal_iff [Fintype N] [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) (rho : ℝ)
    (yStar : PVHCState N G E) (xiStar : QCACSlack N E) :
    IsPVHCQCACOptimal grid vBaseRe vBaseIm rho yStar xiStar ↔
      (yStar, xiStar) ∈ pvhcQCACFeasibleSet grid vBaseRe vBaseIm ∧
        ∀ p ∈ pvhcQCACFeasibleSet grid vBaseRe vBaseIm,
          pvhcQCACObjective rho yStar xiStar ≤ pvhcQCACObjective rho p.1 p.2 := Iff.rfl

/-- Equivalence between `IsPVHCQCACOptimal` and `IsLeast` on penalized objective values. -/
theorem isPVHCQCACOptimal_iff_isLeast [Fintype N] [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) (rho : ℝ)
    (yStar : PVHCState N G E) (xiStar : QCACSlack N E) :
    IsPVHCQCACOptimal grid vBaseRe vBaseIm rho yStar xiStar ↔
      (yStar, xiStar) ∈ pvhcQCACFeasibleSet grid vBaseRe vBaseIm ∧
        IsLeast ((fun p : PVHCState N G E × QCACSlack N E ↦ pvhcQCACObjective rho p.1 p.2) ''
          pvhcQCACFeasibleSet grid vBaseRe vBaseIm)
          (pvhcQCACObjective rho yStar xiStar) := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    exact ⟨hfeas, ⟨(yStar, xiStar), hfeas, rfl⟩, by rintro _ ⟨p, hp, rfl⟩; exact hmin p hp⟩
  · rintro ⟨hfeas, _, hlb⟩
    exact ⟨hfeas, fun p hp ↦ hlb ⟨p, hp, rfl⟩⟩

/-- Feasibility predicate for the zero-slack restriction `xi = 0` of QCAC PV hosting capacity. -/
def IsZeroSlackPVHCQCACFeasible [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) (y : PVHCState N G E) : Prop :=
  IsPVHCQCACFeasible grid vBaseRe vBaseIm y 0
lemma isZeroSlackPVHCQCACFeasible_def [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsZeroSlackPVHCQCACFeasible grid vBaseRe vBaseIm =
      fun y ↦ IsPVHCQCACFeasible grid vBaseRe vBaseIm y 0 := rfl
@[simp, grind =] lemma isZeroSlackPVHCQCACFeasible_iff_zero [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) (y : PVHCState N G E) :
    IsZeroSlackPVHCQCACFeasible grid vBaseRe vBaseIm y ↔
      IsPVHCQCACFeasible grid vBaseRe vBaseIm y 0 := Iff.rfl

/-- Feasible region of the zero-slack restriction of QCAC PV hosting capacity. -/
def zeroSlackPVHCQCACFeasibleSet [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) : Set (PVHCState N G E) :=
  {y | IsZeroSlackPVHCQCACFeasible grid vBaseRe vBaseIm y}
lemma zeroSlackPVHCQCACFeasibleSet_def [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    zeroSlackPVHCQCACFeasibleSet grid vBaseRe vBaseIm =
      {y | IsZeroSlackPVHCQCACFeasible grid vBaseRe vBaseIm y} := rfl
@[simp, grind =] lemma mem_zeroSlackPVHCQCACFeasibleSet_iff [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) (y : PVHCState N G E) :
    y ∈ zeroSlackPVHCQCACFeasibleSet grid vBaseRe vBaseIm ↔
      IsZeroSlackPVHCQCACFeasible grid vBaseRe vBaseIm y := Iff.rfl

/-- Global optimality predicate for the zero-slack restriction of QCAC PV hosting capacity. -/
def IsZeroSlackPVHCQCACOptimal [Fintype N] [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) (yStar : PVHCState N G E) : Prop :=
  yStar ∈ zeroSlackPVHCQCACFeasibleSet grid vBaseRe vBaseIm ∧
    ∀ y ∈ zeroSlackPVHCQCACFeasibleSet grid vBaseRe vBaseIm,
      pvhcObjective yStar ≤ pvhcObjective y
lemma isZeroSlackPVHCQCACOptimal_def [Fintype N] [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsZeroSlackPVHCQCACOptimal grid vBaseRe vBaseIm = fun yStar ↦
      yStar ∈ zeroSlackPVHCQCACFeasibleSet grid vBaseRe vBaseIm ∧
        ∀ y ∈ zeroSlackPVHCQCACFeasibleSet grid vBaseRe vBaseIm,
          pvhcObjective yStar ≤ pvhcObjective y := rfl
@[simp, grind =] lemma isZeroSlackPVHCQCACOptimal_iff [Fintype N] [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) (yStar : PVHCState N G E) :
    IsZeroSlackPVHCQCACOptimal grid vBaseRe vBaseIm yStar ↔
      yStar ∈ zeroSlackPVHCQCACFeasibleSet grid vBaseRe vBaseIm ∧
        ∀ y ∈ zeroSlackPVHCQCACFeasibleSet grid vBaseRe vBaseIm,
          pvhcObjective yStar ≤ pvhcObjective y := Iff.rfl

/-- Equivalence between `IsZeroSlackPVHCQCACOptimal` and maximizing `totalPVHostingCapacity`
over `zeroSlackPVHCQCACFeasibleSet`. -/
theorem isZeroSlackPVHCQCACOptimal_iff_max_hostingCapacity [Fintype N] [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) (yStar : PVHCState N G E) :
    IsZeroSlackPVHCQCACOptimal grid vBaseRe vBaseIm yStar ↔
      yStar ∈ zeroSlackPVHCQCACFeasibleSet grid vBaseRe vBaseIm ∧
        ∀ y ∈ zeroSlackPVHCQCACFeasibleSet grid vBaseRe vBaseIm,
          totalPVHostingCapacity y ≤ totalPVHostingCapacity yStar := by
  rw [isZeroSlackPVHCQCACOptimal_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [pvhcObjective_eq_neg_totalPVHostingCapacity, pvhcObjective_eq_neg_totalPVHostingCapacity,
    neg_le_neg_iff]

/-- Feasibility predicate for Jabr's second-order conic (`SOC`) relaxation of the PV hosting
capacity problem. -/
def IsPVHCSOCFeasible [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (y : PVHCState N G E) : Prop :=
  IsPVHCOperationalCore grid y ∧ IsSOCVoltageRelaxed grid.baseGrid y.ac
lemma isPVHCSOCFeasible_def [Fintype G] [Fintype E] (grid : PVHCGrid N G E) :
    IsPVHCSOCFeasible grid = fun y : PVHCState N G E ↦
      IsPVHCOperationalCore grid y ∧ IsSOCVoltageRelaxed grid.baseGrid y.ac := rfl
@[simp, grind =] lemma isPVHCSOCFeasible_iff [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (y : PVHCState N G E) :
    IsPVHCSOCFeasible grid y ↔
      IsPVHCOperationalCore grid y ∧ IsSOCVoltageRelaxed grid.baseGrid y.ac := Iff.rfl

/-- Feasible region of Jabr's second-order conic (`SOC`) relaxation of PV hosting capacity. -/
def pvhcSOCFeasibleSet [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) : Set (PVHCState N G E) := {y | IsPVHCSOCFeasible grid y}
lemma pvhcSOCFeasibleSet_def [Fintype G] [Fintype E] (grid : PVHCGrid N G E) :
    pvhcSOCFeasibleSet grid = {y | IsPVHCSOCFeasible grid y} := rfl
@[simp, grind =] lemma mem_pvhcSOCFeasibleSet_iff [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (y : PVHCState N G E) :
    y ∈ pvhcSOCFeasibleSet grid ↔ IsPVHCSOCFeasible grid y := Iff.rfl

/-- Global optimality predicate for Jabr's second-order conic (`SOC`) relaxation of the PV hosting
capacity problem. -/
def IsPVHCSOCOptimal [Fintype N] [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (ySOC : PVHCState N G E) : Prop :=
  ySOC ∈ pvhcSOCFeasibleSet grid ∧
    ∀ y ∈ pvhcSOCFeasibleSet grid, pvhcObjective ySOC ≤ pvhcObjective y
lemma isPVHCSOCOptimal_def [Fintype N] [Fintype G] [Fintype E] (grid : PVHCGrid N G E) :
    IsPVHCSOCOptimal grid = fun ySOC : PVHCState N G E ↦
      ySOC ∈ pvhcSOCFeasibleSet grid ∧
        ∀ y ∈ pvhcSOCFeasibleSet grid, pvhcObjective ySOC ≤ pvhcObjective y := rfl
@[simp, grind =] lemma isPVHCSOCOptimal_iff [Fintype N] [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (ySOC : PVHCState N G E) :
    IsPVHCSOCOptimal grid ySOC ↔
      ySOC ∈ pvhcSOCFeasibleSet grid ∧
        ∀ y ∈ pvhcSOCFeasibleSet grid, pvhcObjective ySOC ≤ pvhcObjective y := Iff.rfl

/-- Equivalence between `IsPVHCSOCOptimal` and maximizing `totalPVHostingCapacity` across
`pvhcSOCFeasibleSet grid`. -/
theorem isPVHCSOCOptimal_iff_max_hostingCapacity [Fintype N] [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (ySOC : PVHCState N G E) :
    IsPVHCSOCOptimal grid ySOC ↔
      ySOC ∈ pvhcSOCFeasibleSet grid ∧
        ∀ y ∈ pvhcSOCFeasibleSet grid,
          totalPVHostingCapacity y ≤ totalPVHostingCapacity ySOC := by
  rw [isPVHCSOCOptimal_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [pvhcObjective_eq_neg_totalPVHostingCapacity, pvhcObjective_eq_neg_totalPVHostingCapacity,
    neg_le_neg_iff]

/-- Equivalence between `IsPVHCSOCOptimal` and `IsGreatest` of `totalPVHostingCapacity` on
`pvhcSOCFeasibleSet grid`. -/
theorem isPVHCSOCOptimal_iff_isGreatest [Fintype N] [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (ySOC : PVHCState N G E) :
    IsPVHCSOCOptimal grid ySOC ↔
      ySOC ∈ pvhcSOCFeasibleSet grid ∧
        IsGreatest (totalPVHostingCapacity '' pvhcSOCFeasibleSet grid)
          (totalPVHostingCapacity ySOC) := by
  rw [isPVHCSOCOptimal_iff_max_hostingCapacity]
  constructor
  · rintro ⟨hfeas, hmax⟩
    exact ⟨hfeas, ⟨ySOC, hfeas, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax y hy⟩
  · rintro ⟨hfeas, _, hub⟩
    exact ⟨hfeas, fun y hy ↦ hub ⟨y, hy, rfl⟩⟩

/-! #### Convexity, closedness, zero-slack lower bound, lifting, and SOC upper bound -/

/-- **Joint convexity of `pvhcQCACFeasibleSet`**. -/
theorem convex_pvhcQCACFeasibleSet [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    Convex ℝ (pvhcQCACFeasibleSet grid vBaseRe vBaseIm) := by
  let L : (PVHCState N G E × QCACSlack N E) →ₗ[ℝ] (ACState N G E × QCACSlack N E) :=
    PVHCState.acLM.prodMap LinearMap.id
  have hset : pvhcQCACFeasibleSet grid vBaseRe vBaseIm =
      (LinearMap.fst ℝ (PVHCState N G E) (QCACSlack N E) ⁻¹' pvhcOperationalCoreSet grid) ∩
        (L ⁻¹' qcacVoltageApproxSet grid.baseGrid vBaseRe vBaseIm) := by ext p; simp [L]
  rw [hset]
  exact ((convex_pvhcOperationalCoreSet grid).linear_preimage _).inter
    ((convex_qcacVoltageApproxSet grid.baseGrid vBaseRe vBaseIm).linear_preimage L)

/-- **Closedness of `pvhcQCACFeasibleSet`**. -/
theorem isClosed_pvhcQCACFeasibleSet [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsClosed (pvhcQCACFeasibleSet grid vBaseRe vBaseIm) := by
  have hset : pvhcQCACFeasibleSet grid vBaseRe vBaseIm =
      (Prod.fst ⁻¹' pvhcOperationalCoreSet grid) ∩
        ((fun p : PVHCState N G E × QCACSlack N E ↦ (p.1.ac, p.2)) ⁻¹'
          qcacVoltageApproxSet grid.baseGrid vBaseRe vBaseIm) := by ext p; simp
  rw [hset]
  exact ((isClosed_pvhcOperationalCoreSet grid).preimage continuous_fst).inter
    ((isClosed_qcacVoltageApproxSet grid.baseGrid vBaseRe vBaseIm).preimage
      ((PVHCState.continuous_ac.comp continuous_fst).prodMk continuous_snd))

/-- **Convexity of `zeroSlackPVHCQCACFeasibleSet`**. -/
theorem convex_zeroSlackPVHCQCACFeasibleSet [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    Convex ℝ (zeroSlackPVHCQCACFeasibleSet grid vBaseRe vBaseIm) := by
  let ι : PVHCState N G E →ₗ[ℝ] (PVHCState N G E × QCACSlack N E) :=
    LinearMap.inl ℝ (PVHCState N G E) (QCACSlack N E)
  have hset : zeroSlackPVHCQCACFeasibleSet grid vBaseRe vBaseIm =
      ι ⁻¹' pvhcQCACFeasibleSet grid vBaseRe vBaseIm := by ext y; simp [ι]
  rw [hset]
  exact (convex_pvhcQCACFeasibleSet grid vBaseRe vBaseIm).linear_preimage ι

/-- **Closedness of `zeroSlackPVHCQCACFeasibleSet`**. -/
theorem isClosed_zeroSlackPVHCQCACFeasibleSet [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsClosed (zeroSlackPVHCQCACFeasibleSet grid vBaseRe vBaseIm) := by
  have hset : zeroSlackPVHCQCACFeasibleSet grid vBaseRe vBaseIm =
      (fun y : PVHCState N G E ↦ (y, (0 : QCACSlack N E))) ⁻¹'
        pvhcQCACFeasibleSet grid vBaseRe vBaseIm := by ext y; simp
  rw [hset]
  exact (isClosed_pvhcQCACFeasibleSet grid vBaseRe vBaseIm).preimage
    (continuous_id.prodMk continuous_const)

/-- **Convexity of `pvhcSOCFeasibleSet`**. -/
theorem convex_pvhcSOCFeasibleSet [Fintype G] [Fintype E] (grid : PVHCGrid N G E) :
    Convex ℝ (pvhcSOCFeasibleSet grid) := by
  have hset : pvhcSOCFeasibleSet grid =
      pvhcOperationalCoreSet grid ∩
        (PVHCState.acLM ⁻¹' socVoltageRelaxedSet grid.baseGrid) := by ext y; simp
  rw [hset]
  exact (convex_pvhcOperationalCoreSet grid).inter
    ((convex_socVoltageRelaxedSet grid.baseGrid).linear_preimage PVHCState.acLM)

/-- **Closedness of `pvhcSOCFeasibleSet`**. -/
theorem isClosed_pvhcSOCFeasibleSet [Fintype G] [Fintype E] (grid : PVHCGrid N G E) :
    IsClosed (pvhcSOCFeasibleSet grid) := by
  have hset : pvhcSOCFeasibleSet grid =
      pvhcOperationalCoreSet grid ∩
        (PVHCState.ac ⁻¹' socVoltageRelaxedSet grid.baseGrid) := by ext y; simp
  rw [hset]
  exact (isClosed_pvhcOperationalCoreSet grid).inter
    ((isClosed_socVoltageRelaxedSet grid.baseGrid).preimage PVHCState.continuous_ac)

/-- Voltage-only zero-slack exactness characterization: `IsQCACVoltageApprox` at zero slack holds
if and only if `IsExactVoltageLift` holds and nodal voltages equal `(vBaseRe, vBaseIm)`. -/
theorem isQCACVoltageApprox_zero_iff (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (x : ACState N G E) :
    IsQCACVoltageApprox grid vBaseRe vBaseIm x 0 ↔
      IsExactVoltageLift grid x ∧ x.vRe = vBaseRe ∧ x.vIm = vBaseIm := by
  rw [isQCACVoltageApprox_iff, isQCACDiagLower_iff, isQCACDiagUpper_iff, isQCACCosLower_iff,
    isQCACCosUpper_iff, isQCACSinUpper_iff, isQCACSinLower_iff, isExactVoltageLift_iff,
    isDiagVoltageLift_iff, isCosVoltageLift_iff, isSinVoltageLift_iff]
  constructor
  · rintro ⟨hdl, hdu, hcl, hcu, hsu, hsl, _⟩
    have hv : ∀ i : N, x.vRe i = vBaseRe i ∧ x.vIm i = vBaseIm i := by
      intro i
      have h1 := hdl i
      have h2 := hdu i
      simp only [QCACSlack.zero_xiCDiag, Pi.zero_apply, add_zero] at h2
      exact ⟨by nlinarith [sq_nonneg (x.vIm i - vBaseIm i)],
        by nlinarith [sq_nonneg (x.vRe i - vBaseRe i)]⟩
    have hvRe : x.vRe = vBaseRe := funext fun i ↦ (hv i).1
    have hvIm : x.vIm = vBaseIm := funext fun i ↦ (hv i).2
    refine ⟨⟨fun i ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩, hvRe, hvIm⟩
    · have h1 := hdl i; have h2 := hdu i
      simp only [QCACSlack.zero_xiCDiag, Pi.zero_apply, add_zero, hvRe, hvIm] at h1 h2
      rw [hvRe, hvIm]
      linarith [show 2 * (vBaseRe i * vBaseRe i + vBaseIm i * vBaseIm i) -
        (vBaseRe i ^ 2 + vBaseIm i ^ 2) = vBaseRe i ^ 2 + vBaseIm i ^ 2 from by ring]
    · have h1 := hcl e; have h2 := hcu e
      simp only [QCACSlack.zero_xiCBranch, Pi.zero_apply, zero_add, hvRe, hvIm] at h1 h2
      rw [hvRe, hvIm]
      linarith [show (vBaseRe (grid.busFrom e) + vBaseRe (grid.busTo e)) ^ 2 +
        (vBaseIm (grid.busFrom e) + vBaseIm (grid.busTo e)) ^ 2 -
        ((vBaseRe (grid.busFrom e) - vBaseRe (grid.busTo e)) ^ 2 +
        (vBaseIm (grid.busFrom e) - vBaseIm (grid.busTo e)) ^ 2) =
        4 * (vBaseRe (grid.busFrom e) * vBaseRe (grid.busTo e) +
          vBaseIm (grid.busFrom e) * vBaseIm (grid.busTo e)) from by ring]
    · have h1 := hsu e; have h2 := hsl e
      simp only [QCACSlack.zero_xiSBranch, Pi.zero_apply, zero_add, hvRe, hvIm] at h1 h2
      rw [hvRe, hvIm]
      linarith [show (vBaseRe (grid.busFrom e) - vBaseIm (grid.busTo e)) ^ 2 +
        (vBaseRe (grid.busTo e) + vBaseIm (grid.busFrom e)) ^ 2 -
        ((vBaseRe (grid.busFrom e) + vBaseIm (grid.busTo e)) ^ 2 +
        (vBaseRe (grid.busTo e) - vBaseIm (grid.busFrom e)) ^ 2) =
        -4 * (vBaseRe (grid.busFrom e) * vBaseIm (grid.busTo e) -
          vBaseRe (grid.busTo e) * vBaseIm (grid.busFrom e)) from by ring]
  · rintro ⟨⟨hdiag, hcos, hsin⟩, rfl, rfl⟩
    refine ⟨fun i ↦ (hdiag i).ge, fun i ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_,
      isQCACSlackNonneg_zero⟩
    · simp only [QCACSlack.zero_xiCDiag, Pi.zero_apply, add_zero]; rw [hdiag i]; ring_nf; rfl
    · simp only [QCACSlack.zero_xiCBranch, Pi.zero_apply, zero_add]; rw [hcos e]; ring_nf; rfl
    · simp only [QCACSlack.zero_xiCBranch, Pi.zero_apply, zero_add]; rw [hcos e]; ring_nf; rfl
    · simp only [QCACSlack.zero_xiSBranch, Pi.zero_apply, zero_add]; rw [hsin e]; ring_nf; rfl
    · simp only [QCACSlack.zero_xiSBranch, Pi.zero_apply, zero_add]; rw [hsin e]; ring_nf; rfl

/-- **Exact characterization of zero-slack QCAC-PVHC feasibility**: `y` is zero-slack QCAC
feasible around `(vBaseRe, vBaseIm)` if and only if `y` is exact PVHC-feasible and its nodal
voltages equal `(vBaseRe, vBaseIm)`. -/
theorem isZeroSlackPVHCQCACFeasible_iff [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) (y : PVHCState N G E) :
    IsZeroSlackPVHCQCACFeasible grid vBaseRe vBaseIm y ↔
      IsPVHCFeasible grid y ∧ y.ac.vRe = vBaseRe ∧ y.ac.vIm = vBaseIm := by
  rw [isZeroSlackPVHCQCACFeasible_iff_zero, isPVHCQCACFeasible_iff, isPVHCFeasible_iff,
    isQCACVoltageApprox_zero_iff]
  tauto

/-- Nonemptiness of `zeroSlackPVHCQCACFeasibleSet` holds if and only if the base nodal voltage
`(vBaseRe, vBaseIm)` admits an exact AC-feasible PV hosting capacity dispatch. -/
theorem nonempty_zeroSlackPVHCQCACFeasibleSet_iff [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    (zeroSlackPVHCQCACFeasibleSet grid vBaseRe vBaseIm).Nonempty ↔
      ∃ y ∈ pvhcFeasibleSet grid, y.ac.vRe = vBaseRe ∧ y.ac.vIm = vBaseIm := by
  simp only [Set.Nonempty, mem_zeroSlackPVHCQCACFeasibleSet_iff, isZeroSlackPVHCQCACFeasible_iff,
    mem_pvhcFeasibleSet_iff]

/-- **Zero-slack inner approximation**: `zeroSlackPVHCQCACFeasibleSet grid vBaseRe vBaseIm ⊆
pvhcFeasibleSet grid`. -/
theorem zeroSlackPVHCQCACFeasibleSet_subset_pvhcFeasibleSet [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    zeroSlackPVHCQCACFeasibleSet grid vBaseRe vBaseIm ⊆ pvhcFeasibleSet grid :=
  fun y hy ↦ ((isZeroSlackPVHCQCACFeasible_iff grid vBaseRe vBaseIm y).mp hy).1

/-- **Valid lower bound on maximum PV hosting capacity**: every zero-slack QCAC-feasible point
`y0` lower-bounds the maximum exact PV hosting capacity `totalPVHostingCapacity yStar`. -/
theorem totalPVHostingCapacity_le_of_isZeroSlackPVHCQCACFeasible [Fintype N] [Fintype G] [Fintype E]
    {grid : PVHCGrid N G E} {vBaseRe vBaseIm : N → ℝ} {y0 yStar : PVHCState N G E}
    (hy0 : y0 ∈ zeroSlackPVHCQCACFeasibleSet grid vBaseRe vBaseIm)
    (hOpt : IsPVHCOptimal grid yStar) :
    totalPVHostingCapacity y0 ≤ totalPVHostingCapacity yStar :=
  ((isPVHCOptimal_iff_max_hostingCapacity grid yStar).mp hOpt).2 y0
    (zeroSlackPVHCQCACFeasibleSet_subset_pvhcFeasibleSet grid vBaseRe vBaseIm hy0)

/-- Optimal zero-slack QCAC PV hosting capacity lower-bounds exact optimal PV hosting capacity. -/
theorem totalPVHostingCapacity_zeroSlackOpt_le_exactOpt [Fintype N] [Fintype G] [Fintype E]
    {grid : PVHCGrid N G E} {vBaseRe vBaseIm : N → ℝ} {yZero yStar : PVHCState N G E}
    (hZero : IsZeroSlackPVHCQCACOptimal grid vBaseRe vBaseIm yZero)
    (hOpt : IsPVHCOptimal grid yStar) :
    totalPVHostingCapacity yZero ≤ totalPVHostingCapacity yStar :=
  totalPVHostingCapacity_le_of_isZeroSlackPVHCQCACFeasible hZero.1 hOpt

/-- **Canonical slack lifting of exact PVHC into QCAC-PVHC**: every `y ∈ pvhcFeasibleSet grid`
lifts via `minimalQCACSlack grid.baseGrid vBaseRe vBaseIm y.ac` into
`pvhcQCACFeasibleSet grid vBaseRe vBaseIm`. -/
theorem pvhcFeasibleSet_lifts_to_pvhcQCACFeasibleSet [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) (vBaseRe vBaseIm : N → ℝ) {y : PVHCState N G E}
    (hy : y ∈ pvhcFeasibleSet grid) :
    (y, minimalQCACSlack grid.baseGrid vBaseRe vBaseIm y.ac) ∈
      pvhcQCACFeasibleSet grid vBaseRe vBaseIm :=
  ⟨hy.1, isQCACVoltageApprox_minimalQCACSlack grid.baseGrid vBaseRe vBaseIm
    fun i ↦ (((isExactVoltageLift_iff _ _).mp hy.2).1 i).ge⟩

/-- Nonemptiness of `pvhcFeasibleSet` guarantees nonemptiness of `pvhcQCACFeasibleSet` around
every base nodal voltage `(vBaseRe, vBaseIm)`. -/
theorem nonempty_pvhcQCACFeasibleSet_of_nonempty_pvhcFeasibleSet [Fintype G] [Fintype E]
    {grid : PVHCGrid N G E} (vBaseRe vBaseIm : N → ℝ) (hne : (pvhcFeasibleSet grid).Nonempty) :
    (pvhcQCACFeasibleSet grid vBaseRe vBaseIm).Nonempty := by
  obtain ⟨y, hy⟩ := hne
  exact ⟨_, pvhcFeasibleSet_lifts_to_pvhcQCACFeasibleSet grid vBaseRe vBaseIm hy⟩

/-- Every exact PVHC-feasible state is SOC-feasible for PV hosting capacity. -/
theorem IsPVHCFeasible.isPVHCSOCFeasible [Fintype G] [Fintype E]
    {grid : PVHCGrid N G E} {y : PVHCState N G E} (hy : IsPVHCFeasible grid y) :
    IsPVHCSOCFeasible grid y :=
  ⟨hy.1, hy.2.isSOCVoltageRelaxed⟩

/-- **SOC outer relaxation theorem for PV hosting capacity**: `pvhcFeasibleSet grid ⊆
pvhcSOCFeasibleSet grid`. -/
theorem pvhcFeasibleSet_subset_pvhcSOCFeasibleSet [Fintype G] [Fintype E]
    (grid : PVHCGrid N G E) :
    pvhcFeasibleSet grid ⊆ pvhcSOCFeasibleSet grid :=
  fun _ hy ↦ IsPVHCFeasible.isPVHCSOCFeasible hy

/-- **SOC infeasibility certificate for PV hosting capacity**. -/
theorem pvhcFeasibleSet_eq_empty_of_pvhcSOCFeasibleSet_eq_empty [Fintype G] [Fintype E]
    {grid : PVHCGrid N G E} (hempty : pvhcSOCFeasibleSet grid = ∅) :
    pvhcFeasibleSet grid = ∅ :=
  Set.eq_empty_of_subset (pvhcFeasibleSet_subset_pvhcSOCFeasibleSet grid) hempty

/-- **Valid upper bound (overestimation) property of SOC-PVHC**: any optimal solution `ySOC` of
Jabr's SOC relaxation upper-bounds `totalPVHostingCapacity yAC` for every exact AC PVHC-feasible
operating point `yAC`. -/
theorem totalPVHostingCapacity_le_of_isPVHCSOCOptimal [Fintype N] [Fintype G] [Fintype E]
    {grid : PVHCGrid N G E} {ySOC yAC : PVHCState N G E}
    (hSOC : IsPVHCSOCOptimal grid ySOC) (hAC : yAC ∈ pvhcFeasibleSet grid) :
    totalPVHostingCapacity yAC ≤ totalPVHostingCapacity ySOC :=
  ((isPVHCSOCOptimal_iff_max_hostingCapacity grid ySOC).mp hSOC).2 yAC
    (pvhcFeasibleSet_subset_pvhcSOCFeasibleSet grid hAC)

/-- Optimal SOC PV hosting capacity upper-bounds the exact optimal AC PV hosting capacity. -/
theorem totalPVHostingCapacity_acOpt_le_socOpt [Fintype N] [Fintype G] [Fintype E]
    {grid : PVHCGrid N G E} {ySOC yStar : PVHCState N G E}
    (hSOC : IsPVHCSOCOptimal grid ySOC) (hStar : IsPVHCOptimal grid yStar) :
    totalPVHostingCapacity yStar ≤ totalPVHostingCapacity ySOC :=
  totalPVHostingCapacity_le_of_isPVHCSOCOptimal hSOC hStar.1

/-- **SOC tightness global optimality certificate for PVHC**: if an optimal SOC solution `ySOC`
belongs to `pvhcFeasibleSet grid`, then `ySOC` is globally optimal for exact nonconvex AC PVHC. -/
theorem isPVHCOptimal_of_mem_pvhcFeasibleSet_of_isPVHCSOCOptimal [Fintype N] [Fintype G] [Fintype E]
    {grid : PVHCGrid N G E} {ySOC : PVHCState N G E}
    (hAC : ySOC ∈ pvhcFeasibleSet grid) (hSOC : IsPVHCSOCOptimal grid ySOC) :
    IsPVHCOptimal grid ySOC :=
  ⟨hAC, fun y hy ↦ hSOC.2 y (pvhcFeasibleSet_subset_pvhcSOCFeasibleSet grid hy)⟩

/-- **Unconditional global attainment of SOC-PVHC**: whenever `pvhcSOCFeasibleSet grid` is
nonempty, an optimal SOC PV hosting capacity solution exists unconditionally. -/
theorem exists_isPVHCSOCOptimal_of_nonempty [Fintype N] [Fintype G] [Fintype E]
    {grid : PVHCGrid N G E} (hne : (pvhcSOCFeasibleSet grid).Nonempty) :
    ∃ ySOC : PVHCState N G E, IsPVHCSOCOptimal grid ySOC := by
  let S0 : Set (PVHCState N G E) :=
    pvhcSOCFeasibleSet grid ∩ {y : PVHCState N G E | y.ac.vRe = 0 ∧ y.ac.vIm = 0}
  have hS0_closed : IsClosed S0 :=
    (isClosed_pvhcSOCFeasibleSet grid).inter
      ((isClosed_eq (ACState.continuous_vRe.comp PVHCState.continuous_ac) continuous_const).inter
       (isClosed_eq (ACState.continuous_vIm.comp PVHCState.continuous_ac) continuous_const))
  let bg := grid.baseGrid
  let cBnd : E → ℝ := fun e ↦ |bg.vMax (bg.busFrom e) * bg.vMax (bg.busTo e)|
  have hS0_compact : IsCompact S0 := by
    refine (isCompact_pvhcStateBox grid cBnd).of_isClosed_subset hS0_closed
      fun y ⟨hy, hvRe, hvIm⟩ ↦ mem_pvhcStateBox_of_core hy.1 (fun e ↦ ?_) fun i ↦ ?_
    · refine mem_Icc_neg_abs_of_sq_add_sq_le_pvhc ?_
      have hvmag := ((isBranchOperationalCore_iff _ _).mp
        ((isReactiveOperationalCore_iff _ _).mp hy.1.1).2).2.2.1
      have hmul := mul_le_mul (hvmag (bg.busFrom e)).2 (hvmag (bg.busTo e)).2
        (hy.2.1 (bg.busTo e)) (sq_nonneg _)
      have hcb : cBnd e ^ 2 = bg.vMax (bg.busFrom e) ^ 2 * bg.vMax (bg.busTo e) ^ 2 := by
        dsimp only [cBnd]; rw [sq_abs, mul_pow]
      linarith [hy.2.2 e, hmul, hcb]
    · exact ⟨⟨by rw [hvRe]; simp [abs_nonneg], by rw [hvRe]; simp [abs_nonneg]⟩,
       ⟨by rw [hvIm]; simp [abs_nonneg], by rw [hvIm]; simp [abs_nonneg]⟩⟩
  have hproj : ∀ y ∈ pvhcSOCFeasibleSet grid,
      (⟨{ y.ac with vRe := 0, vIm := 0 }, y.pPv⟩ : PVHCState N G E) ∈ S0 := by
    rintro y ⟨⟨hrc, hbal, hpv, hnr⟩, hsoc⟩
    exact ⟨⟨⟨hrc, hbal, hpv, hnr⟩, hsoc⟩, rfl, rfl⟩
  obtain ⟨y0, hy0⟩ := hne
  obtain ⟨ySOC, hySOC, hmin⟩ :=
    hS0_compact.exists_isMinOn ⟨_, hproj y0 hy0⟩ continuous_pvhcObjective.continuousOn
  refine ⟨ySOC, hySOC.1, fun y hy ↦ ?_⟩
  simpa [pvhcObjective_apply] using hmin (hproj y hy)

private lemma abs_qcac_bilinear_le {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (h1 : |a₁| ≤ c₁) (h2 : |a₂| ≤ c₂) :
    |2 * (a₁ + a₂) * (b₁ + b₂)| ≤ 2 * (c₁ + c₂) * (|b₁| + |b₂|) ∧
    |2 * (a₁ - a₂) * (b₁ - b₂)| ≤ 2 * (c₁ + c₂) * (|b₁| + |b₂|) := by
  have hle1 : |a₁ + a₂| ≤ c₁ + c₂ := (abs_add_le a₁ a₂).trans (add_le_add h1 h2)
  have hle2 : |a₁ - a₂| ≤ c₁ + c₂ := (abs_sub_le a₁ 0 a₂).trans (by
    simpa only [sub_zero, zero_sub, abs_neg] using add_le_add h1 h2)
  have hble1 : |b₁ + b₂| ≤ |b₁| + |b₂| := abs_add_le b₁ b₂
  have hble2 : |b₁ - b₂| ≤ |b₁| + |b₂| := (abs_sub_le b₁ 0 b₂).trans (by simp)
  constructor
  · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 (by norm_num)) hble1 (abs_nonneg _)
      (by linarith [abs_nonneg a₁, abs_nonneg a₂])
  · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hle2 (by norm_num)) hble2 (abs_nonneg _)
      (by linarith [abs_nonneg a₁, abs_nonneg a₂])

/-- **Global attainment of penalized QCAC-PVHC for strictly positive penalty `0 < rho`**:
whenever `pvhcQCACFeasibleSet` is nonempty and `0 < rho`, an optimal `(yStar, xiStar)` exists
unconditionally. -/
theorem exists_isPVHCQCACOptimal_of_nonempty [Fintype N] [Fintype G] [Fintype E]
    {grid : PVHCGrid N G E} {vBaseRe vBaseIm : N → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hne : (pvhcQCACFeasibleSet grid vBaseRe vBaseIm).Nonempty) :
    ∃ yStar : PVHCState N G E, ∃ xiStar : QCACSlack N E,
      IsPVHCQCACOptimal grid vBaseRe vBaseIm rho yStar xiStar := by
  obtain ⟨⟨y0, xi0⟩, hp0⟩ := hne
  let obj0 : ℝ := pvhcQCACObjective rho y0 xi0
  let S : Set (PVHCState N G E × QCACSlack N E) :=
    pvhcQCACFeasibleSet grid vBaseRe vBaseIm ∩
      {p | pvhcQCACObjective rho p.1 p.2 ≤ obj0}
  have hS_closed : IsClosed S :=
    (isClosed_pvhcQCACFeasibleSet grid vBaseRe vBaseIm).inter
      (isClosed_le (continuous_pvhcQCACObjective rho) continuous_const)
  let bg := grid.baseGrid
  let M : ℝ := (obj0 + ∑ i : N, grid.pPvMax i) / rho
  let cBnd : E → ℝ := fun e ↦
    |(1 / 4 : ℝ) * (M + 4 * (|bg.vMax (bg.busFrom e)| + |bg.vMax (bg.busTo e)|) *
      (|vBaseRe (bg.busFrom e)| + |vBaseRe (bg.busTo e)| +
        |vBaseIm (bg.busFrom e)| + |vBaseIm (bg.busTo e)|))|
  let boxXi : Set (QCACSlackCoord N E) :=
    (Set.univ.pi fun _ : N ↦ Set.Icc (0 : ℝ) M) ×ˢ
    ((Set.univ.pi fun _ : E ↦ Set.Icc (0 : ℝ) M) ×ˢ
      (Set.univ.pi fun _ : E ↦ Set.Icc (0 : ℝ) M))
  have hbox_xi : IsCompact ((QCACSlack.homeomorph N E).symm '' boxXi) :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        (isCompact_univ_pi fun _ ↦ isCompact_Icc))).image
      (QCACSlack.homeomorph N E).symm.continuous
  have hS_compact : IsCompact S := by
    refine ((isCompact_pvhcStateBox grid cBnd).prod hbox_xi).of_isClosed_subset hS_closed ?_
    rintro ⟨y, xi⟩ ⟨⟨hcore, hdl, _, hcl, hcu, hsu, hsl, hnn⟩, hobj⟩
    have hvmag := ((isBranchOperationalCore_iff _ _).mp
      ((isReactiveOperationalCore_iff _ _).mp hcore.1).2).2.2.1
    have hv_bnd : ∀ i : N, y.ac.vRe i ∈ Set.Icc (-|bg.vMax i|) |bg.vMax i| ∧
        y.ac.vIm i ∈ Set.Icc (-|bg.vMax i|) |bg.vMax i| := fun i ↦
      mem_Icc_neg_abs_of_sq_add_sq_le_pvhc (by linarith [hdl i, (hvmag i).2])
    have hpv_max := (totalPVHostingCapacity_mem_Icc_of_isPVGenBounded hcore.2.2.1).2
    have htot_le : totalSlack xi ≤ M := by
      have h1 : rho * totalSlack xi ≤ obj0 + ∑ i : N, grid.pPvMax i := by
        simp only [pvhcQCACObjective_apply, pvhcObjective_eq_neg_totalPVHostingCapacity] at hobj
        change -totalPVHostingCapacity y + rho * totalSlack xi ≤ obj0 at hobj
        change totalPVHostingCapacity y ≤ ∑ i : N, grid.pPvMax i at hpv_max
        linarith
      exact (le_div_iff₀' hrho).mpr h1
    have hxi_diag : ∀ i : N, xi.xiCDiag i ≤ M := fun i ↦ by
      have hsum1 := Finset.single_le_sum (fun j _ ↦ hnn.1 j) (Finset.mem_univ i)
      have hsum2 : 0 ≤ ∑ e : E, (xi.xiCBranch e + xi.xiSBranch e) :=
        Finset.sum_nonneg fun e _ ↦ add_nonneg (hnn.2.1 e) (hnn.2.2 e)
      rw [totalSlack_apply] at htot_le; linarith
    have hxi_c : ∀ e : E, xi.xiCBranch e ≤ M := fun e ↦ by
      have hsum1 : 0 ≤ ∑ j : N, xi.xiCDiag j := Finset.sum_nonneg fun j _ ↦ hnn.1 j
      have hsum2 := Finset.single_le_sum (fun f _ ↦ add_nonneg (hnn.2.1 f) (hnn.2.2 f))
        (Finset.mem_univ e)
      rw [totalSlack_apply] at htot_le; linarith [hnn.2.2 e]
    have hxi_s : ∀ e : E, xi.xiSBranch e ≤ M := fun e ↦ by
      have hsum1 : 0 ≤ ∑ j : N, xi.xiCDiag j := Finset.sum_nonneg fun j _ ↦ hnn.1 j
      have hsum2 := Finset.single_le_sum (fun f _ ↦ add_nonneg (hnn.2.1 f) (hnn.2.2 f))
        (Finset.mem_univ e)
      rw [totalSlack_apply] at htot_le; linarith [hnn.2.1 e]
    refine ⟨mem_pvhcStateBox_of_core hcore (fun e ↦ ?_) hv_bnd,
      ⟨QCACSlack.homeomorph N E xi, ⟨fun i _ ↦ ⟨hnn.1 i, hxi_diag i⟩,
        fun e _ ↦ ⟨hnn.2.1 e, hxi_c e⟩, fun e _ ↦ ⟨hnn.2.2 e, hxi_s e⟩⟩,
        (QCACSlack.homeomorph N E).symm_apply_apply xi⟩⟩
    have hvRe_abs : ∀ i : N, |y.ac.vRe i| ≤ |bg.vMax i| := fun i ↦ abs_le.mpr (hv_bnd i).1
    have hvIm_abs : ∀ i : N, |y.ac.vIm i| ≤ |bg.vMax i| := fun i ↦ abs_le.mpr (hv_bnd i).2
    let i := bg.busFrom e
    let j := bg.busTo e
    let K : ℝ := 2 * (|bg.vMax i| + |bg.vMax j|) *
      (|vBaseRe i| + |vBaseRe j| + |vBaseIm i| + |vBaseIm j|)
    have hc1 := abs_qcac_bilinear_le (b₁ := vBaseRe i) (b₂ := vBaseRe j)
      (hvRe_abs i) (hvRe_abs j)
    have hc2 := abs_qcac_bilinear_le (b₁ := vBaseIm i) (b₂ := vBaseIm j)
      (hvIm_abs i) (hvIm_abs j)
    have hs1 := abs_qcac_bilinear_le (b₁ := vBaseRe i) (b₂ := vBaseIm j)
      (hvRe_abs i) (hvIm_abs j)
    have hs2 := abs_qcac_bilinear_le (b₁ := vBaseRe j) (b₂ := vBaseIm i)
      (hvRe_abs j) (hvIm_abs i)
    have hcl_e := hcl e; have hcu_e := hcu e; have hsu_e := hsu e; have hsl_e := hsl e
    have hcb : -(cBnd e) ≤ y.ac.cBranch e ∧ y.ac.cBranch e ≤ cBnd e := by
      have h4_hi : 4 * y.ac.cBranch e ≤ M + 2 * K := by
        have hlin : 4 * y.ac.cBranch e ≤ xi.xiCBranch e +
            2 * (y.ac.vRe i + y.ac.vRe j) * (vBaseRe i + vBaseRe j) +
            2 * (y.ac.vIm i + y.ac.vIm j) * (vBaseIm i + vBaseIm j) := by
          have hsq1 : 0 ≤ (y.ac.vRe i - y.ac.vRe j) ^ 2 + (y.ac.vIm i - y.ac.vIm j) ^ 2 :=
            add_nonneg (sq_nonneg _) (sq_nonneg _)
          have hsq2 : 0 ≤ (vBaseRe i + vBaseRe j) ^ 2 + (vBaseIm i + vBaseIm j) ^ 2 :=
            add_nonneg (sq_nonneg _) (sq_nonneg _)
          change (y.ac.vRe i - y.ac.vRe j) ^ 2 + (y.ac.vIm i - y.ac.vIm j) ^ 2 +
            4 * y.ac.cBranch e ≤ xi.xiCBranch e +
            2 * (y.ac.vRe i + y.ac.vRe j) * (vBaseRe i + vBaseRe j) +
            2 * (y.ac.vIm i + y.ac.vIm j) * (vBaseIm i + vBaseIm j) -
            ((vBaseRe i + vBaseRe j) ^ 2 + (vBaseIm i + vBaseIm j) ^ 2) at hcu_e
          linarith
        have hb1 := (le_abs_self _).trans hc1.1
        have hb2 := (le_abs_self _).trans hc2.1
        have hxi := hxi_c e
        have hK : 2 * (|bg.vMax i| + |bg.vMax j|) * (|vBaseRe i| + |vBaseRe j|) +
            2 * (|bg.vMax i| + |bg.vMax j|) * (|vBaseIm i| + |vBaseIm j|) ≤ 2 * K := by
          dsimp only [K]; linarith [mul_nonneg (add_nonneg (abs_nonneg (bg.vMax i))
            (abs_nonneg (bg.vMax j))) (add_nonneg (add_nonneg (abs_nonneg (vBaseRe i))
            (abs_nonneg (vBaseRe j))) (add_nonneg (abs_nonneg (vBaseIm i))
            (abs_nonneg (vBaseIm j))))]
        linarith
      have h4_lo : -(4 * y.ac.cBranch e) ≤ M + 2 * K := by
        have hlin : -(4 * y.ac.cBranch e) ≤ xi.xiCBranch e +
            2 * (y.ac.vRe i - y.ac.vRe j) * (vBaseRe i - vBaseRe j) +
            2 * (y.ac.vIm i - y.ac.vIm j) * (vBaseIm i - vBaseIm j) := by
          have hsq1 : 0 ≤ (y.ac.vRe i + y.ac.vRe j) ^ 2 + (y.ac.vIm i + y.ac.vIm j) ^ 2 :=
            add_nonneg (sq_nonneg _) (sq_nonneg _)
          have hsq2 : 0 ≤ (vBaseRe i - vBaseRe j) ^ 2 + (vBaseIm i - vBaseIm j) ^ 2 :=
            add_nonneg (sq_nonneg _) (sq_nonneg _)
          change (y.ac.vRe i + y.ac.vRe j) ^ 2 + (y.ac.vIm i + y.ac.vIm j) ^ 2 -
            4 * y.ac.cBranch e ≤ xi.xiCBranch e +
            2 * (y.ac.vRe i - y.ac.vRe j) * (vBaseRe i - vBaseRe j) +
            2 * (y.ac.vIm i - y.ac.vIm j) * (vBaseIm i - vBaseIm j) -
            ((vBaseRe i - vBaseRe j) ^ 2 + (vBaseIm i - vBaseIm j) ^ 2) at hcl_e
          linarith
        have hb1 := (le_abs_self _).trans hc1.2
        have hb2 := (le_abs_self _).trans hc2.2
        have hxi := hxi_c e
        have hK : 2 * (|bg.vMax i| + |bg.vMax j|) * (|vBaseRe i| + |vBaseRe j|) +
            2 * (|bg.vMax i| + |bg.vMax j|) * (|vBaseIm i| + |vBaseIm j|) ≤ 2 * K := by
          dsimp only [K]; linarith [mul_nonneg (add_nonneg (abs_nonneg (bg.vMax i))
            (abs_nonneg (bg.vMax j))) (add_nonneg (add_nonneg (abs_nonneg (vBaseRe i))
            (abs_nonneg (vBaseRe j))) (add_nonneg (abs_nonneg (vBaseIm i))
            (abs_nonneg (vBaseIm j))))]
        linarith
      have hle_c : |y.ac.cBranch e| ≤ (1 / 4 : ℝ) * (M + 2 * K) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hcb_eq : (1 / 4 : ℝ) * (M + 2 * K) ≤ cBnd e := by
        have heq : (1 / 4 : ℝ) * (M + 2 * K) = (1 / 4 : ℝ) * (M + 4 * (|bg.vMax (bg.busFrom e)| +
            |bg.vMax (bg.busTo e)|) * (|vBaseRe (bg.busFrom e)| + |vBaseRe (bg.busTo e)| +
            |vBaseIm (bg.busFrom e)| + |vBaseIm (bg.busTo e)|)) := by dsimp only [K, i, j]; ring
        rw [heq]; exact le_abs_self _
      exact abs_le.mp (hle_c.trans hcb_eq)
    have hsb : -(cBnd e) ≤ y.ac.sBranch e ∧ y.ac.sBranch e ≤ cBnd e := by
      have h4_hi : 4 * y.ac.sBranch e ≤ M + 2 * K := by
        have hlin : 4 * y.ac.sBranch e ≤ xi.xiSBranch e +
            2 * (y.ac.vRe i + y.ac.vIm j) * (vBaseRe i + vBaseIm j) +
            2 * (y.ac.vRe j - y.ac.vIm i) * (vBaseRe j - vBaseIm i) := by
          have hsq1 : 0 ≤ (y.ac.vRe i - y.ac.vIm j) ^ 2 + (y.ac.vRe j + y.ac.vIm i) ^ 2 :=
            add_nonneg (sq_nonneg _) (sq_nonneg _)
          have hsq2 : 0 ≤ (vBaseRe i + vBaseIm j) ^ 2 + (vBaseRe j - vBaseIm i) ^ 2 :=
            add_nonneg (sq_nonneg _) (sq_nonneg _)
          change (y.ac.vRe i - y.ac.vIm j) ^ 2 + (y.ac.vRe j + y.ac.vIm i) ^ 2 +
            4 * y.ac.sBranch e ≤ xi.xiSBranch e +
            2 * (y.ac.vRe i + y.ac.vIm j) * (vBaseRe i + vBaseIm j) +
            2 * (y.ac.vRe j - y.ac.vIm i) * (vBaseRe j - vBaseIm i) -
            ((vBaseRe i + vBaseIm j) ^ 2 + (vBaseRe j - vBaseIm i) ^ 2) at hsu_e
          linarith
        have hb1 := (le_abs_self _).trans hs1.1
        have hb2 := (le_abs_self _).trans hs2.2
        have hxi := hxi_s e
        have hK : 2 * (|bg.vMax j| + |bg.vMax i|) * (|vBaseRe j| + |vBaseIm i|) +
            2 * (|bg.vMax i| + |bg.vMax j|) * (|vBaseRe i| + |vBaseIm j|) ≤ 2 * K := by
          dsimp only [K]; linarith [mul_nonneg (add_nonneg (abs_nonneg (bg.vMax i))
            (abs_nonneg (bg.vMax j))) (add_nonneg (add_nonneg (abs_nonneg (vBaseRe i))
            (abs_nonneg (vBaseRe j))) (add_nonneg (abs_nonneg (vBaseIm i))
            (abs_nonneg (vBaseIm j))))]
        linarith
      have h4_lo : -(4 * y.ac.sBranch e) ≤ M + 2 * K := by
        have hlin : -(4 * y.ac.sBranch e) ≤ xi.xiSBranch e +
            2 * (y.ac.vRe i - y.ac.vIm j) * (vBaseRe i - vBaseIm j) +
            2 * (y.ac.vRe j + y.ac.vIm i) * (vBaseRe j + vBaseIm i) := by
          have hsq1 : 0 ≤ (y.ac.vRe i + y.ac.vIm j) ^ 2 + (y.ac.vRe j - y.ac.vIm i) ^ 2 :=
            add_nonneg (sq_nonneg _) (sq_nonneg _)
          have hsq2 : 0 ≤ (vBaseRe i - vBaseIm j) ^ 2 + (vBaseRe j + vBaseIm i) ^ 2 :=
            add_nonneg (sq_nonneg _) (sq_nonneg _)
          change (y.ac.vRe i + y.ac.vIm j) ^ 2 + (y.ac.vRe j - y.ac.vIm i) ^ 2 -
            4 * y.ac.sBranch e ≤ xi.xiSBranch e +
            2 * (y.ac.vRe i - y.ac.vIm j) * (vBaseRe i - vBaseIm j) +
            2 * (y.ac.vRe j + y.ac.vIm i) * (vBaseRe j + vBaseIm i) -
            ((vBaseRe i - vBaseIm j) ^ 2 + (vBaseRe j + vBaseIm i) ^ 2) at hsl_e
          linarith
        have hb1 := (le_abs_self _).trans hs1.2
        have hb2 := (le_abs_self _).trans hs2.1
        have hxi := hxi_s e
        have hK : 2 * (|bg.vMax j| + |bg.vMax i|) * (|vBaseRe j| + |vBaseIm i|) +
            2 * (|bg.vMax i| + |bg.vMax j|) * (|vBaseRe i| + |vBaseIm j|) ≤ 2 * K := by
          dsimp only [K]; linarith [mul_nonneg (add_nonneg (abs_nonneg (bg.vMax i))
            (abs_nonneg (bg.vMax j))) (add_nonneg (add_nonneg (abs_nonneg (vBaseRe i))
            (abs_nonneg (vBaseRe j))) (add_nonneg (abs_nonneg (vBaseIm i))
            (abs_nonneg (vBaseIm j))))]
        linarith
      have hle_s : |y.ac.sBranch e| ≤ (1 / 4 : ℝ) * (M + 2 * K) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hcb_eq : (1 / 4 : ℝ) * (M + 2 * K) ≤ cBnd e := by
        have heq : (1 / 4 : ℝ) * (M + 2 * K) = (1 / 4 : ℝ) * (M + 4 * (|bg.vMax (bg.busFrom e)| +
            |bg.vMax (bg.busTo e)|) * (|vBaseRe (bg.busFrom e)| + |vBaseRe (bg.busTo e)| +
            |vBaseIm (bg.busFrom e)| + |vBaseIm (bg.busTo e)|)) := by dsimp only [K, i, j]; ring
        rw [heq]; exact le_abs_self _
      exact abs_le.mp (hle_s.trans hcb_eq)
    exact ⟨hcb, hsb⟩
  obtain ⟨⟨yStar, xiStar⟩, hyStar, hmin⟩ :=
    hS_compact.exists_isMinOn ⟨(y0, xi0), hp0, show pvhcQCACObjective rho y0 xi0 ≤ obj0 from le_rfl⟩
      (continuous_pvhcQCACObjective rho).continuousOn
  refine ⟨yStar, xiStar, hyStar.1, fun p hp ↦ ?_⟩
  by_cases hle : pvhcQCACObjective rho p.1 p.2 ≤ obj0
  · exact hmin ⟨hp, hle⟩
  · exact hyStar.2.trans (le_of_not_ge hle)

end QCACAndSOCPVHC

/-! ### 2. Flat Voltage Convexification Specialization and Penalty Trade-Off Frontier -/

section FlatVoltageAndFrontier

variable {N G E : Type*}

/-- Nominal flat voltage real part `V_i^re = 1` across all buses `i : N`. -/
def flatVoltageRe (N : Type*) : N → ℝ := fun _ ↦ 1
lemma flatVoltageRe_def : flatVoltageRe N = fun _ ↦ 1 := rfl
@[simp, grind =] lemma flatVoltageRe_apply (i : N) : flatVoltageRe N i = 1 := rfl

/-- Nominal flat voltage imaginary part `V_i^im = 0` across all buses `i : N`. -/
def flatVoltageIm (N : Type*) : N → ℝ := fun _ ↦ 0
lemma flatVoltageIm_def : flatVoltageIm N = fun _ ↦ 0 := rfl
@[simp, grind =] lemma flatVoltageIm_apply (i : N) : flatVoltageIm N i = 0 := rfl

/-- Simplified diagonal upper inequality `(4c)` at the flat voltage base point `(1, 0)`:
`c_{ii} ≤ 2 v_i^re - 1 + ξ_i^c`. -/
theorem isQCACDiagUpper_flatVoltage_iff (x : ACState N G E) (xi : QCACSlack N E) :
    IsQCACDiagUpper (flatVoltageRe N) (flatVoltageIm N) x xi ↔
      ∀ i : N, x.cDiag i ≤ 2 * x.vRe i - 1 + xi.xiCDiag i := by
  rw [isQCACDiagUpper_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [flatVoltageRe_apply, flatVoltageIm_apply, one_mul, zero_mul, add_zero, one_pow,
    zero_pow (by decide : 2 ≠ 0)]

/-- Simplified cosine lower inequality `(4d)` at the flat voltage base point `(1, 0)`:
`(v_i^re + v_j^re)^2 + (v_i^im + v_j^im)^2 - 4 c_{ij} ≤ ξ_{ij}^c`. -/
theorem isQCACCosLower_flatVoltage_iff (grid : PowerGrid N G E)
    (x : ACState N G E) (xi : QCACSlack N E) :
    IsQCACCosLower grid (flatVoltageRe N) (flatVoltageIm N) x xi ↔
      ∀ e : E,
        (x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) ^ 2 +
          (x.vIm (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 - 4 * x.cBranch e ≤
        xi.xiCBranch e := by
  rw [isQCACCosLower_iff]
  refine forall_congr' fun e ↦ ?_
  simp only [flatVoltageRe_apply, flatVoltageIm_apply, sub_self, mul_zero, add_zero, zero_pow
    (by decide : 2 ≠ 0), sub_zero]

/-- Simplified cosine upper inequality `(4e)` at the flat voltage base point `(1, 0)`:
`(v_i^re - v_j^re)^2 + (v_i^im - v_j^im)^2 + 4 c_{ij} ≤ ξ_{ij}^c + 4(v_i^re + v_j^re) - 4`. -/
theorem isQCACCosUpper_flatVoltage_iff (grid : PowerGrid N G E)
    (x : ACState N G E) (xi : QCACSlack N E) :
    IsQCACCosUpper grid (flatVoltageRe N) (flatVoltageIm N) x xi ↔
      ∀ e : E,
        (x.vRe (grid.busFrom e) - x.vRe (grid.busTo e)) ^ 2 +
          (x.vIm (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 + 4 * x.cBranch e ≤
        xi.xiCBranch e + 4 * (x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) - 4 := by
  rw [isQCACCosUpper_iff]
  refine forall_congr' fun e ↦ ?_
  simp only [flatVoltageRe_apply, flatVoltageIm_apply, add_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero]
  constructor <;> intro h <;> linarith

/-- Simplified sine upper inequality `(4f)` at the flat voltage base point `(1, 0)`:
`(v_i^re - v_j^im)^2 + (v_j^re + v_i^im)^2 + 4 s_{ij} ≤
ξ_{ij}^s + 2(v_i^re + v_j^im) + 2(v_j^re - v_i^im) - 2`. -/
theorem isQCACSinUpper_flatVoltage_iff (grid : PowerGrid N G E)
    (x : ACState N G E) (xi : QCACSlack N E) :
    IsQCACSinUpper grid (flatVoltageRe N) (flatVoltageIm N) x xi ↔
      ∀ e : E,
        (x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 +
          (x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) ^ 2 + 4 * x.sBranch e ≤
        xi.xiSBranch e + 2 * (x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) +
          2 * (x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) - 2 := by
  rw [isQCACSinUpper_iff]
  refine forall_congr' fun e ↦ ?_
  simp only [flatVoltageRe_apply, flatVoltageIm_apply, add_zero, sub_zero, mul_one, one_pow]
  norm_num

/-- Simplified sine lower inequality `(4g)` at the flat voltage base point `(1, 0)`:
`(v_i^re + v_j^im)^2 + (v_j^re - v_i^im)^2 - 4 s_{ij} ≤
ξ_{ij}^s + 2(v_i^re - v_j^im) + 2(v_j^re + v_i^im) - 2`. -/
theorem isQCACSinLower_flatVoltage_iff (grid : PowerGrid N G E)
    (x : ACState N G E) (xi : QCACSlack N E) :
    IsQCACSinLower grid (flatVoltageRe N) (flatVoltageIm N) x xi ↔
      ∀ e : E,
        (x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 +
          (x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) ^ 2 - 4 * x.sBranch e ≤
        xi.xiSBranch e + 2 * (x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) +
          2 * (x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) - 2 := by
  rw [isQCACSinLower_iff]
  refine forall_congr' fun e ↦ ?_
  simp only [flatVoltageRe_apply, flatVoltageIm_apply, sub_zero, add_zero, mul_one, one_pow]
  norm_num

/-- Combined flat-voltage specialization of the full QCAC voltage convexification bundle
`(4b)`–`(4j)`. -/
theorem isQCACVoltageApprox_flatVoltage_iff (grid : PowerGrid N G E)
    (x : ACState N G E) (xi : QCACSlack N E) :
    IsQCACVoltageApprox grid (flatVoltageRe N) (flatVoltageIm N) x xi ↔
      (∀ i : N, x.vRe i ^ 2 + x.vIm i ^ 2 ≤ x.cDiag i) ∧
      (∀ i : N, x.cDiag i ≤ 2 * x.vRe i - 1 + xi.xiCDiag i) ∧
      (∀ e : E,
        (x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) ^ 2 +
          (x.vIm (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 - 4 * x.cBranch e ≤
        xi.xiCBranch e) ∧
      (∀ e : E,
        (x.vRe (grid.busFrom e) - x.vRe (grid.busTo e)) ^ 2 +
          (x.vIm (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 + 4 * x.cBranch e ≤
        xi.xiCBranch e + 4 * (x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) - 4) ∧
      (∀ e : E,
        (x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 +
          (x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) ^ 2 + 4 * x.sBranch e ≤
        xi.xiSBranch e + 2 * (x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) +
          2 * (x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) - 2) ∧
      (∀ e : E,
        (x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 +
          (x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) ^ 2 - 4 * x.sBranch e ≤
        xi.xiSBranch e + 2 * (x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) +
          2 * (x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) - 2) ∧
      IsQCACSlackNonneg xi := by
  rw [isQCACVoltageApprox_iff, isQCACDiagLower_iff, isQCACDiagUpper_flatVoltage_iff,
    isQCACCosLower_flatVoltage_iff, isQCACCosUpper_flatVoltage_iff,
    isQCACSinUpper_flatVoltage_iff, isQCACSinLower_flatVoltage_iff]

/-- Every diagonal slack variable `xi.xiCDiag i` is bounded above by `totalSlack xi` under
`IsQCACSlackNonneg xi`. -/
theorem xiCDiag_le_totalSlack [Fintype N] [Fintype E] {xi : QCACSlack N E}
    (hxi : IsQCACSlackNonneg xi) (i : N) :
    xi.xiCDiag i ≤ totalSlack xi := by
  have h1 : xi.xiCDiag i ≤ ∑ j : N, xi.xiCDiag j :=
    Finset.single_le_sum (fun j _ ↦ hxi.1 j) (Finset.mem_univ i)
  have h2 : 0 ≤ ∑ e : E, (xi.xiCBranch e + xi.xiSBranch e) :=
    Finset.sum_nonneg fun e _ ↦ add_nonneg (hxi.2.1 e) (hxi.2.2 e)
  rw [totalSlack_apply]
  linarith

/-- Every cosine branch slack variable `xi.xiCBranch e` is bounded above by `totalSlack xi` under
`IsQCACSlackNonneg xi`. -/
theorem xiCBranch_le_totalSlack [Fintype N] [Fintype E] {xi : QCACSlack N E}
    (hxi : IsQCACSlackNonneg xi) (e : E) :
    xi.xiCBranch e ≤ totalSlack xi := by
  have h1 : 0 ≤ ∑ j : N, xi.xiCDiag j := Finset.sum_nonneg fun j _ ↦ hxi.1 j
  have h2 : xi.xiCBranch e + xi.xiSBranch e ≤ ∑ f : E, (xi.xiCBranch f + xi.xiSBranch f) :=
    Finset.single_le_sum (fun f _ ↦ add_nonneg (hxi.2.1 f) (hxi.2.2 f)) (Finset.mem_univ e)
  rw [totalSlack_apply]
  linarith [hxi.2.2 e]

/-- Every sine branch slack variable `xi.xiSBranch e` is bounded above by `totalSlack xi` under
`IsQCACSlackNonneg xi`. -/
theorem xiSBranch_le_totalSlack [Fintype N] [Fintype E] {xi : QCACSlack N E}
    (hxi : IsQCACSlackNonneg xi) (e : E) :
    xi.xiSBranch e ≤ totalSlack xi := by
  have h1 : 0 ≤ ∑ j : N, xi.xiCDiag j := Finset.sum_nonneg fun j _ ↦ hxi.1 j
  have h2 : xi.xiCBranch e + xi.xiSBranch e ≤ ∑ f : E, (xi.xiCBranch f + xi.xiSBranch f) :=
    Finset.single_le_sum (fun f _ ↦ add_nonneg (hxi.2.1 f) (hxi.2.2 f)) (Finset.mem_univ e)
  rw [totalSlack_apply]
  linarith [hxi.2.1 e]

/-- Maximum slack component `max {0, max_i ξ_i^c, max_e ξ_{ij}^c, max_e ξ_{ij}^s}` over all
buses and branches, capturing the maximum slack variable metric of the penalty trade-off curve. -/
noncomputable def slackSupNorm [Fintype N] [Fintype E] (xi : QCACSlack N E) : ℝ :=
  max (Finset.univ.fold max 0 xi.xiCDiag)
    (max (Finset.univ.fold max 0 xi.xiCBranch) (Finset.univ.fold max 0 xi.xiSBranch))
lemma slackSupNorm_def [Fintype N] [Fintype E] :
    slackSupNorm (N := N) (E := E) = fun xi ↦
      max (Finset.univ.fold max 0 xi.xiCDiag)
        (max (Finset.univ.fold max 0 xi.xiCBranch) (Finset.univ.fold max 0 xi.xiSBranch)) := rfl

/-- Nonnegativity of `slackSupNorm`. -/
theorem slackSupNorm_nonneg [Fintype N] [Fintype E] (xi : QCACSlack N E) :
    0 ≤ slackSupNorm xi := by
  rw [slackSupNorm_def]
  exact le_max_of_le_left ((Finset.le_fold_max (0 : ℝ)).mpr (Or.inl le_rfl))

/-- Each individual slack component is bounded above by `slackSupNorm xi`. -/
theorem slack_le_slackSupNorm [Fintype N] [Fintype E] (xi : QCACSlack N E) :
    (∀ i : N, xi.xiCDiag i ≤ slackSupNorm xi) ∧
    (∀ e : E, xi.xiCBranch e ≤ slackSupNorm xi) ∧
    (∀ e : E, xi.xiSBranch e ≤ slackSupNorm xi) := by
  refine ⟨fun i ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
  · exact le_trans ((Finset.le_fold_max (xi.xiCDiag i)).mpr
      (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)) (le_max_left _ _)
  · exact le_trans ((Finset.le_fold_max (xi.xiCBranch e)).mpr
      (Or.inr ⟨e, Finset.mem_univ e, le_rfl⟩)) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans ((Finset.le_fold_max (xi.xiSBranch e)).mpr
      (Or.inr ⟨e, Finset.mem_univ e, le_rfl⟩)) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Under `IsQCACSlackNonneg xi`, the maximum slack variable `slackSupNorm xi` is bounded above by
`totalSlack xi`. -/
theorem slackSupNorm_le_totalSlack [Fintype N] [Fintype E] {xi : QCACSlack N E}
    (hxi : IsQCACSlackNonneg xi) :
    slackSupNorm xi ≤ totalSlack xi := by
  have hnn := totalSlack_nonneg hxi
  rw [slackSupNorm_def, max_le_iff, max_le_iff, Finset.fold_max_le, Finset.fold_max_le,
    Finset.fold_max_le]
  exact ⟨⟨hnn, fun i _ ↦ xiCDiag_le_totalSlack hxi i⟩,
    ⟨⟨hnn, fun e _ ↦ xiCBranch_le_totalSlack hxi e⟩,
     ⟨hnn, fun e _ ↦ xiSBranch_le_totalSlack hxi e⟩⟩⟩

/-- **Cross-optimality inequality for the PVHC penalty frontier**: if `(y₁, xi₁)` minimizes
`pvhcQCACObjective rho₁` and `(y₂, xi₂)` minimizes `pvhcQCACObjective rho₂` on
`pvhcQCACFeasibleSet`, then `(rho₂ - rho₁) * (totalSlack xi₂ - totalSlack xi₁) ≤ 0`. -/
theorem mul_sub_totalSlack_nonpos_of_isPVHCQCACOptimal [Fintype N] [Fintype G] [Fintype E]
    {grid : PVHCGrid N G E} {vBaseRe vBaseIm : N → ℝ} {rho₁ rho₂ : ℝ}
    {y₁ y₂ : PVHCState N G E} {xi₁ xi₂ : QCACSlack N E}
    (h1 : IsPVHCQCACOptimal grid vBaseRe vBaseIm rho₁ y₁ xi₁)
    (h2 : IsPVHCQCACOptimal grid vBaseRe vBaseIm rho₂ y₂ xi₂) :
    (rho₂ - rho₁) * (totalSlack xi₂ - totalSlack xi₁) ≤ 0 := by
  have h12 := h1.2 (y₂, xi₂) h2.1
  have h21 := h2.2 (y₁, xi₁) h1.1
  simp only [pvhcQCACObjective_apply] at h12 h21
  nlinarith

/-- **Slack reduction along the penalty trade-off curve**: for `rho₁ < rho₂`, optimal total slack
violation is nonincreasing (`totalSlack xi₂ ≤ totalSlack xi₁`), bounding `slackSupNorm xi₂` by
`totalSlack xi₁`. -/
theorem totalSlack_antitone_of_isPVHCQCACOptimal [Fintype N] [Fintype G] [Fintype E]
    {grid : PVHCGrid N G E} {vBaseRe vBaseIm : N → ℝ} {rho₁ rho₂ : ℝ}
    (hrho : rho₁ < rho₂) {y₁ y₂ : PVHCState N G E} {xi₁ xi₂ : QCACSlack N E}
    (h1 : IsPVHCQCACOptimal grid vBaseRe vBaseIm rho₁ y₁ xi₁)
    (h2 : IsPVHCQCACOptimal grid vBaseRe vBaseIm rho₂ y₂ xi₂) :
    totalSlack xi₂ ≤ totalSlack xi₁ := by
  have hmul := mul_sub_totalSlack_nonpos_of_isPVHCQCACOptimal h1 h2
  nlinarith

/-- **Conservativeness along the PVHC penalty trade-off curve**: for `0 ≤ rho₁ < rho₂`, higher
penalty produces a monotonically nonincreasing optimal PV hosting capacity estimate
(`totalPVHostingCapacity y₂ ≤ totalPVHostingCapacity y₁`). -/
theorem totalPVHostingCapacity_antitone_of_isPVHCQCACOptimal [Fintype N] [Fintype G] [Fintype E]
    {grid : PVHCGrid N G E} {vBaseRe vBaseIm : N → ℝ} {rho₁ rho₂ : ℝ}
    (hrho1 : 0 ≤ rho₁) (hrho : rho₁ < rho₂) {y₁ y₂ : PVHCState N G E} {xi₁ xi₂ : QCACSlack N E}
    (h1 : IsPVHCQCACOptimal grid vBaseRe vBaseIm rho₁ y₁ xi₁)
    (h2 : IsPVHCQCACOptimal grid vBaseRe vBaseIm rho₂ y₂ xi₂) :
    totalPVHostingCapacity y₂ ≤ totalPVHostingCapacity y₁ := by
  have hslack := totalSlack_antitone_of_isPVHCQCACOptimal hrho h1 h2
  have h12 := h1.2 (y₂, xi₂) h2.1
  simp only [pvhcQCACObjective_apply, pvhcObjective_eq_neg_totalPVHostingCapacity] at h12
  nlinarith

/-- Optimal penalized objective value `pvhcQCACObjective` is monotonically nondecreasing in the
penalty parameter `rho`. -/
theorem pvhcQCACObjective_monotone_of_isPVHCQCACOptimal [Fintype N] [Fintype G] [Fintype E]
    {grid : PVHCGrid N G E} {vBaseRe vBaseIm : N → ℝ} {rho₁ rho₂ : ℝ}
    (hrho : rho₁ ≤ rho₂) {y₁ y₂ : PVHCState N G E} {xi₁ xi₂ : QCACSlack N E}
    (h1 : IsPVHCQCACOptimal grid vBaseRe vBaseIm rho₁ y₁ xi₁)
    (h2 : IsPVHCQCACOptimal grid vBaseRe vBaseIm rho₂ y₂ xi₂) :
    pvhcQCACObjective rho₁ y₁ xi₁ ≤ pvhcQCACObjective rho₂ y₂ xi₂ := by
  have h12 := h1.2 (y₂, xi₂) h2.1
  have hnn : 0 ≤ totalSlack xi₂ := totalSlack_nonneg h2.1.2.2.2.2.2.2.2
  simp only [pvhcQCACObjective_apply] at h12 ⊢
  nlinarith

end FlatVoltageAndFrontier

/-! ### 3. Radial Distribution Feeder Witness and Strict SOC Overestimation -/

section RadialFeederWitness

/-- Underlying two-bus radial distribution feeder `PowerGrid (Fin 2) Unit Unit` with substation
slack generator at bus `0`, unit nominal voltage limits `vMin = vMax = 1`, series conductance
`gSeries = 1`, zero susceptance/shunt/demand, zero reactive generation at bus `0` (`qMin = qMax =
0`), and non-negative substation active generation `pMin = 0`. -/
noncomputable def radialFeederBaseGrid : PowerGrid (Fin 2) Unit Unit where
  genBus _ := 0
  busFrom _ := 0
  busTo _ := 1
  gSh _ := 0
  bSh _ := 0
  pDemand _ := 0
  qDemand _ := 0
  vMin _ := 1
  vMax _ := 1
  gSeries _ := 1
  bSeries _ := 0
  bLineSh _ := 0
  tap _ := 1
  sMax _ := 1
  pMin _ := 0
  pMax _ := 2
  qMin _ := 0
  qMax _ := 0
  genCost _ p := p

/-- Concrete two-bus radial distribution feeder `PVHCGrid (Fin 2) Unit Unit` with PV allowed at
bus `1` (`0 ≤ pPv 1 ≤ 2`) and fixed `0` at the substation root bus `0`. -/
noncomputable def radialPVHCGrid : PVHCGrid (Fin 2) Unit Unit where
  baseGrid := radialFeederBaseGrid
  pPvMin _ := 0
  pPvMax i := if i = 0 then 0 else 2
  rootGens := Set.univ

/-- Nominal flat-voltage zero-PV operating point on `radialPVHCGrid` (`V_0 = V_1 = 1`). -/
noncomputable def radialNominalPVHCState : PVHCState (Fin 2) Unit Unit where
  ac := stateOfVoltages radialFeederBaseGrid (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
  pPv _ := 0

/-- Loose SOC-feasible operating point on `radialPVHCGrid` with `cDiag = 1`, `cBranch = sBranch =
0`, `pPv 1 = 1`, and `pGen () = 1`, achieving strictly positive PV hosting capacity `1` by creating
a spurious branch active loss `pFr + pTo = 2`. -/
noncomputable def radialSOCPVHCState : PVHCState (Fin 2) Unit Unit where
  ac := ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0,
    fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0⟩
  pPv i := if i = 0 then 0 else 1

private lemma radial_operational_eqs {y : PVHCState (Fin 2) Unit Unit}
    (hcore : IsPVHCOperationalCore radialPVHCGrid y) :
    y.ac.cDiag 0 = 1 ∧ y.ac.cDiag 1 = 1 ∧
      y.ac.pFr () = 1 - y.ac.cBranch () ∧
      y.ac.pTo () = 1 - y.ac.cBranch () ∧
      y.ac.sBranch () = 0 ∧
      y.ac.pGen () + y.pPv 0 = 1 - y.ac.cBranch () ∧
      y.pPv 1 = 1 - y.ac.cBranch () ∧
      y.pPv 0 = 0 ∧ 0 ≤ y.ac.pGen () ∧
      totalPVHostingCapacity y = 1 - y.ac.cBranch () := by
  obtain ⟨hrc, hbal, hpv, hnr⟩ := hcore
  have hvmag := hrc.2.2.2.1
  have hc0 : y.ac.cDiag 0 = 1 := by
    have h := hvmag 0; dsimp only [radialPVHCGrid, radialFeederBaseGrid] at h; linarith
  have hc1 : y.ac.cDiag 1 = 1 := by
    have h := hvmag 1; dsimp only [radialPVHCGrid, radialFeederBaseGrid] at h; linarith
  have hpFr : y.ac.pFr () = 1 - y.ac.cBranch () := by
    have h := hrc.2.1.1 ()
    rw [branchActiveFromVal_apply] at h
    dsimp only [radialPVHCGrid, radialFeederBaseGrid] at h
    rw [hc0] at h
    linarith
  have hpTo : y.ac.pTo () = 1 - y.ac.cBranch () := by
    have h := hrc.2.1.2.1 ()
    rw [branchActiveToVal_apply] at h
    dsimp only [radialPVHCGrid, radialFeederBaseGrid] at h
    rw [hc1] at h
    linarith
  have hqTo : y.ac.qTo () = 0 := by
    have h := hrc.1 1
    rw [nodalGenReactive_eq_sum_filter, nodalBranchReactiveOut_eq_sum_filter] at h
    simp only [radialPVHCGrid, radialFeederBaseGrid, Fin.isValue,
      zero_ne_one, ↓reduceIte, zero_mul, sub_zero, Finset.sum_filter, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, add_zero] at h
    linarith
  have hsB : y.ac.sBranch () = 0 := by
    have h := hrc.2.1.2.2.2 ()
    rw [branchReactiveToVal_apply] at h
    dsimp only [radialPVHCGrid, radialFeederBaseGrid] at h
    linarith
  have hbal0 := hbal 0
  have hbal1 := hbal 1
  rw [nodalGenActive_eq_sum_filter, nodalBranchActiveOut_eq_sum_filter] at hbal0 hbal1
  simp only [radialPVHCGrid, radialFeederBaseGrid, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    zero_mul, sub_zero, Finset.sum_filter, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, add_zero, zero_add] at hbal0 hbal1
  have hpv0 : y.pPv 0 = 0 := by
    have h := hpv 0; simp only [radialPVHCGrid, ↓reduceIte] at h; linarith
  have hp0 : 0 ≤ y.ac.pGen () := hnr () (Set.mem_univ ())
  have htot : totalPVHostingCapacity y = 1 - y.ac.cBranch () := by
    rw [totalPVHostingCapacity_apply, Fin.sum_univ_two, hpv0, zero_add]; linarith
  exact ⟨hc0, hc1, hpFr, hpTo, hsB, by linarith, by linarith, hpv0, hp0, htot⟩

/-- `radialNominalPVHCState` is zero-slack QCAC-feasible around flat voltages, exact nonconvex
AC PVHC-feasible, and has `totalPVHostingCapacity = 0`. -/
theorem radialNominalPVHCState_mem_zeroSlack_and_exact :
    radialNominalPVHCState ∈
        zeroSlackPVHCQCACFeasibleSet radialPVHCGrid
          (flatVoltageRe (Fin 2)) (flatVoltageIm (Fin 2)) ∧
      radialNominalPVHCState ∈ pvhcFeasibleSet radialPVHCGrid ∧
      totalPVHostingCapacity radialNominalPVHCState = 0 := by
  have hexact : radialNominalPVHCState ∈ pvhcFeasibleSet radialPVHCGrid := by
    refine ⟨⟨⟨?_, isBranchPowerFlow_stateOfVoltages _ _ _ _ _, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
      isExactVoltageLift_stateOfVoltages _ _ _ _ _⟩
    · intro i; rw [nodalGenReactive_eq_sum_filter, nodalBranchReactiveOut_eq_sum_filter]
      fin_cases i <;> simp [radialNominalPVHCState, radialPVHCGrid, radialFeederBaseGrid]
    · intro _; simp [radialNominalPVHCState, radialPVHCGrid, radialFeederBaseGrid]
    · intro i; fin_cases i <;>
        simp [radialNominalPVHCState, radialPVHCGrid, radialFeederBaseGrid]
    · intro _; simp [radialNominalPVHCState, radialPVHCGrid, radialFeederBaseGrid]
    · intro _; simp [radialNominalPVHCState, radialPVHCGrid, radialFeederBaseGrid]
    · intro i; rw [nodalGenActive_eq_sum_filter, nodalBranchActiveOut_eq_sum_filter]
      fin_cases i <;> simp [radialNominalPVHCState, radialPVHCGrid, radialFeederBaseGrid]
    · intro i; fin_cases i <;> simp [radialNominalPVHCState, radialPVHCGrid]
    · intro _ _; simp [radialNominalPVHCState]
  have hzero : radialNominalPVHCState ∈ zeroSlackPVHCQCACFeasibleSet radialPVHCGrid
      (flatVoltageRe (Fin 2)) (flatVoltageIm (Fin 2)) :=
    (isZeroSlackPVHCQCACFeasible_iff _ _ _ _).mpr ⟨hexact, rfl, rfl⟩
  have hcap : totalPVHostingCapacity radialNominalPVHCState = 0 := by
    simp [totalPVHostingCapacity_apply, radialNominalPVHCState]
  exact ⟨hzero, hexact, hcap⟩

/-- Every exact AC PVHC-feasible state on `radialPVHCGrid` has `totalPVHostingCapacity y = 0`. -/
theorem totalPVHostingCapacity_eq_zero_of_mem_pvhcFeasibleSet_radial
    {y : PVHCState (Fin 2) Unit Unit}
    (hy : y ∈ pvhcFeasibleSet radialPVHCGrid) :
    totalPVHostingCapacity y = 0 := by
  obtain ⟨hc0, hc1, hpFr, _, hsB, _, _, _, _, htot⟩ := radial_operational_eqs hy.1
  have hcs := cBranch_sq_add_sBranch_sq_of_isExactVoltageLift hy.2 ()
  have h01 : radialPVHCGrid.baseGrid.busFrom () = 0 ∧ radialPVHCGrid.baseGrid.busTo () = 1 :=
    ⟨rfl, rfl⟩
  rw [h01.1, h01.2, hc0, hc1, hsB, mul_one, zero_pow (by decide : 2 ≠ 0), add_zero] at hcs
  have htherm := (((isBranchOperationalCore_iff _ _).mp
    ((isReactiveOperationalCore_iff _ _).mp hy.1.1).2).2.1) ()
  have hpFr_le1 : y.ac.pFr () ≤ 1 := by
    have h1 := htherm.1
    dsimp only [radialPVHCGrid, radialFeederBaseGrid] at h1
    nlinarith [sq_nonneg (y.ac.qFr ()), sq_nonneg (y.ac.pFr () - 1)]
  have hcB_cases : y.ac.cBranch () = 1 ∨ y.ac.cBranch () = -1 := by
    have hfac : (y.ac.cBranch () - 1) * (y.ac.cBranch () + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · left; linarith
    · right; linarith
  rcases hcB_cases with hc1' | hcm1
  · linarith
  · exfalso; linarith

/-- Global optimality of `radialNominalPVHCState` with exact hosting capacity `0`, and recovery
of exact hosting capacity `0` by zero-slack QCAC around flat voltages. -/
theorem radialNominalPVHCState_optimal_exact_and_zeroSlack :
    IsPVHCOptimal radialPVHCGrid radialNominalPVHCState ∧
      IsZeroSlackPVHCQCACOptimal radialPVHCGrid
        (flatVoltageRe (Fin 2)) (flatVoltageIm (Fin 2)) radialNominalPVHCState := by
  have hmem := radialNominalPVHCState_mem_zeroSlack_and_exact
  have hex : IsPVHCOptimal radialPVHCGrid radialNominalPVHCState := by
    rw [isPVHCOptimal_iff_max_hostingCapacity]
    refine ⟨hmem.2.1, fun y hy ↦ ?_⟩
    rw [totalPVHostingCapacity_eq_zero_of_mem_pvhcFeasibleSet_radial hy, hmem.2.2]
  have hzero : IsZeroSlackPVHCQCACOptimal radialPVHCGrid
      (flatVoltageRe (Fin 2)) (flatVoltageIm (Fin 2)) radialNominalPVHCState := by
    rw [isZeroSlackPVHCQCACOptimal_iff_max_hostingCapacity]
    refine ⟨hmem.1, fun y hy ↦ ?_⟩
    have hy' := zeroSlackPVHCQCACFeasibleSet_subset_pvhcFeasibleSet radialPVHCGrid
      (flatVoltageRe (Fin 2)) (flatVoltageIm (Fin 2)) hy
    rw [totalPVHostingCapacity_eq_zero_of_mem_pvhcFeasibleSet_radial hy', hmem.2.2]
  exact ⟨hex, hzero⟩

/-- For any penalty coefficient `1 / 2 < rho`, penalized QCAC-PVHC around flat voltages on
`radialPVHCGrid` recovers the exact hosting capacity `0` at zero slack (`radialNominalPVHCState`,
`0`), because the flat-voltage diagonal upper bound `(4c)` and cosine lower bound `(4d)` force
`totalPVHostingCapacity y = 1 - cBranch ≤ (1 / 2) * totalSlack xi`. -/
theorem radialNominalPVHCState_isPVHCQCACOptimal_of_half_lt {rho : ℝ} (hrho : 1 / 2 < rho) :
    IsPVHCQCACOptimal radialPVHCGrid (flatVoltageRe (Fin 2)) (flatVoltageIm (Fin 2))
      rho radialNominalPVHCState 0 := by
  have hmem := radialNominalPVHCState_mem_zeroSlack_and_exact
  refine ⟨hmem.1, ?_⟩
  rintro ⟨y, xi⟩ ⟨hcore, _, hdu, hcl, _, _, _, hnn⟩
  obtain ⟨hc0, hc1, _, _, _, _, _, _, _, htot⟩ := radial_operational_eqs hcore
  have hdu0 := (isQCACDiagUpper_flatVoltage_iff y.ac xi).mp hdu 0
  have hdu1 := (isQCACDiagUpper_flatVoltage_iff y.ac xi).mp hdu 1
  rw [hc0] at hdu0; rw [hc1] at hdu1
  have hcl_flat := (isQCACCosLower_flatVoltage_iff radialFeederBaseGrid y.ac xi).mp hcl ()
  simp only [radialFeederBaseGrid] at hcl_flat
  have hsum_lower :
      2 - (1 / 2 : ℝ) * (xi.xiCDiag 0 + xi.xiCDiag 1) ≤ y.ac.vRe 0 + y.ac.vRe 1 := by
    linarith
  have hsq_bound : 4 - 2 * (xi.xiCDiag 0 + xi.xiCDiag 1) ≤ (y.ac.vRe 0 + y.ac.vRe 1) ^ 2 := by
    nlinarith [sq_nonneg
      (y.ac.vRe 0 + y.ac.vRe 1 - (2 - (1 / 2 : ℝ) * (xi.xiCDiag 0 + xi.xiCDiag 1))),
      hnn.1 0, hnn.1 1]
  have hcB_lower :
      4 - 2 * (xi.xiCDiag 0 + xi.xiCDiag 1) - xi.xiCBranch () ≤ 4 * y.ac.cBranch () := by
    linarith [sq_nonneg (y.ac.vIm 0 + y.ac.vIm 1)]
  have hsum_xi : xi.xiCDiag 0 + xi.xiCDiag 1 + xi.xiCBranch () ≤ totalSlack xi := by
    rw [totalSlack_apply, Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton]
    linarith [hnn.2.2 ()]
  have hcap_bound : totalPVHostingCapacity y ≤ (1 / 2 : ℝ) * totalSlack xi := by
    linarith [hnn.1 0, hnn.1 1, hnn.2.1 ()]
  have hslack_nn : 0 ≤ totalSlack xi := totalSlack_nonneg hnn
  have hobj_nom : pvhcQCACObjective rho radialNominalPVHCState 0 = 0 := by
    simp [pvhcQCACObjective_apply, radialNominalPVHCState]
  rw [hobj_nom, pvhcQCACObjective_apply, pvhcObjective_eq_neg_totalPVHostingCapacity]
  nlinarith

/-- `radialSOCPVHCState` belongs to `pvhcSOCFeasibleSet radialPVHCGrid`, achieves global SOC-optimal
PV hosting capacity `1`, and exhibits **strict SOC overestimation** over the exact nonconvex AC
hosting capacity `0` and over flat-voltage QCAC hosting capacity. -/
theorem radialSOCPVHCState_isPVHCSOCOptimal :
    IsPVHCSOCOptimal radialPVHCGrid radialSOCPVHCState ∧
      totalPVHostingCapacity radialSOCPVHCState = 1 := by
  have hfeas : radialSOCPVHCState ∈ pvhcSOCFeasibleSet radialPVHCGrid := by
    refine ⟨⟨⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro i; rw [nodalGenReactive_eq_sum_filter, nodalBranchReactiveOut_eq_sum_filter]
      fin_cases i <;> simp [radialSOCPVHCState, radialPVHCGrid, radialFeederBaseGrid]
    · intro _; simp [radialSOCPVHCState, branchActiveFromVal_apply, radialPVHCGrid,
        radialFeederBaseGrid]
    · intro _; simp [radialSOCPVHCState, branchActiveToVal_apply, radialPVHCGrid,
        radialFeederBaseGrid]
    · intro _; simp [radialSOCPVHCState, branchReactiveFromVal_apply, radialPVHCGrid,
        radialFeederBaseGrid]
    · intro _; simp [radialSOCPVHCState, branchReactiveToVal_apply, radialPVHCGrid,
        radialFeederBaseGrid]
    · intro _; simp [radialSOCPVHCState, radialPVHCGrid, radialFeederBaseGrid]
    · intro i; fin_cases i <;> simp [radialSOCPVHCState, radialPVHCGrid, radialFeederBaseGrid]
    · intro _; simp [radialSOCPVHCState, radialPVHCGrid, radialFeederBaseGrid]
    · intro _; simp [radialSOCPVHCState, radialPVHCGrid, radialFeederBaseGrid]
    · intro i; rw [nodalGenActive_eq_sum_filter, nodalBranchActiveOut_eq_sum_filter]
      fin_cases i <;> simp [radialSOCPVHCState, radialPVHCGrid, radialFeederBaseGrid]
    · intro i; fin_cases i <;> simp [radialSOCPVHCState, radialPVHCGrid]
    · intro _ _; simp [radialSOCPVHCState]
    · intro i; fin_cases i <;> simp [radialSOCPVHCState]
    · intro _; simp [radialSOCPVHCState, radialPVHCGrid, radialFeederBaseGrid]
  have hcap : totalPVHostingCapacity radialSOCPVHCState = 1 := by
    simp [totalPVHostingCapacity_apply, radialSOCPVHCState, Fin.sum_univ_two]
  refine ⟨?_, hcap⟩
  rw [isPVHCSOCOptimal_iff_max_hostingCapacity]
  refine ⟨hfeas, fun y hy ↦ ?_⟩
  obtain ⟨_, _, hpFr, _, _, _, _, _, _, htot⟩ := radial_operational_eqs hy.1
  have htherm := (((isBranchOperationalCore_iff _ _).mp
    ((isReactiveOperationalCore_iff _ _).mp hy.1.1).2).2.1) ()
  have hsq : (1 - y.ac.cBranch ()) ^ 2 ≤ 1 := by
    have h1 := htherm.1
    rw [hpFr] at h1
    dsimp only [radialPVHCGrid, radialFeederBaseGrid] at h1
    nlinarith [sq_nonneg (y.ac.qFr ())]
  nlinarith [sq_nonneg (y.ac.cBranch ())]

/-- **Strict SOC overestimation on `radialPVHCGrid`**: exact AC PVHC and flat-voltage QCAC
(zero-slack and penalized with `1 / 2 < rho`) achieve optimal PV hosting capacity `0`, whereas
Jabr's SOC relaxation achieves optimal hosting capacity `1 > 0` (`radialSOCPVHCState ∉
pvhcFeasibleSet radialPVHCGrid`). -/
theorem strict_soc_overestimation_radialPVHCGrid {rho : ℝ} (hrho : 1 / 2 < rho) :
    IsPVHCOptimal radialPVHCGrid radialNominalPVHCState ∧
      IsZeroSlackPVHCQCACOptimal radialPVHCGrid
        (flatVoltageRe (Fin 2)) (flatVoltageIm (Fin 2)) radialNominalPVHCState ∧
      IsPVHCQCACOptimal radialPVHCGrid
        (flatVoltageRe (Fin 2)) (flatVoltageIm (Fin 2)) rho radialNominalPVHCState 0 ∧
      IsPVHCSOCOptimal radialPVHCGrid radialSOCPVHCState ∧
      radialSOCPVHCState ∉ pvhcFeasibleSet radialPVHCGrid ∧
      totalPVHostingCapacity radialNominalPVHCState <
        totalPVHostingCapacity radialSOCPVHCState := by
  have h12 := radialNominalPVHCState_optimal_exact_and_zeroSlack
  have h3 := radialNominalPVHCState_isPVHCQCACOptimal_of_half_lt hrho
  have h4 := radialSOCPVHCState_isPVHCSOCOptimal
  have hnot : radialSOCPVHCState ∉ pvhcFeasibleSet radialPVHCGrid := by
    intro hmem
    have h0 := totalPVHostingCapacity_eq_zero_of_mem_pvhcFeasibleSet_radial hmem
    linarith [h4.2]
  exact ⟨h12.1, h12.2, h3, h4.1, hnot, by
    linarith [radialNominalPVHCState_mem_zeroSlack_and_exact.2.2, h4.2]⟩

end RadialFeederWitness

end Papers.arxiv_2501_05623
