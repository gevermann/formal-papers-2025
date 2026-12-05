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

public import Papers.arxiv_2501_05623.PowerFlow

import Mathlib.Topology.Order.Compact

/-!
# Taylor Linearization, Second-Order Conic Relaxation, and Dispatch Evaluation Metrics

This module formalizes the comparative convex/linear baseline formulations and the quantitative
dispatch evaluation metrics for the lifted rectangular AC optimal power flow problem under standard
Lean axioms (with concrete two-bus witnesses in
`Papers.«arxiv-2501.05623».DispatchMetricsWitnesses`):

1. **First-order Taylor series linearization (`TS`)**: first-order Taylor expansion of the
   quadratic and bilinear voltage lifting equations around a base nodal voltage `(vBaseRe, vBaseIm)`
   (`tsDiagVal`, `tsCosVal`, `tsSinVal`, `IsTSVoltageLift`, `IsTSFeasible`, `tsFeasibleSet`,
   `IsTSOptimal`), closedness and convexity of the resulting polyhedral-conic feasible set, exact
   second-order Taylor remainder identities, difference-of-convex polarization curvature
   cancellation when both convex quadratic components are linearized simultaneously, and exactness
   at and only at the base voltage.
2. **Jabr second-order conic (`SOC`) relaxation**: hyperbolic quadratic voltage relaxation
   `IsSOCVoltageRelaxed` and `socVoltageRelaxedSet` (reusable across AC-OPF, ORPF, and PV hosting
   capacity models), rotated and Lorentz second-order cone characterizations via
   `ProperCone.polarLiftVec`, convexity and closedness of `socFeasibleSet`, outer relaxation
   inclusion `acFeasibleSet grid ⊆ socFeasibleSet grid`, infeasibility certificate, valid lower
   bound on the optimal AC-OPF objective, global optimality certificate when tight, and
   unconditional Weierstrass global attainment `exists_isSOCOptimal_of_nonempty` via compactness of
   a zero-voltage gauge slice.
3. **Euclidean dispatch projection, optimality gap, and distance to feasibility**: squared
   Euclidean active-dispatch deviation `dispatchSqDist`, `IsProjectedDispatch` with unconditional
   global existence via compactness of `acFeasibleSet`, exactness on AC-feasible dispatches,
   percentage `optimalityGapPct` with clean sign-free reduction and zero-gap optimality
   characterization, root-mean-square `distanceToFeasibility` with symmetry, zero-characterization,
   and minimality across AC-feasible dispatches.

## Main declarations

- `Papers.«arxiv-2501.05623».tsDiagVal`, `Papers.«arxiv-2501.05623».tsCosVal`,
  `Papers.«arxiv-2501.05623».tsSinVal`, `Papers.«arxiv-2501.05623».IsTSDiagLift`,
  `Papers.«arxiv-2501.05623».IsTSCosLift`, `Papers.«arxiv-2501.05623».IsTSSinLift`,
  `Papers.«arxiv-2501.05623».IsTSVoltageLift`, `Papers.«arxiv-2501.05623».tsVoltageLiftSet`,
  `Papers.«arxiv-2501.05623».IsTSFeasible`, `Papers.«arxiv-2501.05623».tsFeasibleSet`,
  `Papers.«arxiv-2501.05623».IsTSOptimal`.
- `Papers.«arxiv-2501.05623».tsDiagVal_remainder`, `Papers.«arxiv-2501.05623».tsCosVal_remainder`,
  `Papers.«arxiv-2501.05623».tsSinVal_remainder`,
  `Papers.«arxiv-2501.05623».tsQuadPolarPos_sub_tsQuadPolarNeg`,
  `Papers.«arxiv-2501.05623».convex_tsFeasibleSet`,
  `Papers.«arxiv-2501.05623».isClosed_tsFeasibleSet`,
  `Papers.«arxiv-2501.05623».mem_tsFeasibleSet_of_mem_acFeasibleSet_eq_base`.
- `Papers.«arxiv-2501.05623».IsSOCVoltageRelaxed`,
  `Papers.«arxiv-2501.05623».socVoltageRelaxedSet`, `Papers.«arxiv-2501.05623».IsSOCFeasible`,
  `Papers.«arxiv-2501.05623».socFeasibleSet`, `Papers.«arxiv-2501.05623».IsSOCOptimal`,
  `Papers.«arxiv-2501.05623».convex_socFeasibleSet`,
  `Papers.«arxiv-2501.05623».isClosed_socFeasibleSet`,
  `Papers.«arxiv-2501.05623».acFeasibleSet_subset_socFeasibleSet`,
  `Papers.«arxiv-2501.05623».acObjective_soc_le_ac`,
  `Papers.«arxiv-2501.05623».isACOptimal_of_mem_acFeasibleSet_of_isSOCOptimal`,
  `Papers.«arxiv-2501.05623».continuousOn_acObjective_socFeasibleSet`,
  `Papers.«arxiv-2501.05623».exists_isSOCOptimal_of_nonempty`,
  `Papers.«arxiv-2501.05623».exists_isSOCOptimal_of_nonempty_acFeasibleSet`,
  `Papers.«arxiv-2501.05623».exists_isSOCOptimal_and_isACOptimal_le`.
- `Papers.«arxiv-2501.05623».dispatchSqDist`, `Papers.«arxiv-2501.05623».IsProjectedDispatch`,
  `Papers.«arxiv-2501.05623».exists_isProjectedDispatch`,
  `Papers.«arxiv-2501.05623».totalGenCost`, `Papers.«arxiv-2501.05623».optimalityGapPct`,
  `Papers.«arxiv-2501.05623».optimalityGapPct_of_isProjectedDispatch_isACOptimal`,
  `Papers.«arxiv-2501.05623».distanceToFeasibility`,
  `Papers.«arxiv-2501.05623».distanceToFeasibility_le_of_isProjectedDispatch`.

## Source correspondence

Formalizes Section I (lines 136, 145), Section II.C item 1 (line 258), and Section III.A–III.B
(lines 336–412) of `main.tex`:
- First-order Taylor series linearization `TS` of `\label{eq:1l}`–`\label{eq:1n}` around a base
  nodal voltage (Section III.A, line 338) and loss of second-order convex curvature compared to
  difference-of-convex partial linearization (Section II.C item 1, line 258): `tsDiagVal`,
  `tsCosVal`, `tsSinVal`, `IsTSVoltageLift`, `IsTSFeasible`, `tsFeasibleSet`, `IsTSOptimal`,
  `tsDiagVal_remainder`, `tsCosVal_remainder`, `tsSinVal_remainder`,
  `tsQuadPolarPos_sub_tsQuadPolarNeg`, `tsCosVal_eq_polarizedLinear_sub`,
  `tsSinVal_eq_polarizedLinear_sub`.
- Second-order conic `SOC` relaxation, infeasibility certificate, lower bound property, tightness
  global optimality certificate, and Weierstrass attainment (Section I, lines 136, 145;
  Section III.A, line 338; Section IV): `IsSOCVoltageRelaxed`, `socVoltageRelaxedSet`,
  `IsSOCFeasible`, `socFeasibleSet`, `IsSOCOptimal`, `acFeasibleSet_subset_socFeasibleSet`,
  `acFeasibleSet_eq_empty_of_socFeasibleSet_eq_empty`, `acObjective_soc_le_ac`,
  `isACOptimal_of_mem_acFeasibleSet_of_isSOCOptimal`, `exists_isSOCOptimal_of_nonempty`,
  `exists_isSOCOptimal_and_isACOptimal_le`.
- Euclidean active-dispatch projection `\label{eq:proj}` (Section III.B.1, lines 390–396),
  percentage optimality gap (lines 398–402), and root-mean-square distance to feasibility
  (Section III.B.2, lines 404–409): `dispatchSqDist`, `IsProjectedDispatch`,
  `exists_isProjectedDispatch`, `totalGenCost`, `optimalityGapPct`, `distanceToFeasibility`.
-/

@[expose] public section

namespace Papers.arxiv_2501_05623

/-! ### First-order Taylor series linearization (`TS`) of quadratic voltage liftings -/

section TaylorLinearization

variable {N G E : Type*}

/-- First-order Taylor linearization of `vRe i ^ 2 + vIm i ^ 2` around `(vBaseRe i, vBaseIm i)`. -/
def tsDiagVal (vBaseRe vBaseIm vRe vIm : N → ℝ) (i : N) : ℝ :=
  2 * vBaseRe i * vRe i + 2 * vBaseIm i * vIm i - (vBaseRe i ^ 2 + vBaseIm i ^ 2)
lemma tsDiagVal_def :
    tsDiagVal (N := N) = fun vBaseRe vBaseIm vRe vIm i ↦
      2 * vBaseRe i * vRe i + 2 * vBaseIm i * vIm i - (vBaseRe i ^ 2 + vBaseIm i ^ 2) := rfl
@[simp, grind =] lemma tsDiagVal_apply (vBaseRe vBaseIm vRe vIm : N → ℝ) (i : N) :
    tsDiagVal vBaseRe vBaseIm vRe vIm i =
      2 * vBaseRe i * vRe i + 2 * vBaseIm i * vIm i - (vBaseRe i ^ 2 + vBaseIm i ^ 2) := rfl

/-- First-order Taylor linearization of `vRe_i * vRe_j + vIm_i * vIm_j` on branch `e = (i, j)`
around `(vBaseRe, vBaseIm)`. -/
def tsCosVal (grid : PowerGrid N G E) (vBaseRe vBaseIm vRe vIm : N → ℝ) (e : E) : ℝ :=
  vBaseRe (grid.busTo e) * vRe (grid.busFrom e) +
    vBaseRe (grid.busFrom e) * vRe (grid.busTo e) -
    vBaseRe (grid.busFrom e) * vBaseRe (grid.busTo e) +
    vBaseIm (grid.busTo e) * vIm (grid.busFrom e) +
    vBaseIm (grid.busFrom e) * vIm (grid.busTo e) -
    vBaseIm (grid.busFrom e) * vBaseIm (grid.busTo e)
lemma tsCosVal_def (grid : PowerGrid N G E) :
    tsCosVal grid = fun vBaseRe vBaseIm vRe vIm e ↦
      vBaseRe (grid.busTo e) * vRe (grid.busFrom e) +
        vBaseRe (grid.busFrom e) * vRe (grid.busTo e) -
        vBaseRe (grid.busFrom e) * vBaseRe (grid.busTo e) +
        vBaseIm (grid.busTo e) * vIm (grid.busFrom e) +
        vBaseIm (grid.busFrom e) * vIm (grid.busTo e) -
        vBaseIm (grid.busFrom e) * vBaseIm (grid.busTo e) := rfl
@[simp, grind =] lemma tsCosVal_apply (grid : PowerGrid N G E)
    (vBaseRe vBaseIm vRe vIm : N → ℝ) (e : E) :
    tsCosVal grid vBaseRe vBaseIm vRe vIm e =
      vBaseRe (grid.busTo e) * vRe (grid.busFrom e) +
        vBaseRe (grid.busFrom e) * vRe (grid.busTo e) -
        vBaseRe (grid.busFrom e) * vBaseRe (grid.busTo e) +
        vBaseIm (grid.busTo e) * vIm (grid.busFrom e) +
        vBaseIm (grid.busFrom e) * vIm (grid.busTo e) -
        vBaseIm (grid.busFrom e) * vBaseIm (grid.busTo e) := rfl

/-- First-order Taylor linearization of `vRe_i * vIm_j - vRe_j * vIm_i` on branch `e = (i, j)`
around `(vBaseRe, vBaseIm)`. -/
def tsSinVal (grid : PowerGrid N G E) (vBaseRe vBaseIm vRe vIm : N → ℝ) (e : E) : ℝ :=
  vBaseIm (grid.busTo e) * vRe (grid.busFrom e) +
    vBaseRe (grid.busFrom e) * vIm (grid.busTo e) -
    vBaseRe (grid.busFrom e) * vBaseIm (grid.busTo e) -
    (vBaseIm (grid.busFrom e) * vRe (grid.busTo e) +
      vBaseRe (grid.busTo e) * vIm (grid.busFrom e) -
      vBaseRe (grid.busTo e) * vBaseIm (grid.busFrom e))
lemma tsSinVal_def (grid : PowerGrid N G E) :
    tsSinVal grid = fun vBaseRe vBaseIm vRe vIm e ↦
      vBaseIm (grid.busTo e) * vRe (grid.busFrom e) +
        vBaseRe (grid.busFrom e) * vIm (grid.busTo e) -
        vBaseRe (grid.busFrom e) * vBaseIm (grid.busTo e) -
        (vBaseIm (grid.busFrom e) * vRe (grid.busTo e) +
          vBaseRe (grid.busTo e) * vIm (grid.busFrom e) -
          vBaseRe (grid.busTo e) * vBaseIm (grid.busFrom e)) := rfl
@[simp, grind =] lemma tsSinVal_apply (grid : PowerGrid N G E)
    (vBaseRe vBaseIm vRe vIm : N → ℝ) (e : E) :
    tsSinVal grid vBaseRe vBaseIm vRe vIm e =
      vBaseIm (grid.busTo e) * vRe (grid.busFrom e) +
        vBaseRe (grid.busFrom e) * vIm (grid.busTo e) -
        vBaseRe (grid.busFrom e) * vBaseIm (grid.busTo e) -
        (vBaseIm (grid.busFrom e) * vRe (grid.busTo e) +
          vBaseRe (grid.busTo e) * vIm (grid.busFrom e) -
          vBaseRe (grid.busTo e) * vBaseIm (grid.busFrom e)) := rfl

/-- Linearized diagonal voltage lifting constraint `cDiag i = tsDiagVal vBaseRe vBaseIm vRe vIm i`
at every bus `i : N`. -/
def IsTSDiagLift (vBaseRe vBaseIm : N → ℝ) (x : ACState N G E) : Prop :=
  ∀ i : N, x.cDiag i = tsDiagVal vBaseRe vBaseIm x.vRe x.vIm i
lemma isTSDiagLift_def (vBaseRe vBaseIm : N → ℝ) :
    IsTSDiagLift (N := N) (G := G) (E := E) vBaseRe vBaseIm = fun x ↦
      ∀ i : N, x.cDiag i = tsDiagVal vBaseRe vBaseIm x.vRe x.vIm i := rfl
@[simp, grind =] lemma isTSDiagLift_iff (vBaseRe vBaseIm : N → ℝ) (x : ACState N G E) :
    IsTSDiagLift vBaseRe vBaseIm x ↔
      ∀ i : N, x.cDiag i = tsDiagVal vBaseRe vBaseIm x.vRe x.vIm i := Iff.rfl

/-- Linearized symmetric off-diagonal voltage lifting constraint
`cBranch e = tsCosVal grid vBaseRe vBaseIm vRe vIm e` on every branch `e : E`. -/
def IsTSCosLift (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) (x : ACState N G E) : Prop :=
  ∀ e : E, x.cBranch e = tsCosVal grid vBaseRe vBaseIm x.vRe x.vIm e
lemma isTSCosLift_def (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsTSCosLift grid vBaseRe vBaseIm = fun x ↦
      ∀ e : E, x.cBranch e = tsCosVal grid vBaseRe vBaseIm x.vRe x.vIm e := rfl
@[simp, grind =] lemma isTSCosLift_iff (grid : PowerGrid N G E)
    (vBaseRe vBaseIm : N → ℝ) (x : ACState N G E) :
    IsTSCosLift grid vBaseRe vBaseIm x ↔
      ∀ e : E, x.cBranch e = tsCosVal grid vBaseRe vBaseIm x.vRe x.vIm e := Iff.rfl

/-- Linearized skew-symmetric off-diagonal voltage lifting constraint
`sBranch e = tsSinVal grid vBaseRe vBaseIm vRe vIm e` on every branch `e : E`. -/
def IsTSSinLift (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) (x : ACState N G E) : Prop :=
  ∀ e : E, x.sBranch e = tsSinVal grid vBaseRe vBaseIm x.vRe x.vIm e
lemma isTSSinLift_def (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsTSSinLift grid vBaseRe vBaseIm = fun x ↦
      ∀ e : E, x.sBranch e = tsSinVal grid vBaseRe vBaseIm x.vRe x.vIm e := rfl
@[simp, grind =] lemma isTSSinLift_iff (grid : PowerGrid N G E)
    (vBaseRe vBaseIm : N → ℝ) (x : ACState N G E) :
    IsTSSinLift grid vBaseRe vBaseIm x ↔
      ∀ e : E, x.sBranch e = tsSinVal grid vBaseRe vBaseIm x.vRe x.vIm e := Iff.rfl

/-- Complete first-order Taylor series voltage lifting predicate combining `IsTSDiagLift`,
`IsTSCosLift`, and `IsTSSinLift`. -/
def IsTSVoltageLift (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) (x : ACState N G E) : Prop :=
  IsTSDiagLift vBaseRe vBaseIm x ∧ IsTSCosLift grid vBaseRe vBaseIm x ∧
    IsTSSinLift grid vBaseRe vBaseIm x
lemma isTSVoltageLift_def (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsTSVoltageLift grid vBaseRe vBaseIm = fun x ↦
      IsTSDiagLift vBaseRe vBaseIm x ∧ IsTSCosLift grid vBaseRe vBaseIm x ∧
        IsTSSinLift grid vBaseRe vBaseIm x := rfl
@[simp, grind =] lemma isTSVoltageLift_iff (grid : PowerGrid N G E)
    (vBaseRe vBaseIm : N → ℝ) (x : ACState N G E) :
    IsTSVoltageLift grid vBaseRe vBaseIm x ↔
      IsTSDiagLift vBaseRe vBaseIm x ∧ IsTSCosLift grid vBaseRe vBaseIm x ∧
        IsTSSinLift grid vBaseRe vBaseIm x := Iff.rfl

/-- Affine subspace of states satisfying `IsTSVoltageLift grid vBaseRe vBaseIm`. -/
def tsVoltageLiftSet (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) : Set (ACState N G E) :=
  {x | IsTSVoltageLift grid vBaseRe vBaseIm x}
lemma tsVoltageLiftSet_def (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    tsVoltageLiftSet grid vBaseRe vBaseIm = {x | IsTSVoltageLift grid vBaseRe vBaseIm x} := rfl
@[simp, grind =] lemma mem_tsVoltageLiftSet_iff (grid : PowerGrid N G E)
    (vBaseRe vBaseIm : N → ℝ) (x : ACState N G E) :
    x ∈ tsVoltageLiftSet grid vBaseRe vBaseIm ↔ IsTSVoltageLift grid vBaseRe vBaseIm x := Iff.rfl

/-- Feasibility predicate for the first-order Taylor series (`TS`) OPF approximation around
`(vBaseRe, vBaseIm)`. -/
def IsTSFeasible [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) (x : ACState N G E) : Prop :=
  IsLinearConicCore grid x ∧ IsTSVoltageLift grid vBaseRe vBaseIm x
lemma isTSFeasible_def [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsTSFeasible grid vBaseRe vBaseIm = fun x ↦
      IsLinearConicCore grid x ∧ IsTSVoltageLift grid vBaseRe vBaseIm x := rfl
@[simp, grind =] lemma isTSFeasible_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) (x : ACState N G E) :
    IsTSFeasible grid vBaseRe vBaseIm x ↔
      IsLinearConicCore grid x ∧ IsTSVoltageLift grid vBaseRe vBaseIm x := Iff.rfl

/-- Feasible region of the first-order Taylor series (`TS`) OPF approximation around
`(vBaseRe, vBaseIm)`. -/
def tsFeasibleSet [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) : Set (ACState N G E) :=
  {x | IsTSFeasible grid vBaseRe vBaseIm x}
lemma tsFeasibleSet_def [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    tsFeasibleSet grid vBaseRe vBaseIm = {x | IsTSFeasible grid vBaseRe vBaseIm x} := rfl
@[simp, grind =] lemma mem_tsFeasibleSet_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) (x : ACState N G E) :
    x ∈ tsFeasibleSet grid vBaseRe vBaseIm ↔ IsTSFeasible grid vBaseRe vBaseIm x := Iff.rfl

/-- Global optimality predicate for the first-order Taylor series (`TS`) OPF model. -/
def IsTSOptimal [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) (xStar : ACState N G E) : Prop :=
  xStar ∈ tsFeasibleSet grid vBaseRe vBaseIm ∧
    ∀ x ∈ tsFeasibleSet grid vBaseRe vBaseIm, acObjective grid xStar ≤ acObjective grid x
lemma isTSOptimal_def [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsTSOptimal grid vBaseRe vBaseIm = fun xStar ↦
      xStar ∈ tsFeasibleSet grid vBaseRe vBaseIm ∧
        ∀ x ∈ tsFeasibleSet grid vBaseRe vBaseIm, acObjective grid xStar ≤ acObjective grid x := rfl
@[simp, grind =] lemma isTSOptimal_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) (xStar : ACState N G E) :
    IsTSOptimal grid vBaseRe vBaseIm xStar ↔
      xStar ∈ tsFeasibleSet grid vBaseRe vBaseIm ∧
        ∀ x ∈ tsFeasibleSet grid vBaseRe vBaseIm, acObjective grid xStar ≤ acObjective grid x :=
  Iff.rfl

/-- Equivalence between `IsTSOptimal` and `IsLeast` on objective image values. -/
theorem isTSOptimal_iff_isLeast [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) (xStar : ACState N G E) :
    IsTSOptimal grid vBaseRe vBaseIm xStar ↔
      xStar ∈ tsFeasibleSet grid vBaseRe vBaseIm ∧
        IsLeast (acObjective grid '' tsFeasibleSet grid vBaseRe vBaseIm)
          (acObjective grid xStar) := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    exact ⟨hfeas, ⟨xStar, hfeas, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx⟩
  · rintro ⟨hfeas, _, hlb⟩
    exact ⟨hfeas, fun x hx ↦ hlb ⟨x, hx, rfl⟩⟩

/-! #### Exact Taylor remainder identities, DC polarization cancellation, and convexity -/

/-- Exact evaluation of `tsDiagVal` at the base voltage `(vBaseRe, vBaseIm)`. -/
theorem tsDiagVal_self (vBaseRe vBaseIm : N → ℝ) (i : N) :
    tsDiagVal vBaseRe vBaseIm vBaseRe vBaseIm i = vBaseRe i ^ 2 + vBaseIm i ^ 2 := by
  simp only [tsDiagVal_apply]; ring

/-- Exact evaluation of `tsCosVal` at the base voltage `(vBaseRe, vBaseIm)`. -/
theorem tsCosVal_self (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) (e : E) :
    tsCosVal grid vBaseRe vBaseIm vBaseRe vBaseIm e =
      vBaseRe (grid.busFrom e) * vBaseRe (grid.busTo e) +
        vBaseIm (grid.busFrom e) * vBaseIm (grid.busTo e) := by
  simp only [tsCosVal_apply]; ring

/-- Exact evaluation of `tsSinVal` at the base voltage `(vBaseRe, vBaseIm)`. -/
theorem tsSinVal_self (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) (e : E) :
    tsSinVal grid vBaseRe vBaseIm vBaseRe vBaseIm e =
      vBaseRe (grid.busFrom e) * vBaseIm (grid.busTo e) -
        vBaseRe (grid.busTo e) * vBaseIm (grid.busFrom e) := by
  simp only [tsSinVal_apply]; ring

/-- **Exact diagonal quadratic Taylor remainder identity**: the truncation error of `tsDiagVal`
equals `(vRe i - vBaseRe i) ^ 2 + (vIm i - vBaseIm i) ^ 2`. -/
theorem tsDiagVal_remainder (vBaseRe vBaseIm vRe vIm : N → ℝ) (i : N) :
    (vRe i ^ 2 + vIm i ^ 2) - tsDiagVal vBaseRe vBaseIm vRe vIm i =
      (vRe i - vBaseRe i) ^ 2 + (vIm i - vBaseIm i) ^ 2 := by
  simp only [tsDiagVal_apply]; ring

/-- `tsDiagVal` is a global affine underestimator of the squared voltage magnitude
`vRe i ^ 2 + vIm i ^ 2`. -/
theorem tsDiagVal_le_sq_add_sq (vBaseRe vBaseIm vRe vIm : N → ℝ) (i : N) :
    tsDiagVal vBaseRe vBaseIm vRe vIm i ≤ vRe i ^ 2 + vIm i ^ 2 := by
  have hrem := tsDiagVal_remainder vBaseRe vBaseIm vRe vIm i
  have hnn : 0 ≤ (vRe i - vBaseRe i) ^ 2 + (vIm i - vBaseIm i) ^ 2 := by positivity
  linarith

/-- `tsDiagVal` matches `vRe i ^ 2 + vIm i ^ 2` if and only if `(vRe i, vIm i)` equals the base
point `(vBaseRe i, vBaseIm i)`. -/
theorem tsDiagVal_eq_sq_add_sq_iff (vBaseRe vBaseIm vRe vIm : N → ℝ) (i : N) :
    tsDiagVal vBaseRe vBaseIm vRe vIm i = vRe i ^ 2 + vIm i ^ 2 ↔
      vRe i = vBaseRe i ∧ vIm i = vBaseIm i := by
  have hrem := tsDiagVal_remainder vBaseRe vBaseIm vRe vIm i
  constructor
  · intro heq
    have hzero : (vRe i - vBaseRe i) ^ 2 + (vIm i - vBaseIm i) ^ 2 = 0 := by linarith
    have h1 : (vRe i - vBaseRe i) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (vIm i - vBaseIm i)]) (sq_nonneg _)
    have h2 : (vIm i - vBaseIm i) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (vRe i - vBaseRe i)]) (sq_nonneg _)
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1), sub_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
  · rintro ⟨hRe, hIm⟩
    simp only [tsDiagVal_apply, hRe, hIm]; ring

/-- **Exact symmetric bilinear Taylor remainder identity**: the truncation error of `tsCosVal`
equals the inner product of nodal voltage perturbations across branch `e`. -/
theorem tsCosVal_remainder (grid : PowerGrid N G E)
    (vBaseRe vBaseIm vRe vIm : N → ℝ) (e : E) :
    (vRe (grid.busFrom e) * vRe (grid.busTo e) + vIm (grid.busFrom e) * vIm (grid.busTo e)) -
        tsCosVal grid vBaseRe vBaseIm vRe vIm e =
      (vRe (grid.busFrom e) - vBaseRe (grid.busFrom e)) *
          (vRe (grid.busTo e) - vBaseRe (grid.busTo e)) +
        (vIm (grid.busFrom e) - vBaseIm (grid.busFrom e)) *
          (vIm (grid.busTo e) - vBaseIm (grid.busTo e)) := by
  simp only [tsCosVal_apply]; ring

/-- **Exact skew-symmetric bilinear Taylor remainder identity**: the truncation error of `tsSinVal`
equals the cross product of nodal voltage perturbations across branch `e`. -/
theorem tsSinVal_remainder (grid : PowerGrid N G E)
    (vBaseRe vBaseIm vRe vIm : N → ℝ) (e : E) :
    (vRe (grid.busFrom e) * vIm (grid.busTo e) - vRe (grid.busTo e) * vIm (grid.busFrom e)) -
        tsSinVal grid vBaseRe vBaseIm vRe vIm e =
      (vRe (grid.busFrom e) - vBaseRe (grid.busFrom e)) *
          (vIm (grid.busTo e) - vBaseIm (grid.busTo e)) -
        (vRe (grid.busTo e) - vBaseRe (grid.busTo e)) *
          (vIm (grid.busFrom e) - vBaseIm (grid.busFrom e)) := by
  simp only [tsSinVal_apply]; ring

/-- First-order Taylor expansion of the positive convex polarization term `(1 / 4) * (x + y) ^ 2`
around `(X, Y)`. -/
noncomputable def tsQuadPolarPos (X Y x y : ℝ) : ℝ :=
  (1 / 4) * (2 * (X + Y) * (x + y) - (X + Y) ^ 2)
@[simp, grind =] lemma tsQuadPolarPos_apply (X Y x y : ℝ) :
    tsQuadPolarPos X Y x y = (1 / 4) * (2 * (X + Y) * (x + y) - (X + Y) ^ 2) := rfl

/-- First-order Taylor expansion of the negative convex polarization term `(1 / 4) * (x - y) ^ 2`
around `(X, Y)`. -/
noncomputable def tsQuadPolarNeg (X Y x y : ℝ) : ℝ :=
  (1 / 4) * (2 * (X - Y) * (x - y) - (X - Y) ^ 2)
@[simp, grind =] lemma tsQuadPolarNeg_apply (X Y x y : ℝ) :
    tsQuadPolarNeg X Y x y = (1 / 4) * (2 * (X - Y) * (x - y) - (X - Y) ^ 2) := rfl

/-- Exact nonnegative quadratic remainder for `(1 / 4) * (x + y) ^ 2 - tsQuadPolarPos X Y x y`. -/
theorem tsQuadPolarPos_remainder (X Y x y : ℝ) :
    (1 / 4 : ℝ) * (x + y) ^ 2 - tsQuadPolarPos X Y x y =
      (1 / 4) * ((x - X) + (y - Y)) ^ 2 := by
  simp only [tsQuadPolarPos_apply]; ring

/-- Exact nonnegative quadratic remainder for `(1 / 4) * (x - y) ^ 2 - tsQuadPolarNeg X Y x y`. -/
theorem tsQuadPolarNeg_remainder (X Y x y : ℝ) :
    (1 / 4 : ℝ) * (x - y) ^ 2 - tsQuadPolarNeg X Y x y =
      (1 / 4) * ((x - X) - (y - Y)) ^ 2 := by
  simp only [tsQuadPolarNeg_apply]; ring

/-- **Difference-of-convex curvature cancellation**: in the polarization decomposition
`x * y = (1 / 4) * (x + y) ^ 2 - (1 / 4) * (x - y) ^ 2`, linearizing *both* convex quadratic
components around `(X, Y)` and subtracting recovers the first-order bilinear Taylor expansion
`Y * x + X * y - X * Y`, discarding all second-order convex curvature. -/
theorem tsQuadPolarPos_sub_tsQuadPolarNeg (X Y x y : ℝ) :
    tsQuadPolarPos X Y x y - tsQuadPolarNeg X Y x y = Y * x + X * y - X * Y := by
  simp only [tsQuadPolarPos_apply, tsQuadPolarNeg_apply]; ring

/-- Branch-level polarization identity for `tsCosVal`: `tsCosVal` equals the difference of the
first-order Taylor linearizations of both convex polarization quadratics of `cBranch`. -/
theorem tsCosVal_eq_polarizedLinear_sub (grid : PowerGrid N G E)
    (vBaseRe vBaseIm vRe vIm : N → ℝ) (e : E) :
    tsCosVal grid vBaseRe vBaseIm vRe vIm e =
      (tsQuadPolarPos (vBaseRe (grid.busFrom e)) (vBaseRe (grid.busTo e))
          (vRe (grid.busFrom e)) (vRe (grid.busTo e)) +
        tsQuadPolarPos (vBaseIm (grid.busFrom e)) (vBaseIm (grid.busTo e))
          (vIm (grid.busFrom e)) (vIm (grid.busTo e))) -
      (tsQuadPolarNeg (vBaseRe (grid.busFrom e)) (vBaseRe (grid.busTo e))
          (vRe (grid.busFrom e)) (vRe (grid.busTo e)) +
        tsQuadPolarNeg (vBaseIm (grid.busFrom e)) (vBaseIm (grid.busTo e))
          (vIm (grid.busFrom e)) (vIm (grid.busTo e))) := by
  simp only [tsCosVal_apply, tsQuadPolarPos_apply, tsQuadPolarNeg_apply]; ring

/-- Branch-level polarization identity for `tsSinVal`: `tsSinVal` equals the difference of the
first-order Taylor linearizations of both convex polarization quadratics of `sBranch`. -/
theorem tsSinVal_eq_polarizedLinear_sub (grid : PowerGrid N G E)
    (vBaseRe vBaseIm vRe vIm : N → ℝ) (e : E) :
    tsSinVal grid vBaseRe vBaseIm vRe vIm e =
      (tsQuadPolarPos (vBaseRe (grid.busFrom e)) (vBaseIm (grid.busTo e))
          (vRe (grid.busFrom e)) (vIm (grid.busTo e)) +
        tsQuadPolarNeg (vBaseRe (grid.busTo e)) (vBaseIm (grid.busFrom e))
          (vRe (grid.busTo e)) (vIm (grid.busFrom e))) -
      (tsQuadPolarNeg (vBaseRe (grid.busFrom e)) (vBaseIm (grid.busTo e))
          (vRe (grid.busFrom e)) (vIm (grid.busTo e)) +
        tsQuadPolarPos (vBaseRe (grid.busTo e)) (vBaseIm (grid.busFrom e))
          (vRe (grid.busTo e)) (vIm (grid.busFrom e))) := by
  simp only [tsSinVal_apply, tsQuadPolarPos_apply, tsQuadPolarNeg_apply]; ring

/-- Convexity of the affine diagonal Taylor voltage lifting constraint set. -/
theorem convex_tsDiagLift (vBaseRe vBaseIm : N → ℝ) :
    Convex ℝ {x : ACState N G E | IsTSDiagLift vBaseRe vBaseIm x} := by
  intro x hx y hy a b _ _ hab i
  have hxi := hx i; have hyi := hy i
  simp only [tsDiagVal_apply, ACState.add_cDiag, ACState.smul_cDiag, ACState.add_vRe,
    ACState.smul_vRe, ACState.add_vIm, ACState.smul_vIm, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hxi hyi ⊢
  calc
    a * x.cDiag i + b * y.cDiag i
      = a * (2 * vBaseRe i * x.vRe i + 2 * vBaseIm i * x.vIm i - (vBaseRe i ^ 2 + vBaseIm i ^ 2)) +
          b * (2 * vBaseRe i * y.vRe i + 2 * vBaseIm i * y.vIm i -
            (vBaseRe i ^ 2 + vBaseIm i ^ 2)) := by rw [hxi, hyi]
    _ = 2 * vBaseRe i * (a * x.vRe i + b * y.vRe i) +
          2 * vBaseIm i * (a * x.vIm i + b * y.vIm i) -
          (a + b) * (vBaseRe i ^ 2 + vBaseIm i ^ 2) := by ring
    _ = 2 * vBaseRe i * (a * x.vRe i + b * y.vRe i) +
          2 * vBaseIm i * (a * x.vIm i + b * y.vIm i) -
          (vBaseRe i ^ 2 + vBaseIm i ^ 2) := by rw [hab, one_mul]

/-- Closedness of the affine diagonal Taylor voltage lifting constraint set. -/
theorem isClosed_tsDiagLift (vBaseRe vBaseIm : N → ℝ) :
    IsClosed {x : ACState N G E | IsTSDiagLift vBaseRe vBaseIm x} := by
  have hset : {x : ACState N G E | IsTSDiagLift vBaseRe vBaseIm x} =
      ⋂ i : N, {x : ACState N G E |
        x.cDiag i = tsDiagVal vBaseRe vBaseIm x.vRe x.vIm i} := by ext x; simp
  rw [hset]
  refine isClosed_iInter fun i ↦ ?_
  simp only [tsDiagVal_apply]
  exact isClosed_eq (ACState.continuous_cDiag_apply i)
    (((continuous_const.mul (ACState.continuous_vRe_apply i)).add
      (continuous_const.mul (ACState.continuous_vIm_apply i))).sub continuous_const)

/-- Convexity of the affine symmetric off-diagonal Taylor voltage lifting constraint set. -/
theorem convex_tsCosLift (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    Convex ℝ {x : ACState N G E | IsTSCosLift grid vBaseRe vBaseIm x} := by
  intro x hx y hy a b _ _ hab e
  have hxe := hx e; have hye := hy e
  simp only [tsCosVal_apply, ACState.add_cBranch, ACState.smul_cBranch, ACState.add_vRe,
    ACState.smul_vRe, ACState.add_vIm, ACState.smul_vIm, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hxe hye ⊢
  calc
    a * x.cBranch e + b * y.cBranch e
      = vBaseRe (grid.busTo e) * (a * x.vRe (grid.busFrom e) + b * y.vRe (grid.busFrom e)) +
          vBaseRe (grid.busFrom e) * (a * x.vRe (grid.busTo e) + b * y.vRe (grid.busTo e)) +
          vBaseIm (grid.busTo e) * (a * x.vIm (grid.busFrom e) + b * y.vIm (grid.busFrom e)) +
          vBaseIm (grid.busFrom e) * (a * x.vIm (grid.busTo e) + b * y.vIm (grid.busTo e)) -
          (a + b) * (vBaseRe (grid.busFrom e) * vBaseRe (grid.busTo e) +
            vBaseIm (grid.busFrom e) * vBaseIm (grid.busTo e)) := by rw [hxe, hye]; ring
    _ = vBaseRe (grid.busTo e) * (a * x.vRe (grid.busFrom e) + b * y.vRe (grid.busFrom e)) +
          vBaseRe (grid.busFrom e) * (a * x.vRe (grid.busTo e) + b * y.vRe (grid.busTo e)) -
          vBaseRe (grid.busFrom e) * vBaseRe (grid.busTo e) +
          vBaseIm (grid.busTo e) * (a * x.vIm (grid.busFrom e) + b * y.vIm (grid.busFrom e)) +
          vBaseIm (grid.busFrom e) * (a * x.vIm (grid.busTo e) + b * y.vIm (grid.busTo e)) -
          vBaseIm (grid.busFrom e) * vBaseIm (grid.busTo e) := by rw [hab]; ring

/-- Closedness of the affine symmetric off-diagonal Taylor voltage lifting constraint set. -/
theorem isClosed_tsCosLift (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsClosed {x : ACState N G E | IsTSCosLift grid vBaseRe vBaseIm x} := by
  have hset : {x : ACState N G E | IsTSCosLift grid vBaseRe vBaseIm x} =
      ⋂ e : E, {x : ACState N G E |
        x.cBranch e = tsCosVal grid vBaseRe vBaseIm x.vRe x.vIm e} := by ext x; simp
  rw [hset]
  refine isClosed_iInter fun e ↦ ?_
  simp only [tsCosVal_apply]
  exact isClosed_eq (ACState.continuous_cBranch_apply e)
    ((((((continuous_const.mul (ACState.continuous_vRe_apply _)).add
      (continuous_const.mul (ACState.continuous_vRe_apply _))).sub continuous_const).add
      (continuous_const.mul (ACState.continuous_vIm_apply _))).add
      (continuous_const.mul (ACState.continuous_vIm_apply _))).sub continuous_const)

/-- Convexity of the affine skew-symmetric off-diagonal Taylor voltage lifting constraint set. -/
theorem convex_tsSinLift (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    Convex ℝ {x : ACState N G E | IsTSSinLift grid vBaseRe vBaseIm x} := by
  intro x hx y hy a b _ _ hab e
  have hxe := hx e; have hye := hy e
  simp only [tsSinVal_apply, ACState.add_sBranch, ACState.smul_sBranch, ACState.add_vRe,
    ACState.smul_vRe, ACState.add_vIm, ACState.smul_vIm, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hxe hye ⊢
  calc
    a * x.sBranch e + b * y.sBranch e
      = vBaseIm (grid.busTo e) * (a * x.vRe (grid.busFrom e) + b * y.vRe (grid.busFrom e)) +
          vBaseRe (grid.busFrom e) * (a * x.vIm (grid.busTo e) + b * y.vIm (grid.busTo e)) -
          vBaseIm (grid.busFrom e) * (a * x.vRe (grid.busTo e) + b * y.vRe (grid.busTo e)) -
          vBaseRe (grid.busTo e) * (a * x.vIm (grid.busFrom e) + b * y.vIm (grid.busFrom e)) -
          (a + b) * (vBaseRe (grid.busFrom e) * vBaseIm (grid.busTo e) -
            vBaseRe (grid.busTo e) * vBaseIm (grid.busFrom e)) := by rw [hxe, hye]; ring
    _ = vBaseIm (grid.busTo e) * (a * x.vRe (grid.busFrom e) + b * y.vRe (grid.busFrom e)) +
          vBaseRe (grid.busFrom e) * (a * x.vIm (grid.busTo e) + b * y.vIm (grid.busTo e)) -
          vBaseRe (grid.busFrom e) * vBaseIm (grid.busTo e) -
          (vBaseIm (grid.busFrom e) * (a * x.vRe (grid.busTo e) + b * y.vRe (grid.busTo e)) +
            vBaseRe (grid.busTo e) * (a * x.vIm (grid.busFrom e) + b * y.vIm (grid.busFrom e)) -
            vBaseRe (grid.busTo e) * vBaseIm (grid.busFrom e)) := by rw [hab]; ring

/-- Closedness of the affine skew-symmetric off-diagonal Taylor voltage lifting constraint set. -/
theorem isClosed_tsSinLift (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsClosed {x : ACState N G E | IsTSSinLift grid vBaseRe vBaseIm x} := by
  have hset : {x : ACState N G E | IsTSSinLift grid vBaseRe vBaseIm x} =
      ⋂ e : E, {x : ACState N G E |
        x.sBranch e = tsSinVal grid vBaseRe vBaseIm x.vRe x.vIm e} := by ext x; simp
  rw [hset]
  refine isClosed_iInter fun e ↦ ?_
  simp only [tsSinVal_apply]
  exact isClosed_eq (ACState.continuous_sBranch_apply e)
    ((((continuous_const.mul (ACState.continuous_vRe_apply _)).add
      (continuous_const.mul (ACState.continuous_vIm_apply _))).sub continuous_const).sub
      (((continuous_const.mul (ACState.continuous_vRe_apply _)).add
        (continuous_const.mul (ACState.continuous_vIm_apply _))).sub continuous_const))

/-- Convexity of `tsVoltageLiftSet grid vBaseRe vBaseIm`. -/
theorem convex_tsVoltageLiftSet (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    Convex ℝ (tsVoltageLiftSet grid vBaseRe vBaseIm) :=
  (convex_tsDiagLift vBaseRe vBaseIm).inter
    ((convex_tsCosLift grid vBaseRe vBaseIm).inter (convex_tsSinLift grid vBaseRe vBaseIm))

/-- Closedness of `tsVoltageLiftSet grid vBaseRe vBaseIm`. -/
theorem isClosed_tsVoltageLiftSet (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsClosed (tsVoltageLiftSet grid vBaseRe vBaseIm) :=
  (isClosed_tsDiagLift vBaseRe vBaseIm).inter
    ((isClosed_tsCosLift grid vBaseRe vBaseIm).inter (isClosed_tsSinLift grid vBaseRe vBaseIm))

/-- **Convexity of `tsFeasibleSet`**: the first-order Taylor series OPF constraint set is convex. -/
theorem convex_tsFeasibleSet [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    Convex ℝ (tsFeasibleSet grid vBaseRe vBaseIm) :=
  (convex_linearConicCoreSet grid).inter (convex_tsVoltageLiftSet grid vBaseRe vBaseIm)

/-- **Closedness of `tsFeasibleSet`**: the first-order Taylor series OPF constraint set is
closed. -/
theorem isClosed_tsFeasibleSet [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsClosed (tsFeasibleSet grid vBaseRe vBaseIm) :=
  (isClosed_linearConicCoreSet grid).inter (isClosed_tsVoltageLiftSet grid vBaseRe vBaseIm)

/-- Convexity of `acObjective grid` on `tsFeasibleSet grid vBaseRe vBaseIm` under convex unit
costs. -/
theorem convexOn_acObjective_tsFeasibleSet [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} (vBaseRe vBaseIm : N → ℝ)
    (hcost : ∀ k : G, ConvexOn ℝ (Set.Icc (grid.pMin k) (grid.pMax k)) (grid.genCost k)) :
    ConvexOn ℝ (tsFeasibleSet grid vBaseRe vBaseIm) (acObjective grid) :=
  convexOn_acObjective (convex_tsFeasibleSet grid vBaseRe vBaseIm) hcost fun _ hx ↦
    hx.1.2.2.2.2.2.1

/-! #### Base-point consistency and exactness characterization -/

/-- Exact voltage lifting at `(vBaseRe, vBaseIm)` satisfies `IsTSVoltageLift`. -/
theorem isTSVoltageLift_of_isExactVoltageLift_eq_base
    {grid : PowerGrid N G E} {vBaseRe vBaseIm : N → ℝ} {x : ACState N G E}
    (hlift : IsExactVoltageLift grid x) (hvRe : x.vRe = vBaseRe) (hvIm : x.vIm = vBaseIm) :
    IsTSVoltageLift grid vBaseRe vBaseIm x := by
  rw [isExactVoltageLift_iff, isDiagVoltageLift_iff, isCosVoltageLift_iff,
    isSinVoltageLift_iff] at hlift
  refine ⟨fun i ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
  · rw [hlift.1 i, hvRe, hvIm, tsDiagVal_self]
  · rw [hlift.2.1 e, hvRe, hvIm, tsCosVal_self]
  · rw [hlift.2.2 e, hvRe, hvIm, tsSinVal_self]

/-- **Base-point consistency**: every AC-feasible operating point whose rectangular voltages equal
`(vBaseRe, vBaseIm)` belongs to `tsFeasibleSet grid vBaseRe vBaseIm`. -/
theorem mem_tsFeasibleSet_of_mem_acFeasibleSet_eq_base [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {vBaseRe vBaseIm : N → ℝ} {x : ACState N G E}
    (hx : x ∈ acFeasibleSet grid) (hvRe : x.vRe = vBaseRe) (hvIm : x.vIm = vBaseIm) :
    x ∈ tsFeasibleSet grid vBaseRe vBaseIm :=
  ⟨hx.1, isTSVoltageLift_of_isExactVoltageLift_eq_base hx.2 hvRe hvIm⟩

/-- Simultaneous satisfaction of `IsTSVoltageLift` and `IsExactVoltageLift` holds if and only if
the nodal voltages coincide identically with `(vBaseRe, vBaseIm)`. -/
theorem isTSVoltageLift_and_isExactVoltageLift_iff
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) (x : ACState N G E) :
    (IsTSVoltageLift grid vBaseRe vBaseIm x ∧ IsExactVoltageLift grid x) ↔
      (IsExactVoltageLift grid x ∧ x.vRe = vBaseRe ∧ x.vIm = vBaseIm) := by
  constructor
  · rintro ⟨hts, hex⟩
    have hv : ∀ i : N, x.vRe i = vBaseRe i ∧ x.vIm i = vBaseIm i := by
      intro i
      rw [← tsDiagVal_eq_sq_add_sq_iff]
      exact (hts.1 i).symm.trans (hex.1 i)
    exact ⟨hex, funext fun i ↦ (hv i).1, funext fun i ↦ (hv i).2⟩
  · rintro ⟨hex, hvRe, hvIm⟩
    exact ⟨isTSVoltageLift_of_isExactVoltageLift_eq_base hex hvRe hvIm, hex⟩

end TaylorLinearization

/-! ### Jabr second-order conic (`SOC`) relaxation -/

section SOCRelaxation

variable {N G E : Type*}

/-- Reusable Jabr second-order conic voltage relaxation predicate requiring nonnegativity of
`cDiag` on every bus and `cBranch e ^ 2 + sBranch e ^ 2 ≤ cDiag i * cDiag j` on every branch. -/
def IsSOCVoltageRelaxed (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  (∀ i : N, 0 ≤ x.cDiag i) ∧
    ∀ e : E, x.cBranch e ^ 2 + x.sBranch e ^ 2 ≤
      x.cDiag (grid.busFrom e) * x.cDiag (grid.busTo e)
lemma isSOCVoltageRelaxed_def (grid : PowerGrid N G E) :
    IsSOCVoltageRelaxed grid = fun x : ACState N G E ↦
      (∀ i : N, 0 ≤ x.cDiag i) ∧
        ∀ e : E, x.cBranch e ^ 2 + x.sBranch e ^ 2 ≤
          x.cDiag (grid.busFrom e) * x.cDiag (grid.busTo e) := rfl
@[simp, grind =] lemma isSOCVoltageRelaxed_iff (grid : PowerGrid N G E) (x : ACState N G E) :
    IsSOCVoltageRelaxed grid x ↔
      (∀ i : N, 0 ≤ x.cDiag i) ∧
        ∀ e : E, x.cBranch e ^ 2 + x.sBranch e ^ 2 ≤
          x.cDiag (grid.busFrom e) * x.cDiag (grid.busTo e) := Iff.rfl

/-- Closed convex cone of states satisfying `IsSOCVoltageRelaxed grid`. -/
def socVoltageRelaxedSet (grid : PowerGrid N G E) : Set (ACState N G E) :=
  {x | IsSOCVoltageRelaxed grid x}
lemma socVoltageRelaxedSet_def (grid : PowerGrid N G E) :
    socVoltageRelaxedSet grid = {x | IsSOCVoltageRelaxed grid x} := rfl
@[simp, grind =] lemma mem_socVoltageRelaxedSet_iff (grid : PowerGrid N G E) (x : ACState N G E) :
    x ∈ socVoltageRelaxedSet grid ↔ IsSOCVoltageRelaxed grid x := Iff.rfl

/-- Complete Jabr second-order conic (`SOC`) OPF feasibility predicate combining
`IsLinearConicCore` and `IsSOCVoltageRelaxed`. -/
def IsSOCFeasible [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  IsLinearConicCore grid x ∧ IsSOCVoltageRelaxed grid x
lemma isSOCFeasible_def [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    IsSOCFeasible grid = fun x : ACState N G E ↦
      IsLinearConicCore grid x ∧ IsSOCVoltageRelaxed grid x := rfl
@[simp, grind =] lemma isSOCFeasible_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    IsSOCFeasible grid x ↔ IsLinearConicCore grid x ∧ IsSOCVoltageRelaxed grid x := Iff.rfl

/-- Feasible region of Jabr's second-order conic (`SOC`) OPF relaxation. -/
def socFeasibleSet [Fintype G] [Fintype E] (grid : PowerGrid N G E) : Set (ACState N G E) :=
  {x | IsSOCFeasible grid x}
lemma socFeasibleSet_def [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    socFeasibleSet grid = {x | IsSOCFeasible grid x} := rfl
@[simp, grind =] lemma mem_socFeasibleSet_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    x ∈ socFeasibleSet grid ↔ IsSOCFeasible grid x := Iff.rfl

/-- Global optimality predicate for Jabr's second-order conic (`SOC`) OPF relaxation. -/
def IsSOCOptimal [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (xSOC : ACState N G E) : Prop :=
  xSOC ∈ socFeasibleSet grid ∧
    ∀ x ∈ socFeasibleSet grid, acObjective grid xSOC ≤ acObjective grid x
lemma isSOCOptimal_def [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    IsSOCOptimal grid = fun xSOC : ACState N G E ↦
      xSOC ∈ socFeasibleSet grid ∧
        ∀ x ∈ socFeasibleSet grid, acObjective grid xSOC ≤ acObjective grid x := rfl
@[simp, grind =] lemma isSOCOptimal_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (xSOC : ACState N G E) :
    IsSOCOptimal grid xSOC ↔
      xSOC ∈ socFeasibleSet grid ∧
        ∀ x ∈ socFeasibleSet grid, acObjective grid xSOC ≤ acObjective grid x := Iff.rfl

/-- Equivalence between `IsSOCOptimal` and `IsLeast` on objective image values. -/
theorem isSOCOptimal_iff_isLeast [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (xSOC : ACState N G E) :
    IsSOCOptimal grid xSOC ↔
      xSOC ∈ socFeasibleSet grid ∧
        IsLeast (acObjective grid '' socFeasibleSet grid) (acObjective grid xSOC) := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    exact ⟨hfeas, ⟨xSOC, hfeas, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx⟩
  · rintro ⟨hfeas, _, hlb⟩
    exact ⟨hfeas, fun x hx ↦ hlb ⟨x, hx, rfl⟩⟩

/-! #### Rotated and Lorentz SOC equivalences, convexity, and outer relaxation theorems -/

/-- Equivalence between `IsSOCVoltageRelaxed` and membership of `ProperCone.polarLiftVec` in
`ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ))` together with nodal diagonal
nonnegativity. -/
theorem isSOCVoltageRelaxed_iff_mem_rotatedSecondOrderCone
    (grid : PowerGrid N G E) (x : ACState N G E) :
    IsSOCVoltageRelaxed grid x ↔
      (∀ i : N, 0 ≤ x.cDiag i) ∧
        ∀ e : E,
          ProperCone.polarLiftVec (x.cBranch e) (x.sBranch e)
              (x.cDiag (grid.busFrom e)) (x.cDiag (grid.busTo e)) ∈
            ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  rw [isSOCVoltageRelaxed_iff]
  constructor
  · rintro ⟨hdiag, hbranch⟩
    refine ⟨hdiag, fun e ↦ ?_⟩
    rw [ProperCone.mem_rotatedSecondOrderCone_polarLiftVec_iff]
    exact ⟨hdiag _, hdiag _, hbranch e⟩
  · rintro ⟨hdiag, hcone⟩
    refine ⟨hdiag, fun e ↦ ?_⟩
    have he := hcone e
    rw [ProperCone.mem_rotatedSecondOrderCone_polarLiftVec_iff] at he
    exact he.2.2

/-- Under `IsVoltageMagBounded`, nodal nonnegativity `0 ≤ x.cDiag i` holds automatically, so
`IsSOCVoltageRelaxed` reduces purely to branchwise `ProperCone.rotatedSecondOrderCone`
membership. -/
theorem isSOCVoltageRelaxed_iff_rotatedSecondOrderCone_of_voltageMagBounded
    {grid : PowerGrid N G E} {x : ACState N G E} (hvmag : IsVoltageMagBounded grid x) :
    IsSOCVoltageRelaxed grid x ↔
      ∀ e : E,
        ProperCone.polarLiftVec (x.cBranch e) (x.sBranch e)
            (x.cDiag (grid.busFrom e)) (x.cDiag (grid.busTo e)) ∈
          ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  rw [isSOCVoltageRelaxed_iff_mem_rotatedSecondOrderCone]
  have hnn : ∀ i : N, 0 ≤ x.cDiag i := fun i ↦ (sq_nonneg (grid.vMin i)).trans (hvmag i).1
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hnn, h⟩⟩

/-- Branchwise rotated second-order cone characterization of `IsSOCFeasible`. -/
theorem isSOCFeasible_iff_mem_rotatedSecondOrderCone [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    IsSOCFeasible grid x ↔
      IsLinearConicCore grid x ∧
        ∀ e : E,
          ProperCone.polarLiftVec (x.cBranch e) (x.sBranch e)
              (x.cDiag (grid.busFrom e)) (x.cDiag (grid.busTo e)) ∈
            ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  rw [isSOCFeasible_iff]
  exact and_congr_right fun hcore ↦
    isSOCVoltageRelaxed_iff_rotatedSecondOrderCone_of_voltageMagBounded hcore.2.2.2.2.1

/-- Standard Lorentz second-order cone norm characterization of `IsSOCFeasible` via
`ProperCone.sq_add_sq_le_mul_iff_lorentz`. -/
theorem isSOCFeasible_iff_lorentz [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    IsSOCFeasible grid x ↔
      IsLinearConicCore grid x ∧
        ∀ e : E,
          ‖WithLp.toLp 2 (x.cDiag (grid.busFrom e) - x.cDiag (grid.busTo e),
              WithLp.toLp 2 (2 * x.cBranch e, 2 * x.sBranch e))‖ ≤
            x.cDiag (grid.busFrom e) + x.cDiag (grid.busTo e) := by
  rw [isSOCFeasible_iff_mem_rotatedSecondOrderCone]
  refine and_congr_right fun _ ↦ forall_congr' fun e ↦ ?_
  rw [ProperCone.mem_rotatedSecondOrderCone_polarLiftVec_iff,
    ProperCone.sq_add_sq_le_mul_iff_lorentz]

/-- **Convexity of `socVoltageRelaxedSet`**, derived from
`ProperCone.convex_rotatedQuadraticCone`. -/
theorem convex_socVoltageRelaxedSet (grid : PowerGrid N G E) :
    Convex ℝ (socVoltageRelaxedSet grid) := by
  rintro x ⟨hxDiag, hxBr⟩ y ⟨hyDiag, hyBr⟩ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hxDiag i)) (mul_nonneg hb (hyDiag i)), fun e ↦ ?_⟩
  have hmem := ProperCone.convex_rotatedQuadraticCone
    (x := (x.cBranch e, x.sBranch e, x.cDiag (grid.busFrom e), x.cDiag (grid.busTo e)))
    ⟨hxDiag _, hxDiag _, hxBr e⟩
    (y := (y.cBranch e, y.sBranch e, y.cDiag (grid.busFrom e), y.cDiag (grid.busTo e)))
    ⟨hyDiag _, hyDiag _, hyBr e⟩ ha hb hab
  exact hmem.2.2

/-- **Closedness of `socVoltageRelaxedSet`**. -/
theorem isClosed_socVoltageRelaxedSet (grid : PowerGrid N G E) :
    IsClosed (socVoltageRelaxedSet grid) := by
  have hset : socVoltageRelaxedSet grid =
      (⋂ i : N, {x : ACState N G E | 0 ≤ x.cDiag i}) ∩
        ⋂ e : E, {x : ACState N G E |
          x.cBranch e ^ 2 + x.sBranch e ^ 2 ≤
            x.cDiag (grid.busFrom e) * x.cDiag (grid.busTo e)} := by
    ext x; simp
  rw [hset]
  refine (isClosed_iInter fun i ↦ isClosed_le continuous_const
      (ACState.continuous_cDiag_apply i)).inter
    (isClosed_iInter fun e ↦ isClosed_le
      (((ACState.continuous_cBranch_apply e).pow 2).add
        ((ACState.continuous_sBranch_apply e).pow 2))
      ((ACState.continuous_cDiag_apply _).mul (ACState.continuous_cDiag_apply _)))

/-- **Convexity of `socFeasibleSet`**. -/
theorem convex_socFeasibleSet [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    Convex ℝ (socFeasibleSet grid) :=
  (convex_linearConicCoreSet grid).inter (convex_socVoltageRelaxedSet grid)

/-- **Closedness of `socFeasibleSet`**. -/
theorem isClosed_socFeasibleSet [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    IsClosed (socFeasibleSet grid) :=
  (isClosed_linearConicCoreSet grid).inter (isClosed_socVoltageRelaxedSet grid)

/-- Convexity of `acObjective grid` on `socFeasibleSet grid` under convex unit costs. -/
theorem convexOn_acObjective_socFeasibleSet [Fintype G] [Fintype E]
    {grid : PowerGrid N G E}
    (hcost : ∀ k : G, ConvexOn ℝ (Set.Icc (grid.pMin k) (grid.pMax k)) (grid.genCost k)) :
    ConvexOn ℝ (socFeasibleSet grid) (acObjective grid) :=
  convexOn_acObjective (convex_socFeasibleSet grid) hcost fun _ hx ↦ hx.1.2.2.2.2.2.1

/-- **Voltage outer relaxation**: every exact rectangular voltage lift satisfies Jabr's second-order
conic relaxation `IsSOCVoltageRelaxed`. -/
theorem IsExactVoltageLift.isSOCVoltageRelaxed {grid : PowerGrid N G E} {x : ACState N G E}
    (hlift : IsExactVoltageLift grid x) : IsSOCVoltageRelaxed grid x :=
  ⟨cDiag_nonneg_of_isDiagVoltageLift hlift.1,
   fun e ↦ (cBranch_sq_add_sBranch_sq_of_isExactVoltageLift hlift e).le⟩

/-- Every AC-feasible state is SOC-feasible. -/
theorem IsACFeasible.isSOCFeasible [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {x : ACState N G E} (hx : IsACFeasible grid x) :
    IsSOCFeasible grid x :=
  ⟨hx.1, hx.2.isSOCVoltageRelaxed⟩

/-- **Outer Relaxation Theorem**: the AC-OPF feasible region is a subset of Jabr's SOC feasible
region. -/
theorem acFeasibleSet_subset_socFeasibleSet [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    acFeasibleSet grid ⊆ socFeasibleSet grid :=
  fun _ hx ↦ IsACFeasible.isSOCFeasible hx

/-- **Infeasibility Certificate**: if Jabr's SOC relaxation is infeasible, then the nonconvex
AC-OPF problem is infeasible. -/
theorem acFeasibleSet_eq_empty_of_socFeasibleSet_eq_empty [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} (hempty : socFeasibleSet grid = ∅) :
    acFeasibleSet grid = ∅ :=
  Set.eq_empty_of_subset (acFeasibleSet_subset_socFeasibleSet grid) hempty

/-- Nonemptiness of `acFeasibleSet` implies nonemptiness of `socFeasibleSet`. -/
theorem nonempty_socFeasibleSet_of_nonempty_acFeasibleSet [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} (hne : (acFeasibleSet grid).Nonempty) :
    (socFeasibleSet grid).Nonempty :=
  hne.mono (acFeasibleSet_subset_socFeasibleSet grid)

/-- **Valid Lower Bound Theorem**: any optimal solution of the SOC relaxation lower-bounds the
production cost of every AC-feasible operating point. -/
theorem acObjective_soc_le_ac [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {xSOC xAC : ACState N G E}
    (hSOC : IsSOCOptimal grid xSOC) (hAC : xAC ∈ acFeasibleSet grid) :
    acObjective grid xSOC ≤ acObjective grid xAC :=
  hSOC.2 xAC (acFeasibleSet_subset_socFeasibleSet grid hAC)

/-- Optimal SOC objective value is less than or equal to the globally optimal AC-OPF objective
value. -/
theorem acObjective_isSOCOptimal_le_isACOptimal [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {xSOC xStar : ACState N G E}
    (hSOC : IsSOCOptimal grid xSOC) (hStar : IsACOptimal grid xStar) :
    acObjective grid xSOC ≤ acObjective grid xStar :=
  acObjective_soc_le_ac hSOC hStar.1

/-- **Tightness Global Optimality Certificate**: if an optimal solution `xSOC` of the SOC
relaxation belongs to `acFeasibleSet grid`, then `xSOC` is globally optimal for the nonconvex
AC-OPF problem. -/
theorem isACOptimal_of_mem_acFeasibleSet_of_isSOCOptimal [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {xSOC : ACState N G E}
    (hAC : xSOC ∈ acFeasibleSet grid) (hSOC : IsSOCOptimal grid xSOC) :
    IsACOptimal grid xSOC :=
  ⟨hAC, fun _ hx ↦ acObjective_soc_le_ac hSOC hx⟩

/-- Continuity of `acObjective grid` on `socFeasibleSet grid` when unit generation costs are
continuous on `[pMin k, pMax k]`. -/
theorem continuousOn_acObjective_socFeasibleSet [Fintype G] [Fintype E]
    {grid : PowerGrid N G E}
    (hcost : ∀ k : G, ContinuousOn (grid.genCost k) (Set.Icc (grid.pMin k) (grid.pMax k))) :
    ContinuousOn (acObjective grid) (socFeasibleSet grid) := by
  rw [acObjective_def]
  refine continuousOn_finsetSum Finset.univ fun k _ ↦ ?_
  exact (hcost k).comp (ACState.continuous_pGen_apply k).continuousOn
    fun x hx ↦ hx.1.2.2.2.2.2.1 k

private lemma mem_Icc_neg_abs_of_sq_add_sq_le_soc {a b r : ℝ} (h : a ^ 2 + b ^ 2 ≤ r ^ 2) :
    a ∈ Set.Icc (-|r|) |r| ∧ b ∈ Set.Icc (-|r|) |r| :=
  ⟨abs_le.mp (sq_le_sq.mp (by linarith [sq_nonneg b])),
   abs_le.mp (sq_le_sq.mp (by linarith [sq_nonneg a]))⟩

/-- **Unconditional Weierstrass Global Attainment of Jabr's SOC Relaxation**: whenever
`socFeasibleSet grid` is nonempty and unit generation costs are continuous on `[pMin k, pMax k]`,
an optimal SOC solution `xSOC` exists unconditionally. -/
theorem exists_isSOCOptimal_of_nonempty [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} (hne : (socFeasibleSet grid).Nonempty)
    (hcost : ∀ k : G, ContinuousOn (grid.genCost k) (Set.Icc (grid.pMin k) (grid.pMax k))) :
    ∃ xSOC : ACState N G E, IsSOCOptimal grid xSOC := by
  let S0 : Set (ACState N G E) :=
    socFeasibleSet grid ∩ {x : ACState N G E | x.vRe = 0 ∧ x.vIm = 0}
  have hS0_closed : IsClosed S0 :=
    (isClosed_socFeasibleSet grid).inter
      ((isClosed_eq ACState.continuous_vRe continuous_const).inter
       (isClosed_eq ACState.continuous_vIm continuous_const))
  let cBnd : E → ℝ := fun e ↦ |grid.vMax (grid.busFrom e) * grid.vMax (grid.busTo e)|
  let boxCoord : Set (ACStateCoord N G E) :=
    (Set.univ.pi fun k : G ↦ Set.Icc (grid.pMin k) (grid.pMax k)) ×ˢ
    ((Set.univ.pi fun k : G ↦ Set.Icc (grid.qMin k) (grid.qMax k)) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-|grid.sMax e|) |grid.sMax e|) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-|grid.sMax e|) |grid.sMax e|) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-|grid.sMax e|) |grid.sMax e|) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-|grid.sMax e|) |grid.sMax e|) ×ˢ
    ((Set.univ.pi fun i : N ↦ Set.Icc (grid.vMin i ^ 2) (grid.vMax i ^ 2)) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-cBnd e) (cBnd e)) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-cBnd e) (cBnd e)) ×ˢ
    ((Set.univ.pi fun i : N ↦ Set.Icc (-|grid.vMax i|) |grid.vMax i|) ×ˢ
      (Set.univ.pi fun i : N ↦ Set.Icc (-|grid.vMax i|) |grid.vMax i|))))))))))
  have hbox_compact : IsCompact boxCoord :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc))))))))))
  have hbox_state : IsCompact ((ACState.homeomorph N G E).symm '' boxCoord) :=
    hbox_compact.image (ACState.homeomorph N G E).symm.continuous
  have hS0_compact : IsCompact S0 := by
    refine hbox_state.of_isClosed_subset hS0_closed fun x ⟨hx, hvRe, hvIm⟩ ↦ ?_
    refine ⟨ACState.homeomorph N G E x, ?_, (ACState.homeomorph N G E).symm_apply_apply x⟩
    obtain ⟨⟨_, _, _, htherm, hvmag, hpgen, hqgen⟩, hdiag_nn, hbranch_soc⟩ := hx
    have hcs_bnd : ∀ e : E, x.cBranch e ∈ Set.Icc (-cBnd e) (cBnd e) ∧
        x.sBranch e ∈ Set.Icc (-cBnd e) (cBnd e) := by
      intro e
      refine mem_Icc_neg_abs_of_sq_add_sq_le_soc ?_
      have hmul : x.cDiag (grid.busFrom e) * x.cDiag (grid.busTo e) ≤
          grid.vMax (grid.busFrom e) ^ 2 * grid.vMax (grid.busTo e) ^ 2 :=
        mul_le_mul (hvmag (grid.busFrom e)).2 (hvmag (grid.busTo e)).2
          (hdiag_nn (grid.busTo e)) (sq_nonneg _)
      have hcb : cBnd e ^ 2 = grid.vMax (grid.busFrom e) ^ 2 * grid.vMax (grid.busTo e) ^ 2 := by
        dsimp only [cBnd]; rw [sq_abs, mul_pow]
      linarith [hbranch_soc e, hmul, hcb]
    exact ⟨fun k _ ↦ hpgen k, fun k _ ↦ hqgen k,
      fun e _ ↦ (mem_Icc_neg_abs_of_sq_add_sq_le_soc (htherm e).1).1,
      fun e _ ↦ (mem_Icc_neg_abs_of_sq_add_sq_le_soc (htherm e).1).2,
      fun e _ ↦ (mem_Icc_neg_abs_of_sq_add_sq_le_soc (htherm e).2).1,
      fun e _ ↦ (mem_Icc_neg_abs_of_sq_add_sq_le_soc (htherm e).2).2,
      fun i _ ↦ hvmag i,
      fun e _ ↦ (hcs_bnd e).1, fun e _ ↦ (hcs_bnd e).2,
      fun i _ ↦ show x.vRe i ∈ _ by rw [hvRe]; exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩,
      fun i _ ↦ show x.vIm i ∈ _ by rw [hvIm]; exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩⟩
  have hproj : ∀ x ∈ socFeasibleSet grid,
      ({ x with vRe := 0, vIm := 0 } : ACState N G E) ∈ S0 := by
    rintro x ⟨hcore, hsoc⟩
    exact ⟨⟨hcore, hsoc⟩, rfl, rfl⟩
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨xSOC, hxSOC, hmin⟩ :=
    hS0_compact.exists_isMinOn ⟨_, hproj x0 hx0⟩
      ((continuousOn_acObjective_socFeasibleSet hcost).mono Set.inter_subset_left)
  refine ⟨xSOC, hxSOC.1, fun x hx ↦ ?_⟩
  simpa [acObjective_apply] using hmin (hproj x hx)

/-- **Global attainment of Jabr's SOC relaxation from exact AC feasibility**: whenever
`acFeasibleSet grid` is nonempty and unit generation costs are continuous on `[pMin k, pMax k]`,
an optimal SOC solution `xSOC` exists unconditionally. -/
theorem exists_isSOCOptimal_of_nonempty_acFeasibleSet [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} (hne : (acFeasibleSet grid).Nonempty)
    (hcost : ∀ k : G, ContinuousOn (grid.genCost k) (Set.Icc (grid.pMin k) (grid.pMax k))) :
    ∃ xSOC : ACState N G E, IsSOCOptimal grid xSOC :=
  exists_isSOCOptimal_of_nonempty (nonempty_socFeasibleSet_of_nonempty_acFeasibleSet hne) hcost

/-- **Joint global attainment and lower-bound guarantee**: whenever `acFeasibleSet grid` is
nonempty and unit generation costs are continuous on `[pMin k, pMax k]`, both an optimal SOC
solution `xSOC` and an optimal AC-OPF solution `xStar` exist and satisfy
`acObjective grid xSOC ≤ acObjective grid xStar`. -/
theorem exists_isSOCOptimal_and_isACOptimal_le [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} (hne : (acFeasibleSet grid).Nonempty)
    (hcost : ∀ k : G, ContinuousOn (grid.genCost k) (Set.Icc (grid.pMin k) (grid.pMax k))) :
    ∃ xSOC xStar : ACState N G E,
      IsSOCOptimal grid xSOC ∧ IsACOptimal grid xStar ∧
        acObjective grid xSOC ≤ acObjective grid xStar := by
  obtain ⟨xSOC, hSOC⟩ := exists_isSOCOptimal_of_nonempty_acFeasibleSet hne hcost
  obtain ⟨xStar, hStar⟩ := exists_isACOptimal_of_nonempty hne hcost
  exact ⟨xSOC, xStar, hSOC, hStar, acObjective_isSOCOptimal_le_isACOptimal hSOC hStar⟩

end SOCRelaxation

/-! ### Euclidean dispatch projection, optimality gap, and distance to feasibility -/

section DispatchMetrics

variable {N G E : Type*}

/-- Squared Euclidean active-power dispatch deviation `∑ k, (pHat k - x.pGen k) ^ 2`. -/
def dispatchSqDist [Fintype G] (pHat : G → ℝ) (x : ACState N G E) : ℝ :=
  ∑ k : G, (pHat k - x.pGen k) ^ 2
lemma dispatchSqDist_def [Fintype G] (pHat : G → ℝ) :
    dispatchSqDist (N := N) (E := E) pHat = fun x ↦ ∑ k : G, (pHat k - x.pGen k) ^ 2 := rfl
@[simp, grind =] lemma dispatchSqDist_apply [Fintype G] (pHat : G → ℝ) (x : ACState N G E) :
    dispatchSqDist pHat x = ∑ k : G, (pHat k - x.pGen k) ^ 2 := rfl

/-- Nonnegativity of `dispatchSqDist`. -/
theorem dispatchSqDist_nonneg [Fintype G] (pHat : G → ℝ) (x : ACState N G E) :
    0 ≤ dispatchSqDist pHat x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `dispatchSqDist` vanishes when `pHat` equals `x.pGen`. -/
theorem dispatchSqDist_self [Fintype G] (x : ACState N G E) :
    dispatchSqDist x.pGen x = 0 := by simp

/-- `dispatchSqDist pHat x` vanishes if and only if `x.pGen = pHat`. -/
theorem dispatchSqDist_eq_zero_iff [Fintype G] (pHat : G → ℝ) (x : ACState N G E) :
    dispatchSqDist pHat x = 0 ↔ x.pGen = pHat := by
  rw [dispatchSqDist_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h
    ext k
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (h k (Finset.mem_univ k)))).symm
  · rintro rfl _ _
    simp

/-- Continuity of `dispatchSqDist pHat` on `ACState N G E`. -/
@[fun_prop] theorem continuous_dispatchSqDist [Fintype G] (pHat : G → ℝ) :
    Continuous (dispatchSqDist pHat (N := N) (E := E)) := by
  rw [dispatchSqDist_def]
  exact continuous_finsetSum Finset.univ fun k _ ↦
    (continuous_const.sub (ACState.continuous_pGen_apply k)).pow 2

/-- Convexity of `dispatchSqDist pHat` on any convex subset `S ⊆ ACState N G E`. -/
theorem convexOn_dispatchSqDist [Fintype G] {S : Set (ACState N G E)}
    (hS : Convex ℝ S) (pHat : G → ℝ) :
    ConvexOn ℝ S (dispatchSqDist pHat) := by
  refine ⟨hS, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [dispatchSqDist_apply, ACState.add_pGen, ACState.smul_pGen, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcomb : pHat k - (a * x.pGen k + b * y.pGen k) =
      a * (pHat k - x.pGen k) + b * (pHat k - y.pGen k) := by
    calc
      pHat k - (a * x.pGen k + b * y.pGen k)
        = (a + b) * pHat k - (a * x.pGen k + b * y.pGen k) := by rw [hab, one_mul]
      _ = a * (pHat k - x.pGen k) + b * (pHat k - y.pGen k) := by ring
  rw [hcomb]
  have hdiff : a * (pHat k - x.pGen k) ^ 2 + b * (pHat k - y.pGen k) ^ 2 -
      (a * (pHat k - x.pGen k) + b * (pHat k - y.pGen k)) ^ 2 =
      a * b * (x.pGen k - y.pGen k) ^ 2 := by
    calc
      a * (pHat k - x.pGen k) ^ 2 + b * (pHat k - y.pGen k) ^ 2 -
          (a * (pHat k - x.pGen k) + b * (pHat k - y.pGen k)) ^ 2
        = (a + b) * (a * (pHat k - x.pGen k) ^ 2 + b * (pHat k - y.pGen k) ^ 2) -
            (a * (pHat k - x.pGen k) + b * (pHat k - y.pGen k)) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (x.pGen k - y.pGen k) ^ 2 := by ring
  have hnn : 0 ≤ a * b * (x.pGen k - y.pGen k) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

/-- Euclidean dispatch projection predicate: `xProj` is an AC-feasible state whose active generation
vector `xProj.pGen` minimizes squared Euclidean distance to `pHat` across `acFeasibleSet grid`. -/
def IsProjectedDispatch [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (pHat : G → ℝ) (xProj : ACState N G E) : Prop :=
  xProj ∈ acFeasibleSet grid ∧
    ∀ x ∈ acFeasibleSet grid, dispatchSqDist pHat xProj ≤ dispatchSqDist pHat x
lemma isProjectedDispatch_def [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (pHat : G → ℝ) :
    IsProjectedDispatch grid pHat = fun xProj : ACState N G E ↦
      xProj ∈ acFeasibleSet grid ∧
        ∀ x ∈ acFeasibleSet grid, dispatchSqDist pHat xProj ≤ dispatchSqDist pHat x := rfl
@[simp, grind =] lemma isProjectedDispatch_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (pHat : G → ℝ) (xProj : ACState N G E) :
    IsProjectedDispatch grid pHat xProj ↔
      xProj ∈ acFeasibleSet grid ∧
        ∀ x ∈ acFeasibleSet grid, dispatchSqDist pHat xProj ≤ dispatchSqDist pHat x := Iff.rfl

/-- Equivalence between `IsProjectedDispatch` and `IsLeast` on squared dispatch distances. -/
theorem isProjectedDispatch_iff_isLeast [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (pHat : G → ℝ) (xProj : ACState N G E) :
    IsProjectedDispatch grid pHat xProj ↔
      xProj ∈ acFeasibleSet grid ∧
        IsLeast (dispatchSqDist pHat '' acFeasibleSet grid) (dispatchSqDist pHat xProj) := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    exact ⟨hfeas, ⟨xProj, hfeas, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx⟩
  · rintro ⟨hfeas, _, hlb⟩
    exact ⟨hfeas, fun x hx ↦ hlb ⟨x, hx, rfl⟩⟩

/-- **Unconditional Global Existence of Euclidean Dispatch Projections**: whenever `acFeasibleSet`
is nonempty, compactness of `acFeasibleSet` and continuity of `dispatchSqDist` guarantee the
existence of a globally closest AC-feasible projected dispatch for every candidate `pHat`. -/
theorem exists_isProjectedDispatch [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} (hne : (acFeasibleSet grid).Nonempty) (pHat : G → ℝ) :
    ∃ xProj : ACState N G E, IsProjectedDispatch grid pHat xProj := by
  obtain ⟨xProj, hxProj, hmin⟩ :=
    (isCompact_acFeasibleSet grid).exists_isMinOn hne (continuous_dispatchSqDist pHat).continuousOn
  exact ⟨xProj, hxProj, fun x hx ↦ hmin hx⟩

/-- Two projected dispatches of the same `pHat` achieve identical squared Euclidean distance. -/
theorem dispatchSqDist_eq_of_isProjectedDispatch [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {pHat : G → ℝ} {xProj₁ xProj₂ : ACState N G E}
    (h₁ : IsProjectedDispatch grid pHat xProj₁) (h₂ : IsProjectedDispatch grid pHat xProj₂) :
    dispatchSqDist pHat xProj₁ = dispatchSqDist pHat xProj₂ :=
  le_antisymm (h₁.2 xProj₂ h₂.1) (h₂.2 xProj₁ h₁.1)

/-- Invariance of `IsProjectedDispatch` under global nodal voltage sign reversal
`negateVoltages`. -/
theorem isProjectedDispatch_negateVoltages_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (pHat : G → ℝ) (xProj : ACState N G E) :
    IsProjectedDispatch grid pHat (negateVoltages xProj) ↔ IsProjectedDispatch grid pHat xProj := by
  rw [isProjectedDispatch_iff, isProjectedDispatch_iff, mem_acFeasibleSet_negateVoltages_iff]
  rfl

/-- **Self-exactness on AC-feasible dispatches**: if `xHat ∈ acFeasibleSet grid`, then `xHat` is a
global Euclidean dispatch projection of its own active generation dispatch `xHat.pGen`. -/
theorem isProjectedDispatch_self_of_mem_acFeasibleSet [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {xHat : ACState N G E} (hxHat : xHat ∈ acFeasibleSet grid) :
    IsProjectedDispatch grid xHat.pGen xHat :=
  ⟨hxHat, fun x _ ↦ by rw [dispatchSqDist_self]; exact dispatchSqDist_nonneg xHat.pGen x⟩

/-- **Uniqueness of projected active dispatch on AC-feasible inputs**: if
`xHat ∈ acFeasibleSet grid` and `IsProjectedDispatch grid xHat.pGen xProj`, then
`xProj.pGen = xHat.pGen`. -/
theorem pGen_eq_of_isProjectedDispatch_of_mem_acFeasibleSet [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {xHat xProj : ACState N G E}
    (hxHat : xHat ∈ acFeasibleSet grid) (hProj : IsProjectedDispatch grid xHat.pGen xProj) :
    xProj.pGen = xHat.pGen := by
  have hle : dispatchSqDist xHat.pGen xProj ≤ 0 := by
    simpa only [dispatchSqDist_self] using hProj.2 xHat hxHat
  have hzero : dispatchSqDist xHat.pGen xProj = 0 :=
    le_antisymm hle (dispatchSqDist_nonneg xHat.pGen xProj)
  exact (dispatchSqDist_eq_zero_iff xHat.pGen xProj).mp hzero

/-! #### Total generation cost and percentage optimality gap -/

/-- Total active power generation cost `∑ k, grid.genCost k (p k)` evaluated directly on a dispatch
vector `p : G → ℝ`. -/
def totalGenCost [Fintype G] (grid : PowerGrid N G E) (p : G → ℝ) : ℝ :=
  ∑ k : G, grid.genCost k (p k)
lemma totalGenCost_def [Fintype G] (grid : PowerGrid N G E) :
    totalGenCost grid = fun p : G → ℝ ↦ ∑ k : G, grid.genCost k (p k) := rfl
@[simp, grind =] lemma totalGenCost_apply [Fintype G] (grid : PowerGrid N G E) (p : G → ℝ) :
    totalGenCost grid p = ∑ k : G, grid.genCost k (p k) := rfl

/-- Evaluating `totalGenCost` on `x.pGen` coincides with `acObjective grid x`. -/
theorem totalGenCost_pGen [Fintype G] (grid : PowerGrid N G E) (x : ACState N G E) :
    totalGenCost grid x.pGen = acObjective grid x := rfl

/-- Percentage optimality gap `100 * |totalGenCost pProj - totalGenCost pStar| / totalGenCost pStar`
comparing a projected dispatch `pProj` against an AC-optimal dispatch `pStar`. -/
noncomputable def optimalityGapPct [Fintype G] (grid : PowerGrid N G E) (pProj pStar : G → ℝ) : ℝ :=
  100 * |totalGenCost grid pProj - totalGenCost grid pStar| / totalGenCost grid pStar
lemma optimalityGapPct_def [Fintype G] (grid : PowerGrid N G E) :
    optimalityGapPct grid = fun pProj pStar : G → ℝ ↦
      100 * |totalGenCost grid pProj - totalGenCost grid pStar| / totalGenCost grid pStar := rfl
@[simp, grind =] lemma optimalityGapPct_apply [Fintype G]
    (grid : PowerGrid N G E) (pProj pStar : G → ℝ) :
    optimalityGapPct grid pProj pStar =
      100 * |totalGenCost grid pProj - totalGenCost grid pStar| / totalGenCost grid pStar := rfl

/-- Nonnegativity of `optimalityGapPct` under strictly positive reference cost
`0 < totalGenCost grid pStar`. -/
theorem optimalityGapPct_nonneg [Fintype G] {grid : PowerGrid N G E}
    (pProj : G → ℝ) {pStar : G → ℝ} (hStar : 0 < totalGenCost grid pStar) :
    0 ≤ optimalityGapPct grid pProj pStar := by
  rw [optimalityGapPct_apply]
  exact div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hStar.le

/-- Self optimality gap vanishes identically. -/
theorem optimalityGapPct_self [Fintype G] (grid : PowerGrid N G E) (p : G → ℝ) :
    optimalityGapPct grid p p = 0 := by simp

/-- For nonzero reference cost `totalGenCost grid pStar ≠ 0`, `optimalityGapPct` vanishes if and
only if `totalGenCost grid pProj = totalGenCost grid pStar`. -/
theorem optimalityGapPct_eq_zero_iff [Fintype G] {grid : PowerGrid N G E}
    {pProj pStar : G → ℝ} (hStar : totalGenCost grid pStar ≠ 0) :
    optimalityGapPct grid pProj pStar = 0 ↔ totalGenCost grid pProj = totalGenCost grid pStar := by
  rw [optimalityGapPct_apply, div_eq_zero_iff]
  constructor
  · rintro (hmul | hden)
    · have habs : |totalGenCost grid pProj - totalGenCost grid pStar| = 0 := by linarith
      exact sub_eq_zero.mp (abs_eq_zero.mp habs)
    · exact absurd hden hStar
  · intro heq
    left
    rw [heq, sub_self, abs_zero, mul_zero]

/-- **Sign-free numerator reduction of `optimalityGapPct`**: when `xProj` is a projected
AC-feasible dispatch and `xStar` is AC-optimal, `acObjective grid xStar ≤ acObjective grid xProj`
drops the absolute value cleanly. -/
theorem optimalityGapPct_eq_of_isProjectedDispatch_isACOptimal [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {pHat : G → ℝ} {xProj xStar : ACState N G E}
    (hProj : IsProjectedDispatch grid pHat xProj) (hStar : IsACOptimal grid xStar) :
    optimalityGapPct grid xProj.pGen xStar.pGen =
      100 * (acObjective grid xProj - acObjective grid xStar) / acObjective grid xStar := by
  have hle : acObjective grid xStar ≤ acObjective grid xProj := hStar.2 xProj hProj.1
  rw [optimalityGapPct_apply, totalGenCost_pGen, totalGenCost_pGen,
    abs_of_nonneg (sub_nonneg.mpr hle)]

/-- **Zero-gap optimality characterization**: when `IsProjectedDispatch grid pHat xProj`,
`IsACOptimal grid xStar`, and `0 < acObjective grid xStar`, the percentage optimality gap vanishes
if and only if the projected state `xProj` is itself globally optimal for AC-OPF. -/
theorem optimalityGapPct_eq_zero_iff_isACOptimal [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {pHat : G → ℝ} {xProj xStar : ACState N G E}
    (hProj : IsProjectedDispatch grid pHat xProj) (hStar : IsACOptimal grid xStar)
    (hpos : 0 < acObjective grid xStar) :
    optimalityGapPct grid xProj.pGen xStar.pGen = 0 ↔ IsACOptimal grid xProj := by
  have hne : totalGenCost grid xStar.pGen ≠ 0 := by
    rw [totalGenCost_pGen]; exact hpos.ne'
  rw [optimalityGapPct_eq_zero_iff hne, totalGenCost_pGen, totalGenCost_pGen]
  constructor
  · intro heq
    exact ⟨hProj.1, fun x hx ↦ heq.le.trans (hStar.2 x hx)⟩
  · intro hOpt
    exact le_antisymm (hOpt.2 xStar hStar.1) (hStar.2 xProj hProj.1)

/-- **Combined optimality-gap reduction and zero-gap optimality criterion** under strictly positive
optimal AC generation cost `0 < acObjective grid xStar`. -/
theorem optimalityGapPct_of_isProjectedDispatch_isACOptimal [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {pHat : G → ℝ} {xProj xStar : ACState N G E}
    (hProj : IsProjectedDispatch grid pHat xProj) (hStar : IsACOptimal grid xStar)
    (hpos : 0 < acObjective grid xStar) :
    optimalityGapPct grid xProj.pGen xStar.pGen =
        100 * (acObjective grid xProj - acObjective grid xStar) / acObjective grid xStar ∧
      (optimalityGapPct grid xProj.pGen xStar.pGen = 0 ↔ IsACOptimal grid xProj) :=
  ⟨optimalityGapPct_eq_of_isProjectedDispatch_isACOptimal hProj hStar,
   optimalityGapPct_eq_zero_iff_isACOptimal hProj hStar hpos⟩

/-! #### Root-mean-square distance to feasibility -/

/-- Root-mean-square active power dispatch distance
`√((1 / |G|) * ∑ k, (pProj k - pHat k) ^ 2)` between a candidate dispatch `pHat` and its AC-feasible
projection `pProj`. -/
noncomputable def distanceToFeasibility [Fintype G] (pProj pHat : G → ℝ) : ℝ :=
  Real.sqrt ((1 / (Fintype.card G : ℝ)) * ∑ k : G, (pProj k - pHat k) ^ 2)
lemma distanceToFeasibility_def [Fintype G] :
    distanceToFeasibility (G := G) = fun pProj pHat ↦
      Real.sqrt ((1 / (Fintype.card G : ℝ)) * ∑ k : G, (pProj k - pHat k) ^ 2) := rfl
@[simp, grind =] lemma distanceToFeasibility_apply [Fintype G] (pProj pHat : G → ℝ) :
    distanceToFeasibility pProj pHat =
      Real.sqrt ((1 / (Fintype.card G : ℝ)) * ∑ k : G, (pProj k - pHat k) ^ 2) := rfl

/-- Nonnegativity of `distanceToFeasibility`. -/
theorem distanceToFeasibility_nonneg [Fintype G] (pProj pHat : G → ℝ) :
    0 ≤ distanceToFeasibility pProj pHat :=
  Real.sqrt_nonneg _

/-- Symmetry of `distanceToFeasibility`. -/
theorem distanceToFeasibility_symm [Fintype G] (pProj pHat : G → ℝ) :
    distanceToFeasibility pProj pHat = distanceToFeasibility pHat pProj := by
  simp only [distanceToFeasibility_apply]
  congr 2
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Self distance to feasibility vanishes identically. -/
theorem distanceToFeasibility_self [Fintype G] (p : G → ℝ) :
    distanceToFeasibility p p = 0 := by simp

/-- Exact quadratic bridge between `distanceToFeasibility` and `dispatchSqDist` on any network with
at least one generating unit `[Nonempty G]`. -/
theorem sq_distanceToFeasibility_eq_dispatchSqDist [Fintype G] [Nonempty G]
    (pHat : G → ℝ) (xProj : ACState N G E) :
    distanceToFeasibility xProj.pGen pHat ^ 2 =
      (1 / (Fintype.card G : ℝ)) * dispatchSqDist pHat xProj := by
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (∑ k : G, (xProj.pGen k - pHat k) ^ 2) = dispatchSqDist pHat xProj := by
    rw [dispatchSqDist_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [distanceToFeasibility_apply, hsum]
  exact Real.sq_sqrt (mul_nonneg (div_pos one_pos hcard).le (dispatchSqDist_nonneg pHat xProj))

/-- Under `[Nonempty G]`, `distanceToFeasibility pProj pHat = 0` holds if and only if
`pProj = pHat`. -/
theorem distanceToFeasibility_eq_zero_iff [Fintype G] [Nonempty G] (pProj pHat : G → ℝ) :
    distanceToFeasibility pProj pHat = 0 ↔ pProj = pHat := by
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hinv : (0 : ℝ) < 1 / (Fintype.card G : ℝ) := div_pos one_pos hcard
  have hsum_nn : 0 ≤ ∑ k : G, (pProj k - pHat k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [distanceToFeasibility_apply, Real.sqrt_eq_zero (mul_nonneg hinv.le hsum_nn), mul_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · rintro (hbad | hsum)
    · exact absurd hbad hinv.ne'
    · ext k
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hsum k (Finset.mem_univ k)))
  · rintro rfl
    right
    intro _ _
    simp

/-- Under `[Nonempty G]`, `distanceToFeasibility pProj pHat` is strictly positive if and only if
`pProj ≠ pHat`. -/
theorem distanceToFeasibility_pos_iff_ne [Fintype G] [Nonempty G] (pProj pHat : G → ℝ) :
    0 < distanceToFeasibility pProj pHat ↔ pProj ≠ pHat := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, distanceToFeasibility_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨distanceToFeasibility_nonneg pProj pHat, h⟩⟩

/-- **Minimality of `distanceToFeasibility` across AC-feasible dispatches**: if `xProj` is a
Euclidean dispatch projection of `pHat`, then `distanceToFeasibility xProj.pGen pHat` minimizes
root-mean-square deviation over all `x ∈ acFeasibleSet grid`. -/
theorem distanceToFeasibility_le_of_isProjectedDispatch [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {pHat : G → ℝ} {xProj x : ACState N G E}
    (hProj : IsProjectedDispatch grid pHat xProj) (hx : x ∈ acFeasibleSet grid) :
    distanceToFeasibility xProj.pGen pHat ≤ distanceToFeasibility x.pGen pHat := by
  simp only [distanceToFeasibility_apply]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h1 : (∑ k : G, (xProj.pGen k - pHat k) ^ 2) = dispatchSqDist pHat xProj :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ k : G, (x.pGen k - pHat k) ^ 2) = dispatchSqDist pHat x :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]
  exact hProj.2 x hx

/-- Under `[Nonempty G]`, the distance to feasibility of a projected dispatch vanishes if and only
if `pHat` is realizable as `x.pGen` for some `x ∈ acFeasibleSet grid`. -/
theorem distanceToFeasibility_eq_zero_iff_exists_mem_acFeasibleSet [Fintype G] [Fintype E]
    [Nonempty G] {grid : PowerGrid N G E} {pHat : G → ℝ} {xProj : ACState N G E}
    (hProj : IsProjectedDispatch grid pHat xProj) :
    distanceToFeasibility xProj.pGen pHat = 0 ↔ ∃ x ∈ acFeasibleSet grid, x.pGen = pHat := by
  rw [distanceToFeasibility_eq_zero_iff]
  constructor
  · intro heq
    exact ⟨xProj, hProj.1, heq⟩
  · rintro ⟨x, hx, rfl⟩
    exact pGen_eq_of_isProjectedDispatch_of_mem_acFeasibleSet hx hProj

end DispatchMetrics

end Papers.arxiv_2501_05623
