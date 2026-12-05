module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lucca Rodrigues Pinto, Wilson de Souza Junior, Jaime Laelson Jacob, Luis Alfonso Gallego Pareja,
and Taufik Abrão, "Manifolds in Power Systems Optimization", arXiv:2507.06883 (v1),
https://arxiv.org/abs/2507.06883. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Branch-Flow (DistFlow) Power Flow Optimization in Electric Power Distribution Systems

This module formalizes Section V-A ("Power Flow in Electric Power Distribution Systems",
Equations `(10)`–`(17)`, `\label{FP:eq1}`–`\label{FP:eq8}`) of Lucca Rodrigues Pinto,
Wilson de Souza Junior, Jaime Laelson Jacob, Luis Alfonso Gallego Pareja, and Taufik Abrão,
*Manifolds in Power Systems Optimization* (`arXiv:2507.06883v1`), under standard Lean axioms:

1. **Distribution network and branch-flow carriers**: `PowerFlow.DistributionNetwork` and the real
   vector space `PowerFlow.DistFlowAllocation` carrying branch current magnitudes $I_{ij}$,
   receiving-end active and reactive branch powers $(P_{ij}, Q_{ij})$, bus voltage magnitudes $V_i$,
   and substation power injections $(P_i^s, Q_i^s)$, together with the active-loss objective
   `PowerFlow.distFlowLoss` (`\label{FP:eq1}`) and exact DistFlow constraint predicates
   `PowerFlow.HasActivePowerBalance` (`\label{FP:eq2}`), `PowerFlow.HasReactivePowerBalance`
   (`\label{FP:eq3}`), `PowerFlow.HasVoltageDropEq` (`\label{FP:eq4}`),
   `PowerFlow.HasApparentPowerEq` (`\label{FP:eq5}`), `PowerFlow.HasCurrentBounds`
   (`\label{FP:eq6}`), `PowerFlow.HasVoltageBounds` (`\label{FP:eq7}`),
   `PowerFlow.IsDistFlowPhysicsFeasible`, and `PowerFlow.IsDistFlowFeasible`.
2. **AC complex phasor-to-DistFlow derivation and global power conservation**: mapping AC bus
   voltage phasors $\vec{V}_i$, branch current phasors $\vec{I}_{ij}$, and substation complex power
   injections via `PowerFlow.distFlowOfPhasors` satisfies all four physical DistFlow equations
   (`\label{FP:eq2}`–`\label{FP:eq5}`) whenever $Z_{ij}^2 = R_{ij}^2 + X_{ij}^2$, Ohm's law
   $\vec{V}_i - \vec{V}_j = (R_{ij} + \mathrm{i} X_{ij}) \vec{I}_{ij}$ holds on each branch, and
   nodal complex power balance (or Kirchhoff's current law) holds at every bus
   (`PowerFlow.isDistFlowPhysicsFeasible_distFlowOfPhasors`,
   `PowerFlow.isDistFlowPhysicsFeasible_distFlowOfPhasors_of_kcl`,
   `PowerFlow.isDistFlowFeasible_distFlowOfPhasors_of_kcl`), along with global active and reactive
   power conservation (`PowerFlow.sum_subP_eq_sum_demandP_add_distFlowLoss`,
   `PowerFlow.sum_subQ_eq_sum_demandQ_add_reactiveLoss`).
3. **Separability and convexity of the active-loss objective**: the scalar second derivative of each
   branch loss term $I_{ij} \mapsto R_{ij} I_{ij}^2$ equals $2 R_{ij}$ (`\label{FP:eq8}`,
   `PowerFlow.branchLoss_secondDeriv_eq`, `PowerFlow.branchLoss_secondDeriv_pos`), yielding
   convexity of `PowerFlow.distFlowLoss` on the full allocation space for nonnegative resistances
   (`PowerFlow.convexOn_distFlowLoss`) and strict convexity on the branch-current space for strictly
   positive resistances (`PowerFlow.strictConvexOn_lineLoss_of_pos`).
4. **Non-convexity of the DistFlow constraint set and convexity of the rotated SOCP relaxation**:
   an explicit non-degenerate two-bus radial feeder `PowerFlow.twoBusFeeder` admitting distinct AC
   phasor-realizable feasible allocations (`PowerFlow.twoBusHighCurrentAlloc`,
   `PowerFlow.twoBusLowCurrentAlloc`, `PowerFlow.nonempty_distFlowFeasible_twoBusFeeder`) whose
   midpoint violates the apparent-power equality `\label{FP:eq5}`, refuting convexity both with and
   without zero-injection constraints at load buses
   (`PowerFlow.not_convex_distFlowFeasible_twoBusFeeder`,
   `PowerFlow.not_convex_distFlowFeasible_twoBusFeeder_singleSource`), contrasted with the convex
   Farivar–Low rotated second-order cone relaxation `PowerFlow.rotatedSOCPCone` and network-level
   SOCP feasible set `PowerFlow.socpRelaxedFeasibleSet`
   (`PowerFlow.mem_rotatedSOCPCone_of_apparentPowerEq`, `PowerFlow.convex_rotatedSOCPCone`,
   `PowerFlow.mem_socpRelaxedFeasibleSet_socpLift`, `PowerFlow.convex_socpRelaxedFeasibleSet`,
   `PowerFlow.nonempty_socpRelaxedFeasibleSet_twoBusFeeder`).

## Main declarations

- `PowerFlow.DistributionNetwork`, `PowerFlow.DistFlowAllocation`,
  `PowerFlow.incomingLines`, `PowerFlow.outgoingLines`, `PowerFlow.distFlowLoss`.
- `PowerFlow.HasActivePowerBalance`, `PowerFlow.HasReactivePowerBalance`,
  `PowerFlow.HasVoltageDropEq`, `PowerFlow.HasApparentPowerEq`,
  `PowerFlow.HasCurrentBounds`, `PowerFlow.HasVoltageBounds`,
  `PowerFlow.IsDistFlowPhysicsFeasible`, `PowerFlow.IsDistFlowFeasible`.
- `PowerFlow.distFlowOfPhasors`, `PowerFlow.sendingComplexPower_of_ohm`,
  `PowerFlow.hasVoltageDropEq_distFlowOfPhasors`, `PowerFlow.hasApparentPowerEq_distFlowOfPhasors`,
  `PowerFlow.isDistFlowPhysicsFeasible_distFlowOfPhasors`,
  `PowerFlow.isDistFlowPhysicsFeasible_distFlowOfPhasors_of_kcl`,
  `PowerFlow.isDistFlowFeasible_distFlowOfPhasors_of_kcl`,
  `PowerFlow.sum_subP_eq_sum_demandP_add_distFlowLoss`,
  `PowerFlow.sum_subQ_eq_sum_demandQ_add_reactiveLoss`.
- `PowerFlow.branchLoss_secondDeriv_eq`, `PowerFlow.branchLoss_secondDeriv_pos`,
  `PowerFlow.convexOn_distFlowLoss`, `PowerFlow.strictConvexOn_lineLoss_of_pos`.
- `PowerFlow.twoBusFeeder`, `PowerFlow.twoBusHighCurrentAlloc`, `PowerFlow.twoBusLowCurrentAlloc`,
  `PowerFlow.isDistFlowFeasible_twoBusHighCurrentAlloc`,
  `PowerFlow.isDistFlowFeasible_twoBusLowCurrentAlloc`,
  `PowerFlow.nonempty_distFlowFeasible_twoBusFeeder`,
  `PowerFlow.not_convex_distFlowFeasible_twoBusFeeder`,
  `PowerFlow.not_convex_distFlowFeasible_twoBusFeeder_singleSource`.
- `PowerFlow.rotatedSOCPCone`, `PowerFlow.mem_rotatedSOCPCone_of_apparentPowerEq`,
  `PowerFlow.convex_rotatedSOCPCone`, `PowerFlow.socpLift`, `PowerFlow.socpRelaxedFeasibleSet`,
  `PowerFlow.mem_socpRelaxedFeasibleSet_socpLift`, `PowerFlow.convex_socpRelaxedFeasibleSet`,
  `PowerFlow.nonempty_socpRelaxedFeasibleSet_twoBusFeeder`.

## Source correspondence

- `arXiv:2507.06883v1`, Section V-A ("Power Flow in Electric Power Distribution Systems"):
  - Single-line EPDS parameters and branch-flow decision variables (lines 781–817):
    `PowerFlow.DistributionNetwork`, `PowerFlow.DistFlowAllocation`, `PowerFlow.incomingLines`,
    `PowerFlow.outgoingLines`.
  - Active power loss objective `\label{FP:eq1}` (line 805): `PowerFlow.distFlowLoss`,
    `PowerFlow.distFlowLoss_nonneg`.
  - Active and reactive nodal power balance `\label{FP:eq2}`–`\label{FP:eq3}` (lines 807–808, 818)
    and global power conservation: `PowerFlow.HasActivePowerBalance`,
    `PowerFlow.HasReactivePowerBalance`, `PowerFlow.sum_subP_eq_sum_demandP_add_distFlowLoss`,
    `PowerFlow.sum_subQ_eq_sum_demandQ_add_reactiveLoss`.
  - Branch voltage drop `\label{FP:eq4}`, apparent power `\label{FP:eq5}`, current limits
    `\label{FP:eq6}`, voltage limits `\label{FP:eq7}`, and AC phasor derivation from
    $\vec{V}_i - \vec{V}_j = (R_{ij} + \mathrm{i} X_{ij}) \vec{I}_{ij}$ (lines 809–822):
    `PowerFlow.HasVoltageDropEq`, `PowerFlow.HasApparentPowerEq`, `PowerFlow.HasCurrentBounds`,
    `PowerFlow.HasVoltageBounds`, `PowerFlow.IsDistFlowPhysicsFeasible`,
    `PowerFlow.IsDistFlowFeasible`, `PowerFlow.distFlowOfPhasors`,
    `PowerFlow.sendingComplexPower_of_ohm`, `PowerFlow.hasVoltageDropEq_distFlowOfPhasors`,
    `PowerFlow.hasApparentPowerEq_distFlowOfPhasors`,
    `PowerFlow.isDistFlowPhysicsFeasible_distFlowOfPhasors`,
    `PowerFlow.isDistFlowPhysicsFeasible_distFlowOfPhasors_of_kcl`,
    `PowerFlow.isDistFlowFeasible_distFlowOfPhasors_of_kcl`.
  - Separable objective second derivative `\label{FP:eq8}` and convexity (lines 824–830):
    `PowerFlow.branchLoss_secondDeriv_eq`, `PowerFlow.branchLoss_secondDeriv_pos`,
    `PowerFlow.convexOn_distFlowLoss`, `PowerFlow.strictConvexOn_lineLoss_of_pos`.
  - Non-convexity of the DistFlow constraint set from `\label{FP:eq5}` (line 832) and SOCP
    convexification (line 836): `PowerFlow.twoBusFeeder`, `PowerFlow.twoBusHighCurrentAlloc`,
    `PowerFlow.twoBusLowCurrentAlloc`, `PowerFlow.nonempty_distFlowFeasible_twoBusFeeder`,
    `PowerFlow.not_convex_distFlowFeasible_twoBusFeeder`,
    `PowerFlow.not_convex_distFlowFeasible_twoBusFeeder_singleSource`, `PowerFlow.rotatedSOCPCone`,
    `PowerFlow.mem_rotatedSOCPCone_of_apparentPowerEq`, `PowerFlow.convex_rotatedSOCPCone`,
    `PowerFlow.socpLift`, `PowerFlow.socpRelaxedFeasibleSet`,
    `PowerFlow.mem_socpRelaxedFeasibleSet_socpLift`, `PowerFlow.convex_socpRelaxedFeasibleSet`,
    `PowerFlow.nonempty_socpRelaxedFeasibleSet_twoBusFeeder`.

-/

@[expose] public section

namespace Papers.«arxiv_2507_06883».PowerFlow

/-! ### Distribution network parameters and branch-flow decision vector space -/

section Carriers

/-- Single-phase equivalent electric power distribution network over bus index type `B` ($\Omega_b$)
and directed distribution line index type `L` ($\Omega_l$), carrying line series resistances,
inductive reactances, impedance magnitudes, constant bus power demands, and operational current and
voltage magnitude bounds. -/
@[ext]
structure DistributionNetwork (B L : Type*) where
  /-- Sending (initial) bus $i \in \Omega_b$ of each directed branch $ij \in \Omega_l$. -/
  sender : L → B
  /-- Receiving (terminal) bus $j \in \Omega_b$ of each directed branch $ij \in \Omega_l$. -/
  receiver : L → B
  /-- Series resistance $R_{ij}$ of each branch $ij \in \Omega_l$. -/
  lineR : L → ℝ
  /-- Series inductive reactance $X_{ij}$ of each branch $ij \in \Omega_l$. -/
  lineX : L → ℝ
  /-- Series impedance magnitude $Z_{ij}$ of each branch $ij \in \Omega_l$. -/
  lineZ : L → ℝ
  /-- Constant demanded active power $P_i^d$ at each bus $i \in \Omega_b$. -/
  demandP : B → ℝ
  /-- Constant demanded reactive power $Q_i^d$ at each bus $i \in \Omega_b$. -/
  demandQ : B → ℝ
  /-- Lower current magnitude limit $\underline{I}_{ij}$ on each branch $ij \in \Omega_l$. -/
  minI : L → ℝ
  /-- Upper current magnitude limit $\overline{I}_{ij}$ on each branch $ij \in \Omega_l$. -/
  maxI : L → ℝ
  /-- Lower voltage magnitude limit $\underline{V}_i$ at each bus $i \in \Omega_b$. -/
  minV : B → ℝ
  /-- Upper voltage magnitude limit $\overline{V}_i$ at each bus $i \in \Omega_b$. -/
  maxV : B → ℝ

/-- Decision allocation $(I_{ij}, P_{ij}, Q_{ij}, V_i, P_i^s, Q_i^s)$ for the DistFlow optimization
problem over buses `B` and directed branches `L`. -/
@[ext]
structure DistFlowAllocation (B L : Type*) where
  /-- Branch current magnitude $I_{ij}$ on each line $ij \in \Omega_l$. -/
  lineI : L → ℝ
  /-- Receiving-end active branch power $P_{ij}$ arriving at `receiver e` on $ij \in \Omega_l$. -/
  lineP : L → ℝ
  /-- Receiving-end reactive branch power $Q_{ij}$ arriving at `receiver e` on $ij \in \Omega_l$. -/
  lineQ : L → ℝ
  /-- Voltage magnitude $V_i$ at each bus $i \in \Omega_b$. -/
  busV : B → ℝ
  /-- Substation active power injection $P_i^s$ at each bus $i \in \Omega_b$. -/
  subP : B → ℝ
  /-- Substation reactive power injection $Q_i^s$ at each bus $i \in \Omega_b$. -/
  subQ : B → ℝ

namespace DistFlowAllocation

variable {B L : Type*}

/-- Zero DistFlow allocation with all branch and bus variables identically zero. -/
instance : Zero (DistFlowAllocation B L) where
  zero := ⟨0, 0, 0, 0, 0, 0⟩

/-- Pointwise sum of two DistFlow allocations. -/
instance : Add (DistFlowAllocation B L) where
  add s₁ s₂ :=
    ⟨s₁.lineI + s₂.lineI, s₁.lineP + s₂.lineP, s₁.lineQ + s₂.lineQ,
      s₁.busV + s₂.busV, s₁.subP + s₂.subP, s₁.subQ + s₂.subQ⟩

/-- Pointwise negation of a DistFlow allocation. -/
instance : Neg (DistFlowAllocation B L) where
  neg s := ⟨-s.lineI, -s.lineP, -s.lineQ, -s.busV, -s.subP, -s.subQ⟩

/-- Pointwise difference of two DistFlow allocations. -/
instance : Sub (DistFlowAllocation B L) where
  sub s₁ s₂ :=
    ⟨s₁.lineI - s₂.lineI, s₁.lineP - s₂.lineP, s₁.lineQ - s₂.lineQ,
      s₁.busV - s₂.busV, s₁.subP - s₂.subP, s₁.subQ - s₂.subQ⟩

/-- Pointwise scalar multiplication of a DistFlow allocation by any scalar acting on `ℝ`. -/
instance {M : Type*} [SMul M ℝ] : SMul M (DistFlowAllocation B L) where
  smul c s := ⟨c • s.lineI, c • s.lineP, c • s.lineQ, c • s.busV, c • s.subP, c • s.subQ⟩

@[simp, grind =] lemma zero_lineI : (0 : DistFlowAllocation B L).lineI = 0 := rfl
@[simp, grind =] lemma zero_lineP : (0 : DistFlowAllocation B L).lineP = 0 := rfl
@[simp, grind =] lemma zero_lineQ : (0 : DistFlowAllocation B L).lineQ = 0 := rfl
@[simp, grind =] lemma zero_busV : (0 : DistFlowAllocation B L).busV = 0 := rfl
@[simp, grind =] lemma zero_subP : (0 : DistFlowAllocation B L).subP = 0 := rfl
@[simp, grind =] lemma zero_subQ : (0 : DistFlowAllocation B L).subQ = 0 := rfl

@[simp, grind =]
lemma add_lineI (s₁ s₂ : DistFlowAllocation B L) : (s₁ + s₂).lineI = s₁.lineI + s₂.lineI := rfl
@[simp, grind =]
lemma add_lineP (s₁ s₂ : DistFlowAllocation B L) : (s₁ + s₂).lineP = s₁.lineP + s₂.lineP := rfl
@[simp, grind =]
lemma add_lineQ (s₁ s₂ : DistFlowAllocation B L) : (s₁ + s₂).lineQ = s₁.lineQ + s₂.lineQ := rfl
@[simp, grind =]
lemma add_busV (s₁ s₂ : DistFlowAllocation B L) : (s₁ + s₂).busV = s₁.busV + s₂.busV := rfl
@[simp, grind =]
lemma add_subP (s₁ s₂ : DistFlowAllocation B L) : (s₁ + s₂).subP = s₁.subP + s₂.subP := rfl
@[simp, grind =]
lemma add_subQ (s₁ s₂ : DistFlowAllocation B L) : (s₁ + s₂).subQ = s₁.subQ + s₂.subQ := rfl

@[simp, grind =] lemma neg_lineI (s : DistFlowAllocation B L) : (-s).lineI = -s.lineI := rfl
@[simp, grind =] lemma neg_lineP (s : DistFlowAllocation B L) : (-s).lineP = -s.lineP := rfl
@[simp, grind =] lemma neg_lineQ (s : DistFlowAllocation B L) : (-s).lineQ = -s.lineQ := rfl
@[simp, grind =] lemma neg_busV (s : DistFlowAllocation B L) : (-s).busV = -s.busV := rfl
@[simp, grind =] lemma neg_subP (s : DistFlowAllocation B L) : (-s).subP = -s.subP := rfl
@[simp, grind =] lemma neg_subQ (s : DistFlowAllocation B L) : (-s).subQ = -s.subQ := rfl

@[simp, grind =]
lemma sub_lineI (s₁ s₂ : DistFlowAllocation B L) : (s₁ - s₂).lineI = s₁.lineI - s₂.lineI := rfl
@[simp, grind =]
lemma sub_lineP (s₁ s₂ : DistFlowAllocation B L) : (s₁ - s₂).lineP = s₁.lineP - s₂.lineP := rfl
@[simp, grind =]
lemma sub_lineQ (s₁ s₂ : DistFlowAllocation B L) : (s₁ - s₂).lineQ = s₁.lineQ - s₂.lineQ := rfl
@[simp, grind =]
lemma sub_busV (s₁ s₂ : DistFlowAllocation B L) : (s₁ - s₂).busV = s₁.busV - s₂.busV := rfl
@[simp, grind =]
lemma sub_subP (s₁ s₂ : DistFlowAllocation B L) : (s₁ - s₂).subP = s₁.subP - s₂.subP := rfl
@[simp, grind =]
lemma sub_subQ (s₁ s₂ : DistFlowAllocation B L) : (s₁ - s₂).subQ = s₁.subQ - s₂.subQ := rfl

@[simp, grind =]
lemma smul_lineI {M : Type*} [SMul M ℝ] (c : M) (s : DistFlowAllocation B L) :
    (c • s).lineI = c • s.lineI := rfl
@[simp, grind =]
lemma smul_lineP {M : Type*} [SMul M ℝ] (c : M) (s : DistFlowAllocation B L) :
    (c • s).lineP = c • s.lineP := rfl
@[simp, grind =]
lemma smul_lineQ {M : Type*} [SMul M ℝ] (c : M) (s : DistFlowAllocation B L) :
    (c • s).lineQ = c • s.lineQ := rfl
@[simp, grind =]
lemma smul_busV {M : Type*} [SMul M ℝ] (c : M) (s : DistFlowAllocation B L) :
    (c • s).busV = c • s.busV := rfl
@[simp, grind =]
lemma smul_subP {M : Type*} [SMul M ℝ] (c : M) (s : DistFlowAllocation B L) :
    (c • s).subP = c • s.subP := rfl
@[simp, grind =]
lemma smul_subQ {M : Type*} [SMul M ℝ] (c : M) (s : DistFlowAllocation B L) :
    (c • s).subQ = c • s.subQ := rfl

/-- Abelian group structure on `DistFlowAllocation B L` defined componentwise. -/
instance : AddCommGroup (DistFlowAllocation B L) where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul n a := n • a
  nsmul_zero a := by ext <;> exact zero_smul ℕ _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ n
  zsmul z a := z • a
  zsmul_zero' a := by ext <;> exact zero_smul ℤ _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _

/-- Real vector space structure on `DistFlowAllocation B L` defined componentwise. -/
instance : Module ℝ (DistFlowAllocation B L) where
  one_smul a := by ext <;> exact one_smul ℝ _
  mul_smul r₁ r₂ a := by ext <;> exact mul_smul r₁ r₂ _
  smul_zero r := by ext <;> exact smul_zero r
  smul_add r a b := by ext <;> exact smul_add r _ _
  add_smul r₁ r₂ a := by ext <;> exact add_smul r₁ r₂ _
  zero_smul a := by ext <;> exact zero_smul ℝ _

end DistFlowAllocation

end Carriers

/-! ### Exact DistFlow objective and constraint predicates (`\label{FP:eq1}`–`\label{FP:eq7}`) -/

section DistFlowEquations

variable {B L : Type*}

/-- Finite set of incoming distribution lines terminating at bus `b`
($\{e \in \Omega_l \mid \mathrm{receiver}(e) = b\}$). -/
noncomputable def incomingLines [Fintype L] (net : DistributionNetwork B L) (b : B) : Finset L :=
  by classical exact Finset.univ.filter (fun e ↦ net.receiver e = b)

lemma incomingLines_def [Fintype L] (net : DistributionNetwork B L) (b : B) :
    incomingLines net b = by classical exact Finset.univ.filter (fun e ↦ net.receiver e = b) := rfl

@[simp, grind =]
lemma mem_incomingLines [Fintype L] (net : DistributionNetwork B L) (b : B) (e : L) :
    e ∈ incomingLines net b ↔ net.receiver e = b := by
  classical simp [incomingLines_def]

lemma incomingLines_eq_filter [Fintype L] [DecidableEq B]
    (net : DistributionNetwork B L) (b : B) :
    incomingLines net b = Finset.univ.filter (fun e ↦ net.receiver e = b) := by
  ext e; simp

/-- Finite set of outgoing distribution lines originating at bus `b`
($\{e \in \Omega_l \mid \mathrm{sender}(e) = b\}$). -/
noncomputable def outgoingLines [Fintype L] (net : DistributionNetwork B L) (b : B) : Finset L :=
  by classical exact Finset.univ.filter (fun e ↦ net.sender e = b)

lemma outgoingLines_def [Fintype L] (net : DistributionNetwork B L) (b : B) :
    outgoingLines net b = by classical exact Finset.univ.filter (fun e ↦ net.sender e = b) := rfl

@[simp, grind =]
lemma mem_outgoingLines [Fintype L] (net : DistributionNetwork B L) (b : B) (e : L) :
    e ∈ outgoingLines net b ↔ net.sender e = b := by
  classical simp [outgoingLines_def]

lemma outgoingLines_eq_filter [Fintype L] [DecidableEq B]
    (net : DistributionNetwork B L) (b : B) :
    outgoingLines net b = Finset.univ.filter (fun e ↦ net.sender e = b) := by
  ext e; simp

/-- Total active power loss objective $f = \sum_{ij \in \Omega_l} R_{ij} I_{ij}^2$
(Equation `\label{FP:eq1}`). -/
def distFlowLoss [Fintype L] (net : DistributionNetwork B L) (s : DistFlowAllocation B L) : ℝ :=
  ∑ e : L, net.lineR e * (s.lineI e) ^ 2

lemma distFlowLoss_def [Fintype L] (net : DistributionNetwork B L) (s : DistFlowAllocation B L) :
    distFlowLoss net s = ∑ e : L, net.lineR e * (s.lineI e) ^ 2 := rfl

@[simp]
lemma distFlowLoss_zero [Fintype L] (net : DistributionNetwork B L) : distFlowLoss net 0 = 0 := by
  simp [distFlowLoss_def]

/-- Nonnegativity of total active power losses when all line resistances are nonnegative. -/
theorem distFlowLoss_nonneg [Fintype L] {net : DistributionNetwork B L}
    (hR : ∀ e : L, 0 ≤ net.lineR e) (s : DistFlowAllocation B L) :
    0 ≤ distFlowLoss net s :=
  Finset.sum_nonneg fun e _ ↦ mul_nonneg (hR e) (sq_nonneg _)

/-- Nodal active power balance at every bus $i \in \Omega_b$:
$\sum_{ki \in \Omega_l} P_{ki} - \sum_{ij \in \Omega_l} (P_{ij} + R_{ij} I_{ij}^2) + P_i^s = P_i^d$
(Equation `\label{FP:eq2}`). -/
def HasActivePowerBalance [Fintype L]
    (net : DistributionNetwork B L) (s : DistFlowAllocation B L) : Prop :=
  ∀ b : B, (∑ e ∈ incomingLines net b, s.lineP e) -
    (∑ e ∈ outgoingLines net b, (s.lineP e + net.lineR e * (s.lineI e) ^ 2)) +
    s.subP b = net.demandP b

lemma hasActivePowerBalance_def [Fintype L]
    (net : DistributionNetwork B L) (s : DistFlowAllocation B L) :
    HasActivePowerBalance net s = ∀ b : B, (∑ e ∈ incomingLines net b, s.lineP e) -
      (∑ e ∈ outgoingLines net b, (s.lineP e + net.lineR e * (s.lineI e) ^ 2)) +
      s.subP b = net.demandP b := rfl

@[simp, grind =]
lemma hasActivePowerBalance_iff [Fintype L]
    (net : DistributionNetwork B L) (s : DistFlowAllocation B L) :
    HasActivePowerBalance net s ↔ ∀ b : B, (∑ e ∈ incomingLines net b, s.lineP e) -
      (∑ e ∈ outgoingLines net b, (s.lineP e + net.lineR e * (s.lineI e) ^ 2)) +
      s.subP b = net.demandP b := Iff.rfl

/-- Nodal reactive power balance at every bus $i \in \Omega_b$:
$\sum_{ki \in \Omega_l} Q_{ki} - \sum_{ij \in \Omega_l} (Q_{ij} + X_{ij} I_{ij}^2) + Q_i^s = Q_i^d$
(Equation `\label{FP:eq3}`). -/
def HasReactivePowerBalance [Fintype L]
    (net : DistributionNetwork B L) (s : DistFlowAllocation B L) : Prop :=
  ∀ b : B, (∑ e ∈ incomingLines net b, s.lineQ e) -
    (∑ e ∈ outgoingLines net b, (s.lineQ e + net.lineX e * (s.lineI e) ^ 2)) +
    s.subQ b = net.demandQ b

lemma hasReactivePowerBalance_def [Fintype L]
    (net : DistributionNetwork B L) (s : DistFlowAllocation B L) :
    HasReactivePowerBalance net s = ∀ b : B, (∑ e ∈ incomingLines net b, s.lineQ e) -
      (∑ e ∈ outgoingLines net b, (s.lineQ e + net.lineX e * (s.lineI e) ^ 2)) +
      s.subQ b = net.demandQ b := rfl

@[simp, grind =]
lemma hasReactivePowerBalance_iff [Fintype L]
    (net : DistributionNetwork B L) (s : DistFlowAllocation B L) :
    HasReactivePowerBalance net s ↔ ∀ b : B, (∑ e ∈ incomingLines net b, s.lineQ e) -
      (∑ e ∈ outgoingLines net b, (s.lineQ e + net.lineX e * (s.lineI e) ^ 2)) +
      s.subQ b = net.demandQ b := Iff.rfl

/-- Branch voltage-drop equation on every line $ij \in \Omega_l$:
$V_i^2 - 2 (R_{ij} P_{ij} + X_{ij} Q_{ij}) - Z_{ij}^2 I_{ij}^2 - V_j^2 = 0$
(Equation `\label{FP:eq4}`). -/
def HasVoltageDropEq (net : DistributionNetwork B L) (s : DistFlowAllocation B L) : Prop :=
  ∀ e : L, (s.busV (net.sender e)) ^ 2 -
    2 * (net.lineR e * s.lineP e + net.lineX e * s.lineQ e) -
    (net.lineZ e) ^ 2 * (s.lineI e) ^ 2 - (s.busV (net.receiver e)) ^ 2 = 0

lemma hasVoltageDropEq_def (net : DistributionNetwork B L) (s : DistFlowAllocation B L) :
    HasVoltageDropEq net s = ∀ e : L, (s.busV (net.sender e)) ^ 2 -
      2 * (net.lineR e * s.lineP e + net.lineX e * s.lineQ e) -
      (net.lineZ e) ^ 2 * (s.lineI e) ^ 2 - (s.busV (net.receiver e)) ^ 2 = 0 := rfl

@[simp, grind =]
lemma hasVoltageDropEq_iff (net : DistributionNetwork B L) (s : DistFlowAllocation B L) :
    HasVoltageDropEq net s ↔ ∀ e : L, (s.busV (net.sender e)) ^ 2 -
      2 * (net.lineR e * s.lineP e + net.lineX e * s.lineQ e) -
      (net.lineZ e) ^ 2 * (s.lineI e) ^ 2 - (s.busV (net.receiver e)) ^ 2 = 0 := Iff.rfl

/-- Receiving-end apparent-power equality on every line $ij \in \Omega_l$:
$I_{ij}^2 V_j^2 = P_{ij}^2 + Q_{ij}^2$ (Equation `\label{FP:eq5}`). -/
def HasApparentPowerEq (net : DistributionNetwork B L) (s : DistFlowAllocation B L) : Prop :=
  ∀ e : L, (s.lineI e) ^ 2 * (s.busV (net.receiver e)) ^ 2 = (s.lineP e) ^ 2 + (s.lineQ e) ^ 2

lemma hasApparentPowerEq_def (net : DistributionNetwork B L) (s : DistFlowAllocation B L) :
    HasApparentPowerEq net s =
      ∀ e : L, (s.lineI e) ^ 2 * (s.busV (net.receiver e)) ^ 2 =
        (s.lineP e) ^ 2 + (s.lineQ e) ^ 2 := rfl

@[simp, grind =]
lemma hasApparentPowerEq_iff (net : DistributionNetwork B L) (s : DistFlowAllocation B L) :
    HasApparentPowerEq net s ↔
      ∀ e : L, (s.lineI e) ^ 2 * (s.busV (net.receiver e)) ^ 2 =
        (s.lineP e) ^ 2 + (s.lineQ e) ^ 2 := Iff.rfl

/-- Operational line current magnitude bounds $\underline{I}_{ij} \le I_{ij} \le \overline{I}_{ij}$
on every line $ij \in \Omega_l$ (Equation `\label{FP:eq6}`). -/
def HasCurrentBounds (net : DistributionNetwork B L) (s : DistFlowAllocation B L) : Prop :=
  ∀ e : L, net.minI e ≤ s.lineI e ∧ s.lineI e ≤ net.maxI e

lemma hasCurrentBounds_def (net : DistributionNetwork B L) (s : DistFlowAllocation B L) :
    HasCurrentBounds net s = ∀ e : L, net.minI e ≤ s.lineI e ∧ s.lineI e ≤ net.maxI e := rfl

@[simp, grind =]
lemma hasCurrentBounds_iff (net : DistributionNetwork B L) (s : DistFlowAllocation B L) :
    HasCurrentBounds net s ↔ ∀ e : L, net.minI e ≤ s.lineI e ∧ s.lineI e ≤ net.maxI e := Iff.rfl

/-- Operational bus voltage magnitude bounds $\underline{V}_i \le V_i \le \overline{V}_i$ at every
bus $i \in \Omega_b$ (Equation `\label{FP:eq7}`). -/
def HasVoltageBounds (net : DistributionNetwork B L) (s : DistFlowAllocation B L) : Prop :=
  ∀ b : B, net.minV b ≤ s.busV b ∧ s.busV b ≤ net.maxV b

lemma hasVoltageBounds_def (net : DistributionNetwork B L) (s : DistFlowAllocation B L) :
    HasVoltageBounds net s = ∀ b : B, net.minV b ≤ s.busV b ∧ s.busV b ≤ net.maxV b := rfl

@[simp, grind =]
lemma hasVoltageBounds_iff (net : DistributionNetwork B L) (s : DistFlowAllocation B L) :
    HasVoltageBounds net s ↔ ∀ b : B, net.minV b ≤ s.busV b ∧ s.busV b ≤ net.maxV b := Iff.rfl

/-- Physical DistFlow equality feasibility (Equations `\label{FP:eq2}`–`\label{FP:eq5}`): active
and reactive nodal power balance, branch voltage drop, and receiving-end apparent power. -/
def IsDistFlowPhysicsFeasible [Fintype L]
    (net : DistributionNetwork B L) (s : DistFlowAllocation B L) : Prop :=
  HasActivePowerBalance net s ∧ HasReactivePowerBalance net s ∧
    HasVoltageDropEq net s ∧ HasApparentPowerEq net s

lemma isDistFlowPhysicsFeasible_def [Fintype L]
    (net : DistributionNetwork B L) (s : DistFlowAllocation B L) :
    IsDistFlowPhysicsFeasible net s = (HasActivePowerBalance net s ∧ HasReactivePowerBalance net s ∧
      HasVoltageDropEq net s ∧ HasApparentPowerEq net s) := rfl

@[simp, grind =]
lemma isDistFlowPhysicsFeasible_iff [Fintype L]
    (net : DistributionNetwork B L) (s : DistFlowAllocation B L) :
    IsDistFlowPhysicsFeasible net s ↔ HasActivePowerBalance net s ∧ HasReactivePowerBalance net s ∧
      HasVoltageDropEq net s ∧ HasApparentPowerEq net s := Iff.rfl

/-- Full DistFlow feasibility (Equations `\label{FP:eq2}`–`\label{FP:eq7}`): physical DistFlow
equalities together with operational current and voltage magnitude bounds. -/
def IsDistFlowFeasible [Fintype L]
    (net : DistributionNetwork B L) (s : DistFlowAllocation B L) : Prop :=
  HasActivePowerBalance net s ∧ HasReactivePowerBalance net s ∧
    HasVoltageDropEq net s ∧ HasApparentPowerEq net s ∧
    HasCurrentBounds net s ∧ HasVoltageBounds net s

lemma isDistFlowFeasible_def [Fintype L]
    (net : DistributionNetwork B L) (s : DistFlowAllocation B L) :
    IsDistFlowFeasible net s = (HasActivePowerBalance net s ∧ HasReactivePowerBalance net s ∧
      HasVoltageDropEq net s ∧ HasApparentPowerEq net s ∧
      HasCurrentBounds net s ∧ HasVoltageBounds net s) := rfl

@[simp, grind =]
lemma isDistFlowFeasible_iff [Fintype L]
    (net : DistributionNetwork B L) (s : DistFlowAllocation B L) :
    IsDistFlowFeasible net s ↔ HasActivePowerBalance net s ∧ HasReactivePowerBalance net s ∧
      HasVoltageDropEq net s ∧ HasApparentPowerEq net s ∧
      HasCurrentBounds net s ∧ HasVoltageBounds net s := Iff.rfl

lemma isDistFlowFeasible_iff_physics_and_bounds [Fintype L]
    (net : DistributionNetwork B L) (s : DistFlowAllocation B L) :
    IsDistFlowFeasible net s ↔
      IsDistFlowPhysicsFeasible net s ∧ HasCurrentBounds net s ∧ HasVoltageBounds net s := by
  simp only [isDistFlowFeasible_def, isDistFlowPhysicsFeasible_def, and_assoc]

end DistFlowEquations

/-! ### AC complex phasor-to-DistFlow derivation and global power conservation -/

section PhasorDerivationAndConservation

variable {B L : Type*}

/-- Canonical branch-flow allocation induced by AC bus voltage phasors `vPhasor : B → ℂ`, directed
branch current phasors `iBranch : L → ℂ`, and substation complex power injections `sSub : B → ℂ`,
with receiving-end branch power $P_{ij} + \mathrm{i} Q_{ij} = \vec{V}_j \overline{\vec{I}_{ij}}$. -/
noncomputable def distFlowOfPhasors
    (net : DistributionNetwork B L) (vPhasor : B → ℂ) (iBranch : L → ℂ) (sSub : B → ℂ) :
    DistFlowAllocation B L where
  lineI e := ‖iBranch e‖
  lineP e := (vPhasor (net.receiver e) * star (iBranch e)).re
  lineQ e := (vPhasor (net.receiver e) * star (iBranch e)).im
  busV b := ‖vPhasor b‖
  subP b := (sSub b).re
  subQ b := (sSub b).im

lemma distFlowOfPhasors_def
    (net : DistributionNetwork B L) (vPhasor : B → ℂ) (iBranch : L → ℂ) (sSub : B → ℂ) :
    distFlowOfPhasors net vPhasor iBranch sSub =
      { lineI := fun e ↦ ‖iBranch e‖
        lineP := fun e ↦ (vPhasor (net.receiver e) * star (iBranch e)).re
        lineQ := fun e ↦ (vPhasor (net.receiver e) * star (iBranch e)).im
        busV := fun b ↦ ‖vPhasor b‖
        subP := fun b ↦ (sSub b).re
        subQ := fun b ↦ (sSub b).im } := rfl

@[simp, grind =]
lemma distFlowOfPhasors_lineI
    (net : DistributionNetwork B L) (vPhasor : B → ℂ) (iBranch : L → ℂ) (sSub : B → ℂ) (e : L) :
    (distFlowOfPhasors net vPhasor iBranch sSub).lineI e = ‖iBranch e‖ := rfl

@[simp, grind =]
lemma distFlowOfPhasors_lineP
    (net : DistributionNetwork B L) (vPhasor : B → ℂ) (iBranch : L → ℂ) (sSub : B → ℂ) (e : L) :
    (distFlowOfPhasors net vPhasor iBranch sSub).lineP e =
      (vPhasor (net.receiver e) * star (iBranch e)).re := rfl

@[simp, grind =]
lemma distFlowOfPhasors_lineQ
    (net : DistributionNetwork B L) (vPhasor : B → ℂ) (iBranch : L → ℂ) (sSub : B → ℂ) (e : L) :
    (distFlowOfPhasors net vPhasor iBranch sSub).lineQ e =
      (vPhasor (net.receiver e) * star (iBranch e)).im := rfl

@[simp, grind =]
lemma distFlowOfPhasors_busV
    (net : DistributionNetwork B L) (vPhasor : B → ℂ) (iBranch : L → ℂ) (sSub : B → ℂ) (b : B) :
    (distFlowOfPhasors net vPhasor iBranch sSub).busV b = ‖vPhasor b‖ := rfl

@[simp, grind =]
lemma distFlowOfPhasors_subP
    (net : DistributionNetwork B L) (vPhasor : B → ℂ) (iBranch : L → ℂ) (sSub : B → ℂ) (b : B) :
    (distFlowOfPhasors net vPhasor iBranch sSub).subP b = (sSub b).re := rfl

@[simp, grind =]
lemma distFlowOfPhasors_subQ
    (net : DistributionNetwork B L) (vPhasor : B → ℂ) (iBranch : L → ℂ) (sSub : B → ℂ) (b : B) :
    (distFlowOfPhasors net vPhasor iBranch sSub).subQ b = (sSub b).im := rfl

private lemma complex_norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Sending-end complex branch power decomposition under Ohm's law
$\vec{V}_i - \vec{V}_j = (R_{ij} + \mathrm{i} X_{ij}) \vec{I}_{ij}$: the complex power leaving the
sending bus equals the receiving-end complex power plus concentrated series impedance losses
$(R_{ij} + \mathrm{i} X_{ij}) \|\vec{I}_{ij}\|^2$. -/
theorem sendingComplexPower_of_ohm {net : DistributionNetwork B L}
    {vPhasor : B → ℂ} {iBranch : L → ℂ} {e : L}
    (hOhm : vPhasor (net.sender e) - vPhasor (net.receiver e) =
      ((net.lineR e : ℂ) + (net.lineX e : ℂ) * Complex.I) * iBranch e) :
    vPhasor (net.sender e) * star (iBranch e) =
      vPhasor (net.receiver e) * star (iBranch e) +
        ((net.lineR e : ℂ) + (net.lineX e : ℂ) * Complex.I) * ((‖iBranch e‖ ^ 2 : ℝ) : ℂ) := by
  have hv : vPhasor (net.sender e) = vPhasor (net.receiver e) +
      ((net.lineR e : ℂ) + (net.lineX e : ℂ) * Complex.I) * iBranch e := by linear_combination hOhm
  rw [hv, add_mul, mul_assoc, complex_mul_star_self]

/-- Unconditional apparent-power identity $I_{ij}^2 V_j^2 = P_{ij}^2 + Q_{ij}^2$
(Equation `\label{FP:eq5}`) for `distFlowOfPhasors`. -/
theorem hasApparentPowerEq_distFlowOfPhasors
    (net : DistributionNetwork B L) (vPhasor : B → ℂ) (iBranch : L → ℂ) (sSub : B → ℂ) :
    HasApparentPowerEq net (distFlowOfPhasors net vPhasor iBranch sSub) := by
  intro e
  simp only [distFlowOfPhasors_lineI, distFlowOfPhasors_busV, distFlowOfPhasors_lineP,
    distFlowOfPhasors_lineQ]
  rw [← complex_norm_sq_eq_re_sq_add_im_sq, norm_mul, norm_star, mul_pow, mul_comm]

/-- Derivation of the DistFlow branch voltage-drop equation `\label{FP:eq4}` from series impedance
magnitude consistency $Z_{ij}^2 = R_{ij}^2 + X_{ij}^2$ and complex Ohm's law
$\vec{V}_i - \vec{V}_j = (R_{ij} + \mathrm{i} X_{ij}) \vec{I}_{ij}$. -/
theorem hasVoltageDropEq_distFlowOfPhasors {net : DistributionNetwork B L}
    {vPhasor : B → ℂ} {iBranch : L → ℂ} (sSub : B → ℂ)
    (hZ : ∀ e : L, (net.lineZ e) ^ 2 = (net.lineR e) ^ 2 + (net.lineX e) ^ 2)
    (hOhm : ∀ e : L, vPhasor (net.sender e) - vPhasor (net.receiver e) =
      ((net.lineR e : ℂ) + (net.lineX e : ℂ) * Complex.I) * iBranch e) :
    HasVoltageDropEq net (distFlowOfPhasors net vPhasor iBranch sSub) := by
  intro e
  simp only [distFlowOfPhasors_busV, distFlowOfPhasors_lineP, distFlowOfPhasors_lineQ,
    distFlowOfPhasors_lineI]
  have hv : vPhasor (net.sender e) = vPhasor (net.receiver e) +
      ((net.lineR e : ℂ) + (net.lineX e : ℂ) * Complex.I) * iBranch e := by
    linear_combination hOhm e
  have hre : (vPhasor (net.sender e)).re =
      (vPhasor (net.receiver e)).re + net.lineR e * (iBranch e).re -
        net.lineX e * (iBranch e).im := by
    simpa [sub_eq_add_neg, add_assoc] using congrArg Complex.re hv
  have him : (vPhasor (net.sender e)).im =
      (vPhasor (net.receiver e)).im + net.lineR e * (iBranch e).im +
        net.lineX e * (iBranch e).re := by
    have h := congrArg Complex.im hv
    simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at h
    linarith
  rw [complex_norm_sq_eq_re_sq_add_im_sq (vPhasor (net.sender e)),
    complex_norm_sq_eq_re_sq_add_im_sq (vPhasor (net.receiver e)),
    complex_norm_sq_eq_re_sq_add_im_sq (iBranch e), hZ e, hre, him]
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- **AC Phasor-to-DistFlow Derivation**: if series impedance magnitudes satisfy
$Z_{ij}^2 = R_{ij}^2 + X_{ij}^2$, branch voltages and currents obey complex Ohm's law
$\vec{V}_i - \vec{V}_j = (R_{ij} + \mathrm{i} X_{ij}) \vec{I}_{ij}$, and nodal complex power
balance holds at every bus, then `distFlowOfPhasors` satisfies all physical DistFlow equations
`\label{FP:eq2}`–`\label{FP:eq5}`. -/
theorem isDistFlowPhysicsFeasible_distFlowOfPhasors [Fintype L]
    {net : DistributionNetwork B L} {vPhasor : B → ℂ} {iBranch : L → ℂ} {sSub : B → ℂ}
    (hZ : ∀ e : L, (net.lineZ e) ^ 2 = (net.lineR e) ^ 2 + (net.lineX e) ^ 2)
    (hOhm : ∀ e : L, vPhasor (net.sender e) - vPhasor (net.receiver e) =
      ((net.lineR e : ℂ) + (net.lineX e : ℂ) * Complex.I) * iBranch e)
    (hPower : ∀ b : B,
      (∑ e ∈ incomingLines net b, vPhasor b * star (iBranch e)) -
        (∑ e ∈ outgoingLines net b, vPhasor b * star (iBranch e)) +
        sSub b = (net.demandP b : ℂ) + (net.demandQ b : ℂ) * Complex.I) :
    IsDistFlowPhysicsFeasible net (distFlowOfPhasors net vPhasor iBranch sSub) := by
  refine ⟨?_, ?_, hasVoltageDropEq_distFlowOfPhasors sSub hZ hOhm,
    hasApparentPowerEq_distFlowOfPhasors net vPhasor iBranch sSub⟩
  · intro b
    have hre := congrArg Complex.re (hPower b)
    have hrhs : ((net.demandP b : ℂ) + (net.demandQ b : ℂ) * Complex.I).re = net.demandP b := by
      simp
    rw [hrhs, Complex.add_re, Complex.sub_re, Complex.re_sum, Complex.re_sum] at hre
    have hin :
        (∑ e ∈ incomingLines net b, (vPhasor b * star (iBranch e)).re) =
          ∑ e ∈ incomingLines net b,
            (distFlowOfPhasors net vPhasor iBranch sSub).lineP e := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [mem_incomingLines] at he
      rw [← he, distFlowOfPhasors_lineP]
    have hout :
        (∑ e ∈ outgoingLines net b, (vPhasor b * star (iBranch e)).re) =
          ∑ e ∈ outgoingLines net b,
            ((distFlowOfPhasors net vPhasor iBranch sSub).lineP e +
              net.lineR e * ((distFlowOfPhasors net vPhasor iBranch sSub).lineI e) ^ 2) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [mem_outgoingLines] at he
      rw [← he, sendingComplexPower_of_ohm (hOhm e), distFlowOfPhasors_lineP,
        distFlowOfPhasors_lineI]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [hin, hout, ← distFlowOfPhasors_subP net vPhasor iBranch sSub b] at hre
    exact hre
  · intro b
    have him := congrArg Complex.im (hPower b)
    have hrhs : ((net.demandP b : ℂ) + (net.demandQ b : ℂ) * Complex.I).im = net.demandQ b := by
      simp
    rw [hrhs, Complex.add_im, Complex.sub_im, Complex.im_sum, Complex.im_sum] at him
    have hin :
        (∑ e ∈ incomingLines net b, (vPhasor b * star (iBranch e)).im) =
          ∑ e ∈ incomingLines net b,
            (distFlowOfPhasors net vPhasor iBranch sSub).lineQ e := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [mem_incomingLines] at he
      rw [← he, distFlowOfPhasors_lineQ]
    have hout :
        (∑ e ∈ outgoingLines net b, (vPhasor b * star (iBranch e)).im) =
          ∑ e ∈ outgoingLines net b,
            ((distFlowOfPhasors net vPhasor iBranch sSub).lineQ e +
              net.lineX e * ((distFlowOfPhasors net vPhasor iBranch sSub).lineI e) ^ 2) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [mem_outgoingLines] at he
      rw [← he, sendingComplexPower_of_ohm (hOhm e), distFlowOfPhasors_lineQ,
        distFlowOfPhasors_lineI]
      simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hin, hout, ← distFlowOfPhasors_subQ net vPhasor iBranch sSub b] at him
    exact him

/-- **Kirchhoff's Current Law (KCL) Corollary for AC Phasor-to-DistFlow Derivation**: if branch
currents and nodal substation/load currents obey KCL at every bus, constant-power load currents
satisfy $\vec{V}_b \overline{\vec{I}_b^{\mathrm{load}}} = P_b^d + \mathrm{i} Q_b^d$, and substation
injections satisfy $S_b^s = \vec{V}_b \overline{\vec{I}_b^{\mathrm{sub}}}$, then
`distFlowOfPhasors` satisfies `IsDistFlowPhysicsFeasible`. -/
theorem isDistFlowPhysicsFeasible_distFlowOfPhasors_of_kcl [Fintype L]
    {net : DistributionNetwork B L} {vPhasor : B → ℂ} {iBranch : L → ℂ}
    {iSub iLoad sSub : B → ℂ}
    (hZ : ∀ e : L, (net.lineZ e) ^ 2 = (net.lineR e) ^ 2 + (net.lineX e) ^ 2)
    (hOhm : ∀ e : L, vPhasor (net.sender e) - vPhasor (net.receiver e) =
      ((net.lineR e : ℂ) + (net.lineX e : ℂ) * Complex.I) * iBranch e)
    (hKCL : ∀ b : B,
      (∑ e ∈ incomingLines net b, iBranch e) -
        (∑ e ∈ outgoingLines net b, iBranch e) + iSub b = iLoad b)
    (hLoad : ∀ b : B,
      vPhasor b * star (iLoad b) = (net.demandP b : ℂ) + (net.demandQ b : ℂ) * Complex.I)
    (hSub : ∀ b : B, sSub b = vPhasor b * star (iSub b)) :
    IsDistFlowPhysicsFeasible net (distFlowOfPhasors net vPhasor iBranch sSub) := by
  refine isDistFlowPhysicsFeasible_distFlowOfPhasors hZ hOhm fun b ↦ ?_
  have hstar := congrArg (fun z : ℂ ↦ vPhasor b * star z) (hKCL b)
  simpa only [star_add, star_sub, star_sum, mul_add, mul_sub, Finset.mul_sum, ← hSub b,
    hLoad b] using hstar

/-- Full DistFlow feasibility (`\label{FP:eq2}`–`\label{FP:eq7}`) of `distFlowOfPhasors` under KCL,
Ohm's law, and phasor current/voltage magnitude limits. -/
theorem isDistFlowFeasible_distFlowOfPhasors_of_kcl [Fintype L]
    {net : DistributionNetwork B L} {vPhasor : B → ℂ} {iBranch : L → ℂ}
    {iSub iLoad sSub : B → ℂ}
    (hZ : ∀ e : L, (net.lineZ e) ^ 2 = (net.lineR e) ^ 2 + (net.lineX e) ^ 2)
    (hOhm : ∀ e : L, vPhasor (net.sender e) - vPhasor (net.receiver e) =
      ((net.lineR e : ℂ) + (net.lineX e : ℂ) * Complex.I) * iBranch e)
    (hKCL : ∀ b : B,
      (∑ e ∈ incomingLines net b, iBranch e) -
        (∑ e ∈ outgoingLines net b, iBranch e) + iSub b = iLoad b)
    (hLoad : ∀ b : B,
      vPhasor b * star (iLoad b) = (net.demandP b : ℂ) + (net.demandQ b : ℂ) * Complex.I)
    (hSub : ∀ b : B, sSub b = vPhasor b * star (iSub b))
    (hI : ∀ e : L, net.minI e ≤ ‖iBranch e‖ ∧ ‖iBranch e‖ ≤ net.maxI e)
    (hV : ∀ b : B, net.minV b ≤ ‖vPhasor b‖ ∧ ‖vPhasor b‖ ≤ net.maxV b) :
    IsDistFlowFeasible net (distFlowOfPhasors net vPhasor iBranch sSub) := by
  rw [isDistFlowFeasible_iff_physics_and_bounds]
  exact ⟨isDistFlowPhysicsFeasible_distFlowOfPhasors_of_kcl hZ hOhm hKCL hLoad hSub, hI, hV⟩

private lemma sum_fiberwise_univ [Fintype B] [Fintype L]
    (g : L → B) (f : L → ℝ) :
    (∑ b : B, ∑ e ∈ (by classical exact Finset.univ.filter (fun e ↦ g e = b)), f e) =
      ∑ e : L, f e := by
  classical simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]; simp

private lemma sum_incomingLines [Fintype B] [Fintype L]
    (net : DistributionNetwork B L) (f : L → ℝ) :
    (∑ b : B, ∑ e ∈ incomingLines net b, f e) = ∑ e : L, f e :=
  sum_fiberwise_univ net.receiver f

private lemma sum_outgoingLines [Fintype B] [Fintype L]
    (net : DistributionNetwork B L) (f : L → ℝ) :
    (∑ b : B, ∑ e ∈ outgoingLines net b, f e) = ∑ e : L, f e :=
  sum_fiberwise_univ net.sender f

/-- **Global Active Power Conservation**: summing nodal active power balance `\label{FP:eq2}` over
all buses telescopes branch active power flows and equates total substation active generation to
total active demand plus network active power loss `distFlowLoss`. -/
theorem sum_subP_eq_sum_demandP_add_distFlowLoss [Fintype B] [Fintype L]
    {net : DistributionNetwork B L} {s : DistFlowAllocation B L}
    (hBal : HasActivePowerBalance net s) :
    (∑ b : B, s.subP b) = (∑ b : B, net.demandP b) + distFlowLoss net s := by
  have hsum : (∑ b : B, ∑ e ∈ incomingLines net b, s.lineP e) -
      (∑ b : B, ∑ e ∈ outgoingLines net b, (s.lineP e + net.lineR e * (s.lineI e) ^ 2)) +
      (∑ b : B, s.subP b) = ∑ b : B, net.demandP b := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ hBal b
  rw [sum_incomingLines, sum_outgoingLines, Finset.sum_add_distrib, ← distFlowLoss_def] at hsum
  linarith

/-- **Global Reactive Power Conservation**: summing nodal reactive power balance `\label{FP:eq3}`
over all buses telescopes branch reactive power flows and equates total substation reactive
injection to total reactive demand plus total series inductive reactive loss
$\sum_{ij \in \Omega_l} X_{ij} I_{ij}^2$. -/
theorem sum_subQ_eq_sum_demandQ_add_reactiveLoss [Fintype B] [Fintype L]
    {net : DistributionNetwork B L} {s : DistFlowAllocation B L}
    (hBal : HasReactivePowerBalance net s) :
    (∑ b : B, s.subQ b) = (∑ b : B, net.demandQ b) + ∑ e : L, net.lineX e * (s.lineI e) ^ 2 := by
  have hsum : (∑ b : B, ∑ e ∈ incomingLines net b, s.lineQ e) -
      (∑ b : B, ∑ e ∈ outgoingLines net b, (s.lineQ e + net.lineX e * (s.lineI e) ^ 2)) +
      (∑ b : B, s.subQ b) = ∑ b : B, net.demandQ b := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ hBal b
  rw [sum_incomingLines, sum_outgoingLines, Finset.sum_add_distrib] at hsum
  linarith

end PhasorDerivationAndConservation

/-! ### Separable active-loss second derivative (`\label{FP:eq8}`) and convexity -/

section ObjectiveConvexity

/-- Second derivative of a single separable branch-loss term $I_{ij} \mapsto R_{ij} I_{ij}^2$ equals
$2 R_{ij}$ (Equation `\label{FP:eq8}`). -/
theorem branchLoss_secondDeriv_eq (r cur : ℝ) :
    deriv (deriv (fun x : ℝ ↦ r * x ^ 2)) cur = 2 * r := by
  have hfirst : deriv (fun x : ℝ ↦ r * x ^ 2) = fun x : ℝ ↦ 2 * r * x := by
    ext x
    have hd : HasDerivAt (fun y : ℝ ↦ r * y ^ 2) (r * (2 * x ^ 1)) x :=
      (hasDerivAt_pow 2 x).const_mul r
    rw [hd.deriv]
    ring
  rw [hfirst]
  have hsecond : HasDerivAt (fun x : ℝ ↦ 2 * r * x) (2 * r * 1) cur :=
    (hasDerivAt_id cur).const_mul (2 * r)
  rw [hsecond.deriv]
  ring

/-- Strict positivity of the second derivative $H(R_{ij} I_{ij}^2) = 2 R_{ij} > 0$ for strictly
positive line resistance $R_{ij} > 0$ (Equation `\label{FP:eq8}`). -/
theorem branchLoss_secondDeriv_pos {r : ℝ} (hr : 0 < r) (cur : ℝ) :
    0 < deriv (deriv (fun x : ℝ ↦ r * x ^ 2)) cur := by
  rw [branchLoss_secondDeriv_eq]
  linarith

private lemma branch_loss_convex_diff {r a b x y : ℝ} (hab : a + b = 1) :
    a * (r * x ^ 2) + b * (r * y ^ 2) - r * (a * x + b * y) ^ 2 = r * (a * b * (x - y) ^ 2) := by
  calc
    a * (r * x ^ 2) + b * (r * y ^ 2) - r * (a * x + b * y) ^ 2 =
        r * ((a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2) := by rw [hab]; ring
    _ = r * (a * b * (x - y) ^ 2) := by ring

/-- **Convexity of the DistFlow Active-Loss Objective (`\label{FP:eq1}`)**: when every line has
nonnegative resistance $R_{ij} \ge 0$, `distFlowLoss net` is convex on the entire allocation vector
space `DistFlowAllocation B L`. -/
theorem convexOn_distFlowLoss {B L : Type*} [Fintype L] {net : DistributionNetwork B L}
    (hR : ∀ e : L, 0 ≤ net.lineR e) :
    ConvexOn ℝ Set.univ (distFlowLoss net) := by
  refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
  simp only [distFlowLoss_def, DistFlowAllocation.add_lineI, DistFlowAllocation.smul_lineI,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hdiff := branch_loss_convex_diff (r := net.lineR e) (x := s₁.lineI e) (y := s₂.lineI e) hab
  have hr := hR e
  have hnonneg : 0 ≤ net.lineR e * (a * b * (s₁.lineI e - s₂.lineI e) ^ 2) := by positivity
  linarith

/-- **Strict Convexity of the Separable Line-Current Loss**: when every line has strictly positive
resistance $R_{ij} > 0$, the loss functional $I \mapsto \sum_{ij \in \Omega_l} R_{ij} I_{ij}^2$ is
strictly convex on `L → ℝ`. -/
theorem strictConvexOn_lineLoss_of_pos {B L : Type*} [Fintype L] {net : DistributionNetwork B L}
    (hR : ∀ e : L, 0 < net.lineR e) :
    StrictConvexOn ℝ Set.univ (fun cur : L → ℝ ↦ ∑ e : L, net.lineR e * (cur e) ^ 2) := by
  refine ⟨convex_univ, fun cur₁ _ cur₂ _ hne a b ha hb hab ↦ ?_⟩
  obtain ⟨e₀, he₀⟩ := Function.ne_iff.mp hne
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun e _ ↦ ?_) ⟨e₀, Finset.mem_univ e₀, ?_⟩
  · have hdiff := branch_loss_convex_diff (r := net.lineR e) (x := cur₁ e) (y := cur₂ e) hab
    have hr := (hR e).le
    have hnonneg : 0 ≤ net.lineR e * (a * b * (cur₁ e - cur₂ e) ^ 2) := by positivity
    linarith
  · have hdiff := branch_loss_convex_diff (r := net.lineR e₀) (x := cur₁ e₀) (y := cur₂ e₀) hab
    have hsub : cur₁ e₀ - cur₂ e₀ ≠ 0 := sub_ne_zero.mpr he₀
    have hr := hR e₀
    have hpos : 0 < net.lineR e₀ * (a * b * (cur₁ e₀ - cur₂ e₀) ^ 2) := by positivity
    linarith

end ObjectiveConvexity

/-! ### Non-convexity of the DistFlow feasible set and convexity of the rotated SOCP relaxation -/

section NonConvexityAndSOCPRelaxation

/-- Concrete two-bus radial distribution feeder (`Fin 2` buses, `Fin 1` line from substation bus `0`
to load bus `1`) with unit series resistance $R_{01} = Z_{01} = 1$, $X_{01} = 0$, active load
$P_1^d = 2$ at bus `1`, current limits $[0, 5]$, and voltage limits $[1 / 2, 5]$. -/
noncomputable def twoBusFeeder : DistributionNetwork (Fin 2) (Fin 1) where
  sender := fun _ ↦ 0
  receiver := fun _ ↦ 1
  lineR := fun _ ↦ 1
  lineX := fun _ ↦ 0
  lineZ := fun _ ↦ 1
  demandP := ![0, 2]
  demandQ := ![0, 0]
  minI := fun _ ↦ 0
  maxI := fun _ ↦ 5
  minV := fun _ ↦ 1 / 2
  maxV := fun _ ↦ 5

/-- High-current, low-receiving-voltage physical power-flow solution on `twoBusFeeder`
($V = (3, 1)$, $I_{01} = 2$, $P_{01} = 2$, $P^s = (6, 0)$, $Q = 0$). -/
def twoBusHighCurrentAlloc : DistFlowAllocation (Fin 2) (Fin 1) where
  lineI := ![2]
  lineP := ![2]
  lineQ := ![0]
  busV := ![3, 1]
  subP := ![6, 0]
  subQ := ![0, 0]

/-- Low-current, high-receiving-voltage physical power-flow solution on `twoBusFeeder`
($V = (3, 2)$, $I_{01} = 1$, $P_{01} = 2$, $P^s = (3, 0)$, $Q = 0$). -/
def twoBusLowCurrentAlloc : DistFlowAllocation (Fin 2) (Fin 1) where
  lineI := ![1]
  lineP := ![2]
  lineQ := ![0]
  busV := ![3, 2]
  subP := ![3, 0]
  subQ := ![0, 0]

private lemma incomingLines_twoBusFeeder_zero : incomingLines twoBusFeeder 0 = ∅ := by
  ext e; rw [Subsingleton.elim e 0]; simp [twoBusFeeder]

private lemma incomingLines_twoBusFeeder_one : incomingLines twoBusFeeder 1 = {0} := by
  ext e; rw [Subsingleton.elim e 0]; simp [twoBusFeeder]

private lemma outgoingLines_twoBusFeeder_zero : outgoingLines twoBusFeeder 0 = {0} := by
  ext e; rw [Subsingleton.elim e 0]; simp [twoBusFeeder]

private lemma outgoingLines_twoBusFeeder_one : outgoingLines twoBusFeeder 1 = ∅ := by
  ext e; rw [Subsingleton.elim e 0]; simp [twoBusFeeder]

/-- Feasibility of `twoBusHighCurrentAlloc` for Equations `\label{FP:eq2}`–`\label{FP:eq7}` on
`twoBusFeeder`. -/
theorem isDistFlowFeasible_twoBusHighCurrentAlloc :
    IsDistFlowFeasible twoBusFeeder twoBusHighCurrentAlloc := by
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_,
    Fin.forall_fin_one.mpr ?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [incomingLines_twoBusFeeder_zero, outgoingLines_twoBusFeeder_zero,
      Finset.sum_empty, Finset.sum_singleton]
    norm_num [twoBusFeeder, twoBusHighCurrentAlloc]
  · rw [incomingLines_twoBusFeeder_one, outgoingLines_twoBusFeeder_one,
      Finset.sum_singleton, Finset.sum_empty]
    norm_num [twoBusFeeder, twoBusHighCurrentAlloc]
  · rw [incomingLines_twoBusFeeder_zero, outgoingLines_twoBusFeeder_zero,
      Finset.sum_empty, Finset.sum_singleton]
    norm_num [twoBusFeeder, twoBusHighCurrentAlloc]
  · rw [incomingLines_twoBusFeeder_one, outgoingLines_twoBusFeeder_one,
      Finset.sum_singleton, Finset.sum_empty]
    norm_num [twoBusFeeder, twoBusHighCurrentAlloc]
  · norm_num [twoBusFeeder, twoBusHighCurrentAlloc]
  · norm_num [twoBusFeeder, twoBusHighCurrentAlloc]
  · norm_num [twoBusFeeder, twoBusHighCurrentAlloc]
  · norm_num [twoBusFeeder, twoBusHighCurrentAlloc]
  · norm_num [twoBusFeeder, twoBusHighCurrentAlloc]

/-- Feasibility of `twoBusLowCurrentAlloc` for Equations `\label{FP:eq2}`–`\label{FP:eq7}` on
`twoBusFeeder`. -/
theorem isDistFlowFeasible_twoBusLowCurrentAlloc :
    IsDistFlowFeasible twoBusFeeder twoBusLowCurrentAlloc := by
  refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_,
    Fin.forall_fin_one.mpr ?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [incomingLines_twoBusFeeder_zero, outgoingLines_twoBusFeeder_zero,
      Finset.sum_empty, Finset.sum_singleton]
    norm_num [twoBusFeeder, twoBusLowCurrentAlloc]
  · rw [incomingLines_twoBusFeeder_one, outgoingLines_twoBusFeeder_one,
      Finset.sum_singleton, Finset.sum_empty]
    norm_num [twoBusFeeder, twoBusLowCurrentAlloc]
  · rw [incomingLines_twoBusFeeder_zero, outgoingLines_twoBusFeeder_zero,
      Finset.sum_empty, Finset.sum_singleton]
    norm_num [twoBusFeeder, twoBusLowCurrentAlloc]
  · rw [incomingLines_twoBusFeeder_one, outgoingLines_twoBusFeeder_one,
      Finset.sum_singleton, Finset.sum_empty]
    norm_num [twoBusFeeder, twoBusLowCurrentAlloc]
  · norm_num [twoBusFeeder, twoBusLowCurrentAlloc]
  · norm_num [twoBusFeeder, twoBusLowCurrentAlloc]
  · norm_num [twoBusFeeder, twoBusLowCurrentAlloc]
  · norm_num [twoBusFeeder, twoBusLowCurrentAlloc]
  · norm_num [twoBusFeeder, twoBusLowCurrentAlloc]

/-- The DistFlow feasible set on `twoBusFeeder` is nonempty. -/
theorem nonempty_distFlowFeasible_twoBusFeeder :
    {s | IsDistFlowFeasible twoBusFeeder s}.Nonempty :=
  ⟨twoBusHighCurrentAlloc, isDistFlowFeasible_twoBusHighCurrentAlloc⟩

private lemma not_hasApparentPowerEq_midpoint_twoBusFeeder :
    ¬ HasApparentPowerEq twoBusFeeder
        ((1 / 2 : ℝ) • twoBusHighCurrentAlloc + (1 / 2 : ℝ) • twoBusLowCurrentAlloc) := by
  intro happ
  have h0 := happ 0
  simp only [twoBusFeeder, DistFlowAllocation.add_lineI, DistFlowAllocation.smul_lineI,
    DistFlowAllocation.add_busV, DistFlowAllocation.smul_busV, DistFlowAllocation.add_lineP,
    DistFlowAllocation.smul_lineP, DistFlowAllocation.add_lineQ, DistFlowAllocation.smul_lineQ,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, twoBusHighCurrentAlloc, twoBusLowCurrentAlloc,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
  norm_num at h0

/-- **Non-Convexity of the DistFlow Feasible Set**: on `twoBusFeeder`, the set of allocations
satisfying Equations `\label{FP:eq2}`–`\label{FP:eq7}` is non-convex because the midpoint of
`twoBusHighCurrentAlloc` and `twoBusLowCurrentAlloc` violates the bilinear apparent-power equality
$I_{ij}^2 V_j^2 = P_{ij}^2 + Q_{ij}^2$ (`\label{FP:eq5}`). -/
theorem not_convex_distFlowFeasible_twoBusFeeder :
    ¬ Convex ℝ {s | IsDistFlowFeasible twoBusFeeder s} := by
  intro hconv
  have hmid :
      (1 / 2 : ℝ) • twoBusHighCurrentAlloc + (1 / 2 : ℝ) • twoBusLowCurrentAlloc ∈
        {s | IsDistFlowFeasible twoBusFeeder s} :=
    hconv isDistFlowFeasible_twoBusHighCurrentAlloc isDistFlowFeasible_twoBusLowCurrentAlloc
      (by norm_num) (by norm_num) (by norm_num)
  exact not_hasApparentPowerEq_midpoint_twoBusFeeder hmid.2.2.2.1

/-- **Non-Convexity with Single-Substation Source**: even when load bus `1` is constrained to have
zero substation active and reactive injection ($P_1^s = 0$, $Q_1^s = 0$), the DistFlow feasible set
on `twoBusFeeder` remains non-convex. -/
theorem not_convex_distFlowFeasible_twoBusFeeder_singleSource :
    ¬ Convex ℝ {s | IsDistFlowFeasible twoBusFeeder s ∧ s.subP 1 = 0 ∧ s.subQ 1 = 0} := by
  intro hconv
  have h1 :
      twoBusHighCurrentAlloc ∈
        {s | IsDistFlowFeasible twoBusFeeder s ∧ s.subP 1 = 0 ∧ s.subQ 1 = 0} :=
    ⟨isDistFlowFeasible_twoBusHighCurrentAlloc, rfl, rfl⟩
  have h2 :
      twoBusLowCurrentAlloc ∈
        {s | IsDistFlowFeasible twoBusFeeder s ∧ s.subP 1 = 0 ∧ s.subQ 1 = 0} :=
    ⟨isDistFlowFeasible_twoBusLowCurrentAlloc, rfl, rfl⟩
  have hmid := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  exact not_hasApparentPowerEq_midpoint_twoBusFeeder hmid.1.2.2.2.1

/-- Farivar–Low rotated second-order cone
$\{(\ell, v, P, Q) \in \mathbb{R}^4 \mid 0 \le \ell,\; 0 \le v,\; P^2 + Q^2 \le \ell v\}$,
relaxing the apparent-power equality $I_{ij}^2 V_j^2 = P_{ij}^2 + Q_{ij}^2$ (`\label{FP:eq5}`) in
squared current-and-voltage coordinates $(\ell_{ij}, v_j) = (I_{ij}^2, V_j^2)$. -/
def rotatedSOCPCone : Set (ℝ × ℝ × ℝ × ℝ) :=
  {w | 0 ≤ w.1 ∧ 0 ≤ w.2.1 ∧ w.2.2.1 ^ 2 + w.2.2.2 ^ 2 ≤ w.1 * w.2.1}

lemma rotatedSOCPCone_def :
    rotatedSOCPCone = {w | 0 ≤ w.1 ∧ 0 ≤ w.2.1 ∧ w.2.2.1 ^ 2 + w.2.2.2 ^ 2 ≤ w.1 * w.2.1} := rfl

@[simp, grind =]
lemma mem_rotatedSOCPCone_iff (w : ℝ × ℝ × ℝ × ℝ) :
    w ∈ rotatedSOCPCone ↔ 0 ≤ w.1 ∧ 0 ≤ w.2.1 ∧ w.2.2.1 ^ 2 + w.2.2.2 ^ 2 ≤ w.1 * w.2.1 :=
  Iff.rfl

/-- Every allocation satisfying the exact apparent-power equality `HasApparentPowerEq` lifts on each
branch into `rotatedSOCPCone` via $(I_{ij}^2, V_j^2, P_{ij}, Q_{ij})$. -/
theorem mem_rotatedSOCPCone_of_apparentPowerEq {B L : Type*} {net : DistributionNetwork B L}
    {s : DistFlowAllocation B L} (hApp : HasApparentPowerEq net s) (e : L) :
    ((s.lineI e) ^ 2, (s.busV (net.receiver e)) ^ 2, s.lineP e, s.lineQ e) ∈ rotatedSOCPCone :=
  ⟨sq_nonneg _, sq_nonneg _, (hApp e).symm.le⟩

/-- **Convexity of the Rotated Second-Order Cone (`rotatedSOCPCone`)**: the hyperbolic quadratic
relaxation $\{(\ell, v, P, Q) \mid 0 \le \ell,\; 0 \le v,\; P^2 + Q^2 \le \ell v\}$ is convex over
`ℝ`. -/
theorem convex_rotatedSOCPCone : Convex ℝ rotatedSOCPCone := by
  rintro ⟨u₁, v₁, p₁, q₁⟩ ⟨hu₁, hv₁, hpq₁⟩ ⟨u₂, v₂, p₂, q₂⟩ ⟨hu₂, hv₂, hpq₂⟩ a b ha hb _
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_rotatedSOCPCone_iff]
  refine ⟨by positivity, by positivity, ?_⟩
  have hcs : (p₁ * p₂ + q₁ * q₂) ^ 2 ≤ (u₁ * v₁) * (u₂ * v₂) := by
    have hid :
        (p₁ * p₂ + q₁ * q₂) ^ 2 + (p₁ * q₂ - q₁ * p₂) ^ 2 =
          (p₁ ^ 2 + q₁ ^ 2) * (p₂ ^ 2 + q₂ ^ 2) := by ring
    have hmul : (p₁ ^ 2 + q₁ ^ 2) * (p₂ ^ 2 + q₂ ^ 2) ≤ (u₁ * v₁) * (u₂ * v₂) :=
      mul_le_mul hpq₁ hpq₂ (by positivity) (by positivity)
    nlinarith [sq_nonneg (p₁ * q₂ - q₁ * p₂)]
  have hsq : (2 * (p₁ * p₂ + q₁ * q₂)) ^ 2 ≤ (u₁ * v₂ + u₂ * v₁) ^ 2 := by
    have hgm : (u₁ * v₂ + u₂ * v₁) ^ 2 - 4 * ((u₁ * v₁) * (u₂ * v₂)) = (u₁ * v₂ - u₂ * v₁) ^ 2 := by
      ring
    nlinarith [sq_nonneg (u₁ * v₂ - u₂ * v₁)]
  have hcross : 2 * (p₁ * p₂ + q₁ * q₂) ≤ u₁ * v₂ + u₂ * v₁ := by
    have hsum_nonneg : 0 ≤ u₁ * v₂ + u₂ * v₁ := by positivity
    by_cases hpos : 0 ≤ 2 * (p₁ * p₂ + q₁ * q₂)
    · nlinarith
    · linarith
  have hexpand :
      (a * u₁ + b * u₂) * (a * v₁ + b * v₂) -
        ((a * p₁ + b * p₂) ^ 2 + (a * q₁ + b * q₂) ^ 2) =
        a ^ 2 * (u₁ * v₁ - (p₁ ^ 2 + q₁ ^ 2)) +
          b ^ 2 * (u₂ * v₂ - (p₂ ^ 2 + q₂ ^ 2)) +
          a * b * ((u₁ * v₂ + u₂ * v₁) - 2 * (p₁ * p₂ + q₁ * q₂)) := by ring
  have hd₁ : 0 ≤ u₁ * v₁ - (p₁ ^ 2 + q₁ ^ 2) := sub_nonneg.mpr hpq₁
  have hd₂ : 0 ≤ u₂ * v₂ - (p₂ ^ 2 + q₂ ^ 2) := sub_nonneg.mpr hpq₂
  have hd₃ : 0 ≤ (u₁ * v₂ + u₂ * v₁) - 2 * (p₁ * p₂ + q₁ * q₂) := sub_nonneg.mpr hcross
  have hrhs :
      0 ≤ a ^ 2 * (u₁ * v₁ - (p₁ ^ 2 + q₁ ^ 2)) +
        b ^ 2 * (u₂ * v₂ - (p₂ ^ 2 + q₂ ^ 2)) +
        a * b * ((u₁ * v₂ + u₂ * v₁) - 2 * (p₁ * p₂ + q₁ * q₂)) := by positivity
  linarith

/-- Quadratic lifting map $(I, P, Q, V, P^s, Q^s) \mapsto (I^2, P, Q, V^2, P^s, Q^s)$ sending a
DistFlow allocation to Farivar–Low SOCP coordinates. -/
def socpLift {B L : Type*} (s : DistFlowAllocation B L) :
    (L → ℝ) × (L → ℝ) × (L → ℝ) × (B → ℝ) × (B → ℝ) × (B → ℝ) :=
  (fun e ↦ (s.lineI e) ^ 2, s.lineP, s.lineQ, fun b ↦ (s.busV b) ^ 2, s.subP, s.subQ)

/-- Network-level Farivar–Low SOCP-relaxed DistFlow feasible set in lifted coordinates
$(\ell, P, Q, v, P^s, Q^s) = (I^2, P, Q, V^2, P^s, Q^s)$, where Equations
`\label{FP:eq2}`–`\label{FP:eq4}` become affine equalities, `\label{FP:eq5}` is relaxed to
`rotatedSOCPCone`, and `\label{FP:eq6}`–`\label{FP:eq7}` become squared magnitude box bounds. -/
def socpRelaxedFeasibleSet {B L : Type*} [Fintype L] (net : DistributionNetwork B L) :
    Set ((L → ℝ) × (L → ℝ) × (L → ℝ) × (B → ℝ) × (B → ℝ) × (B → ℝ)) :=
  {w |
    (∀ b : B,
      (∑ e ∈ incomingLines net b, w.2.1 e) -
        (∑ e ∈ outgoingLines net b, (w.2.1 e + net.lineR e * w.1 e)) +
        w.2.2.2.2.1 b = net.demandP b) ∧
    (∀ b : B,
      (∑ e ∈ incomingLines net b, w.2.2.1 e) -
        (∑ e ∈ outgoingLines net b, (w.2.2.1 e + net.lineX e * w.1 e)) +
        w.2.2.2.2.2 b = net.demandQ b) ∧
    (∀ e : L,
      w.2.2.2.1 (net.sender e) -
        2 * (net.lineR e * w.2.1 e + net.lineX e * w.2.2.1 e) -
        (net.lineZ e) ^ 2 * w.1 e -
        w.2.2.2.1 (net.receiver e) = 0) ∧
    (∀ e : L, (w.1 e, w.2.2.2.1 (net.receiver e), w.2.1 e, w.2.2.1 e) ∈ rotatedSOCPCone) ∧
    (∀ e : L, (net.minI e) ^ 2 ≤ w.1 e ∧ w.1 e ≤ (net.maxI e) ^ 2) ∧
    (∀ b : B, (net.minV b) ^ 2 ≤ w.2.2.2.1 b ∧ w.2.2.2.1 b ≤ (net.maxV b) ^ 2)}

/-- Every DistFlow-feasible allocation on a network with nonnegative lower current and voltage
limits lifts into `socpRelaxedFeasibleSet net` via `socpLift`. -/
theorem mem_socpRelaxedFeasibleSet_socpLift {B L : Type*} [Fintype L]
    {net : DistributionNetwork B L} {s : DistFlowAllocation B L}
    (hMinI : ∀ e : L, 0 ≤ net.minI e) (hMinV : ∀ b : B, 0 ≤ net.minV b)
    (hFeas : IsDistFlowFeasible net s) :
    socpLift s ∈ socpRelaxedFeasibleSet net := by
  rcases hFeas with ⟨hP, hQ, hVdrop, hApp, hI, hV⟩
  refine ⟨hP, hQ, hVdrop, fun e ↦ mem_rotatedSOCPCone_of_apparentPowerEq hApp e, ?_, ?_⟩
  · intro e
    obtain ⟨hlo, hhi⟩ := hI e
    exact ⟨pow_le_pow_left₀ (hMinI e) hlo 2,
      pow_le_pow_left₀ ((hMinI e).trans hlo) hhi 2⟩
  · intro b
    obtain ⟨hlo, hhi⟩ := hV b
    exact ⟨pow_le_pow_left₀ (hMinV b) hlo 2,
      pow_le_pow_left₀ ((hMinV b).trans hlo) hhi 2⟩

/-- **Convexity of the Network-Level Farivar–Low SOCP Relaxation**: for every distribution network
`net`, `socpRelaxedFeasibleSet net` is a convex subset of the lifted branch-flow vector space. -/
theorem convex_socpRelaxedFeasibleSet {B L : Type*} [Fintype L] (net : DistributionNetwork B L) :
    Convex ℝ (socpRelaxedFeasibleSet net) := by
  rintro ⟨ℓ₁, p₁, q₁, v₁, sp₁, sq₁⟩ ⟨hP₁, hQ₁, hVd₁, hSoc₁, hI₁, hV₁⟩
    ⟨ℓ₂, p₂, q₂, v₂, sp₂, sq₂⟩ ⟨hP₂, hQ₂, hVd₂, hSoc₂, hI₂, hV₂⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    have h₁ := hP₁ c
    have h₂ := hP₂ c
    simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hin :
        (∑ e ∈ incomingLines net c, (a * p₁ e + b * p₂ e)) =
          a * (∑ e ∈ incomingLines net c, p₁ e) + b * (∑ e ∈ incomingLines net c, p₂ e) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    have hout :
        (∑ e ∈ outgoingLines net c,
          (a * p₁ e + b * p₂ e + net.lineR e * (a * ℓ₁ e + b * ℓ₂ e))) =
          a * (∑ e ∈ outgoingLines net c, (p₁ e + net.lineR e * ℓ₁ e)) +
            b * (∑ e ∈ outgoingLines net c, (p₂ e + net.lineR e * ℓ₂ e)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hin, hout]
    linear_combination a * h₁ + b * h₂ - net.demandP c * (hab.symm)
  · intro c
    have h₁ := hQ₁ c
    have h₂ := hQ₂ c
    simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hin :
        (∑ e ∈ incomingLines net c, (a * q₁ e + b * q₂ e)) =
          a * (∑ e ∈ incomingLines net c, q₁ e) + b * (∑ e ∈ incomingLines net c, q₂ e) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    have hout :
        (∑ e ∈ outgoingLines net c,
          (a * q₁ e + b * q₂ e + net.lineX e * (a * ℓ₁ e + b * ℓ₂ e))) =
          a * (∑ e ∈ outgoingLines net c, (q₁ e + net.lineX e * ℓ₁ e)) +
            b * (∑ e ∈ outgoingLines net c, (q₂ e + net.lineX e * ℓ₂ e)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hin, hout]
    linear_combination a * h₁ + b * h₂ - net.demandQ c * (hab.symm)
  · intro e
    have h₁ := hVd₁ e
    have h₂ := hVd₂ e
    simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination a * h₁ + b * h₂
  · intro e
    exact convex_rotatedSOCPCone (hSoc₁ e) (hSoc₂ e) ha hb hab
  · intro e
    obtain ⟨hlo₁, hhi₁⟩ := hI₁ e
    obtain ⟨hlo₂, hhi₂⟩ := hI₂ e
    simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  · intro c
    obtain ⟨hlo₁, hhi₁⟩ := hV₁ c
    obtain ⟨hlo₂, hhi₂⟩ := hV₂ c
    simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Nonemptiness of the SOCP-relaxed feasible set on `twoBusFeeder`. -/
theorem nonempty_socpRelaxedFeasibleSet_twoBusFeeder :
    (socpRelaxedFeasibleSet twoBusFeeder).Nonempty :=
  ⟨socpLift twoBusHighCurrentAlloc,
    mem_socpRelaxedFeasibleSet_socpLift
      (Fin.forall_fin_one.mpr (by norm_num [twoBusFeeder]))
      (Fin.forall_fin_two.mpr ⟨by norm_num [twoBusFeeder], by norm_num [twoBusFeeder]⟩)
      isDistFlowFeasible_twoBusHighCurrentAlloc⟩

end NonConvexityAndSOCPRelaxation

end Papers.«arxiv_2507_06883».PowerFlow
