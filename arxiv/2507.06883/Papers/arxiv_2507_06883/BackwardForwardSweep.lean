module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lucca Rodrigues Pinto, Wilson de Souza Junior, Jaime Laelson Jacob, Luis Alfonso Gallego Pareja,
and Taufik Abrão, "Manifolds in Power Systems Optimization", arXiv:2507.06883 (v1),
https://arxiv.org/abs/2507.06883. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2507_06883.DistributionDistFlow
public import Papers.arxiv_2507_06883.PenaltyMethod

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Backward/Forward Sweep Power Flow Cost Function

This module formalizes Section V-A-1 (Algorithm 3 `\label{alg:bfs_power_flow}` and Equations
`\label{fcost}`–`\label{FP:grad_complex}`) and the Master–Slave line-switching extension from
Section VI (line 1703) of Lucca Rodrigues Pinto, Wilson de Souza Junior, Jaime Laelson Jacob,
Luis Alfonso Gallego Pareja, and Taufik Abrão, *Manifolds in Power Systems Optimization*
(`arXiv:2507.06883v1`), under standard Lean axioms:

1. **Euclidean Load-Bus Voltage State Space (`\label{alg:bfs_power_flow}` & Eq. (26))**:
   `PowerFlow.BFSLoadCoord`, `PowerFlow.BFSState`, `PowerFlow.finrank_bfsState`,
   `PowerFlow.bfsBusVoltage`, `PowerFlow.bfsLoadState`, polar form
   `PowerFlow.bfsBusVoltage_polar_coords`, and flat nominal start `PowerFlow.bfsNominalInit`.
2. **Algorithm 3 Procedural Sweep & Master–Slave Switching**: `PowerFlow.bfsBranchImpedance`,
   `PowerFlow.bfsComplexDemand`, `PowerFlow.bfsNodalCurrent` (`PowerFlow.mul_star_bfsNodalCurrent`),
   switched and standard backward sweeps `PowerFlow.bfsBackwardStepSwitched`
   (`PowerFlow.bfsBackwardStepSwitched_of_zero`), `PowerFlow.bfsBackwardSweepSwitchedFrom`,
   `PowerFlow.bfsBackwardSweepFrom`, `PowerFlow.bfsBackwardSweepSwitched`,
   `PowerFlow.bfsBackwardSweep`, forward sweep `PowerFlow.bfsForwardStep` /
   `PowerFlow.bfsForwardSweep`, residual `PowerFlow.bfsVoltageResidual`, cost `PowerFlow.bfsCost`
   (`\label{fcost}`, `\label{fcost_complex}`), and `PowerFlow.bfsSolutionSet` (`\label{manifold1}`).
3. **Exactness & Equivalence with Physical DistFlow on Spanning Radial Trees**:
   `PowerFlow.IsRadialSweepOrder`, `PowerFlow.IsSpanningRadialOrder`, backward-sweep KCL
   `PowerFlow.bfsBackwardSweepFrom_kcl`, buffer-independent forward-sweep Ohm's law
   `PowerFlow.bfsForwardSweep_congr_init`, `PowerFlow.bfsForwardSweep_ohm`, soundness
   `PowerFlow.isDistFlowPhysicsFeasible_of_bfsCost_eq_zero`, and converse completeness
   `PowerFlow.bfsCost_eq_zero_of_acPhasor_solution`.
4. **Open Nonvanishing-Voltage Domain, Differentiability & Manopt Gradient
   (`\label{FP:grad_complex}`)**: `PowerFlow.bfsNonvanishingDomain`,
   `PowerFlow.isOpen_bfsNonvanishingDomain`, `PowerFlow.bfsNominalInit_mem_bfsNonvanishingDomain`,
   `PowerFlow.differentiableAt_bfsCost`, and `PowerFlow.gradient_bfsCost_apply`.

## Main declarations

- `PowerFlow.BFSLoadCoord`, `PowerFlow.BFSState`, `PowerFlow.finrank_bfsState`,
  `PowerFlow.bfsBusVoltage`, `PowerFlow.bfsLoadState`, `PowerFlow.bfsNominalInit`.
- `PowerFlow.bfsBranchImpedance`, `PowerFlow.bfsComplexDemand`, `PowerFlow.bfsNodalCurrent`,
  `PowerFlow.bfsBackwardStepSwitched`, `PowerFlow.bfsBackwardSweepFrom`,
  `PowerFlow.bfsBackwardSweep`, `PowerFlow.bfsForwardSweep`, `PowerFlow.bfsVoltageResidual`,
  `PowerFlow.bfsCost`, `PowerFlow.bfsSolutionSet`.
- `PowerFlow.IsRadialSweepOrder`, `PowerFlow.IsSpanningRadialOrder`,
  `PowerFlow.bfsBackwardSweepFrom_kcl`, `PowerFlow.bfsForwardSweep_ohm`,
  `PowerFlow.isDistFlowPhysicsFeasible_of_bfsCost_eq_zero`,
  `PowerFlow.bfsCost_eq_zero_of_acPhasor_solution`.
- `PowerFlow.bfsNonvanishingDomain`, `PowerFlow.isOpen_bfsNonvanishingDomain`,
  `PowerFlow.differentiableAt_bfsCost`, `PowerFlow.gradient_bfsCost_apply`.

## Source correspondence

- `arXiv:2507.06883v1`, Section V-A-1 (lines 957–1082):
  - Flat nominal start (line 957): `PowerFlow.bfsNominalInit`.
  - Algorithm 3 `\label{alg:bfs_power_flow}` (lines 965–1011) and `\label{fcost}`:
    `PowerFlow.bfsBusVoltage`, `PowerFlow.bfsBranchImpedance`, `PowerFlow.bfsComplexDemand`,
    `PowerFlow.bfsNodalCurrent`, `PowerFlow.bfsBackwardSweep`, `PowerFlow.bfsForwardSweep`,
    `PowerFlow.bfsVoltageResidual`, `PowerFlow.bfsCost`.
  - Optimization space $\mathbb{R}^{2(n-1)}$ and polar form (lines 1013–1022):
    `PowerFlow.BFSLoadCoord`, `PowerFlow.BFSState`, `PowerFlow.finrank_bfsState`,
    `PowerFlow.bfsBusVoltage_polar_coords`.
  - Zero-residual locus `\label{manifold1}`, real/imaginary decomposition `\label{fcost_complex}`,
    and gradient `\label{FP:grad_complex}` (lines 1024–1082): `PowerFlow.bfsSolutionSet`,
    `PowerFlow.bfsCost_eq_sum_re_sq_add_im_sq`, `PowerFlow.differentiableAt_bfsCost`,
    `PowerFlow.gradient_bfsCost_apply`.
- `arXiv:2507.06883v1`, Section VI (line 1703):
  - Master–Slave binary line weights: `PowerFlow.bfsBackwardStepSwitched`,
    `PowerFlow.bfsBackwardStepSwitched_of_zero`, `PowerFlow.bfsBackwardSweepSwitched`,
    `PowerFlow.bfsCostSwitched`.

-/

@[expose] public section

namespace Papers.«arxiv_2507_06883».PowerFlow

/-! ### Section V-A-1: Euclidean Load-Bus Voltage State Space $\mathbb{R}^{2(n-1)}$ -/

section StateSpace

/-- Coordinate index `{b : B // b ≠ slack} × Fin 2` parameterizing real (`0`) and imaginary (`1`)
load-bus voltage components in $\mathbb{R}^{2(n-1)}$ relative to substation bus `slack`. -/
abbrev BFSLoadCoord (B : Type*) (slack : B) : Type _ :=
  {b : B // b ≠ slack} × Fin 2

/-- Euclidean load-bus voltage state space $\mathbb{R}^{2(n-1)}$ on `BFSLoadCoord B slack`. -/
abbrev BFSState (B : Type*) (slack : B) : Type _ :=
  EuclideanSpace ℝ (BFSLoadCoord B slack)

/-- Dimension identity $\dim_{\mathbb{R}} \mathrm{BFSState}(B, \mathrm{slack}) = 2 (|B| - 1)$
matching $\mathbb{R}^{2(n-1)}$ for an $n$-bus distribution system. -/
theorem finrank_bfsState {B : Type*} [Fintype B] (slack : B) :
    Module.finrank ℝ (BFSState B slack) = 2 * (Fintype.card B - 1) := by
  classical
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_subtype_compl (· = slack), Fintype.card_subtype_eq, mul_comm]

/-- Reconstructed complex bus voltage profile $V : B \to \mathbb{C}$ from substation nominal
voltage `vNom` and load-bus state vector `x : BFSState B slack` (Algorithm 3, lines 981–985). -/
noncomputable def bfsBusVoltage {B : Type*} {slack : B}
    (vNom : ℂ) (x : BFSState B slack) (b : B) : ℂ := by
  classical
  exact if hb : b = slack then vNom else (x (⟨b, hb⟩, 0) : ℂ) + (x (⟨b, hb⟩, 1) : ℂ) * Complex.I

lemma bfsBusVoltage_def {B : Type*} {slack : B} (vNom : ℂ) (x : BFSState B slack) (b : B) :
    bfsBusVoltage vNom x b = (by
      classical
      exact if hb : b = slack then vNom
        else (x (⟨b, hb⟩, 0) : ℂ) + (x (⟨b, hb⟩, 1) : ℂ) * Complex.I) := rfl

@[simp, grind =]
lemma bfsBusVoltage_slack {B : Type*} {slack : B} (vNom : ℂ) (x : BFSState B slack) :
    bfsBusVoltage vNom x slack = vNom := by classical simp [bfsBusVoltage_def]

/-- Evaluation of `bfsBusVoltage` at any load bus `b ≠ slack`. -/
@[grind =]
theorem bfsBusVoltage_ne_slack {B : Type*} {slack : B}
    (vNom : ℂ) (x : BFSState B slack) {b : B} (hb : b ≠ slack) :
    bfsBusVoltage vNom x b = (x (⟨b, hb⟩, 0) : ℂ) + (x (⟨b, hb⟩, 1) : ℂ) * Complex.I := by
  classical simp [bfsBusVoltage_def, hb]

@[simp, grind =]
lemma bfsBusVoltage_re_ne_slack {B : Type*} {slack : B}
    (vNom : ℂ) (x : BFSState B slack) {b : B} (hb : b ≠ slack) :
    (bfsBusVoltage vNom x b).re = x (⟨b, hb⟩, 0) := by
  rw [bfsBusVoltage_ne_slack vNom x hb]; simp

@[simp, grind =]
lemma bfsBusVoltage_im_ne_slack {B : Type*} {slack : B}
    (vNom : ℂ) (x : BFSState B slack) {b : B} (hb : b ≠ slack) :
    (bfsBusVoltage vNom x b).im = x (⟨b, hb⟩, 1) := by
  rw [bfsBusVoltage_ne_slack vNom x hb]; simp

/-- Extraction of the Euclidean load-bus voltage state vector
$x = [\mathrm{Re}(\boldsymbol{V}_{T_b = 0}), \mathrm{Im}(\boldsymbol{V}_{T_b = 0})]$ from an AC
bus voltage profile `v : B → ℂ` (Section V-A-1, lines 1016–1019). -/
noncomputable def bfsLoadState {B : Type*} (slack : B) (v : B → ℂ) : BFSState B slack :=
  WithLp.toLp 2 fun c ↦ Fin.cases (v c.1.1).re (fun _ ↦ (v c.1.1).im) c.2

lemma bfsLoadState_def {B : Type*} (slack : B) (v : B → ℂ) :
    bfsLoadState slack v =
      WithLp.toLp 2 fun c ↦ Fin.cases (v c.1.1).re (fun _ ↦ (v c.1.1).im) c.2 := rfl

@[simp, grind =]
lemma bfsLoadState_re {B : Type*} (slack : B) (v : B → ℂ) (b : {b : B // b ≠ slack}) :
    bfsLoadState slack v (b, 0) = (v b.1).re := rfl

@[simp, grind =]
lemma bfsLoadState_im {B : Type*} (slack : B) (v : B → ℂ) (b : {b : B // b ≠ slack}) :
    bfsLoadState slack v (b, 1) = (v b.1).im := rfl

/-- Polar magnitude-angle decomposition `(‖x_b‖ * cos(arg x_b), ‖x_b‖ * sin(arg x_b))` of any
load-bus complex voltage reconstructed by `bfsBusVoltage` (Section V-A-1, line 1018). -/
theorem bfsBusVoltage_polar_coords {B : Type*} {slack : B}
    (vNom : ℂ) (x : BFSState B slack) (b : {b : B // b ≠ slack}) :
    (x (b, 0), x (b, 1)) =
      (‖bfsBusVoltage vNom x b.1‖ * Real.cos (Complex.arg (bfsBusVoltage vNom x b.1)),
        ‖bfsBusVoltage vNom x b.1‖ * Real.sin (Complex.arg (bfsBusVoltage vNom x b.1))) := by
  rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg,
    bfsBusVoltage_re_ne_slack vNom x b.2, bfsBusVoltage_im_ne_slack vNom x b.2]

@[simp]
theorem bfsLoadState_bfsBusVoltage {B : Type*} {slack : B}
    (vNom : ℂ) (x : BFSState B slack) : bfsLoadState slack (bfsBusVoltage vNom x) = x := by
  ext ⟨⟨b, hb⟩, k⟩; fin_cases k
  · exact bfsBusVoltage_re_ne_slack vNom x hb
  · exact bfsBusVoltage_im_ne_slack vNom x hb

/-- Reconstructing `bfsBusVoltage` from `bfsLoadState slack v` recovers `v` whenever
`v slack = vNom`. -/
theorem bfsBusVoltage_bfsLoadState {B : Type*} {slack : B} {vNom : ℂ} {v : B → ℂ}
    (hv : v slack = vNom) : bfsBusVoltage vNom (bfsLoadState slack v) = v := by
  funext b; by_cases hb : b = slack
  · subst hb; simp [hv]
  · rw [bfsBusVoltage_ne_slack vNom _ hb, bfsLoadState_re, bfsLoadState_im, Complex.re_add_im]

/-- Flat nominal starting state $x_0 \in \mathbb{R}^{2(n-1)}$ with real part `vNom.re` and zero
imaginary part at every load bus (Section V-A-1, line 957). -/
noncomputable def bfsNominalInit {B : Type*} (slack : B) (vNom : ℂ) : BFSState B slack :=
  WithLp.toLp 2 fun c ↦ Fin.cases vNom.re (fun _ ↦ 0) c.2

lemma bfsNominalInit_def {B : Type*} (slack : B) (vNom : ℂ) :
    bfsNominalInit slack vNom = WithLp.toLp 2 fun c ↦ Fin.cases vNom.re (fun _ ↦ 0) c.2 := rfl

@[simp, grind =]
lemma bfsNominalInit_re {B : Type*} (slack : B) (vNom : ℂ) (b : {b : B // b ≠ slack}) :
    bfsNominalInit slack vNom (b, 0) = vNom.re := rfl

@[simp, grind =]
lemma bfsNominalInit_im {B : Type*} (slack : B) (vNom : ℂ) (b : {b : B // b ≠ slack}) :
    bfsNominalInit slack vNom (b, 1) = 0 := rfl

/-- At every load bus `b ≠ slack`, `bfsNominalInit` reconstructs `(vNom.re : ℂ)`. -/
theorem bfsBusVoltage_bfsNominalInit_ne_slack {B : Type*} {slack : B}
    (vNom : ℂ) {b : B} (hb : b ≠ slack) :
    bfsBusVoltage vNom (bfsNominalInit slack vNom) b = (vNom.re : ℂ) := by
  rw [bfsBusVoltage_ne_slack vNom _ hb, bfsNominalInit_re, bfsNominalInit_im]; simp

/-- When `vNom.im = 0`, `bfsNominalInit` assigns every bus voltage identically to `vNom`. -/
theorem bfsBusVoltage_bfsNominalInit_of_im_eq_zero {B : Type*} {slack : B}
    {vNom : ℂ} (him : vNom.im = 0) (b : B) :
    bfsBusVoltage vNom (bfsNominalInit slack vNom) b = vNom := by
  by_cases hb : b = slack
  · subst hb; simp
  · rw [bfsBusVoltage_bfsNominalInit_ne_slack vNom hb]; apply Complex.ext <;> simp [him]

end StateSpace

/-! ### Section V-A-1 & Section VI: Procedural BFS Power Flow and Master–Slave Line Switching -/

section ProceduralBFS

variable {B L : Type*}

/-- Complex series branch impedance $Z(e) = R(e) + \mathrm{i} X(e)$ of line `e` (Algorithm 3,
line 975). -/
def bfsBranchImpedance (net : DistributionNetwork B L) (e : L) : ℂ :=
  (net.lineR e : ℂ) + (net.lineX e : ℂ) * Complex.I

lemma bfsBranchImpedance_def (net : DistributionNetwork B L) (e : L) :
    bfsBranchImpedance net e = (net.lineR e : ℂ) + (net.lineX e : ℂ) * Complex.I := rfl

@[simp, grind =]
lemma bfsBranchImpedance_re (net : DistributionNetwork B L) (e : L) :
    (bfsBranchImpedance net e).re = net.lineR e := by simp [bfsBranchImpedance_def]

@[simp, grind =]
lemma bfsBranchImpedance_im (net : DistributionNetwork B L) (e : L) :
    (bfsBranchImpedance net e).im = net.lineX e := by simp [bfsBranchImpedance_def]

/-- Complex apparent power demand $S_D(b) = P_b^d + \mathrm{i} Q_b^d$ at bus `b` (Algorithm 3,
line 973). -/
def bfsComplexDemand (net : DistributionNetwork B L) (b : B) : ℂ :=
  (net.demandP b : ℂ) + (net.demandQ b : ℂ) * Complex.I

lemma bfsComplexDemand_def (net : DistributionNetwork B L) (b : B) :
    bfsComplexDemand net b = (net.demandP b : ℂ) + (net.demandQ b : ℂ) * Complex.I := rfl

@[simp, grind =]
lemma bfsComplexDemand_re (net : DistributionNetwork B L) (b : B) :
    (bfsComplexDemand net b).re = net.demandP b := by simp [bfsComplexDemand_def]

@[simp, grind =]
lemma bfsComplexDemand_im (net : DistributionNetwork B L) (b : B) :
    (bfsComplexDemand net b).im = net.demandQ b := by simp [bfsComplexDemand_def]

/-- Nodal injected load current $I_n(b) = \overline{S_D(b) / V(b)}$ at bus `b` given complex bus
voltage profile `v : B → ℂ` (Algorithm 3, lines 988–990). -/
noncomputable def bfsNodalCurrent (net : DistributionNetwork B L) (v : B → ℂ) (b : B) : ℂ :=
  star (bfsComplexDemand net b / v b)

lemma bfsNodalCurrent_def (net : DistributionNetwork B L) (v : B → ℂ) (b : B) :
    bfsNodalCurrent net v b = star (bfsComplexDemand net b / v b) := rfl

@[simp, grind =]
lemma bfsNodalCurrent_apply (net : DistributionNetwork B L) (v : B → ℂ) (b : B) :
    bfsNodalCurrent net v b = star (bfsComplexDemand net b) / star (v b) := by
  rw [bfsNodalCurrent_def, star_div₀]

/-- Constant-power load current identity $V(b) \overline{I_n(b)} = S_D(b)$ whenever `v b ≠ 0`. -/
theorem mul_star_bfsNodalCurrent (net : DistributionNetwork B L) {v : B → ℂ} {b : B}
    (hv : v b ≠ 0) : v b * star (bfsNodalCurrent net v b) = bfsComplexDemand net b := by
  rw [bfsNodalCurrent_def, star_star, mul_div_cancel₀ _ hv]

/-- Single backward-sweep step on branch `e` with Master–Slave line-activation weight `y e : ℝ`
(Algorithm 3 lines 995–996 and Section VI line 1703). -/
noncomputable def bfsBackwardStepSwitched (net : DistributionNetwork B L) (y : L → ℝ)
    (st : (B → ℂ) × (L → ℂ)) (e : L) : (B → ℂ) × (L → ℂ) := by
  classical
  let iNew : ℂ := st.1 (net.receiver e) * (y e : ℂ)
  exact (Function.update st.1 (net.sender e) (st.1 (net.sender e) + iNew),
    Function.update st.2 e iNew)

lemma bfsBackwardStepSwitched_def (net : DistributionNetwork B L) (y : L → ℝ)
    (st : (B → ℂ) × (L → ℂ)) (e : L) :
    bfsBackwardStepSwitched net y st e = (by
      classical
      let iNew : ℂ := st.1 (net.receiver e) * (y e : ℂ)
      exact (Function.update st.1 (net.sender e) (st.1 (net.sender e) + iNew),
        Function.update st.2 e iNew)) := rfl

@[simp, grind =]
lemma bfsBackwardStepSwitched_snd_self (net : DistributionNetwork B L) (y : L → ℝ)
    (st : (B → ℂ) × (L → ℂ)) (e : L) :
    (bfsBackwardStepSwitched net y st e).2 e = st.1 (net.receiver e) * (y e : ℂ) := by
  classical simp [bfsBackwardStepSwitched_def]

@[grind =]
lemma bfsBackwardStepSwitched_snd_of_ne (net : DistributionNetwork B L) (y : L → ℝ)
    (st : (B → ℂ) × (L → ℂ)) {e e' : L} (hne : e' ≠ e) :
    (bfsBackwardStepSwitched net y st e).2 e' = st.2 e' := by
  classical simp [bfsBackwardStepSwitched_def, hne]

@[simp, grind =]
lemma bfsBackwardStepSwitched_fst_sender (net : DistributionNetwork B L) (y : L → ℝ)
    (st : (B → ℂ) × (L → ℂ)) (e : L) :
    (bfsBackwardStepSwitched net y st e).1 (net.sender e) =
      st.1 (net.sender e) + st.1 (net.receiver e) * (y e : ℂ) := by
  classical simp [bfsBackwardStepSwitched_def]

@[grind =]
lemma bfsBackwardStepSwitched_fst_of_ne (net : DistributionNetwork B L) (y : L → ℝ)
    (st : (B → ℂ) × (L → ℂ)) (e : L) {b : B} (hb : b ≠ net.sender e) :
    (bfsBackwardStepSwitched net y st e).1 b = st.1 b := by
  classical simp [bfsBackwardStepSwitched_def, hb]

/-- **Inactive Line Property in Master–Slave Reconfiguration (Section VI, line 1703)**: when
`y e = 0`, `bfsBackwardStepSwitched` sets `iLine e = 0` and leaves `st.1` unchanged at all buses. -/
theorem bfsBackwardStepSwitched_of_zero (net : DistributionNetwork B L) {y : L → ℝ}
    (st : (B → ℂ) × (L → ℂ)) {e : L} (hy : y e = 0) :
    (bfsBackwardStepSwitched net y st e).1 = st.1 ∧
      (bfsBackwardStepSwitched net y st e).2 e = 0 ∧
      ∀ e' ≠ e, (bfsBackwardStepSwitched net y st e).2 e' = st.2 e' := by
  refine ⟨?_, ?_, fun e' hne ↦ bfsBackwardStepSwitched_snd_of_ne net y st hne⟩
  · funext b; by_cases hb : b = net.sender e
    · subst hb; simp [hy]
    · exact bfsBackwardStepSwitched_fst_of_ne net y st e hb
  · simp [hy]

/-- Switched backward sweep iterating over `order.reverse` from initial nodal current `iLoad`. -/
noncomputable def bfsBackwardSweepSwitchedFrom (net : DistributionNetwork B L) (y : L → ℝ)
    (order : List L) (iLoad : B → ℂ) : (B → ℂ) × (L → ℂ) :=
  order.reverse.foldl (bfsBackwardStepSwitched net y) (iLoad, 0)

lemma bfsBackwardSweepSwitchedFrom_def (net : DistributionNetwork B L) (y : L → ℝ)
    (order : List L) (iLoad : B → ℂ) :
    bfsBackwardSweepSwitchedFrom net y order iLoad =
      order.reverse.foldl (bfsBackwardStepSwitched net y) (iLoad, 0) := rfl

@[simp]
lemma bfsBackwardSweepSwitchedFrom_nil (net : DistributionNetwork B L) (y : L → ℝ)
    (iLoad : B → ℂ) : bfsBackwardSweepSwitchedFrom net y [] iLoad = (iLoad, 0) := rfl

/-- Standard all-active (`y ≡ 1`) backward sweep from nodal current vector `iLoad` (Algorithm 3). -/
noncomputable def bfsBackwardSweepFrom (net : DistributionNetwork B L)
    (order : List L) (iLoad : B → ℂ) : (B → ℂ) × (L → ℂ) :=
  bfsBackwardSweepSwitchedFrom net (fun _ ↦ 1) order iLoad

lemma bfsBackwardSweepFrom_def (net : DistributionNetwork B L)
    (order : List L) (iLoad : B → ℂ) :
    bfsBackwardSweepFrom net order iLoad =
      bfsBackwardSweepSwitchedFrom net (fun _ ↦ 1) order iLoad := rfl

@[simp]
lemma bfsBackwardSweepFrom_nil (net : DistributionNetwork B L) (iLoad : B → ℂ) :
    bfsBackwardSweepFrom net [] iLoad = (iLoad, 0) := rfl

/-- Switched backward sweep from complex voltage profile `v` with line weights `y`. -/
noncomputable def bfsBackwardSweepSwitched (net : DistributionNetwork B L) (y : L → ℝ)
    (order : List L) (v : B → ℂ) : (B → ℂ) × (L → ℂ) :=
  bfsBackwardSweepSwitchedFrom net y order (bfsNodalCurrent net v)

lemma bfsBackwardSweepSwitched_def (net : DistributionNetwork B L) (y : L → ℝ)
    (order : List L) (v : B → ℂ) :
    bfsBackwardSweepSwitched net y order v =
      bfsBackwardSweepSwitchedFrom net y order (bfsNodalCurrent net v) := rfl

/-- Standard backward sweep from complex bus voltage profile `v` (Algorithm 3, lines 988–997). -/
noncomputable def bfsBackwardSweep (net : DistributionNetwork B L)
    (order : List L) (v : B → ℂ) : (B → ℂ) × (L → ℂ) :=
  bfsBackwardSweepFrom net order (bfsNodalCurrent net v)

lemma bfsBackwardSweep_def (net : DistributionNetwork B L) (order : List L) (v : B → ℂ) :
    bfsBackwardSweep net order v = bfsBackwardSweepFrom net order (bfsNodalCurrent net v) := rfl

@[simp]
lemma bfsBackwardSweepSwitched_ones (net : DistributionNetwork B L) (order : List L) (v : B → ℂ) :
    bfsBackwardSweepSwitched net (fun _ ↦ 1) order v = bfsBackwardSweep net order v := rfl

/-- Single forward-sweep voltage drop update on branch `e` (Algorithm 3, line 1002). -/
noncomputable def bfsForwardStep (net : DistributionNetwork B L) (iLine : L → ℂ)
    (vCalc : B → ℂ) (e : L) : B → ℂ := by
  classical
  exact Function.update vCalc (net.receiver e)
    (vCalc (net.sender e) - bfsBranchImpedance net e * iLine e)

lemma bfsForwardStep_def (net : DistributionNetwork B L) (iLine : L → ℂ)
    (vCalc : B → ℂ) (e : L) :
    bfsForwardStep net iLine vCalc e = (by
      classical
      exact Function.update vCalc (net.receiver e)
        (vCalc (net.sender e) - bfsBranchImpedance net e * iLine e)) := rfl

@[simp, grind =]
lemma bfsForwardStep_receiver (net : DistributionNetwork B L) (iLine : L → ℂ)
    (vCalc : B → ℂ) (e : L) :
    bfsForwardStep net iLine vCalc e (net.receiver e) =
      vCalc (net.sender e) - bfsBranchImpedance net e * iLine e := by
  classical simp [bfsForwardStep_def]

@[grind =]
lemma bfsForwardStep_of_ne (net : DistributionNetwork B L) (iLine : L → ℂ)
    (vCalc : B → ℂ) (e : L) {b : B} (hb : b ≠ net.receiver e) :
    bfsForwardStep net iLine vCalc e b = vCalc b := by
  classical simp [bfsForwardStep_def, hb]

/-- Forward sweep calculating bus voltages along `order : List L` (Algorithm 3, lines 1000–1003). -/
noncomputable def bfsForwardSweep (net : DistributionNetwork B L) (slack : B) (vNom : ℂ)
    (order : List L) (vInit : B → ℂ) (iLine : L → ℂ) : B → ℂ := by
  classical
  exact order.foldl (bfsForwardStep net iLine) (Function.update vInit slack vNom)

lemma bfsForwardSweep_def (net : DistributionNetwork B L) (slack : B) (vNom : ℂ)
    (order : List L) (vInit : B → ℂ) (iLine : L → ℂ) :
    bfsForwardSweep net slack vNom order vInit iLine = (by
      classical
      exact order.foldl (bfsForwardStep net iLine) (Function.update vInit slack vNom)) := rfl

@[simp]
lemma bfsForwardSweep_nil_slack (net : DistributionNetwork B L) (slack : B) (vNom : ℂ)
    (vInit : B → ℂ) (iLine : L → ℂ) :
    bfsForwardSweep net slack vNom [] vInit iLine slack = vNom := by
  classical simp [bfsForwardSweep_def]

lemma bfsForwardSweep_snoc (net : DistributionNetwork B L) (slack : B) (vNom : ℂ)
    (order : List L) (e : L) (vInit : B → ℂ) (iLine : L → ℂ) :
    bfsForwardSweep net slack vNom (order ++ [e]) vInit iLine =
      bfsForwardStep net iLine (bfsForwardSweep net slack vNom order vInit iLine) e := by
  classical simp [bfsForwardSweep_def]

/-- Switched BFS complex voltage residual vector `V_calc - V` with line weights `y`. -/
noncomputable def bfsVoltageResidualSwitched (net : DistributionNetwork B L) (slack : B)
    (vNom : ℂ) (y : L → ℝ) (order : List L) (vInit v : B → ℂ) (b : B) : ℂ :=
  bfsForwardSweep net slack vNom order vInit (bfsBackwardSweepSwitched net y order v).2 b - v b

lemma bfsVoltageResidualSwitched_def (net : DistributionNetwork B L) (slack : B)
    (vNom : ℂ) (y : L → ℝ) (order : List L) (vInit v : B → ℂ) (b : B) :
    bfsVoltageResidualSwitched net slack vNom y order vInit v b =
      bfsForwardSweep net slack vNom order vInit
        (bfsBackwardSweepSwitched net y order v).2 b - v b := rfl

/-- Complex voltage residual vector `residuals = V_calc - V` of Algorithm 3 (line 1006). -/
noncomputable def bfsVoltageResidual (net : DistributionNetwork B L) (slack : B)
    (vNom : ℂ) (order : List L) (vInit v : B → ℂ) (b : B) : ℂ :=
  bfsForwardSweep net slack vNom order vInit (bfsBackwardSweep net order v).2 b - v b

lemma bfsVoltageResidual_def (net : DistributionNetwork B L) (slack : B)
    (vNom : ℂ) (order : List L) (vInit v : B → ℂ) (b : B) :
    bfsVoltageResidual net slack vNom order vInit v b =
      bfsForwardSweep net slack vNom order vInit (bfsBackwardSweep net order v).2 b - v b := rfl

@[simp]
lemma bfsVoltageResidualSwitched_ones (net : DistributionNetwork B L) (slack : B)
    (vNom : ℂ) (order : List L) (vInit v : B → ℂ) (b : B) :
    bfsVoltageResidualSwitched net slack vNom (fun _ ↦ 1) order vInit v b =
      bfsVoltageResidual net slack vNom order vInit v b := rfl

/-- Switched BFS sum-of-squared-residuals cost function (Section VI line 1703). -/
noncomputable def bfsCostSwitched [Fintype B] (net : DistributionNetwork B L) (slack : B)
    (vNom : ℂ) (y : L → ℝ) (order : List L) (vInit : B → ℂ) (x : BFSState B slack) : ℝ :=
  complexResidualCost
    (fun b z ↦ bfsVoltageResidualSwitched net slack vNom y order vInit (bfsBusVoltage vNom z) b) x

lemma bfsCostSwitched_def [Fintype B] (net : DistributionNetwork B L) (slack : B)
    (vNom : ℂ) (y : L → ℝ) (order : List L) (vInit : B → ℂ) (x : BFSState B slack) :
    bfsCostSwitched net slack vNom y order vInit x =
      complexResidualCost
        (fun b z ↦
          bfsVoltageResidualSwitched net slack vNom y order vInit (bfsBusVoltage vNom z) b) x := rfl

/-- BFS sum-of-squared-residuals cost function `cost = sum(abs(residuals)^2)` on
`BFSState B slack` (Algorithm 3 line 1009, Equations `\label{fcost}` and
`\label{fcost_complex}`). -/
noncomputable def bfsCost [Fintype B] (net : DistributionNetwork B L) (slack : B)
    (vNom : ℂ) (order : List L) (vInit : B → ℂ) (x : BFSState B slack) : ℝ :=
  complexResidualCost
    (fun b z ↦ bfsVoltageResidual net slack vNom order vInit (bfsBusVoltage vNom z) b) x

lemma bfsCost_def [Fintype B] (net : DistributionNetwork B L) (slack : B)
    (vNom : ℂ) (order : List L) (vInit : B → ℂ) (x : BFSState B slack) :
    bfsCost net slack vNom order vInit x =
      complexResidualCost
        (fun b z ↦ bfsVoltageResidual net slack vNom order vInit (bfsBusVoltage vNom z) b) x := rfl

@[simp]
lemma bfsCostSwitched_ones [Fintype B] (net : DistributionNetwork B L) (slack : B)
    (vNom : ℂ) (order : List L) (vInit : B → ℂ) (x : BFSState B slack) :
    bfsCostSwitched net slack vNom (fun _ ↦ 1) order vInit x =
      bfsCost net slack vNom order vInit x := rfl

lemma bfsCost_nonneg [Fintype B] (net : DistributionNetwork B L) (slack : B)
    (vNom : ℂ) (order : List L) (vInit : B → ℂ) (x : BFSState B slack) :
    0 ≤ bfsCost net slack vNom order vInit x := complexResidualCost_nonneg _ x

/-- Real-and-imaginary decomposition of `bfsCost` matching Equation `\label{fcost_complex}`. -/
theorem bfsCost_eq_sum_re_sq_add_im_sq [Fintype B] (net : DistributionNetwork B L) (slack : B)
    (vNom : ℂ) (order : List L) (vInit : B → ℂ) (x : BFSState B slack) :
    bfsCost net slack vNom order vInit x =
      ∑ b : B,
        ((bfsVoltageResidual net slack vNom order vInit (bfsBusVoltage vNom x) b).re ^ 2 +
          (bfsVoltageResidual net slack vNom order vInit (bfsBusVoltage vNom x) b).im ^ 2) :=
  complexResidualCost_eq_sum_re_sq_add_im_sq _ x

/-- Zero-residual solution set $\mathcal{M} = \{x \in \mathbb{R}^{2(n-1)} \mid h(x) = 0\}$
encoding the BFS power-flow equality model (Equation `\label{manifold1}`). -/
def bfsSolutionSet (net : DistributionNetwork B L) (slack : B)
    (vNom : ℂ) (order : List L) (vInit : B → ℂ) : Set (BFSState B slack) :=
  {x | ∀ b : B, bfsVoltageResidual net slack vNom order vInit (bfsBusVoltage vNom x) b = 0}

lemma bfsSolutionSet_def (net : DistributionNetwork B L) (slack : B)
    (vNom : ℂ) (order : List L) (vInit : B → ℂ) :
    bfsSolutionSet net slack vNom order vInit =
      {x | ∀ b : B, bfsVoltageResidual net slack vNom order vInit (bfsBusVoltage vNom x) b = 0} :=
  rfl

@[simp, grind =]
lemma mem_bfsSolutionSet_iff (net : DistributionNetwork B L) (slack : B)
    (vNom : ℂ) (order : List L) (vInit : B → ℂ) (x : BFSState B slack) :
    x ∈ bfsSolutionSet net slack vNom order vInit ↔
      ∀ b : B, bfsVoltageResidual net slack vNom order vInit (bfsBusVoltage vNom x) b = 0 :=
  Iff.rfl

/-- Exact equivalence between `bfsCost = 0` and membership in `bfsSolutionSet`
(Equations `\label{fcost}` and `\label{manifold1}`). -/
@[grind =]
theorem bfsCost_eq_zero_iff [Fintype B] (net : DistributionNetwork B L) (slack : B)
    (vNom : ℂ) (order : List L) (vInit : B → ℂ) (x : BFSState B slack) :
    bfsCost net slack vNom order vInit x = 0 ↔ x ∈ bfsSolutionSet net slack vNom order vInit :=
  complexResidualCost_eq_zero_iff

end ProceduralBFS

/-! ### Exactness of BFS and Equivalence with Physical DistFlow on Spanning Radial Trees -/

section RadialSweepEquivalence

/-- Inductive predicate characterizing a parent-before-child radial sweep ordering `order : List L`
with visited bus set `vis : Finset B` rooted at substation `slack`. -/
inductive IsRadialSweepOrder {B L : Type*} (net : DistributionNetwork B L) (slack : B) :
    List L → Finset B → Prop
  | nil : IsRadialSweepOrder net slack [] {slack}
  | snoc {order : List L} {vis : Finset B} {e : L} :
      IsRadialSweepOrder net slack order vis →
      e ∉ order →
      net.sender e ∈ vis →
      net.receiver e ∉ vis →
      IsRadialSweepOrder net slack (order ++ [e])
        (by classical exact insert (net.receiver e) vis)

/-- Spanning radial sweep order covering all buses `Finset.univ` and containing every branch of
`net`. -/
def IsSpanningRadialOrder {B L : Type*} (net : DistributionNetwork B L) [Fintype B]
    (slack : B) (order : List L) : Prop :=
  IsRadialSweepOrder net slack order Finset.univ ∧ ∀ e : L, e ∈ order

lemma isSpanningRadialOrder_def {B L : Type*} (net : DistributionNetwork B L) [Fintype B]
    (slack : B) (order : List L) :
    IsSpanningRadialOrder net slack order =
      (IsRadialSweepOrder net slack order Finset.univ ∧ ∀ e : L, e ∈ order) := rfl

@[simp, grind =]
lemma isSpanningRadialOrder_iff {B L : Type*} (net : DistributionNetwork B L) [Fintype B]
    (slack : B) (order : List L) :
    IsSpanningRadialOrder net slack order ↔
      IsRadialSweepOrder net slack order Finset.univ ∧ ∀ e : L, e ∈ order := Iff.rfl

section StructuralLemmas

variable {B L : Type*} {net : DistributionNetwork B L} {slack : B}

/-- The substation `slack` belongs to the visited bus set of every `IsRadialSweepOrder`. -/
theorem IsRadialSweepOrder.slack_mem {order : List L} {vis : Finset B}
    (h : IsRadialSweepOrder net slack order vis) : slack ∈ vis := by
  classical induction h with
  | nil => simp
  | snoc _ _ _ _ ih => exact Finset.mem_insert_of_mem ih

/-- Every branch in a radial sweep order has distinct sending and receiving buses. -/
theorem IsRadialSweepOrder.sender_ne_receiver {order : List L} {vis : Finset B}
    (h : IsRadialSweepOrder net slack order vis) {e : L} (he : e ∈ order) :
    net.sender e ≠ net.receiver e := by
  induction h with
  | nil => simp at he
  | snoc _ _ hsend hrecv ih =>
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact ih he
    · intro hEq; exact hrecv (hEq ▸ hsend)

/-- Both endpoints of every branch in `order` belong to `vis`. -/
theorem IsRadialSweepOrder.endpoints_mem {order : List L} {vis : Finset B}
    (h : IsRadialSweepOrder net slack order vis) {e : L} (he : e ∈ order) :
    net.sender e ∈ vis ∧ net.receiver e ∈ vis := by
  classical induction h with
  | nil => simp at he
  | snoc _ _ hsend _ ih =>
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · obtain ⟨hs, hr⟩ := ih he
      exact ⟨Finset.mem_insert_of_mem hs, Finset.mem_insert_of_mem hr⟩
    · exact ⟨Finset.mem_insert_of_mem hsend, Finset.mem_insert_self _ _⟩

/-- No branch in a radial sweep order terminates at the substation `slack`. -/
theorem IsRadialSweepOrder.receiver_ne_slack {order : List L} {vis : Finset B}
    (h : IsRadialSweepOrder net slack order vis) {e : L} (he : e ∈ order) :
    net.receiver e ≠ slack := by
  induction h with
  | nil => simp at he
  | snoc hprev _ _ hrecv ih =>
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact ih he
    · intro hEq; exact hrecv (hEq ▸ hprev.slack_mem)

/-- Distinct branches in a radial sweep order have distinct receiving buses (in-degree `≤ 1`). -/
theorem IsRadialSweepOrder.nodup_And_receiver_injOn {order : List L} {vis : Finset B}
    (h : IsRadialSweepOrder net slack order vis) :
    order.Nodup ∧ ∀ ⦃e₁ e₂ : L⦄, e₁ ∈ order → e₂ ∈ order →
      net.receiver e₁ = net.receiver e₂ → e₁ = e₂ := by
  induction h with
  | nil => simp
  | snoc hprev hnotmem _ hrecv ih =>
    obtain ⟨hnodup, hinj⟩ := ih
    refine ⟨List.nodup_append.mpr ⟨hnodup, List.nodup_singleton _, ?_⟩, ?_⟩
    · intro x hx y hy hxy; rw [List.mem_singleton] at hy; subst hy; subst hxy; exact hnotmem hx
    · intro e₁ e₂ he₁ he₂ hEq
      rw [List.mem_append, List.mem_singleton] at he₁ he₂
      rcases he₁ with he₁ | rfl <;> rcases he₂ with he₂ | rfl
      · exact hinj he₁ he₂ hEq
      · exact False.elim (hrecv (hEq ▸ (hprev.endpoints_mem he₁).2))
      · exact False.elim (hrecv (hEq.symm ▸ (hprev.endpoints_mem he₂).2))
      · rfl

/-- Every visited load bus `b ∈ vis`, `b ≠ slack`, is the receiver of some branch in `order`. -/
theorem IsRadialSweepOrder.exists_receiver_of_mem_ne_slack {order : List L} {vis : Finset B}
    (h : IsRadialSweepOrder net slack order vis) {b : B} (hb : b ∈ vis) (hne : b ≠ slack) :
    ∃ e ∈ order, net.receiver e = b := by
  classical induction h with
  | nil => rw [Finset.mem_singleton] at hb; exact False.elim (hne hb)
  | snoc _ _ _ _ ih =>
    rw [Finset.mem_insert] at hb; rcases hb with rfl | hb
    · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
    · obtain ⟨e, he, hr⟩ := ih hb; exact ⟨e, List.mem_append_left _ he, hr⟩

/-- Exact bus-edge count identity `vis.card = order.length + 1` for every radial sweep order. -/
theorem IsRadialSweepOrder.card_eq_length_add_one {order : List L} {vis : Finset B}
    (h : IsRadialSweepOrder net slack order vis) : vis.card = order.length + 1 := by
  classical induction h with
  | nil => simp
  | snoc _ _ _ hrecv ih =>
    rw [Finset.card_insert_of_notMem hrecv, List.length_append, List.length_singleton, ih]

/-- Tree size identity `Fintype.card B = Fintype.card L + 1` on any network admitting a spanning
radial sweep order. -/
theorem IsSpanningRadialOrder.card_bus_eq_card_line_add_one [Fintype B] [Fintype L]
    {order : List L} (h : IsSpanningRadialOrder net slack order) :
    Fintype.card B = Fintype.card L + 1 := by
  classical
  have hcard := h.1.card_eq_length_add_one
  rw [Finset.card_univ] at hcard
  have hperm : order.toFinset = Finset.univ := by ext e; simp [h.2 e]
  have hlen : order.length = Fintype.card L := by
    rw [← List.toFinset_card_of_nodup h.1.nodup_And_receiver_injOn.1, hperm, Finset.card_univ]
  omega

end StructuralLemmas

section BackwardSweepExactKCL

variable {B L : Type*}

private lemma foldl_bfsBackwardStepSwitched_invariant
    (net : DistributionNetwork B L) (y : L → ℝ) :
    ∀ (rev : List L) (st : (B → ℂ) × (L → ℂ)),
      rev.Nodup → (∀ e ∈ rev, st.2 e = 0) →
      let res := rev.foldl (bfsBackwardStepSwitched net y) st
      (∀ e ∉ rev, res.2 e = st.2 e) ∧
        (∀ b : B, res.1 b = st.1 b +
          ∑ e ∈ (by classical exact rev.toFinset.filter (fun e ↦ net.sender e = b)), res.2 e) ∧
        (∀ l₁ l₂ : List L, ∀ e : L, rev = l₁ ++ e :: l₂ →
          res.2 e = (st.1 (net.receiver e) +
            ∑ e' ∈ (by
              classical exact l₁.toFinset.filter (fun e' ↦ net.sender e' = net.receiver e)),
              res.2 e') * (y e : ℂ)) := by
  classical
  intro rev; induction rev with
  | nil =>
    intro st _ _
    refine ⟨fun _ _ ↦ rfl, fun b ↦ by simp, fun l₁ _ _ hEq ↦ by cases l₁ <;> simp at hEq⟩
  | cons e₀ tail ih =>
    intro st hnodup hzero
    obtain ⟨he₀_not_mem, hnodup_tail⟩ := List.nodup_cons.mp hnodup
    set st₁ := bfsBackwardStepSwitched net y st e₀ with hst₁_def
    have hst₁_zero : ∀ e ∈ tail, st₁.2 e = 0 := by
      intro e he
      have hne : e ≠ e₀ := fun hEq ↦ he₀_not_mem (hEq ▸ he)
      rw [hst₁_def, bfsBackwardStepSwitched_snd_of_ne net y st hne]
      exact hzero e (List.mem_cons_of_mem e₀ he)
    obtain ⟨hout, hbus, hsplit⟩ := ih st₁ hnodup_tail hst₁_zero
    have hres_e₀ : (tail.foldl (bfsBackwardStepSwitched net y) st₁).2 e₀ =
        st.1 (net.receiver e₀) * (y e₀ : ℂ) := by
      rw [hout e₀ he₀_not_mem, hst₁_def]; exact bfsBackwardStepSwitched_snd_self net y st e₀
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      have he_ne : e ≠ e₀ := fun hEq ↦ he (hEq ▸ List.mem_cons_self)
      have he_not_tail : e ∉ tail := fun hm ↦ he (List.mem_cons_of_mem e₀ hm)
      rw [List.foldl_cons, ← hst₁_def, hout e he_not_tail, hst₁_def,
        bfsBackwardStepSwitched_snd_of_ne net y st he_ne]
    · intro b
      rw [List.foldl_cons, ← hst₁_def, hbus b, List.toFinset_cons, Finset.filter_insert]
      by_cases hb : net.sender e₀ = b
      · subst hb; simp only [↓reduceIte]
        rw [Finset.sum_insert (by simp [he₀_not_mem]), hres_e₀, hst₁_def,
          bfsBackwardStepSwitched_fst_sender]; ring
      · have hb' : b ≠ net.sender e₀ := Ne.symm hb
        simp only [hb, ↓reduceIte]
        rw [hst₁_def, bfsBackwardStepSwitched_fst_of_ne net y st e₀ hb']
    · intro l₁ l₂ e hEq; cases l₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hEq
        rcases hEq with ⟨h1, h2⟩; subst h1; subst h2
        rw [List.foldl_cons, ← hst₁_def, hres_e₀]; simp
      | cons a l₁' =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        rcases hEq with ⟨ha_eq, htail⟩; subst ha_eq
        rw [List.foldl_cons, ← hst₁_def, hsplit l₁' l₂ e htail, List.toFinset_cons,
          Finset.filter_insert]
        have ha_not : e₀ ∉ l₁' := fun hm ↦ he₀_not_mem (htail ▸ List.mem_append_left _ hm)
        by_cases hsend : net.sender e₀ = net.receiver e
        · simp only [hsend, ↓reduceIte]
          rw [Finset.sum_insert (by simp [ha_not]), hres_e₀, ← hsend, hst₁_def,
            bfsBackwardStepSwitched_fst_sender]; ring
        · have hne : net.receiver e ≠ net.sender e₀ := Ne.symm hsend
          simp only [hsend, ↓reduceIte]
          rw [hst₁_def, bfsBackwardStepSwitched_fst_of_ne net y st e₀ hne]

private lemma sender_mem_prefix_of_isRadialSweepOrder {net : DistributionNetwork B L} {slack : B}
    {order : List L} {vis : Finset B} (h : IsRadialSweepOrder net slack order vis) :
    ∀ l₁ l₂ : List L, ∀ e e' : L,
      order = l₁ ++ e :: l₂ → e' ∈ l₁ → net.sender e' ≠ net.receiver e := by
  induction h with
  | nil => intro l₁ _ _ _ hEq _; cases l₁ <;> simp at hEq
  | @snoc ord vis₀ elast hprev _ _ hrecv ih =>
    intro l₁ l₂ e e' hEq he'
    cases l₂ using List.reverseRecOn with
    | nil =>
      have hlen : ord.length = l₁.length := by
        have hl := congrArg List.length hEq
        simp only [List.length_append, List.length_singleton] at hl; omega
      obtain ⟨hord, hlast⟩ := List.append_inj hEq hlen
      subst hord; simp only [List.cons.injEq, and_true] at hlast; subst hlast
      intro hsend; exact hrecv (hsend ▸ (hprev.endpoints_mem he').1)
    | append_singleton l₂' elast' =>
      have hEq' : ord ++ [elast] = (l₁ ++ e :: l₂') ++ [elast'] := by
        simpa [List.append_assoc] using hEq
      have hlen : ord.length = (l₁ ++ e :: l₂').length := by
        have hl := congrArg List.length hEq'
        rw [List.length_append, List.length_append, List.length_singleton,
          List.length_singleton] at hl; omega
      exact ih l₁ l₂' e e' (List.append_inj hEq' hlen).1 he'

/-- **Exact Nodal KCL Theorem for `bfsBackwardSweepFrom` on Spanning Radial Trees**: for any
spanning radial sweep order `order` rooted at `slack` and any nodal load current vector
`iLoad : B → ℂ`, `(iAux, iLine) = bfsBackwardSweepFrom net order iLoad` satisfies
`incomingLines net slack = ∅`, exact KCL at every load bus `b ≠ slack`, and
`iAux slack = iLoad slack + ∑ e ∈ outgoingLines net slack, iLine e`. -/
theorem bfsBackwardSweepFrom_kcl [Fintype B] [Fintype L]
    {net : DistributionNetwork B L} {slack : B} {order : List L}
    (hSpan : IsSpanningRadialOrder net slack order) (iLoad : B → ℂ) :
    let res := bfsBackwardSweepFrom net order iLoad
    incomingLines net slack = ∅ ∧
      (∀ b : B, b ≠ slack →
        (∑ e ∈ incomingLines net b, res.2 e) -
          (∑ e ∈ outgoingLines net b, res.2 e) = iLoad b) ∧
      res.1 slack = iLoad slack + ∑ e ∈ outgoingLines net slack, res.2 e := by
  classical
  intro res; obtain ⟨hRad, hall⟩ := hSpan
  obtain ⟨_, hbus, hsplit⟩ := foldl_bfsBackwardStepSwitched_invariant net (fun _ ↦ 1)
    order.reverse (iLoad, 0) (List.nodup_reverse.mpr hRad.nodup_And_receiver_injOn.1)
    (fun _ _ ↦ rfl)
  have hrev_univ : order.reverse.toFinset = Finset.univ := by ext e; simp [hall e]
  have hout_eq : ∀ b : B,
      (order.reverse.toFinset.filter (fun e ↦ net.sender e = b)) = outgoingLines net b := by
    intro b; ext e; simp [hrev_univ]
  refine ⟨?_, ?_, ?_⟩
  · ext e; simp only [mem_incomingLines, Finset.notMem_empty, iff_false]
    exact hRad.receiver_ne_slack (hall e)
  · intro b hb
    obtain ⟨e₀, he₀_mem, he₀_recv⟩ :=
      hRad.exists_receiver_of_mem_ne_slack (Finset.mem_univ b) hb
    have hin_eq : incomingLines net b = {e₀} := by
      ext e; simp only [mem_incomingLines, Finset.mem_singleton]
      exact ⟨fun hr ↦ hRad.nodup_And_receiver_injOn.2 (hall e) he₀_mem (hr.trans he₀_recv.symm),
        fun hEq ↦ hEq ▸ he₀_recv⟩
    obtain ⟨p₁, p₂, hp⟩ := List.append_of_mem he₀_mem
    have hrev_split : order.reverse = p₂.reverse ++ e₀ :: p₁.reverse := by
      rw [hp, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
    have hline_e₀ : res.2 e₀ = iLoad b + ∑ e' ∈ outgoingLines net b, res.2 e' := by
      have hs := hsplit p₂.reverse p₁.reverse e₀ hrev_split
      have hfilt :
          p₂.reverse.toFinset.filter (fun e' ↦ net.sender e' = net.receiver e₀) =
            outgoingLines net b := by
        ext e'; simp only [List.mem_toFinset, List.mem_reverse, Finset.mem_filter,
          mem_outgoingLines, he₀_recv]
        refine ⟨fun h ↦ h.2, fun hsend ↦ ⟨?_, hsend⟩⟩
        have hall_e' : e' ∈ p₁ ++ e₀ :: p₂ := hp ▸ hall e'
        rw [List.mem_append, List.mem_cons] at hall_e'
        rcases hall_e' with hp₁ | rfl | hp₂
        · exact False.elim (sender_mem_prefix_of_isRadialSweepOrder hRad p₁ p₂ e₀ e' hp hp₁
            (hsend.trans he₀_recv.symm))
        · exact False.elim (hRad.sender_ne_receiver he₀_mem (hsend.trans he₀_recv.symm))
        · exact hp₂
      have hres_eq : res = order.reverse.foldl (bfsBackwardStepSwitched net (fun _ ↦ 1))
          (iLoad, 0) := rfl
      rw [hres_eq, hs, hfilt, he₀_recv]; simp only [Complex.ofReal_one, mul_one]
    rw [hin_eq, Finset.sum_singleton, hline_e₀]; ring
  · have hres_eq : res = order.reverse.foldl (bfsBackwardStepSwitched net (fun _ ↦ 1))
        (iLoad, 0) := rfl
    rw [hres_eq, hbus slack, hout_eq slack]

end BackwardSweepExactKCL

section ForwardSweepExactOhm

variable {B L : Type*}

private lemma bfsForwardSweep_preserves_visited
    {net : DistributionNetwork B L} {slack : B} {vNom : ℂ}
    {order : List L} {vis : Finset B} (h : IsRadialSweepOrder net slack order vis)
    (vInit₁ vInit₂ : B → ℂ) (iLine : L → ℂ) :
    (∀ b ∈ vis, bfsForwardSweep net slack vNom order vInit₁ iLine b =
        bfsForwardSweep net slack vNom order vInit₂ iLine b) ∧
      bfsForwardSweep net slack vNom order vInit₁ iLine slack = vNom ∧
      (∀ e ∈ order,
        bfsForwardSweep net slack vNom order vInit₁ iLine (net.sender e) -
          bfsForwardSweep net slack vNom order vInit₁ iLine (net.receiver e) =
          bfsBranchImpedance net e * iLine e) := by
  classical induction h with
  | nil =>
    refine ⟨fun b hb ↦ ?_, by simp, fun e he ↦ by simp at he⟩
    rw [Finset.mem_singleton] at hb; subst hb; simp
  | @snoc ord vis₀ elast hprev _ hsend hrecv ih =>
    obtain ⟨heq_vis, hslack, hohm⟩ := ih
    have hnot_recv : ∀ b ∈ vis₀, b ≠ net.receiver elast := fun b hb hEq ↦ hrecv (hEq ▸ hb)
    refine ⟨?_, ?_, ?_⟩
    · intro b hb; rw [Finset.mem_insert] at hb; rw [bfsForwardSweep_snoc, bfsForwardSweep_snoc]
      rcases hb with rfl | hb
      · rw [bfsForwardStep_receiver, bfsForwardStep_receiver, heq_vis _ hsend]
      · rw [bfsForwardStep_of_ne _ _ _ _ (hnot_recv b hb),
          bfsForwardStep_of_ne _ _ _ _ (hnot_recv b hb), heq_vis b hb]
    · rw [bfsForwardSweep_snoc,
        bfsForwardStep_of_ne _ _ _ _ (hnot_recv slack hprev.slack_mem), hslack]
    · intro e he; rw [List.mem_append, List.mem_singleton] at he; rw [bfsForwardSweep_snoc]
      rcases he with he | rfl
      · obtain ⟨hs_mem, hr_mem⟩ := hprev.endpoints_mem he
        rw [bfsForwardStep_of_ne _ _ _ _ (hnot_recv _ hs_mem),
          bfsForwardStep_of_ne _ _ _ _ (hnot_recv _ hr_mem)]; exact hohm e he
      · rw [bfsForwardStep_of_ne _ _ _ _ (hnot_recv _ hsend), bfsForwardStep_receiver]; ring

/-- **Buffer-Independence of `bfsForwardSweep` on Spanning Radial Trees**. -/
theorem bfsForwardSweep_congr_init [Fintype B] {net : DistributionNetwork B L} {slack : B}
    (vNom : ℂ) {order : List L} (hSpan : IsSpanningRadialOrder net slack order)
    (vInit₁ vInit₂ : B → ℂ) (iLine : L → ℂ) :
    bfsForwardSweep net slack vNom order vInit₁ iLine =
      bfsForwardSweep net slack vNom order vInit₂ iLine :=
  funext fun b ↦
    (bfsForwardSweep_preserves_visited hSpan.1 vInit₁ vInit₂ iLine).1 b (Finset.mem_univ b)

/-- **Exact Ohm's Law Theorem for `bfsForwardSweep` on Spanning Radial Trees**: `vCalc slack = vNom`
and `vCalc (net.sender e) - vCalc (net.receiver e) = Z(e) * iLine(e)` on every branch `e : L`. -/
theorem bfsForwardSweep_ohm [Fintype B] {net : DistributionNetwork B L} {slack : B}
    (vNom : ℂ) {order : List L} (hSpan : IsSpanningRadialOrder net slack order)
    (vInit : B → ℂ) (iLine : L → ℂ) :
    bfsForwardSweep net slack vNom order vInit iLine slack = vNom ∧
      ∀ e : L,
        bfsForwardSweep net slack vNom order vInit iLine (net.sender e) -
          bfsForwardSweep net slack vNom order vInit iLine (net.receiver e) =
          bfsBranchImpedance net e * iLine e := by
  obtain ⟨_, hslack, hohm⟩ := bfsForwardSweep_preserves_visited hSpan.1 vInit vInit iLine
  exact ⟨hslack, fun e ↦ hohm e (hSpan.2 e)⟩

/-- Uniqueness of complex bus voltages on a radial tree given `v slack` and branch voltage
drops. -/
theorem eq_of_slack_and_ohm_on_radial {net : DistributionNetwork B L} {slack : B}
    {order : List L} {vis : Finset B} (hRad : IsRadialSweepOrder net slack order vis)
    {v₁ v₂ : B → ℂ} (hslack : v₁ slack = v₂ slack)
    (hdrop : ∀ e ∈ order, v₁ (net.sender e) - v₁ (net.receiver e) =
      v₂ (net.sender e) - v₂ (net.receiver e)) :
    ∀ b ∈ vis, v₁ b = v₂ b := by
  classical induction hRad with
  | nil => intro b hb; rw [Finset.mem_singleton] at hb; exact hb ▸ hslack
  | @snoc ord vis₀ elast _ _ hsend _ ih =>
    intro b hb
    have hprev_eq : ∀ c ∈ vis₀, v₁ c = v₂ c :=
      fun c hc ↦ ih (fun e he ↦ hdrop e (List.mem_append_left _ he)) c hc
    rw [Finset.mem_insert] at hb; rcases hb with rfl | hb
    · have hs := hprev_eq _ hsend
      have hd := hdrop elast (List.mem_append_right _ (List.mem_singleton_self _))
      linear_combination hs - hd
    · exact hprev_eq b hb

/-- Uniqueness of branch currents on a spanning radial tree given load-bus KCL. -/
theorem eq_of_load_kcl_on_spanning_radial [Fintype B] [Fintype L]
    {net : DistributionNetwork B L} {slack : B} {order : List L}
    (hSpan : IsSpanningRadialOrder net slack order) {i₁ i₂ : L → ℂ}
    (hkcl : ∀ b : B, b ≠ slack →
      (∑ e ∈ incomingLines net b, i₁ e) - (∑ e ∈ outgoingLines net b, i₁ e) =
        (∑ e ∈ incomingLines net b, i₂ e) - (∑ e ∈ outgoingLines net b, i₂ e)) :
    i₁ = i₂ := by
  classical
  obtain ⟨hRad, hall⟩ := hSpan
  suffices hmem : ∀ (suff pref : List L), order = pref ++ suff → ∀ e ∈ suff, i₁ e = i₂ e by
    funext e; exact hmem order [] rfl e (hall e)
  intro suff; induction suff with
  | nil => intro _ _ _ he; simp at he
  | cons e₀ tail ih =>
    intro pref hord e he; rw [List.mem_cons] at he
    have htail_eq : ∀ e' ∈ tail, i₁ e' = i₂ e' := ih (pref ++ [e₀]) (by simp [hord])
    rcases he with h_eq | he
    · rw [h_eq]; have he₀_mem : e₀ ∈ order := by simp [hord]
      have hin_eq : incomingLines net (net.receiver e₀) = {e₀} := by
        ext e'; rw [mem_incomingLines, Finset.mem_singleton]
        exact ⟨fun hr ↦ hRad.nodup_And_receiver_injOn.2 (hall e') he₀_mem hr,
          fun hEq ↦ hEq ▸ rfl⟩
      have hout_sub : ∀ e' ∈ outgoingLines net (net.receiver e₀), e' ∈ tail := by
        intro e' he'; rw [mem_outgoingLines] at he'
        have hall_e' : e' ∈ pref ++ e₀ :: tail := hord ▸ hall e'
        rw [List.mem_append, List.mem_cons] at hall_e'
        rcases hall_e' with hpref | h_self | htail
        · exact False.elim
            (sender_mem_prefix_of_isRadialSweepOrder hRad pref tail e₀ e' hord hpref he')
        · exact False.elim (hRad.sender_ne_receiver he₀_mem (h_self ▸ he'))
        · exact htail
      have hout_sum :
          (∑ e' ∈ outgoingLines net (net.receiver e₀), i₁ e') =
            ∑ e' ∈ outgoingLines net (net.receiver e₀), i₂ e' :=
        Finset.sum_congr rfl fun e' he' ↦ htail_eq e' (hout_sub e' he')
      have hbal := hkcl (net.receiver e₀) (hRad.receiver_ne_slack he₀_mem)
      rw [hin_eq, Finset.sum_singleton, Finset.sum_singleton, hout_sum] at hbal
      linear_combination hbal
    · exact htail_eq e he

end ForwardSweepExactOhm

section BFSDistFlowEquivalence

variable {B L : Type*}

/-- Single-substation complex power injection vector `sSub : B → ℂ` induced by substation voltage
`vNom` and outgoing branch currents at `slack`, with zero injection at load buses `b ≠ slack`. -/
noncomputable def bfsSubstationPower [Fintype L] (net : DistributionNetwork B L) (slack : B)
    (vNom : ℂ) (iLine : L → ℂ) (b : B) : ℂ := by
  classical exact if b = slack then vNom * star (∑ e ∈ outgoingLines net slack, iLine e) else 0

lemma bfsSubstationPower_def [Fintype L] (net : DistributionNetwork B L) (slack : B)
    (vNom : ℂ) (iLine : L → ℂ) (b : B) :
    bfsSubstationPower net slack vNom iLine b = (by
      classical
      exact if b = slack then vNom * star (∑ e ∈ outgoingLines net slack, iLine e) else 0) := rfl

@[simp, grind =]
lemma bfsSubstationPower_slack [Fintype L] (net : DistributionNetwork B L) (slack : B)
    (vNom : ℂ) (iLine : L → ℂ) :
    bfsSubstationPower net slack vNom iLine slack =
      vNom * star (∑ e ∈ outgoingLines net slack, iLine e) := by
  classical simp [bfsSubstationPower_def]

@[grind =]
lemma bfsSubstationPower_ne_slack [Fintype L] (net : DistributionNetwork B L) (slack : B)
    (vNom : ℂ) (iLine : L → ℂ) {b : B} (hb : b ≠ slack) :
    bfsSubstationPower net slack vNom iLine b = 0 := by
  classical simp [bfsSubstationPower_def, hb]

/-- **Main BFS Soundness Theorem (Zero BFS Cost Implies Exact Physical DistFlow Feasibility)**:
on a distribution network `net` with spanning radial sweep order `order` rooted at `slack`, zero
demand at `slack`, `Z(e)^2 = R(e)^2 + X(e)^2`, and nonvanishing voltages
`∀ b, bfsBusVoltage vNom x b ≠ 0`, `bfsCost net slack vNom order vInit x = 0` yields via
`distFlowOfPhasors` a physically feasible DistFlow allocation (`IsDistFlowPhysicsFeasible`,
`\label{FP:eq2}`–`\label{FP:eq5}`) with zero substation injection at all load buses `b ≠ slack`. -/
theorem isDistFlowPhysicsFeasible_of_bfsCost_eq_zero [Fintype B] [Fintype L]
    {net : DistributionNetwork B L} {slack : B} {vNom : ℂ} {order : List L} {vInit : B → ℂ}
    {x : BFSState B slack} (hSpan : IsSpanningRadialOrder net slack order)
    (hDemP : net.demandP slack = 0) (hDemQ : net.demandQ slack = 0)
    (hZ : ∀ e : L, (net.lineZ e) ^ 2 = (net.lineR e) ^ 2 + (net.lineX e) ^ 2)
    (hVne : ∀ b : B, bfsBusVoltage vNom x b ≠ 0)
    (hCost : bfsCost net slack vNom order vInit x = 0) :
    let v := bfsBusVoltage vNom x
    let iLine := (bfsBackwardSweep net order v).2
    let sSub := bfsSubstationPower net slack vNom iLine
    IsDistFlowPhysicsFeasible net (distFlowOfPhasors net v iLine sSub) ∧
      ∀ b : B, b ≠ slack →
        (distFlowOfPhasors net v iLine sSub).subP b = 0 ∧
          (distFlowOfPhasors net v iLine sSub).subQ b = 0 := by
  classical
  intro v iLine sSub
  have hvCalc_eq : bfsForwardSweep net slack vNom order vInit iLine = v :=
    funext fun b ↦ sub_eq_zero.mp ((bfsCost_eq_zero_iff net slack vNom order vInit x).mp hCost b)
  obtain ⟨_, hOhmCalc⟩ := bfsForwardSweep_ohm vNom hSpan vInit iLine
  have hOhm : ∀ e : L, v (net.sender e) - v (net.receiver e) =
      ((net.lineR e : ℂ) + (net.lineX e : ℂ) * Complex.I) * iLine e := fun e ↦ by
    simpa [hvCalc_eq, bfsBranchImpedance_def] using hOhmCalc e
  obtain ⟨hin_slack, hkcl_load, _⟩ := bfsBackwardSweepFrom_kcl hSpan (bfsNodalCurrent net v)
  let iSub : B → ℂ := fun b ↦
    if b = slack then ∑ e ∈ outgoingLines net slack, iLine e else 0
  let iLoad : B → ℂ := fun b ↦ if b = slack then 0 else bfsNodalCurrent net v b
  have hKCL : ∀ b : B,
      (∑ e ∈ incomingLines net b, iLine e) -
        (∑ e ∈ outgoingLines net b, iLine e) + iSub b = iLoad b := fun b ↦ by
    by_cases hb : b = slack
    · subst hb; simp [iSub, iLoad, hin_slack]
    · simp only [iSub, iLoad, hb, ↓reduceIte, add_zero]; exact hkcl_load b hb
  have hLoad : ∀ b : B,
      v b * star (iLoad b) = (net.demandP b : ℂ) + (net.demandQ b : ℂ) * Complex.I := fun b ↦ by
    by_cases hb : b = slack
    · subst hb; simp [iLoad, hDemP, hDemQ]
    · simp only [iLoad, hb, ↓reduceIte]
      simpa [bfsComplexDemand_def] using mul_star_bfsNodalCurrent net (hVne b)
  have hSub : ∀ b : B, sSub b = v b * star (iSub b) := fun b ↦ by
    by_cases hb : b = slack
    · subst hb; simp [sSub, v, iSub]
    · simp [sSub, iSub, bfsSubstationPower_ne_slack net slack vNom iLine hb, hb]
  refine ⟨isDistFlowPhysicsFeasible_distFlowOfPhasors_of_kcl hZ hOhm hKCL hLoad hSub, ?_⟩
  intro b hb; simp [sSub, bfsSubstationPower_ne_slack net slack vNom iLine hb]

/-- **Converse BFS Completeness Theorem on Spanning Radial Trees**: any AC phasor profile
`(v, iLine)` on a spanning radial tree `order` satisfying `v slack = vNom`, `∀ b, v b ≠ 0`,
complex Ohm's law on every branch, and load-bus KCL with `v b * star (iLoad b) = S_D(b)` for
`b ≠ slack` recovers `iLine` in the backward sweep and yields `bfsVoltageResidual = 0` and
`bfsCost = 0` at `bfsLoadState slack v` for every `vInit`. -/
theorem bfsCost_eq_zero_of_acPhasor_solution [Fintype B] [Fintype L]
    {net : DistributionNetwork B L} {slack : B} {vNom : ℂ} {order : List L}
    {v iLoad : B → ℂ} {iLine : L → ℂ} (hSpan : IsSpanningRadialOrder net slack order)
    (hvSlack : v slack = vNom) (hvNe : ∀ b : B, v b ≠ 0)
    (hOhm : ∀ e : L, v (net.sender e) - v (net.receiver e) = bfsBranchImpedance net e * iLine e)
    (hKCL : ∀ b : B, b ≠ slack →
      (∑ e ∈ incomingLines net b, iLine e) - (∑ e ∈ outgoingLines net b, iLine e) = iLoad b)
    (hLoad : ∀ b : B, b ≠ slack → v b * star (iLoad b) = bfsComplexDemand net b)
    (vInit : B → ℂ) :
    (bfsBackwardSweep net order v).2 = iLine ∧
      (∀ b : B, bfsVoltageResidual net slack vNom order vInit v b = 0) ∧
      bfsCost net slack vNom order vInit (bfsLoadState slack v) = 0 := by
  have hiLoad_eq : ∀ b : B, b ≠ slack → iLoad b = bfsNodalCurrent net v b := fun b hb ↦ by
    have hmul : v b * star (iLoad b) = v b * star (bfsNodalCurrent net v b) := by
      rw [hLoad b hb, mul_star_bfsNodalCurrent net (hvNe b)]
    exact star_injective (mul_left_cancel₀ (hvNe b) hmul)
  obtain ⟨_, hkcl_bfs, _⟩ := bfsBackwardSweepFrom_kcl hSpan (bfsNodalCurrent net v)
  have hiLine_eq : (bfsBackwardSweep net order v).2 = iLine :=
    eq_of_load_kcl_on_spanning_radial hSpan fun b hb ↦ by
      rw [bfsBackwardSweep_def, hkcl_bfs b hb, hKCL b hb, hiLoad_eq b hb]
  obtain ⟨hCalcSlack, hCalcOhm⟩ := bfsForwardSweep_ohm vNom hSpan vInit iLine
  have hvCalc_eq : ∀ b : B, bfsForwardSweep net slack vNom order vInit iLine b = v b := fun b ↦
    eq_of_slack_and_ohm_on_radial hSpan.1 (hCalcSlack.trans hvSlack.symm)
      (fun e _ ↦ by rw [hCalcOhm e, hOhm e]) b (Finset.mem_univ b)
  have hRes : ∀ b : B, bfsVoltageResidual net slack vNom order vInit v b = 0 := fun b ↦ by
    rw [bfsVoltageResidual_def, hiLine_eq, hvCalc_eq b, sub_self]
  refine ⟨hiLine_eq, hRes, ?_⟩
  rw [bfsCost_eq_zero_iff, mem_bfsSolutionSet_iff, bfsBusVoltage_bfsLoadState hvSlack]
  exact hRes

end BFSDistFlowEquivalence

end RadialSweepEquivalence

/-! ### Open Nonvanishing-Voltage Domain, Differentiability, and Manopt Gradient
(`\label{FP:grad_complex}`) -/

section OpenDomainAndGradient

variable {B L : Type*}

/-- Open domain $\{x \in \mathrm{BFSState}(B, \mathrm{slack}) \mid \forall b, V_b(x) \neq 0\}$ of
load-bus states at which every reconstructed complex bus voltage is nonzero. -/
def bfsNonvanishingDomain (slack : B) (vNom : ℂ) : Set (BFSState B slack) :=
  {x | ∀ b : B, bfsBusVoltage vNom x b ≠ 0}

lemma bfsNonvanishingDomain_def (slack : B) (vNom : ℂ) :
    bfsNonvanishingDomain slack vNom = {x | ∀ b : B, bfsBusVoltage vNom x b ≠ 0} := rfl

@[simp, grind =]
lemma mem_bfsNonvanishingDomain_iff {slack : B} {vNom : ℂ} {x : BFSState B slack} :
    x ∈ bfsNonvanishingDomain slack vNom ↔ ∀ b : B, bfsBusVoltage vNom x b ≠ 0 := Iff.rfl

/-- Real Fréchet differentiability of `x ↦ bfsBusVoltage vNom x b` on `BFSState B slack`. -/
theorem differentiable_bfsBusVoltage [Finite B] {slack : B} (vNom : ℂ) (b : B) :
    Differentiable ℝ (fun x : BFSState B slack ↦ bfsBusVoltage vNom x b) := by
  classical
  cases nonempty_fintype B
  by_cases hb : b = slack
  · subst b
    have hfun : (fun x : BFSState B slack ↦ bfsBusVoltage vNom x slack) = fun _ ↦ vNom := by
      funext x; exact bfsBusVoltage_slack vNom x
    rw [hfun]
    exact differentiable_const vNom
  · let c0 : BFSLoadCoord B slack := (⟨b, hb⟩, 0)
    let c1 : BFSLoadCoord B slack := (⟨b, hb⟩, 1)
    have hfun : (fun x : BFSState B slack ↦ bfsBusVoltage vNom x b) =
        fun x : BFSState B slack ↦
          Complex.ofRealCLM (EuclideanSpace.proj (𝕜 := ℝ) c0 x) +
            Complex.ofRealCLM (EuclideanSpace.proj (𝕜 := ℝ) c1 x) * Complex.I := by
      funext x
      exact bfsBusVoltage_ne_slack vNom x hb
    rw [hfun]
    have h0 : Differentiable ℝ
        (fun x : BFSState B slack ↦ Complex.ofRealCLM (EuclideanSpace.proj (𝕜 := ℝ) c0 x)) :=
      Complex.ofRealCLM.differentiable.comp (EuclideanSpace.proj (𝕜 := ℝ) c0).differentiable
    have h1 : Differentiable ℝ
        (fun x : BFSState B slack ↦ Complex.ofRealCLM (EuclideanSpace.proj (𝕜 := ℝ) c1 x)) :=
      Complex.ofRealCLM.differentiable.comp (EuclideanSpace.proj (𝕜 := ℝ) c1).differentiable
    exact h0.add (h1.mul_const Complex.I)

/-- Continuity of `x ↦ bfsBusVoltage vNom x b` for every bus `b : B` on a finite bus set. -/
theorem continuous_bfsBusVoltage [Finite B] {slack : B} (vNom : ℂ) (b : B) :
    Continuous (fun x : BFSState B slack ↦ bfsBusVoltage vNom x b) := by
  classical
  cases nonempty_fintype B
  exact (differentiable_bfsBusVoltage vNom b).continuous

/-- **Openness of the Nonvanishing-Voltage Domain**: on any finite-bus network,
`bfsNonvanishingDomain slack vNom` is open in `BFSState B slack`. -/
theorem isOpen_bfsNonvanishingDomain [Finite B] (slack : B) (vNom : ℂ) :
    IsOpen (bfsNonvanishingDomain slack vNom) := by
  have hEq : bfsNonvanishingDomain slack vNom =
      ⋂ b : B, {x : BFSState B slack | bfsBusVoltage vNom x b ≠ 0} := by
    ext x; simp [bfsNonvanishingDomain_def]
  rw [hEq]
  exact isOpen_iInter_of_finite fun b ↦ isOpen_ne.preimage (continuous_bfsBusVoltage vNom b)

/-- Whenever `vNom.re ≠ 0`, `bfsNominalInit slack vNom` lies inside
`bfsNonvanishingDomain slack vNom` (Section V-A-1, line 957). -/
theorem bfsNominalInit_mem_bfsNonvanishingDomain {slack : B} {vNom : ℂ} (hre : vNom.re ≠ 0) :
    bfsNominalInit slack vNom ∈ bfsNonvanishingDomain slack vNom := by
  intro b; by_cases hb : b = slack
  · subst hb; rw [bfsBusVoltage_slack]; intro hv; exact hre (by simp [hv])
  · rw [bfsBusVoltage_bfsNominalInit_ne_slack vNom hb]; exact Complex.ofReal_ne_zero.mpr hre

private lemma differentiableAt_complex_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} {x : E} (hg : DifferentiableAt ℝ g x) (hx : g x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ (g y)⁻¹) x := by
  have hinv_c : DifferentiableAt ℂ (fun z : ℂ ↦ z⁻¹) (g x) := differentiableAt_inv hx
  exact (hinv_c.restrictScalars ℝ).comp x hg

/-- Real Fréchet differentiability of `y ↦ bfsNodalCurrent net (bfsBusVoltage vNom y) b` at
any state `x` with `bfsBusVoltage vNom x b ≠ 0`. -/
theorem differentiableAt_bfsNodalCurrent [Finite B] (net : DistributionNetwork B L) {slack : B}
    (vNom : ℂ) {x : BFSState B slack} {b : B} (hxb : bfsBusVoltage vNom x b ≠ 0) :
    DifferentiableAt ℝ (fun y : BFSState B slack ↦ bfsNodalCurrent net (bfsBusVoltage vNom y) b)
      x := by
  classical
  cases nonempty_fintype B
  have hv : DifferentiableAt ℝ (fun y : BFSState B slack ↦ bfsBusVoltage vNom y b) x :=
    (differentiable_bfsBusVoltage vNom b).differentiableAt
  have hinv : DifferentiableAt ℝ (fun y : BFSState B slack ↦ (bfsBusVoltage vNom y b)⁻¹) x :=
    differentiableAt_complex_inv (E := BFSState B slack) hv hxb
  have hdiv : DifferentiableAt ℝ
      (fun y : BFSState B slack ↦ bfsComplexDemand net b / bfsBusVoltage vNom y b) x := by
    have hfun : (fun y : BFSState B slack ↦ bfsComplexDemand net b / bfsBusVoltage vNom y b) =
        fun y ↦ bfsComplexDemand net b * (bfsBusVoltage vNom y b)⁻¹ := by
      funext y; rw [div_eq_mul_inv]
    rw [hfun]; exact (differentiableAt_const (bfsComplexDemand net b)).mul hinv
  exact hdiv.star

private lemma differentiableAt_foldl_bfsBackwardStepSwitched {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (net : DistributionNetwork B L) (y : L → ℝ) (x : E) :
    ∀ (rev : List L) (st : E → (B → ℂ) × (L → ℂ)),
      (∀ b : B, DifferentiableAt ℝ (fun z ↦ (st z).1 b) x) →
      (∀ e : L, DifferentiableAt ℝ (fun z ↦ (st z).2 e) x) →
      (∀ b : B, DifferentiableAt ℝ
        (fun z ↦ (rev.foldl (bfsBackwardStepSwitched net y) (st z)).1 b) x) ∧
      (∀ e : L, DifferentiableAt ℝ
        (fun z ↦ (rev.foldl (bfsBackwardStepSwitched net y) (st z)).2 e) x) := by
  classical intro rev; induction rev with
  | nil => intro st h1 h2; exact ⟨h1, h2⟩
  | cons e₀ tail ih =>
    intro st h1 h2
    refine ih (fun z ↦ bfsBackwardStepSwitched net y (st z) e₀) (fun b ↦ ?_) (fun e ↦ ?_)
    · by_cases hb : b = net.sender e₀
      · subst hb
        have hfun : (fun z ↦ (bfsBackwardStepSwitched net y (st z) e₀).1 (net.sender e₀)) =
            fun z ↦ (st z).1 (net.sender e₀) + (st z).1 (net.receiver e₀) * (y e₀ : ℂ) := by
          funext z; exact bfsBackwardStepSwitched_fst_sender net y (st z) e₀
        rw [hfun]; exact (h1 (net.sender e₀)).add ((h1 (net.receiver e₀)).mul_const (y e₀ : ℂ))
      · have hfun : (fun z ↦ (bfsBackwardStepSwitched net y (st z) e₀).1 b) =
            fun z ↦ (st z).1 b := by
          funext z; exact bfsBackwardStepSwitched_fst_of_ne net y (st z) e₀ hb
        rw [hfun]; exact h1 b
    · by_cases he : e = e₀
      · subst he
        have hfun : (fun z ↦ (bfsBackwardStepSwitched net y (st z) e).2 e) =
            fun z ↦ (st z).1 (net.receiver e) * (y e : ℂ) := by
          funext z; exact bfsBackwardStepSwitched_snd_self net y (st z) e
        rw [hfun]; exact (h1 (net.receiver e)).mul_const (y e : ℂ)
      · have hfun : (fun z ↦ (bfsBackwardStepSwitched net y (st z) e₀).2 e) =
            fun z ↦ (st z).2 e := by
          funext z; exact bfsBackwardStepSwitched_snd_of_ne net y (st z) he
        rw [hfun]; exact h2 e

private lemma differentiableAt_foldl_bfsForwardStep {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (net : DistributionNetwork B L) (x : E) (iLine : E → L → ℂ)
    (hi : ∀ e : L, DifferentiableAt ℝ (fun z ↦ iLine z e) x) :
    ∀ (ord : List L) (vCalc : E → B → ℂ),
      (∀ b : B, DifferentiableAt ℝ (fun z ↦ vCalc z b) x) →
      ∀ b : B, DifferentiableAt ℝ
        (fun z ↦ ord.foldl (bfsForwardStep net (iLine z)) (vCalc z) b) x := by
  classical intro ord; induction ord with
  | nil => intro vCalc hv b; exact hv b
  | cons e₀ tail ih =>
    intro vCalc hv
    refine ih (fun z ↦ bfsForwardStep net (iLine z) (vCalc z) e₀) fun b ↦ ?_
    by_cases hb : b = net.receiver e₀
    · subst hb
      have hfun : (fun z ↦ bfsForwardStep net (iLine z) (vCalc z) e₀ (net.receiver e₀)) =
          fun z ↦ vCalc z (net.sender e₀) - bfsBranchImpedance net e₀ * iLine z e₀ := by
        funext z; exact bfsForwardStep_receiver net (iLine z) (vCalc z) e₀
      rw [hfun]; exact (hv (net.sender e₀)).sub ((hi e₀).const_mul (bfsBranchImpedance net e₀))
    · have hfun : (fun z ↦ bfsForwardStep net (iLine z) (vCalc z) e₀ b) =
          fun z ↦ vCalc z b := by
        funext z; exact bfsForwardStep_of_ne net (iLine z) (vCalc z) e₀ hb
      rw [hfun]; exact hv b

/-- **Real Fréchet Differentiability of Switched BFS Voltage Residuals**: at every state
`x ∈ bfsNonvanishingDomain slack vNom`, every bus residual component
`z ↦ bfsVoltageResidualSwitched net slack vNom y order vInit (bfsBusVoltage vNom z) b` is real
Fréchet differentiable at `x`. -/
theorem differentiableAt_bfsVoltageResidualSwitched [Finite B]
    (net : DistributionNetwork B L) {slack : B}
    (vNom : ℂ) (y : L → ℝ) (order : List L) (vInit : B → ℂ)
    {x : BFSState B slack} (hx : x ∈ bfsNonvanishingDomain slack vNom) (b : B) :
    DifferentiableAt ℝ
      (fun z ↦ bfsVoltageResidualSwitched net slack vNom y order vInit (bfsBusVoltage vNom z) b)
      x := by
  classical
  cases nonempty_fintype B
  have hi_init : ∀ c : B, DifferentiableAt ℝ
      (fun z : BFSState B slack ↦ bfsNodalCurrent net (bfsBusVoltage vNom z) c) x :=
    fun c ↦ differentiableAt_bfsNodalCurrent net vNom (hx c)
  have hback := (differentiableAt_foldl_bfsBackwardStepSwitched (E := BFSState B slack)
    net y x order.reverse (fun z ↦ (bfsNodalCurrent net (bfsBusVoltage vNom z), 0))
    hi_init (fun _ ↦ differentiableAt_const 0)).2
  have hvCalc₀ : ∀ c : B, DifferentiableAt ℝ
      (fun _ : BFSState B slack ↦ Function.update vInit slack vNom c) x :=
    fun c ↦ differentiableAt_const _
  have hforw := differentiableAt_foldl_bfsForwardStep (E := BFSState B slack) net x
    (fun z ↦ (bfsBackwardSweepSwitched net y order (bfsBusVoltage vNom z)).2) hback order
    (fun _ ↦ Function.update vInit slack vNom) hvCalc₀ b
  have hforw' : DifferentiableAt ℝ
      (fun z ↦ bfsForwardSweep net slack vNom order vInit
        (bfsBackwardSweepSwitched net y order (bfsBusVoltage vNom z)).2 b) x := by
    convert hforw using 1; funext z; rw [bfsForwardSweep_def]
  exact hforw'.sub (differentiable_bfsBusVoltage vNom b).differentiableAt

/-- **Real Fréchet Differentiability of Standard BFS Voltage Residuals** on
`bfsNonvanishingDomain slack vNom`. -/
theorem differentiableAt_bfsVoltageResidual [Finite B]
    (net : DistributionNetwork B L) {slack : B}
    (vNom : ℂ) (order : List L) (vInit : B → ℂ)
    {x : BFSState B slack} (hx : x ∈ bfsNonvanishingDomain slack vNom) (b : B) :
    DifferentiableAt ℝ
      (fun z ↦ bfsVoltageResidual net slack vNom order vInit (bfsBusVoltage vNom z) b) x :=
  differentiableAt_bfsVoltageResidualSwitched net vNom (fun _ ↦ 1) order vInit hx b

/-- **Real Fréchet Differentiability of `bfsCost`** on `bfsNonvanishingDomain slack vNom`. -/
theorem differentiableAt_bfsCost [Fintype B] (net : DistributionNetwork B L) {slack : B}
    (vNom : ℂ) (order : List L) (vInit : B → ℂ)
    {x : BFSState B slack} (hx : x ∈ bfsNonvanishingDomain slack vNom) :
    DifferentiableAt ℝ (bfsCost net slack vNom order vInit) x := by
  classical
  exact (hasFDerivAt_complexResidualCost (E := BFSState B slack) fun b ↦
    (differentiableAt_bfsVoltageResidual net vNom order vInit hx b).hasFDerivAt).differentiableAt

/-- **Manopt Euclidean/Riemannian Gradient Formula for `bfsCost` (`\label{FP:grad_complex}`)**:
at every state `x ∈ bfsNonvanishingDomain slack vNom`, the gradient coordinate of `bfsCost` along
`k : BFSLoadCoord B slack` equals `2 * ∑ b : B, Re(conj(h_b(x)) * dh_b(x)(e_k))` via
`PenaltyMethod.gradient_complexResidualCost_apply`. -/
theorem gradient_bfsCost_apply [Fintype B] [DecidableEq B]
    (net : DistributionNetwork B L) {slack : B}
    (vNom : ℂ) (order : List L) (vInit : B → ℂ)
    {x : BFSState B slack} (hx : x ∈ bfsNonvanishingDomain slack vNom)
    (k : BFSLoadCoord B slack) :
    let h : B → BFSState B slack → ℂ :=
      fun b z ↦ bfsVoltageResidual net slack vNom order vInit (bfsBusVoltage vNom z) b
    gradient (bfsCost net slack vNom order vInit) x k =
      2 * ∑ b : B, (star (h b x) * fderiv ℝ (h b) x (EuclideanSpace.single k 1)).re := by
  classical intro h
  exact gradient_complexResidualCost_apply
    (fun b ↦ (differentiableAt_bfsVoltageResidual net vNom order vInit hx b).hasFDerivAt) k

end OpenDomainAndGradient

end Papers.«arxiv_2507_06883».PowerFlow
