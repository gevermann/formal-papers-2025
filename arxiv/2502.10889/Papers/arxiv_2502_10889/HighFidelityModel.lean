module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Vernekar, "Nonlinear Feedback
   Linearization and LQG/LTR Control: A Comparative Study for a Single-Machine Infinite-Bus
   System", arXiv:2502.10889 (v1), https://arxiv.org/abs/2502.10889v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# High-Fidelity Ninth-Order Model of the SMIB System

Formalization of the physics-based ninth-order single-machine infinite-bus (SMIB) synchronous
generator, turbine, and governor model in Lean with standard axioms.

## Main declarations
- `SMIBPhysicalParams`: 26 per-unit generator, transmission-line, and turbine-governor parameters
  together with derived inverse-inductance, state-space, and terminal-voltage coefficients.
- `dAxisInductanceMatrix`, `qAxisInductanceMatrix`, `dAxisInductanceInv`, `qAxisInductanceInv`:
  direct- and quadrature-axis Park inductance matrices, their determinants, and exact algebraic
  inverses.
- `highFidelityDrift`, `highFidelityInput`, `highFidelityVd`, `highFidelityVq`, `highFidelityVt`:
  ninth-order nonlinear state-space drift, input matrix, and terminal voltage readout.
- `IsHighFidelityDAESolution`, `IsHighFidelityStateSpaceSolution`: coupled implicit Park $dq$
  differential-algebraic solution predicate and explicit ninth-order state-space solution predicate.
- `highFidelity_dae_iff_stateSpace`: equivalence between the implicit Park $dq$ DAE and the
  explicit ninth-order state-space equations under non-degeneracy of the inductance determinants and
  mechanical, turbine, and governor time constants.
- `highFidelity_terminalVoltage_eq`, `highFidelity_terminalVoltage_deriv_eq`: equivalence between
  the infinite-bus constraint and the explicit terminal voltage readout along state-space solutions.
- `benchmarkParams`, `benchmarkParams_nondegenerate`: benchmark synchronous generator parameters and
  non-degeneracy verification.

## Source correspondence
- `arXiv:2502.10889v1`, Section II ("High-Fidelity Model of the SMIB System"):
  - Infinite-bus constraint: `\eqref{inf_bus}`
  - Coupled Park $dq$ electrical dynamics: `\eqref{electrical_dynamics}`
  - Swing equation: `\eqref{mechanical_pu}`
  - Turbine dynamics: `\eqref{turbine}`
  - Speed governor dynamics: `\eqref{governor}`
  - Ninth-order component and state-space equations: `\eqref{ninthorder}`, `\eqref{ninthorder1}`
  - Terminal voltage readout: `\eqref{truthvt1}`

## Formalization Notes
- `None.` (In `\eqref{ninthorder1}`, the displayed input matrix $G(x)$ omits the two zero rows
  corresponding to $\dot{\delta}$ and $\dot{T}_m$, whereas the accompanying text specifies
  $G(x) : D \to \mathbb{R}^{9 \times 2}$ and `\eqref{ninthorder}` specifies all nine state
  equations; `highFidelityInput` formalizes the full $9 \times 2$ input matrix.)
-/

@[expose] public section

namespace Papers.arxiv_2502_10889

open scoped Matrix

/-- Per-unit physical parameters of the ninth-order single-machine infinite-bus (SMIB) system. -/
@[ext]
structure SMIBPhysicalParams : Type where
  /-- Direct-axis stator self-inductance $L_d$. -/
  Ld : ℝ
  /-- Field winding self-inductance $L_F$. -/
  LF : ℝ
  /-- Direct-axis damper winding self-inductance $L_D$. -/
  LD : ℝ
  /-- Quadrature-axis stator self-inductance $L_q$. -/
  Lq : ℝ
  /-- Quadrature-axis damper winding self-inductance $L_Q$. -/
  LQ : ℝ
  /-- Park flux linkage constant $k$ (equal to $\sqrt{3/2}$ in standard per-unit scaling). -/
  k : ℝ
  /-- Mutual inductance $M_F$ between direct-axis stator and field windings. -/
  MF : ℝ
  /-- Mutual inductance $M_D$ between direct-axis stator and damper windings. -/
  MD : ℝ
  /-- Mutual inductance $M_Q$ between quadrature-axis stator and damper windings. -/
  MQ : ℝ
  /-- Mutual inductance $M_R$ between field and direct-axis damper windings. -/
  MR : ℝ
  /-- Stator armature winding resistance $r$. -/
  r : ℝ
  /-- Field winding resistance $r_F$. -/
  rF : ℝ
  /-- Direct-axis damper winding resistance $r_D$. -/
  rD : ℝ
  /-- Quadrature-axis damper winding resistance $r_Q$. -/
  rQ : ℝ
  /-- Transmission line resistance $R_e$. -/
  Re : ℝ
  /-- Transmission line inductance $L_e$. -/
  Le : ℝ
  /-- Infinite-bus voltage magnitude $V_\infty$. -/
  VInf : ℝ
  /-- Infinite-bus load angle $\alpha$. -/
  alpha : ℝ
  /-- Rotor inertia constant $H$. -/
  H : ℝ
  /-- Base/reference angular velocity $\omega_R$. -/
  omegaR : ℝ
  /-- Mechanical damping constant $D$. -/
  D : ℝ
  /-- Turbine gain $K_T$. -/
  KT : ℝ
  /-- Turbine time constant $\tau_T$. -/
  tauT : ℝ
  /-- Speed governor gain $K_G$. -/
  KG : ℝ
  /-- Speed governor time constant $\tau_G$. -/
  tauG : ℝ
  /-- Governor speed regulation constant $R_T$. -/
  RT : ℝ

namespace SMIBPhysicalParams

/-- Denominator $\mu$ of the direct-axis inductance matrix inverse. -/
def mu (p : SMIBPhysicalParams) : ℝ :=
  (p.Ld + p.Le) * p.MR ^ 2 - p.LD * p.LF * (p.Ld + p.Le) +
    p.k ^ 2 * (p.LD * p.MF ^ 2 + p.LF * p.MD ^ 2 - 2 * p.MD * p.MF * p.MR)

/-- Unfolding lemma for `SMIBPhysicalParams.mu`. -/
theorem mu_def (p : SMIBPhysicalParams) :
    p.mu = (p.Ld + p.Le) * p.MR ^ 2 - p.LD * p.LF * (p.Ld + p.Le) +
      p.k ^ 2 * (p.LD * p.MF ^ 2 + p.LF * p.MD ^ 2 - 2 * p.MD * p.MF * p.MR) :=
  rfl

/-- Denominator $\nu$ of the quadrature-axis inductance matrix inverse. -/
def nu (p : SMIBPhysicalParams) : ℝ :=
  -(p.k ^ 2 * p.MQ ^ 2) + p.LQ * (p.Le + p.Lq)

/-- Unfolding lemma for `SMIBPhysicalParams.nu`. -/
theorem nu_def (p : SMIBPhysicalParams) :
    p.nu = -(p.k ^ 2 * p.MQ ^ 2) + p.LQ * (p.Le + p.Lq) :=
  rfl

/-- Mechanical inertia time constant $\tau_j = 2 H \omega_R$. -/
def tauJ (p : SMIBPhysicalParams) : ℝ := 2 * p.H * p.omegaR

/-- Unfolding lemma for `SMIBPhysicalParams.tauJ`. -/
theorem tauJ_def (p : SMIBPhysicalParams) : p.tauJ = 2 * p.H * p.omegaR := rfl

noncomputable section

/-- Effective inverse direct-axis self-inductance $L_{d1}$. -/
def Ld1 (p : SMIBPhysicalParams) : ℝ := (p.MR ^ 2 - p.LD * p.LF) / p.mu

/-- Unfolding lemma for `SMIBPhysicalParams.Ld1`. -/
theorem Ld1_def (p : SMIBPhysicalParams) :
    p.Ld1 = (p.MR ^ 2 - p.LD * p.LF) / p.mu :=
  rfl

/-- Effective inverse field self-inductance $L_{F1}$. -/
def LF1 (p : SMIBPhysicalParams) : ℝ :=
  (p.MD ^ 2 * p.k ^ 2 - p.LD * (p.Ld + p.Le)) / p.mu

/-- Unfolding lemma for `SMIBPhysicalParams.LF1`. -/
theorem LF1_def (p : SMIBPhysicalParams) :
    p.LF1 = (p.MD ^ 2 * p.k ^ 2 - p.LD * (p.Ld + p.Le)) / p.mu :=
  rfl

/-- Effective inverse direct-axis damper self-inductance $L_{D1}$. -/
def LD1 (p : SMIBPhysicalParams) : ℝ :=
  (p.MF ^ 2 * p.k ^ 2 - p.LF * (p.Ld + p.Le)) / p.mu

/-- Unfolding lemma for `SMIBPhysicalParams.LD1`. -/
theorem LD1_def (p : SMIBPhysicalParams) :
    p.LD1 = (p.MF ^ 2 * p.k ^ 2 - p.LF * (p.Ld + p.Le)) / p.mu :=
  rfl

/-- Effective inverse stator-field mutual inductance $M_{F1}$. -/
def MF1 (p : SMIBPhysicalParams) : ℝ := (p.MD * p.MR - p.LD * p.MF) / p.mu

/-- Unfolding lemma for `SMIBPhysicalParams.MF1`. -/
theorem MF1_def (p : SMIBPhysicalParams) :
    p.MF1 = (p.MD * p.MR - p.LD * p.MF) / p.mu :=
  rfl

/-- Effective inverse stator-damper mutual inductance $M_{D1}$. -/
def MD1 (p : SMIBPhysicalParams) : ℝ := (p.MF * p.MR - p.LF * p.MD) / p.mu

/-- Unfolding lemma for `SMIBPhysicalParams.MD1`. -/
theorem MD1_def (p : SMIBPhysicalParams) :
    p.MD1 = (p.MF * p.MR - p.LF * p.MD) / p.mu :=
  rfl

/-- Effective inverse field-damper mutual inductance $M_{R1}$. -/
def MR1 (p : SMIBPhysicalParams) : ℝ :=
  ((p.Ld + p.Le) * p.MR - p.MD * p.MF * p.k ^ 2) / p.mu

/-- Unfolding lemma for `SMIBPhysicalParams.MR1`. -/
theorem MR1_def (p : SMIBPhysicalParams) :
    p.MR1 = ((p.Ld + p.Le) * p.MR - p.MD * p.MF * p.k ^ 2) / p.mu :=
  rfl

/-- Effective inverse quadrature-axis self-inductance $L_{q1}$. -/
def Lq1 (p : SMIBPhysicalParams) : ℝ := p.LQ / p.nu

/-- Unfolding lemma for `SMIBPhysicalParams.Lq1`. -/
theorem Lq1_def (p : SMIBPhysicalParams) : p.Lq1 = p.LQ / p.nu := rfl

/-- Effective inverse quadrature-axis damper self-inductance $L_{Q1}$. -/
def LQ1 (p : SMIBPhysicalParams) : ℝ := (p.Le + p.Lq) / p.nu

/-- Unfolding lemma for `SMIBPhysicalParams.LQ1`. -/
theorem LQ1_def (p : SMIBPhysicalParams) : p.LQ1 = (p.Le + p.Lq) / p.nu := rfl

/-- Effective inverse quadrature-axis mutual inductance $M_{Q1}$. -/
def MQ1 (p : SMIBPhysicalParams) : ℝ := p.MQ / p.nu

/-- Unfolding lemma for `SMIBPhysicalParams.MQ1`. -/
theorem MQ1_def (p : SMIBPhysicalParams) : p.MQ1 = p.MQ / p.nu := rfl

/-- State-space coefficient $F_{11}$. -/
def F11 (p : SMIBPhysicalParams) : ℝ := -p.Ld1 * (p.r + p.Re)

/-- Unfolding lemma for `SMIBPhysicalParams.F11`. -/
theorem F11_def (p : SMIBPhysicalParams) : p.F11 = -p.Ld1 * (p.r + p.Re) := rfl

/-- State-space coefficient $F_{12}$. -/
def F12 (p : SMIBPhysicalParams) : ℝ := p.k * p.MF1 * p.rF

/-- Unfolding lemma for `SMIBPhysicalParams.F12`. -/
theorem F12_def (p : SMIBPhysicalParams) : p.F12 = p.k * p.MF1 * p.rF := rfl

/-- State-space coefficient $F_{13}$. -/
def F13 (p : SMIBPhysicalParams) : ℝ := p.k * p.MD1 * p.rD

/-- Unfolding lemma for `SMIBPhysicalParams.F13`. -/
theorem F13_def (p : SMIBPhysicalParams) : p.F13 = p.k * p.MD1 * p.rD := rfl

/-- State-space coefficient $F_{14}$. -/
def F14 (p : SMIBPhysicalParams) : ℝ := -(p.Lq + p.Le) * p.Ld1

/-- Unfolding lemma for `SMIBPhysicalParams.F14`. -/
theorem F14_def (p : SMIBPhysicalParams) : p.F14 = -(p.Lq + p.Le) * p.Ld1 := rfl

/-- State-space coefficient $F_{15}$. -/
def F15 (p : SMIBPhysicalParams) : ℝ := -p.k * p.MQ * p.Ld1

/-- Unfolding lemma for `SMIBPhysicalParams.F15`. -/
theorem F15_def (p : SMIBPhysicalParams) : p.F15 = -p.k * p.MQ * p.Ld1 := rfl

/-- State-space coefficient $F_{16}$. -/
def F16 (p : SMIBPhysicalParams) : ℝ := p.VInf * p.Ld1

/-- Unfolding lemma for `SMIBPhysicalParams.F16`. -/
theorem F16_def (p : SMIBPhysicalParams) : p.F16 = p.VInf * p.Ld1 := rfl

/-- Input coefficient $G_{11}$. -/
def G11 (p : SMIBPhysicalParams) : ℝ := -p.k * p.MF1

/-- Unfolding lemma for `SMIBPhysicalParams.G11`. -/
theorem G11_def (p : SMIBPhysicalParams) : p.G11 = -p.k * p.MF1 := rfl

/-- State-space coefficient $F_{21}$. -/
def F21 (p : SMIBPhysicalParams) : ℝ := p.k * p.MF1 * (p.r + p.Re)

/-- Unfolding lemma for `SMIBPhysicalParams.F21`. -/
theorem F21_def (p : SMIBPhysicalParams) : p.F21 = p.k * p.MF1 * (p.r + p.Re) := rfl

/-- State-space coefficient $F_{22}$. -/
def F22 (p : SMIBPhysicalParams) : ℝ := -p.LF1 * p.rF

/-- Unfolding lemma for `SMIBPhysicalParams.F22`. -/
theorem F22_def (p : SMIBPhysicalParams) : p.F22 = -p.LF1 * p.rF := rfl

/-- State-space coefficient $F_{23}$. -/
def F23 (p : SMIBPhysicalParams) : ℝ := -p.MR1 * p.rD

/-- Unfolding lemma for `SMIBPhysicalParams.F23`. -/
theorem F23_def (p : SMIBPhysicalParams) : p.F23 = -p.MR1 * p.rD := rfl

/-- State-space coefficient $F_{24}$. -/
def F24 (p : SMIBPhysicalParams) : ℝ := p.k * p.MF1 * (p.Lq + p.Le)

/-- Unfolding lemma for `SMIBPhysicalParams.F24`. -/
theorem F24_def (p : SMIBPhysicalParams) : p.F24 = p.k * p.MF1 * (p.Lq + p.Le) := rfl

/-- State-space coefficient $F_{25}$. -/
def F25 (p : SMIBPhysicalParams) : ℝ := p.k ^ 2 * p.MF1 * p.MQ

/-- Unfolding lemma for `SMIBPhysicalParams.F25`. -/
theorem F25_def (p : SMIBPhysicalParams) : p.F25 = p.k ^ 2 * p.MF1 * p.MQ := rfl

/-- State-space coefficient $F_{26}$. -/
def F26 (p : SMIBPhysicalParams) : ℝ := -p.VInf * p.k * p.MF1

/-- Unfolding lemma for `SMIBPhysicalParams.F26`. -/
theorem F26_def (p : SMIBPhysicalParams) : p.F26 = -p.VInf * p.k * p.MF1 := rfl

/-- Input coefficient $G_{21}$. -/
def G21 (p : SMIBPhysicalParams) : ℝ := p.LF1

/-- Unfolding lemma for `SMIBPhysicalParams.G21`. -/
theorem G21_def (p : SMIBPhysicalParams) : p.G21 = p.LF1 := rfl

/-- State-space coefficient $F_{31}$. -/
def F31 (p : SMIBPhysicalParams) : ℝ := p.k * p.MD1 * (p.r + p.Re)

/-- Unfolding lemma for `SMIBPhysicalParams.F31`. -/
theorem F31_def (p : SMIBPhysicalParams) : p.F31 = p.k * p.MD1 * (p.r + p.Re) := rfl

/-- State-space coefficient $F_{32}$. -/
def F32 (p : SMIBPhysicalParams) : ℝ := -p.MR1 * p.rF

/-- Unfolding lemma for `SMIBPhysicalParams.F32`. -/
theorem F32_def (p : SMIBPhysicalParams) : p.F32 = -p.MR1 * p.rF := rfl

/-- State-space coefficient $F_{33}$. -/
def F33 (p : SMIBPhysicalParams) : ℝ := -p.LD1 * p.rD

/-- Unfolding lemma for `SMIBPhysicalParams.F33`. -/
theorem F33_def (p : SMIBPhysicalParams) : p.F33 = -p.LD1 * p.rD := rfl

/-- State-space coefficient $F_{34}$. -/
def F34 (p : SMIBPhysicalParams) : ℝ := p.k * p.MD1 * (p.Lq + p.Le)

/-- Unfolding lemma for `SMIBPhysicalParams.F34`. -/
theorem F34_def (p : SMIBPhysicalParams) : p.F34 = p.k * p.MD1 * (p.Lq + p.Le) := rfl

/-- State-space coefficient $F_{35}$. -/
def F35 (p : SMIBPhysicalParams) : ℝ := p.k ^ 2 * p.MD1 * p.MQ

/-- Unfolding lemma for `SMIBPhysicalParams.F35`. -/
theorem F35_def (p : SMIBPhysicalParams) : p.F35 = p.k ^ 2 * p.MD1 * p.MQ := rfl

/-- State-space coefficient $F_{36}$. -/
def F36 (p : SMIBPhysicalParams) : ℝ := -p.VInf * p.k * p.MD1

/-- Unfolding lemma for `SMIBPhysicalParams.F36`. -/
theorem F36_def (p : SMIBPhysicalParams) : p.F36 = -p.VInf * p.k * p.MD1 := rfl

/-- Input coefficient $G_{31}$. -/
def G31 (p : SMIBPhysicalParams) : ℝ := p.MR1

/-- Unfolding lemma for `SMIBPhysicalParams.G31`. -/
theorem G31_def (p : SMIBPhysicalParams) : p.G31 = p.MR1 := rfl

/-- State-space coefficient $F_{41}$. -/
def F41 (p : SMIBPhysicalParams) : ℝ := p.Lq1 * (p.Ld + p.Le)

/-- Unfolding lemma for `SMIBPhysicalParams.F41`. -/
theorem F41_def (p : SMIBPhysicalParams) : p.F41 = p.Lq1 * (p.Ld + p.Le) := rfl

/-- State-space coefficient $F_{42}$. -/
def F42 (p : SMIBPhysicalParams) : ℝ := p.k * p.MF * p.Lq1

/-- Unfolding lemma for `SMIBPhysicalParams.F42`. -/
theorem F42_def (p : SMIBPhysicalParams) : p.F42 = p.k * p.MF * p.Lq1 := rfl

/-- State-space coefficient $F_{43}$. -/
def F43 (p : SMIBPhysicalParams) : ℝ := p.k * p.MD * p.Lq1

/-- Unfolding lemma for `SMIBPhysicalParams.F43`. -/
theorem F43_def (p : SMIBPhysicalParams) : p.F43 = p.k * p.MD * p.Lq1 := rfl

/-- State-space coefficient $F_{44}$. -/
def F44 (p : SMIBPhysicalParams) : ℝ := -p.Lq1 * (p.r + p.Re)

/-- Unfolding lemma for `SMIBPhysicalParams.F44`. -/
theorem F44_def (p : SMIBPhysicalParams) : p.F44 = -p.Lq1 * (p.r + p.Re) := rfl

/-- State-space coefficient $F_{45}$. -/
def F45 (p : SMIBPhysicalParams) : ℝ := p.k * p.MQ1 * p.rQ

/-- Unfolding lemma for `SMIBPhysicalParams.F45`. -/
theorem F45_def (p : SMIBPhysicalParams) : p.F45 = p.k * p.MQ1 * p.rQ := rfl

/-- State-space coefficient $F_{46}$. -/
def F46 (p : SMIBPhysicalParams) : ℝ := -p.VInf * p.Lq1

/-- Unfolding lemma for `SMIBPhysicalParams.F46`. -/
theorem F46_def (p : SMIBPhysicalParams) : p.F46 = -p.VInf * p.Lq1 := rfl

/-- State-space coefficient $F_{51}$. -/
def F51 (p : SMIBPhysicalParams) : ℝ := -p.k * p.MQ1 * (p.Ld + p.Le)

/-- Unfolding lemma for `SMIBPhysicalParams.F51`. -/
theorem F51_def (p : SMIBPhysicalParams) : p.F51 = -p.k * p.MQ1 * (p.Ld + p.Le) := rfl

/-- State-space coefficient $F_{52}$. -/
def F52 (p : SMIBPhysicalParams) : ℝ := -p.k ^ 2 * p.MQ1 * p.MF

/-- Unfolding lemma for `SMIBPhysicalParams.F52`. -/
theorem F52_def (p : SMIBPhysicalParams) : p.F52 = -p.k ^ 2 * p.MQ1 * p.MF := rfl

/-- State-space coefficient $F_{53}$. -/
def F53 (p : SMIBPhysicalParams) : ℝ := -p.k ^ 2 * p.MQ1 * p.MD

/-- Unfolding lemma for `SMIBPhysicalParams.F53`. -/
theorem F53_def (p : SMIBPhysicalParams) : p.F53 = -p.k ^ 2 * p.MQ1 * p.MD := rfl

/-- State-space coefficient $F_{54}$. -/
def F54 (p : SMIBPhysicalParams) : ℝ := p.k * p.MQ1 * (p.r + p.Re)

/-- Unfolding lemma for `SMIBPhysicalParams.F54`. -/
theorem F54_def (p : SMIBPhysicalParams) : p.F54 = p.k * p.MQ1 * (p.r + p.Re) := rfl

/-- State-space coefficient $F_{55}$. -/
def F55 (p : SMIBPhysicalParams) : ℝ := -p.LQ1 * p.rQ

/-- Unfolding lemma for `SMIBPhysicalParams.F55`. -/
theorem F55_def (p : SMIBPhysicalParams) : p.F55 = -p.LQ1 * p.rQ := rfl

/-- State-space coefficient $F_{56}$. -/
def F56 (p : SMIBPhysicalParams) : ℝ := p.VInf * p.k * p.MQ1

/-- Unfolding lemma for `SMIBPhysicalParams.F56`. -/
theorem F56_def (p : SMIBPhysicalParams) : p.F56 = p.VInf * p.k * p.MQ1 := rfl

/-- State-space coefficient $F_{61}$. -/
def F61 (p : SMIBPhysicalParams) : ℝ := -(p.Ld - p.Lq) / p.tauJ

/-- Unfolding lemma for `SMIBPhysicalParams.F61`. -/
theorem F61_def (p : SMIBPhysicalParams) : p.F61 = -(p.Ld - p.Lq) / p.tauJ := rfl

/-- State-space coefficient $F_{62}$. -/
def F62 (p : SMIBPhysicalParams) : ℝ := -(p.k * p.MF) / p.tauJ

/-- Unfolding lemma for `SMIBPhysicalParams.F62`. -/
theorem F62_def (p : SMIBPhysicalParams) : p.F62 = -(p.k * p.MF) / p.tauJ := rfl

/-- State-space coefficient $F_{63}$. -/
def F63 (p : SMIBPhysicalParams) : ℝ := -(p.k * p.MD) / p.tauJ

/-- Unfolding lemma for `SMIBPhysicalParams.F63`. -/
theorem F63_def (p : SMIBPhysicalParams) : p.F63 = -(p.k * p.MD) / p.tauJ := rfl

/-- State-space coefficient $F_{64}$. -/
def F64 (p : SMIBPhysicalParams) : ℝ := (p.k * p.MQ) / p.tauJ

/-- Unfolding lemma for `SMIBPhysicalParams.F64`. -/
theorem F64_def (p : SMIBPhysicalParams) : p.F64 = (p.k * p.MQ) / p.tauJ := rfl

/-- State-space coefficient $F_{65}$. -/
def F65 (p : SMIBPhysicalParams) : ℝ := -p.D / p.tauJ

/-- Unfolding lemma for `SMIBPhysicalParams.F65`. -/
theorem F65_def (p : SMIBPhysicalParams) : p.F65 = -p.D / p.tauJ := rfl

/-- State-space coefficient $F_{66}$. -/
def F66 (p : SMIBPhysicalParams) : ℝ := 1 / p.tauJ

/-- Unfolding lemma for `SMIBPhysicalParams.F66`. -/
theorem F66_def (p : SMIBPhysicalParams) : p.F66 = 1 / p.tauJ := rfl

/-- State-space coefficient $F_{81}$. -/
def F81 (p : SMIBPhysicalParams) : ℝ := -1 / p.tauT

/-- Unfolding lemma for `SMIBPhysicalParams.F81`. -/
theorem F81_def (p : SMIBPhysicalParams) : p.F81 = -1 / p.tauT := rfl

/-- State-space coefficient $F_{82}$. -/
def F82 (p : SMIBPhysicalParams) : ℝ := p.KT / p.tauT

/-- Unfolding lemma for `SMIBPhysicalParams.F82`. -/
theorem F82_def (p : SMIBPhysicalParams) : p.F82 = p.KT / p.tauT := rfl

/-- State-space coefficient $F_{91}$. -/
def F91 (p : SMIBPhysicalParams) : ℝ := -p.KG / (p.tauG * p.RT)

/-- Unfolding lemma for `SMIBPhysicalParams.F91`. -/
theorem F91_def (p : SMIBPhysicalParams) : p.F91 = -p.KG / (p.tauG * p.RT) := rfl

/-- State-space coefficient $F_{92}$. -/
def F92 (p : SMIBPhysicalParams) : ℝ := -1 / p.tauG

/-- Unfolding lemma for `SMIBPhysicalParams.F92`. -/
theorem F92_def (p : SMIBPhysicalParams) : p.F92 = -1 / p.tauG := rfl

/-- Input coefficient $G_{92}$. -/
def G92 (p : SMIBPhysicalParams) : ℝ := p.KG / p.tauG

/-- Unfolding lemma for `SMIBPhysicalParams.G92`. -/
theorem G92_def (p : SMIBPhysicalParams) : p.G92 = p.KG / p.tauG := rfl

/-- Terminal $d$-axis voltage output coefficient $y_{11}$. -/
def y11 (p : SMIBPhysicalParams) : ℝ := p.Re + p.Le * p.F11

/-- Unfolding lemma for `SMIBPhysicalParams.y11`. -/
theorem y11_def (p : SMIBPhysicalParams) : p.y11 = p.Re + p.Le * p.F11 := rfl

/-- Terminal $d$-axis voltage output coefficient $y_{12}$. -/
def y12 (p : SMIBPhysicalParams) : ℝ := p.Le * p.F12

/-- Unfolding lemma for `SMIBPhysicalParams.y12`. -/
theorem y12_def (p : SMIBPhysicalParams) : p.y12 = p.Le * p.F12 := rfl

/-- Terminal $d$-axis voltage output coefficient $y_{13}$. -/
def y13 (p : SMIBPhysicalParams) : ℝ := p.Le * p.F13

/-- Unfolding lemma for `SMIBPhysicalParams.y13`. -/
theorem y13_def (p : SMIBPhysicalParams) : p.y13 = p.Le * p.F13 := rfl

/-- Terminal $d$-axis voltage output coefficient $y_{14}$. -/
def y14 (p : SMIBPhysicalParams) : ℝ := p.Le * p.F14 + p.Le

/-- Unfolding lemma for `SMIBPhysicalParams.y14`. -/
theorem y14_def (p : SMIBPhysicalParams) : p.y14 = p.Le * p.F14 + p.Le := rfl

/-- Terminal $d$-axis voltage output coefficient $y_{15}$. -/
def y15 (p : SMIBPhysicalParams) : ℝ := p.Le * p.F15

/-- Unfolding lemma for `SMIBPhysicalParams.y15`. -/
theorem y15_def (p : SMIBPhysicalParams) : p.y15 = p.Le * p.F15 := rfl

/-- Terminal $d$-axis voltage output coefficient $y_{16}$. -/
def y16 (p : SMIBPhysicalParams) : ℝ := p.Le * p.F16 - p.VInf

/-- Unfolding lemma for `SMIBPhysicalParams.y16`. -/
theorem y16_def (p : SMIBPhysicalParams) : p.y16 = p.Le * p.F16 - p.VInf := rfl

/-- Terminal $d$-axis voltage feedthrough coefficient $i_{11}$. -/
def i11 (p : SMIBPhysicalParams) : ℝ := p.Le * p.G11

/-- Unfolding lemma for `SMIBPhysicalParams.i11`. -/
theorem i11_def (p : SMIBPhysicalParams) : p.i11 = p.Le * p.G11 := rfl

/-- Terminal $q$-axis voltage output coefficient $y_{21}$. -/
def y21 (p : SMIBPhysicalParams) : ℝ := p.Le * p.F41 - p.Le

/-- Unfolding lemma for `SMIBPhysicalParams.y21`. -/
theorem y21_def (p : SMIBPhysicalParams) : p.y21 = p.Le * p.F41 - p.Le := rfl

/-- Terminal $q$-axis voltage output coefficient $y_{22}$. -/
def y22 (p : SMIBPhysicalParams) : ℝ := p.Le * p.F42

/-- Unfolding lemma for `SMIBPhysicalParams.y22`. -/
theorem y22_def (p : SMIBPhysicalParams) : p.y22 = p.Le * p.F42 := rfl

/-- Terminal $q$-axis voltage output coefficient $y_{23}$. -/
def y23 (p : SMIBPhysicalParams) : ℝ := p.Le * p.F43

/-- Unfolding lemma for `SMIBPhysicalParams.y23`. -/
theorem y23_def (p : SMIBPhysicalParams) : p.y23 = p.Le * p.F43 := rfl

/-- Terminal $q$-axis voltage output coefficient $y_{24}$. -/
def y24 (p : SMIBPhysicalParams) : ℝ := p.Re + p.Le * p.F44

/-- Unfolding lemma for `SMIBPhysicalParams.y24`. -/
theorem y24_def (p : SMIBPhysicalParams) : p.y24 = p.Re + p.Le * p.F44 := rfl

/-- Terminal $q$-axis voltage output coefficient $y_{25}$. -/
def y25 (p : SMIBPhysicalParams) : ℝ := p.Le * p.F45

/-- Unfolding lemma for `SMIBPhysicalParams.y25`. -/
theorem y25_def (p : SMIBPhysicalParams) : p.y25 = p.Le * p.F45 := rfl

/-- Terminal $q$-axis voltage output coefficient $y_{26}$. -/
def y26 (p : SMIBPhysicalParams) : ℝ := p.Le * p.F46 + p.VInf

/-- Unfolding lemma for `SMIBPhysicalParams.y26`. -/
theorem y26_def (p : SMIBPhysicalParams) : p.y26 = p.Le * p.F46 + p.VInf := rfl

end

end SMIBPhysicalParams

/-! ### Park $dq$ Inductance Matrices and Algebraic Inversion -/

/-- Direct-axis $3 \times 3$ inductance matrix in the Park $dq$ electrical dynamics. -/
def dAxisInductanceMatrix (p : SMIBPhysicalParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![p.Ld + p.Le, p.k * p.MF, p.k * p.MD],
      ![-(p.k * p.MF), -p.LF, -p.MR],
      ![-(p.k * p.MD), -p.MR, -p.LD]]

/-- Unfolding lemma for `dAxisInductanceMatrix`. -/
theorem dAxisInductanceMatrix_def (p : SMIBPhysicalParams) :
    dAxisInductanceMatrix p = Matrix.of
      ![![p.Ld + p.Le, p.k * p.MF, p.k * p.MD],
        ![-(p.k * p.MF), -p.LF, -p.MR],
        ![-(p.k * p.MD), -p.MR, -p.LD]] :=
  rfl

/-- Entrywise evaluation of `dAxisInductanceMatrix`. -/
@[simp, grind =]
theorem dAxisInductanceMatrix_apply (p : SMIBPhysicalParams) (i j : Fin 3) :
    dAxisInductanceMatrix p i j =
      match i, j with
      | 0, 0 => p.Ld + p.Le
      | 0, 1 => p.k * p.MF
      | 0, 2 => p.k * p.MD
      | 1, 0 => -(p.k * p.MF)
      | 1, 1 => -p.LF
      | 1, 2 => -p.MR
      | 2, 0 => -(p.k * p.MD)
      | 2, 1 => -p.MR
      | 2, 2 => -p.LD := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Quadrature-axis $2 \times 2$ inductance matrix in the Park $dq$ electrical dynamics. -/
def qAxisInductanceMatrix (p : SMIBPhysicalParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![p.Lq + p.Le, p.k * p.MQ],
      ![-(p.k * p.MQ), -p.LQ]]

/-- Unfolding lemma for `qAxisInductanceMatrix`. -/
theorem qAxisInductanceMatrix_def (p : SMIBPhysicalParams) :
    qAxisInductanceMatrix p = Matrix.of
      ![![p.Lq + p.Le, p.k * p.MQ],
        ![-(p.k * p.MQ), -p.LQ]] :=
  rfl

/-- Entrywise evaluation of `qAxisInductanceMatrix`. -/
@[simp, grind =]
theorem qAxisInductanceMatrix_apply (p : SMIBPhysicalParams) (i j : Fin 2) :
    qAxisInductanceMatrix p i j =
      match i, j with
      | 0, 0 => p.Lq + p.Le
      | 0, 1 => p.k * p.MQ
      | 1, 0 => -(p.k * p.MQ)
      | 1, 1 => -p.LQ := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Explicit inverse of the direct-axis $3 \times 3$ inductance matrix when `p.mu ≠ 0`. -/
noncomputable def dAxisInductanceInv (p : SMIBPhysicalParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![p.Ld1, p.k * p.MF1, p.k * p.MD1],
      ![-(p.k * p.MF1), -p.LF1, -p.MR1],
      ![-(p.k * p.MD1), -p.MR1, -p.LD1]]

/-- Unfolding lemma for `dAxisInductanceInv`. -/
theorem dAxisInductanceInv_def (p : SMIBPhysicalParams) :
    dAxisInductanceInv p = Matrix.of
      ![![p.Ld1, p.k * p.MF1, p.k * p.MD1],
        ![-(p.k * p.MF1), -p.LF1, -p.MR1],
        ![-(p.k * p.MD1), -p.MR1, -p.LD1]] :=
  rfl

/-- Entrywise evaluation of `dAxisInductanceInv`. -/
@[simp, grind =]
theorem dAxisInductanceInv_apply (p : SMIBPhysicalParams) (i j : Fin 3) :
    dAxisInductanceInv p i j =
      match i, j with
      | 0, 0 => p.Ld1
      | 0, 1 => p.k * p.MF1
      | 0, 2 => p.k * p.MD1
      | 1, 0 => -(p.k * p.MF1)
      | 1, 1 => -p.LF1
      | 1, 2 => -p.MR1
      | 2, 0 => -(p.k * p.MD1)
      | 2, 1 => -p.MR1
      | 2, 2 => -p.LD1 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Explicit inverse of the quadrature-axis $2 \times 2$ inductance matrix when `p.nu ≠ 0`. -/
noncomputable def qAxisInductanceInv (p : SMIBPhysicalParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![p.Lq1, p.k * p.MQ1],
      ![-(p.k * p.MQ1), -p.LQ1]]

/-- Unfolding lemma for `qAxisInductanceInv`. -/
theorem qAxisInductanceInv_def (p : SMIBPhysicalParams) :
    qAxisInductanceInv p = Matrix.of
      ![![p.Lq1, p.k * p.MQ1],
        ![-(p.k * p.MQ1), -p.LQ1]] :=
  rfl

/-- Entrywise evaluation of `qAxisInductanceInv`. -/
@[simp, grind =]
theorem qAxisInductanceInv_apply (p : SMIBPhysicalParams) (i j : Fin 2) :
    qAxisInductanceInv p i j =
      match i, j with
      | 0, 0 => p.Lq1
      | 0, 1 => p.k * p.MQ1
      | 1, 0 => -(p.k * p.MQ1)
      | 1, 1 => -p.LQ1 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of the direct-axis $3 \times 3$ inductance matrix equals `-p.mu`. -/
theorem det_dAxisInductanceMatrix (p : SMIBPhysicalParams) :
    (dAxisInductanceMatrix p).det = -p.mu := by
  rw [Matrix.det_fin_three]
  simp only [dAxisInductanceMatrix_apply, SMIBPhysicalParams.mu_def]
  ring

/-- Determinant of the quadrature-axis $2 \times 2$ inductance matrix equals `-p.nu`. -/
theorem det_qAxisInductanceMatrix (p : SMIBPhysicalParams) :
    (qAxisInductanceMatrix p).det = -p.nu := by
  rw [Matrix.det_fin_two]
  simp only [qAxisInductanceMatrix_apply, SMIBPhysicalParams.nu_def]
  ring

/-- Right inverse identity for the direct-axis inductance matrix when `p.mu ≠ 0`. -/
theorem dAxisInductanceMatrix_mul_inv (p : SMIBPhysicalParams) (hmu : p.mu ≠ 0) :
    dAxisInductanceMatrix p * dAxisInductanceInv p = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [SMIBPhysicalParams.Ld1_def, SMIBPhysicalParams.LF1_def,
      SMIBPhysicalParams.LD1_def, SMIBPhysicalParams.MF1_def, SMIBPhysicalParams.MD1_def,
      SMIBPhysicalParams.MR1_def] <;>
    field_simp [hmu] <;>
    simp only [SMIBPhysicalParams.mu_def] <;>
    ring

/-- Left inverse identity for the direct-axis inductance matrix when `p.mu ≠ 0`. -/
theorem inv_mul_dAxisInductanceMatrix (p : SMIBPhysicalParams) (hmu : p.mu ≠ 0) :
    dAxisInductanceInv p * dAxisInductanceMatrix p = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [SMIBPhysicalParams.Ld1_def, SMIBPhysicalParams.LF1_def,
      SMIBPhysicalParams.LD1_def, SMIBPhysicalParams.MF1_def, SMIBPhysicalParams.MD1_def,
      SMIBPhysicalParams.MR1_def] <;>
    field_simp [hmu] <;>
    simp only [SMIBPhysicalParams.mu_def] <;>
    ring

/-- Right inverse identity for the quadrature-axis inductance matrix when `p.nu ≠ 0`. -/
theorem qAxisInductanceMatrix_mul_inv (p : SMIBPhysicalParams) (hnu : p.nu ≠ 0) :
    qAxisInductanceMatrix p * qAxisInductanceInv p = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [SMIBPhysicalParams.Lq1_def, SMIBPhysicalParams.LQ1_def,
      SMIBPhysicalParams.MQ1_def] <;>
    field_simp [hnu] <;>
    simp only [SMIBPhysicalParams.nu_def] <;>
    ring

/-- Left inverse identity for the quadrature-axis inductance matrix when `p.nu ≠ 0`. -/
theorem inv_mul_qAxisInductanceMatrix (p : SMIBPhysicalParams) (hnu : p.nu ≠ 0) :
    qAxisInductanceInv p * qAxisInductanceMatrix p = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [SMIBPhysicalParams.Lq1_def, SMIBPhysicalParams.LQ1_def,
      SMIBPhysicalParams.MQ1_def] <;>
    field_simp [hnu] <;>
    simp only [SMIBPhysicalParams.nu_def] <;>
    ring

/-! ### Ninth-Order State-Space Model and Terminal Voltage Readout -/

/-- Nonlinear drift vector field $F(x)$ of the ninth-order SMIB state-space model on
`x = [Id, IF, ID, Iq, IQ, omega, delta, Tm, GV]`. -/
noncomputable def highFidelityDrift (p : SMIBPhysicalParams) (x : Fin 9 → ℝ) : Fin 9 → ℝ :=
  ![p.F11 * x 0 + p.F12 * x 1 + p.F13 * x 2 + p.F14 * x 3 * x 5 + p.F15 * x 4 * x 5 +
      p.F16 * Real.sin (x 6 - p.alpha),
    p.F21 * x 0 + p.F22 * x 1 + p.F23 * x 2 + p.F24 * x 3 * x 5 + p.F25 * x 4 * x 5 +
      p.F26 * Real.sin (x 6 - p.alpha),
    p.F31 * x 0 + p.F32 * x 1 + p.F33 * x 2 + p.F34 * x 3 * x 5 + p.F35 * x 4 * x 5 +
      p.F36 * Real.sin (x 6 - p.alpha),
    p.F41 * x 0 * x 5 + p.F42 * x 1 * x 5 + p.F43 * x 2 * x 5 + p.F44 * x 3 + p.F45 * x 4 +
      p.F46 * Real.cos (x 6 - p.alpha),
    p.F51 * x 0 * x 5 + p.F52 * x 1 * x 5 + p.F53 * x 2 * x 5 + p.F54 * x 3 + p.F55 * x 4 +
      p.F56 * Real.cos (x 6 - p.alpha),
    p.F61 * x 0 * x 3 + p.F62 * x 1 * x 3 + p.F63 * x 2 * x 3 + p.F64 * x 0 * x 4 +
      p.F65 * x 5 + p.F66 * x 7,
    x 5 - 1,
    p.F81 * x 7 + p.F82 * x 8,
    p.F91 * x 5 + p.F92 * x 8]

/-- Unfolding lemma for `highFidelityDrift`. -/
theorem highFidelityDrift_def (p : SMIBPhysicalParams) (x : Fin 9 → ℝ) :
    highFidelityDrift p x =
      ![p.F11 * x 0 + p.F12 * x 1 + p.F13 * x 2 + p.F14 * x 3 * x 5 + p.F15 * x 4 * x 5 +
          p.F16 * Real.sin (x 6 - p.alpha),
        p.F21 * x 0 + p.F22 * x 1 + p.F23 * x 2 + p.F24 * x 3 * x 5 + p.F25 * x 4 * x 5 +
          p.F26 * Real.sin (x 6 - p.alpha),
        p.F31 * x 0 + p.F32 * x 1 + p.F33 * x 2 + p.F34 * x 3 * x 5 + p.F35 * x 4 * x 5 +
          p.F36 * Real.sin (x 6 - p.alpha),
        p.F41 * x 0 * x 5 + p.F42 * x 1 * x 5 + p.F43 * x 2 * x 5 + p.F44 * x 3 + p.F45 * x 4 +
          p.F46 * Real.cos (x 6 - p.alpha),
        p.F51 * x 0 * x 5 + p.F52 * x 1 * x 5 + p.F53 * x 2 * x 5 + p.F54 * x 3 + p.F55 * x 4 +
          p.F56 * Real.cos (x 6 - p.alpha),
        p.F61 * x 0 * x 3 + p.F62 * x 1 * x 3 + p.F63 * x 2 * x 3 + p.F64 * x 0 * x 4 +
          p.F65 * x 5 + p.F66 * x 7,
        x 5 - 1,
        p.F81 * x 7 + p.F82 * x 8,
        p.F91 * x 5 + p.F92 * x 8] :=
  rfl

/-- Componentwise evaluation of `highFidelityDrift`. -/
@[simp, grind =]
theorem highFidelityDrift_apply (p : SMIBPhysicalParams) (x : Fin 9 → ℝ) (i : Fin 9) :
    highFidelityDrift p x i =
      match i with
      | 0 => p.F11 * x 0 + p.F12 * x 1 + p.F13 * x 2 + p.F14 * x 3 * x 5 +
          p.F15 * x 4 * x 5 + p.F16 * Real.sin (x 6 - p.alpha)
      | 1 => p.F21 * x 0 + p.F22 * x 1 + p.F23 * x 2 + p.F24 * x 3 * x 5 +
          p.F25 * x 4 * x 5 + p.F26 * Real.sin (x 6 - p.alpha)
      | 2 => p.F31 * x 0 + p.F32 * x 1 + p.F33 * x 2 + p.F34 * x 3 * x 5 +
          p.F35 * x 4 * x 5 + p.F36 * Real.sin (x 6 - p.alpha)
      | 3 => p.F41 * x 0 * x 5 + p.F42 * x 1 * x 5 + p.F43 * x 2 * x 5 +
          p.F44 * x 3 + p.F45 * x 4 + p.F46 * Real.cos (x 6 - p.alpha)
      | 4 => p.F51 * x 0 * x 5 + p.F52 * x 1 * x 5 + p.F53 * x 2 * x 5 +
          p.F54 * x 3 + p.F55 * x 4 + p.F56 * Real.cos (x 6 - p.alpha)
      | 5 => p.F61 * x 0 * x 3 + p.F62 * x 1 * x 3 + p.F63 * x 2 * x 3 +
          p.F64 * x 0 * x 4 + p.F65 * x 5 + p.F66 * x 7
      | 6 => x 5 - 1
      | 7 => p.F81 * x 7 + p.F82 * x 8
      | 8 => p.F91 * x 5 + p.F92 * x 8 := by
  fin_cases i <;> rfl

/-- Constant $9 \times 2$ input matrix $G$ for control inputs `u = [VF, uT]`. -/
noncomputable def highFidelityInput (p : SMIBPhysicalParams) : Matrix (Fin 9) (Fin 2) ℝ :=
  Matrix.of
    ![![p.G11, 0],
      ![p.G21, 0],
      ![p.G31, 0],
      ![0, 0],
      ![0, 0],
      ![0, 0],
      ![0, 0],
      ![0, 0],
      ![0, p.G92]]

/-- Unfolding lemma for `highFidelityInput`. -/
theorem highFidelityInput_def (p : SMIBPhysicalParams) :
    highFidelityInput p = Matrix.of
      ![![p.G11, 0],
        ![p.G21, 0],
        ![p.G31, 0],
        ![0, 0],
        ![0, 0],
        ![0, 0],
        ![0, 0],
        ![0, 0],
        ![0, p.G92]] :=
  rfl

/-- Entrywise evaluation of `highFidelityInput`. -/
@[simp, grind =]
theorem highFidelityInput_apply (p : SMIBPhysicalParams) (i : Fin 9) (j : Fin 2) :
    highFidelityInput p i j =
      match i.1, j.1 with
      | 0, 0 => p.G11
      | 1, 0 => p.G21
      | 2, 0 => p.G31
      | 8, 1 => p.G92
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Coordinatewise action of `highFidelityInput p` on control input `u = [VF, uT]`. -/
theorem highFidelityInput_mulVec (p : SMIBPhysicalParams) (u : Fin 2 → ℝ) (i : Fin 9) :
    (highFidelityInput p *ᵥ u) i =
      if i = 0 then p.G11 * u 0
      else if i = 1 then p.G21 * u 0
      else if i = 2 then p.G31 * u 0
      else if i = 8 then p.G92 * u 1
      else 0 := by
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =]
theorem highFidelityInput_mulVec_zero (p : SMIBPhysicalParams) (u : Fin 2 → ℝ) :
    (highFidelityInput p *ᵥ u) 0 = p.G11 * u 0 := by
  simp [highFidelityInput_mulVec]

@[simp, grind =]
theorem highFidelityInput_mulVec_one (p : SMIBPhysicalParams) (u : Fin 2 → ℝ) :
    (highFidelityInput p *ᵥ u) 1 = p.G21 * u 0 := by
  simp [highFidelityInput_mulVec]

@[simp, grind =]
theorem highFidelityInput_mulVec_two (p : SMIBPhysicalParams) (u : Fin 2 → ℝ) :
    (highFidelityInput p *ᵥ u) 2 = p.G31 * u 0 := by
  simp [highFidelityInput_mulVec]

@[simp, grind =]
theorem highFidelityInput_mulVec_three (p : SMIBPhysicalParams) (u : Fin 2 → ℝ) :
    (highFidelityInput p *ᵥ u) 3 = 0 := by
  simp [highFidelityInput_mulVec]

@[simp, grind =]
theorem highFidelityInput_mulVec_four (p : SMIBPhysicalParams) (u : Fin 2 → ℝ) :
    (highFidelityInput p *ᵥ u) 4 = 0 := by
  simp [highFidelityInput_mulVec]

@[simp, grind =]
theorem highFidelityInput_mulVec_five (p : SMIBPhysicalParams) (u : Fin 2 → ℝ) :
    (highFidelityInput p *ᵥ u) 5 = 0 := by
  simp [highFidelityInput_mulVec]

@[simp, grind =]
theorem highFidelityInput_mulVec_six (p : SMIBPhysicalParams) (u : Fin 2 → ℝ) :
    (highFidelityInput p *ᵥ u) 6 = 0 := by
  simp [highFidelityInput_mulVec]

@[simp, grind =]
theorem highFidelityInput_mulVec_seven (p : SMIBPhysicalParams) (u : Fin 2 → ℝ) :
    (highFidelityInput p *ᵥ u) 7 = 0 := by
  simp [highFidelityInput_mulVec]

@[simp, grind =]
theorem highFidelityInput_mulVec_eight (p : SMIBPhysicalParams) (u : Fin 2 → ℝ) :
    (highFidelityInput p *ᵥ u) 8 = p.G92 * u 1 := by
  simp [highFidelityInput_mulVec]

/-- Direct-axis RMS terminal voltage readout $V_d(x, u)$ in the ninth-order model. -/
noncomputable def highFidelityVd (p : SMIBPhysicalParams) (x : Fin 9 → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  p.y11 * x 0 + p.y12 * x 1 + p.y13 * x 2 + p.y14 * x 3 * x 5 + p.y15 * x 4 * x 5 +
    p.y16 * Real.sin (x 6 - p.alpha) + p.i11 * u 0

/-- Unfolding lemma for `highFidelityVd`. -/
theorem highFidelityVd_def (p : SMIBPhysicalParams) (x : Fin 9 → ℝ) (u : Fin 2 → ℝ) :
    highFidelityVd p x u =
      p.y11 * x 0 + p.y12 * x 1 + p.y13 * x 2 + p.y14 * x 3 * x 5 + p.y15 * x 4 * x 5 +
        p.y16 * Real.sin (x 6 - p.alpha) + p.i11 * u 0 :=
  rfl

/-- Quadrature-axis RMS terminal voltage readout $V_q(x)$ in the ninth-order model. -/
noncomputable def highFidelityVq (p : SMIBPhysicalParams) (x : Fin 9 → ℝ) : ℝ :=
  p.y21 * x 0 * x 5 + p.y22 * x 1 * x 5 + p.y23 * x 2 * x 5 + p.y24 * x 3 + p.y25 * x 4 +
    p.y26 * Real.cos (x 6 - p.alpha)

/-- Unfolding lemma for `highFidelityVq`. -/
theorem highFidelityVq_def (p : SMIBPhysicalParams) (x : Fin 9 → ℝ) :
    highFidelityVq p x =
      p.y21 * x 0 * x 5 + p.y22 * x 1 * x 5 + p.y23 * x 2 * x 5 + p.y24 * x 3 + p.y25 * x 4 +
        p.y26 * Real.cos (x 6 - p.alpha) :=
  rfl

/-- Generator RMS terminal voltage magnitude $V_t(x, u) = \sqrt{V_d(x, u)^2 + V_q(x)^2}$. -/
noncomputable def highFidelityVt (p : SMIBPhysicalParams) (x : Fin 9 → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (highFidelityVd p x u ^ 2 + highFidelityVq p x ^ 2)

/-- Unfolding lemma for `highFidelityVt`. -/
theorem highFidelityVt_def (p : SMIBPhysicalParams) (x : Fin 9 → ℝ) (u : Fin 2 → ℝ) :
    highFidelityVt p x u = Real.sqrt (highFidelityVd p x u ^ 2 + highFidelityVq p x ^ 2) :=
  rfl

/-! ### Coupled Park $dq$ DAE vs Explicit Ninth-Order State-Space Equivalence -/

/-- Coupled implicit Park $dq$ electrical, mechanical swing, turbine, and governor DAE solution
predicate in RMS per-unit variables (`I_• = i_• / √3`, `V_F = v_F / √3`). -/
def IsHighFidelityDAESolution (p : SMIBPhysicalParams)
    (x : ℝ → Fin 9 → ℝ) (u : ℝ → Fin 2 → ℝ) : Prop :=
  ∀ t : ℝ, ∃ dx : Fin 9 → ℝ, HasDerivAt x dx t ∧
    dAxisInductanceMatrix p *ᵥ ![dx 0, dx 1, dx 2] =
      ![-(p.r + p.Re) * x t 0 - x t 5 * (p.Lq + p.Le) * x t 3 -
          x t 5 * p.k * p.MQ * x t 4 + p.VInf * Real.sin (x t 6 - p.alpha),
        p.rF * x t 1 - u t 0,
        p.rD * x t 2] ∧
    qAxisInductanceMatrix p *ᵥ ![dx 3, dx 4] =
      ![x t 5 * (p.Ld + p.Le) * x t 0 + x t 5 * p.k * p.MF * x t 1 +
          x t 5 * p.k * p.MD * x t 2 - (p.r + p.Re) * x t 3 -
          p.VInf * Real.cos (x t 6 - p.alpha),
        p.rQ * x t 4] ∧
    p.tauJ * dx 5 =
      -(p.Ld * x t 0 * x t 3 + p.k * p.MF * x t 1 * x t 3 +
        p.k * p.MD * x t 2 * x t 3 - p.Lq * x t 0 * x t 3 -
        p.k * p.MQ * x t 0 * x t 4) - p.D * x t 5 + x t 7 ∧
    dx 6 = x t 5 - 1 ∧
    p.tauT * dx 7 = -x t 7 + p.KT * x t 8 ∧
    p.tauG * dx 8 = -x t 8 + p.KG * (u t 1 - x t 5 / p.RT)

/-- Unfolding lemma for `IsHighFidelityDAESolution`. -/
theorem isHighFidelityDAESolution_def (p : SMIBPhysicalParams)
    (x : ℝ → Fin 9 → ℝ) (u : ℝ → Fin 2 → ℝ) :
    IsHighFidelityDAESolution p x u ↔
      ∀ t : ℝ, ∃ dx : Fin 9 → ℝ, HasDerivAt x dx t ∧
        dAxisInductanceMatrix p *ᵥ ![dx 0, dx 1, dx 2] =
          ![-(p.r + p.Re) * x t 0 - x t 5 * (p.Lq + p.Le) * x t 3 -
              x t 5 * p.k * p.MQ * x t 4 + p.VInf * Real.sin (x t 6 - p.alpha),
            p.rF * x t 1 - u t 0,
            p.rD * x t 2] ∧
        qAxisInductanceMatrix p *ᵥ ![dx 3, dx 4] =
          ![x t 5 * (p.Ld + p.Le) * x t 0 + x t 5 * p.k * p.MF * x t 1 +
              x t 5 * p.k * p.MD * x t 2 - (p.r + p.Re) * x t 3 -
              p.VInf * Real.cos (x t 6 - p.alpha),
            p.rQ * x t 4] ∧
        p.tauJ * dx 5 =
          -(p.Ld * x t 0 * x t 3 + p.k * p.MF * x t 1 * x t 3 +
            p.k * p.MD * x t 2 * x t 3 - p.Lq * x t 0 * x t 3 -
            p.k * p.MQ * x t 0 * x t 4) - p.D * x t 5 + x t 7 ∧
        dx 6 = x t 5 - 1 ∧
        p.tauT * dx 7 = -x t 7 + p.KT * x t 8 ∧
        p.tauG * dx 8 = -x t 8 + p.KG * (u t 1 - x t 5 / p.RT) :=
  Iff.rfl

/-- Simplification equivalence for `IsHighFidelityDAESolution`. -/
@[simp, grind =]
theorem isHighFidelityDAESolution_iff (p : SMIBPhysicalParams)
    (x : ℝ → Fin 9 → ℝ) (u : ℝ → Fin 2 → ℝ) :
    IsHighFidelityDAESolution p x u ↔
      ∀ t : ℝ, ∃ dx : Fin 9 → ℝ, HasDerivAt x dx t ∧
        dAxisInductanceMatrix p *ᵥ ![dx 0, dx 1, dx 2] =
          ![-(p.r + p.Re) * x t 0 - x t 5 * (p.Lq + p.Le) * x t 3 -
              x t 5 * p.k * p.MQ * x t 4 + p.VInf * Real.sin (x t 6 - p.alpha),
            p.rF * x t 1 - u t 0,
            p.rD * x t 2] ∧
        qAxisInductanceMatrix p *ᵥ ![dx 3, dx 4] =
          ![x t 5 * (p.Ld + p.Le) * x t 0 + x t 5 * p.k * p.MF * x t 1 +
              x t 5 * p.k * p.MD * x t 2 - (p.r + p.Re) * x t 3 -
              p.VInf * Real.cos (x t 6 - p.alpha),
            p.rQ * x t 4] ∧
        p.tauJ * dx 5 =
          -(p.Ld * x t 0 * x t 3 + p.k * p.MF * x t 1 * x t 3 +
            p.k * p.MD * x t 2 * x t 3 - p.Lq * x t 0 * x t 3 -
            p.k * p.MQ * x t 0 * x t 4) - p.D * x t 5 + x t 7 ∧
        dx 6 = x t 5 - 1 ∧
        p.tauT * dx 7 = -x t 7 + p.KT * x t 8 ∧
        p.tauG * dx 8 = -x t 8 + p.KG * (u t 1 - x t 5 / p.RT) :=
  Iff.rfl

/-- Explicit ninth-order nonlinear state-space solution predicate
$\dot{x}(t) = F(x(t)) + G u(t)$. -/
def IsHighFidelityStateSpaceSolution (p : SMIBPhysicalParams)
    (x : ℝ → Fin 9 → ℝ) (u : ℝ → Fin 2 → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (highFidelityDrift p (x t) + highFidelityInput p *ᵥ u t) t

/-- Unfolding lemma for `IsHighFidelityStateSpaceSolution`. -/
theorem isHighFidelityStateSpaceSolution_def (p : SMIBPhysicalParams)
    (x : ℝ → Fin 9 → ℝ) (u : ℝ → Fin 2 → ℝ) :
    IsHighFidelityStateSpaceSolution p x u ↔
      ∀ t : ℝ, HasDerivAt x (highFidelityDrift p (x t) + highFidelityInput p *ᵥ u t) t :=
  Iff.rfl

/-- Simplification equivalence for `IsHighFidelityStateSpaceSolution`. -/
@[simp, grind =]
theorem isHighFidelityStateSpaceSolution_iff (p : SMIBPhysicalParams)
    (x : ℝ → Fin 9 → ℝ) (u : ℝ → Fin 2 → ℝ) :
    IsHighFidelityStateSpaceSolution p x u ↔
      ∀ t : ℝ, HasDerivAt x (highFidelityDrift p (x t) + highFidelityInput p *ᵥ u t) t :=
  Iff.rfl

private noncomputable def dAxisRhs (p : SMIBPhysicalParams) (x : Fin 9 → ℝ)
    (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![-(p.r + p.Re) * x 0 - x 5 * (p.Lq + p.Le) * x 3 - x 5 * p.k * p.MQ * x 4 +
      p.VInf * Real.sin (x 6 - p.alpha),
    p.rF * x 1 - u 0,
    p.rD * x 2]

private noncomputable def qAxisRhs (p : SMIBPhysicalParams) (x : Fin 9 → ℝ) : Fin 2 → ℝ :=
  ![x 5 * (p.Ld + p.Le) * x 0 + x 5 * p.k * p.MF * x 1 + x 5 * p.k * p.MD * x 2 -
      (p.r + p.Re) * x 3 - p.VInf * Real.cos (x 6 - p.alpha),
    p.rQ * x 4]

private lemma dAxisInductanceInv_mulVec_dAxisRhs (p : SMIBPhysicalParams)
    (x : Fin 9 → ℝ) (u : Fin 2 → ℝ) :
    dAxisInductanceInv p *ᵥ dAxisRhs p x u =
      ![(highFidelityDrift p x + highFidelityInput p *ᵥ u) 0,
        (highFidelityDrift p x + highFidelityInput p *ᵥ u) 1,
        (highFidelityDrift p x + highFidelityInput p *ᵥ u) 2] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, dAxisRhs,
      SMIBPhysicalParams.F11_def, SMIBPhysicalParams.F12_def, SMIBPhysicalParams.F13_def,
      SMIBPhysicalParams.F14_def, SMIBPhysicalParams.F15_def, SMIBPhysicalParams.F16_def,
      SMIBPhysicalParams.G11_def, SMIBPhysicalParams.F21_def, SMIBPhysicalParams.F22_def,
      SMIBPhysicalParams.F23_def, SMIBPhysicalParams.F24_def, SMIBPhysicalParams.F25_def,
      SMIBPhysicalParams.F26_def, SMIBPhysicalParams.G21_def, SMIBPhysicalParams.F31_def,
      SMIBPhysicalParams.F32_def, SMIBPhysicalParams.F33_def, SMIBPhysicalParams.F34_def,
      SMIBPhysicalParams.F35_def, SMIBPhysicalParams.F36_def, SMIBPhysicalParams.G31_def] <;>
    ring

private lemma qAxisInductanceInv_mulVec_qAxisRhs (p : SMIBPhysicalParams)
    (x : Fin 9 → ℝ) (u : Fin 2 → ℝ) :
    qAxisInductanceInv p *ᵥ qAxisRhs p x =
      ![(highFidelityDrift p x + highFidelityInput p *ᵥ u) 3,
        (highFidelityDrift p x + highFidelityInput p *ᵥ u) 4] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, qAxisRhs,
      SMIBPhysicalParams.F41_def, SMIBPhysicalParams.F42_def, SMIBPhysicalParams.F43_def,
      SMIBPhysicalParams.F44_def, SMIBPhysicalParams.F45_def, SMIBPhysicalParams.F46_def,
      SMIBPhysicalParams.F51_def, SMIBPhysicalParams.F52_def, SMIBPhysicalParams.F53_def,
      SMIBPhysicalParams.F54_def, SMIBPhysicalParams.F55_def, SMIBPhysicalParams.F56_def] <;>
    ring

/-- Under non-degeneracy of the $d$- and $q$-axis inductance determinants (`p.mu ≠ 0`, `p.nu ≠ 0`)
and nonzero mechanical, turbine, and governor time constants (`p.tauJ ≠ 0`, `p.tauT ≠ 0`,
`p.tauG ≠ 0`), a trajectory solves the coupled Park $dq$ DAE if and only if it solves the
explicit ninth-order nonlinear state-space ODE $\dot{x} = F(x) + G u$. -/
theorem highFidelity_dae_iff_stateSpace (p : SMIBPhysicalParams)
    (hmu : p.mu ≠ 0) (hnu : p.nu ≠ 0) (htauJ : p.tauJ ≠ 0)
    (htauT : p.tauT ≠ 0) (htauG : p.tauG ≠ 0)
    (x : ℝ → Fin 9 → ℝ) (u : ℝ → Fin 2 → ℝ) :
    IsHighFidelityDAESolution p x u ↔ IsHighFidelityStateSpaceSolution p x u := by
  simp only [isHighFidelityDAESolution_iff, isHighFidelityStateSpaceSolution_iff]
  refine forall_congr' fun t ↦ ?_
  set v : Fin 9 → ℝ := highFidelityDrift p (x t) + highFidelityInput p *ᵥ u t
  have hvd : ![v 0, v 1, v 2] = dAxisInductanceInv p *ᵥ dAxisRhs p (x t) (u t) :=
    (dAxisInductanceInv_mulVec_dAxisRhs p (x t) (u t)).symm
  have hvq : ![v 3, v 4] = qAxisInductanceInv p *ᵥ qAxisRhs p (x t) :=
    (qAxisInductanceInv_mulVec_qAxisRhs p (x t) (u t)).symm
  constructor
  · rintro ⟨dx, hdx, hd_eq, hq_eq, hw_eq, hdel_eq, htm_eq, hgv_eq⟩
    have hdx_d : ![dx 0, dx 1, dx 2] = ![v 0, v 1, v 2] := by
      calc
        ![dx 0, dx 1, dx 2] = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![dx 0, dx 1, dx 2] := by simp
        _ = (dAxisInductanceInv p * dAxisInductanceMatrix p) *ᵥ ![dx 0, dx 1, dx 2] := by
            rw [inv_mul_dAxisInductanceMatrix p hmu]
        _ = dAxisInductanceInv p *ᵥ (dAxisInductanceMatrix p *ᵥ ![dx 0, dx 1, dx 2]) := by
            rw [Matrix.mulVec_mulVec]
        _ = dAxisInductanceInv p *ᵥ dAxisRhs p (x t) (u t) := by rw [hd_eq]; rfl
        _ = ![v 0, v 1, v 2] := hvd.symm
    have hdx_q : ![dx 3, dx 4] = ![v 3, v 4] := by
      calc
        ![dx 3, dx 4] = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![dx 3, dx 4] := by simp
        _ = (qAxisInductanceInv p * qAxisInductanceMatrix p) *ᵥ ![dx 3, dx 4] := by
            rw [inv_mul_qAxisInductanceMatrix p hnu]
        _ = qAxisInductanceInv p *ᵥ (qAxisInductanceMatrix p *ᵥ ![dx 3, dx 4]) := by
            rw [Matrix.mulVec_mulVec]
        _ = qAxisInductanceInv p *ᵥ qAxisRhs p (x t) := by rw [hq_eq]; rfl
        _ = ![v 3, v 4] := hvq.symm
    have hdx_eq : dx = v := by
      ext i
      fin_cases i
      · exact congr_fun hdx_d 0
      · exact congr_fun hdx_d 1
      · exact congr_fun hdx_d 2
      · exact congr_fun hdx_q 0
      · exact congr_fun hdx_q 1
      · apply mul_left_cancel₀ htauJ
        change p.tauJ * dx 5 = p.tauJ * v 5
        rw [hw_eq]
        simp only [v, Pi.add_apply, highFidelityDrift_apply, highFidelityInput_mulVec_five,
          SMIBPhysicalParams.F61_def, SMIBPhysicalParams.F62_def, SMIBPhysicalParams.F63_def,
          SMIBPhysicalParams.F64_def, SMIBPhysicalParams.F65_def, SMIBPhysicalParams.F66_def,
          add_zero]
        field_simp [htauJ]
        ring
      · simpa [v] using hdel_eq
      · apply mul_left_cancel₀ htauT
        change p.tauT * dx 7 = p.tauT * v 7
        rw [htm_eq]
        simp only [v, Pi.add_apply, highFidelityDrift_apply, highFidelityInput_mulVec_seven,
          SMIBPhysicalParams.F81_def, SMIBPhysicalParams.F82_def, add_zero]
        field_simp [htauT]
      · apply mul_left_cancel₀ htauG
        change p.tauG * dx 8 = p.tauG * v 8
        rw [hgv_eq]
        simp only [v, Pi.add_apply, highFidelityDrift_apply, highFidelityInput_mulVec_eight,
          SMIBPhysicalParams.F91_def, SMIBPhysicalParams.F92_def, SMIBPhysicalParams.G92_def]
        have h91 : -p.KG / (p.tauG * p.RT) * x t 5 = -p.KG * (x t 5 / p.RT) / p.tauG := by
          rw [div_eq_mul_inv, mul_inv]
          ring
        rw [h91]
        field_simp [htauG]
        ring
    exact hdx_eq ▸ hdx
  · intro hv
    refine ⟨v, hv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc
        dAxisInductanceMatrix p *ᵥ ![v 0, v 1, v 2] =
            dAxisInductanceMatrix p *ᵥ (dAxisInductanceInv p *ᵥ dAxisRhs p (x t) (u t)) := by
          rw [hvd]
        _ = (dAxisInductanceMatrix p * dAxisInductanceInv p) *ᵥ dAxisRhs p (x t) (u t) := by
          rw [Matrix.mulVec_mulVec]
        _ = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ dAxisRhs p (x t) (u t) := by
          rw [dAxisInductanceMatrix_mul_inv p hmu]
        _ = dAxisRhs p (x t) (u t) := by simp
    · calc
        qAxisInductanceMatrix p *ᵥ ![v 3, v 4] =
            qAxisInductanceMatrix p *ᵥ (qAxisInductanceInv p *ᵥ qAxisRhs p (x t)) := by
          rw [hvq]
        _ = (qAxisInductanceMatrix p * qAxisInductanceInv p) *ᵥ qAxisRhs p (x t) := by
          rw [Matrix.mulVec_mulVec]
        _ = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ qAxisRhs p (x t) := by
          rw [qAxisInductanceMatrix_mul_inv p hnu]
        _ = qAxisRhs p (x t) := by simp
    · simp only [v, Pi.add_apply, highFidelityDrift_apply, highFidelityInput_mulVec_five,
        SMIBPhysicalParams.F61_def, SMIBPhysicalParams.F62_def, SMIBPhysicalParams.F63_def,
        SMIBPhysicalParams.F64_def, SMIBPhysicalParams.F65_def, SMIBPhysicalParams.F66_def,
        add_zero]
      field_simp [htauJ]
      ring
    · simp [v]
    · simp only [v, Pi.add_apply, highFidelityDrift_apply, highFidelityInput_mulVec_seven,
        SMIBPhysicalParams.F81_def, SMIBPhysicalParams.F82_def, add_zero]
      field_simp [htauT]
    · simp only [v, Pi.add_apply, highFidelityDrift_apply, highFidelityInput_mulVec_eight,
        SMIBPhysicalParams.F91_def, SMIBPhysicalParams.F92_def, SMIBPhysicalParams.G92_def]
      have h91 : -p.KG / (p.tauG * p.RT) * x t 5 = -p.KG * (x t 5 / p.RT) / p.tauG := by
        rw [div_eq_mul_inv, mul_inv]
        ring
      rw [h91]
      field_simp [htauG]
      ring

/-- Along any ninth-order state-space solution, the RMS infinite-bus voltage constraint determines
the terminal $d$- and $q$-axis voltages `vd = highFidelityVd p (x t) (u t)` and
`vq = highFidelityVq p (x t)`, and hence
`Real.sqrt (vd ^ 2 + vq ^ 2) = highFidelityVt p (x t) (u t)`. -/
theorem highFidelity_terminalVoltage_eq (p : SMIBPhysicalParams)
    (x : ℝ → Fin 9 → ℝ) (u : ℝ → Fin 2 → ℝ)
    (hsol : IsHighFidelityStateSpaceSolution p x u) (t : ℝ)
    {dId dIq vd vq : ℝ}
    (hdId : HasDerivAt (fun s ↦ x s 0) dId t)
    (hdIq : HasDerivAt (fun s ↦ x s 3) dIq t)
    (hvd : vd = p.Re * x t 0 + p.Le * dId + x t 5 * p.Le * x t 3 -
      p.VInf * Real.sin (x t 6 - p.alpha))
    (hvq : vq = p.Re * x t 3 + p.Le * dIq - x t 5 * p.Le * x t 0 +
      p.VInf * Real.cos (x t 6 - p.alpha)) :
    vd = highFidelityVd p (x t) (u t) ∧
      vq = highFidelityVq p (x t) ∧
      Real.sqrt (vd ^ 2 + vq ^ 2) = highFidelityVt p (x t) (u t) := by
  have hcomp := hasDerivAt_pi.mp ((isHighFidelityStateSpaceSolution_def p x u).mp hsol t)
  have hdId_eq : dId = (highFidelityDrift p (x t) + highFidelityInput p *ᵥ u t) 0 :=
    hdId.unique (hcomp 0)
  have hdIq_eq : dIq = (highFidelityDrift p (x t) + highFidelityInput p *ᵥ u t) 3 :=
    hdIq.unique (hcomp 3)
  have hvd_eq : vd = highFidelityVd p (x t) (u t) := by
    rw [hvd, hdId_eq, highFidelityVd_def]
    simp only [Pi.add_apply, highFidelityDrift_apply, highFidelityInput_mulVec_zero,
      SMIBPhysicalParams.y11_def, SMIBPhysicalParams.y12_def, SMIBPhysicalParams.y13_def,
      SMIBPhysicalParams.y14_def, SMIBPhysicalParams.y15_def, SMIBPhysicalParams.y16_def,
      SMIBPhysicalParams.i11_def]
    ring
  have hvq_eq : vq = highFidelityVq p (x t) := by
    rw [hvq, hdIq_eq, highFidelityVq_def]
    simp only [Pi.add_apply, highFidelityDrift_apply, highFidelityInput_mulVec_three,
      SMIBPhysicalParams.y21_def, SMIBPhysicalParams.y22_def, SMIBPhysicalParams.y23_def,
      SMIBPhysicalParams.y24_def, SMIBPhysicalParams.y25_def, SMIBPhysicalParams.y26_def,
      add_zero]
    ring
  refine ⟨hvd_eq, hvq_eq, ?_⟩
  rw [hvd_eq, hvq_eq, highFidelityVt_def]

/-- Corollary of `highFidelity_terminalVoltage_eq` formulated directly in terms of `deriv`. -/
theorem highFidelity_terminalVoltage_deriv_eq (p : SMIBPhysicalParams)
    (x : ℝ → Fin 9 → ℝ) (u : ℝ → Fin 2 → ℝ)
    (hsol : IsHighFidelityStateSpaceSolution p x u) (t : ℝ)
    {vd vq : ℝ}
    (hvd : vd = p.Re * x t 0 + p.Le * deriv (fun s ↦ x s 0) t +
      x t 5 * p.Le * x t 3 - p.VInf * Real.sin (x t 6 - p.alpha))
    (hvq : vq = p.Re * x t 3 + p.Le * deriv (fun s ↦ x s 3) t -
      x t 5 * p.Le * x t 0 + p.VInf * Real.cos (x t 6 - p.alpha)) :
    vd = highFidelityVd p (x t) (u t) ∧
      vq = highFidelityVq p (x t) ∧
      Real.sqrt (vd ^ 2 + vq ^ 2) = highFidelityVt p (x t) (u t) := by
  have hcomp := hasDerivAt_pi.mp ((isHighFidelityStateSpaceSolution_def p x u).mp hsol t)
  exact highFidelity_terminalVoltage_eq p x u hsol t
    ((hcomp 0).differentiableAt.hasDerivAt) ((hcomp 3).differentiableAt.hasDerivAt) hvd hvq

/-! ### Benchmark Generator Parameters and Joint Non-Degeneracy -/

/-- Benchmark per-unit synchronous generator, transmission-line, and turbine-governor parameters
used for numerical validation of the ninth-order SMIB plant model. -/
noncomputable def benchmarkParams : SMIBPhysicalParams where
  Ld := 1.70
  LF := 1.65
  LD := 1.605
  Lq := 1.64
  LQ := 1.526
  k := Real.sqrt (3 / 2)
  MF := 1.55 / Real.sqrt (3 / 2)
  MD := 1.55 / Real.sqrt (3 / 2)
  MQ := 1.49 / Real.sqrt (3 / 2)
  MR := 1.55
  r := 0.001096
  rF := 0.000742
  rD := 0.0131
  rQ := 0.0540
  Re := 0.02
  Le := 0.4
  VInf := 1
  alpha := 3.5598 * Real.pi / 180
  H := 2.37
  omegaR := 1
  D := 0
  KT := 1
  tauT := 0.5
  KG := 1
  tauG := 0.2
  RT := 20

/-- Unfolding lemma for `benchmarkParams`. -/
theorem benchmarkParams_def :
    benchmarkParams =
      { Ld := 1.70, LF := 1.65, LD := 1.605, Lq := 1.64, LQ := 1.526,
        k := Real.sqrt (3 / 2), MF := 1.55 / Real.sqrt (3 / 2),
        MD := 1.55 / Real.sqrt (3 / 2), MQ := 1.49 / Real.sqrt (3 / 2),
        MR := 1.55, r := 0.001096, rF := 0.000742, rD := 0.0131, rQ := 0.0540,
        Re := 0.02, Le := 0.4, VInf := 1, alpha := 3.5598 * Real.pi / 180,
        H := 2.37, omegaR := 1, D := 0, KT := 1, tauT := 0.5,
        KG := 1, tauG := 0.2, RT := 20 } :=
  rfl

/-- The benchmark SMIB parameter set satisfies all five non-degeneracy conditions of
`highFidelity_dae_iff_stateSpace`. -/
theorem benchmarkParams_nondegenerate :
    benchmarkParams.mu ≠ 0 ∧ benchmarkParams.nu ≠ 0 ∧ benchmarkParams.tauJ ≠ 0 ∧
      benchmarkParams.tauT ≠ 0 ∧ benchmarkParams.tauG ≠ 0 := by
  have hk : Real.sqrt (3 / 2) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [SMIBPhysicalParams.mu_def, benchmarkParams_def]
    dsimp only
    field_simp
    norm_num
  · rw [SMIBPhysicalParams.nu_def, benchmarkParams_def]
    dsimp only
    field_simp
    norm_num
  · rw [SMIBPhysicalParams.tauJ_def, benchmarkParams_def]
    norm_num
  · rw [benchmarkParams_def]
    norm_num
  · rw [benchmarkParams_def]
    norm_num

end Papers.arxiv_2502_10889
