module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rom Levy, Ari Dantus, Zitao Yu, Yizhar Or,
   "Analysis and experiments of the dissipative Twistcar: direction reversal and asymptotic
   approximations", arXiv:2506.19112 (v3), https://arxiv.org/abs/2506.19112. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Twistcar Parameters, Kinematics, Energies, and Constrained Dynamics Definitions

This module defines the physical and nondimensional parameters, coordinate conventions, wheel
roll/skid Jacobians, Rayleigh rolling-resistance dissipation function, total kinetic energy,
`4 × 4` inertia matrix `M(q)`, Coriolis/centrifugal vector `B(q, q̇)`, nonholonomic no-skid
constraint equations, and the simulation and experimental parameter sets of Levy, Dantus, Yu,
and Or (*Analysis and experiments of the dissipative Twistcar: direction reversal and asymptotic
approximations*, `arXiv:2506.19112v3`, Sections II–V and Table I).
-/

namespace Papers.arxiv_2506_19112

open Real Matrix

@[expose] public section

noncomputable section

/-- Dimensional physical parameters of the planar two-link Twistcar model (Section II, Fig. 1). -/
structure TwistcarParams where
  /-- Length `l₁` of link 1 from rear axle midpoint `P₁` to steering joint `P₂`. -/
  l₁ : ℝ
  /-- Length `l₂` of link 2 from steering joint `P₂` to front wheel apex. -/
  l₂ : ℝ
  /-- Distance `b₁` from `P₁` to link 1 center of mass `C₁`. -/
  b₁ : ℝ
  /-- Distance `b₂` from `P₂` to link 2 center of mass `C₂`. -/
  b₂ : ℝ
  /-- Distance `b₀` from `P₁` to added point mass `m₀` on link 1. -/
  b₀ : ℝ
  /-- Mass `m₁` of link 1. -/
  m₁ : ℝ
  /-- Mass `m₂` of link 2. -/
  m₂ : ℝ
  /-- Mass `m₀` of the added point-mass block on link 1. -/
  m₀ : ℝ
  /-- Moment of inertia `J₁` of link 1 about its center of mass `C₁`. -/
  J₁ : ℝ
  /-- Moment of inertia `J₂` of link 2 about its center of mass `C₂`. -/
  J₂ : ℝ
  /-- Half-track width `d` from `P₁` to each rear wheel. -/
  d : ℝ
  /-- Viscous rolling-resistance dissipation coefficient `c`. -/
  c : ℝ

/-- Physical admissibility conditions for `TwistcarParams`: positive link lengths, positive link
masses, non-negative point mass, moments of inertia, half-track width, and viscous damping. -/
def TwistcarParams.Valid (p : TwistcarParams) : Prop :=
  0 < p.l₁ ∧ 0 < p.l₂ ∧ 0 < p.m₁ ∧ 0 < p.m₂ ∧ 0 ≤ p.m₀ ∧
  0 ≤ p.J₁ ∧ 0 ≤ p.J₂ ∧ 0 ≤ p.d ∧ 0 < p.c

theorem TwistcarParams.valid_def (p : TwistcarParams) :
    p.Valid ↔ 0 < p.l₁ ∧ 0 < p.l₂ ∧ 0 < p.m₁ ∧ 0 < p.m₂ ∧ 0 ≤ p.m₀ ∧
      0 ≤ p.J₁ ∧ 0 ≤ p.J₂ ∧ 0 ≤ p.d ∧ 0 < p.c :=
  Iff.rfl

/-- Nondimensional parameters of the Twistcar model (Section IV, Eq. (25)). -/
structure NondimParams where
  /-- Length ratio `α = l₂ / l₁`. -/
  α : ℝ
  /-- Half-track ratio `σ = d / l₁`. -/
  σ : ℝ
  /-- Mass ratio `κ = m₂ / m₁`. -/
  κ : ℝ
  /-- Link-1 CoM ratio `β₁ = b₁ / l₁`. -/
  β₁ : ℝ
  /-- Link-2 CoM ratio `β₂ = b₂ / l₂`. -/
  β₂ : ℝ
  /-- Link-1 dimensionless inertia `η₁ = J₁ / (m₁ l₁²)`. -/
  η₁ : ℝ
  /-- Link-2 dimensionless inertia `η₂ = J₂ / (m₂ l₂²)`. -/
  η₂ : ℝ

/-- Physical admissibility conditions for `NondimParams`: positive length ratio `α = l₂ / l₁` and
non-negative mass ratio `κ = m₂ / m₁`. -/
def NondimParams.Valid (p : NondimParams) : Prop :=
  0 < p.α ∧ 0 ≤ p.κ

theorem NondimParams.valid_def (p : NondimParams) :
    p.Valid ↔ 0 < p.α ∧ 0 ≤ p.κ :=
  Iff.rfl

/-- Printed link-1 parameter merge rule for absorbing point-mass `m₀` (Section IV, Eq. (24)). -/
def TwistcarParams.mergedM1 (p : TwistcarParams) : ℝ :=
  p.m₁ + p.m₀

theorem TwistcarParams.mergedM1_def (p : TwistcarParams) : p.mergedM1 = p.m₁ + p.m₀ := rfl

/-- Printed link-1 inertia merge rule in Section IV, Eq. (24): `J₁ = J₁* + m₀ (b₀ - b₁)²`. -/
def TwistcarParams.mergedJ1Printed (p : TwistcarParams) : ℝ :=
  p.J₁ + p.m₀ * (p.b₀ - p.b₁) ^ 2

theorem TwistcarParams.mergedJ1Printed_def (p : TwistcarParams) :
    p.mergedJ1Printed = p.J₁ + p.m₀ * (p.b₀ - p.b₁) ^ 2 := rfl

/-- Exact composite-body CoM location `b₁ = (m₁* b₁* + m₀ b₀) / (m₁* + m₀)` when merging `m₀`
into link 1. -/
def TwistcarParams.mergedB1Exact (p : TwistcarParams) : ℝ :=
  (p.m₁ * p.b₁ + p.m₀ * p.b₀) / (p.m₁ + p.m₀)

theorem TwistcarParams.mergedB1Exact_def (p : TwistcarParams) :
    p.mergedB1Exact = (p.m₁ * p.b₁ + p.m₀ * p.b₀) / (p.m₁ + p.m₀) := rfl

/-- Exact parallel-axis moment of inertia `J₁ = J₁* + (m₁* m₀ / (m₁* + m₀)) (b₀ - b₁*)²` about
the combined CoM `mergedB1Exact`. -/
def TwistcarParams.mergedJ1Exact (p : TwistcarParams) : ℝ :=
  p.J₁ + p.m₁ * p.m₀ / (p.m₁ + p.m₀) * (p.b₀ - p.b₁) ^ 2

theorem TwistcarParams.mergedJ1Exact_def (p : TwistcarParams) :
    p.mergedJ1Exact = p.J₁ + p.m₁ * p.m₀ / (p.m₁ + p.m₀) * (p.b₀ - p.b₁) ^ 2 := rfl

/-- Nondimensionalization map using the printed Eq. (24) merge rule and Eq. (25) ratios. -/
def TwistcarParams.toNondimPrinted (p : TwistcarParams) : NondimParams where
  α := p.l₂ / p.l₁
  σ := p.d / p.l₁
  κ := p.m₂ / p.mergedM1
  β₁ := p.b₁ / p.l₁
  β₂ := p.b₂ / p.l₂
  η₁ := p.mergedJ1Printed / (p.mergedM1 * p.l₁ ^ 2)
  η₂ := p.J₂ / (p.m₂ * p.l₂ ^ 2)

theorem TwistcarParams.toNondimPrinted_def (p : TwistcarParams) :
    p.toNondimPrinted =
      { α := p.l₂ / p.l₁, σ := p.d / p.l₁, κ := p.m₂ / p.mergedM1,
        β₁ := p.b₁ / p.l₁, β₂ := p.b₂ / p.l₂,
        η₁ := p.mergedJ1Printed / (p.mergedM1 * p.l₁ ^ 2),
        η₂ := p.J₂ / (p.m₂ * p.l₂ ^ 2) } := rfl

/-- Nondimensionalization map using the exact Steiner composite-body merge rule and Eq. (25)
ratios. -/
def TwistcarParams.toNondimExact (p : TwistcarParams) : NondimParams where
  α := p.l₂ / p.l₁
  σ := p.d / p.l₁
  κ := p.m₂ / p.mergedM1
  β₁ := p.mergedB1Exact / p.l₁
  β₂ := p.b₂ / p.l₂
  η₁ := p.mergedJ1Exact / (p.mergedM1 * p.l₁ ^ 2)
  η₂ := p.J₂ / (p.m₂ * p.l₂ ^ 2)

theorem TwistcarParams.toNondimExact_def (p : TwistcarParams) :
    p.toNondimExact =
      { α := p.l₂ / p.l₁, σ := p.d / p.l₁, κ := p.m₂ / p.mergedM1,
        β₁ := p.mergedB1Exact / p.l₁, β₂ := p.b₂ / p.l₂,
        η₁ := p.mergedJ1Exact / (p.mergedM1 * p.l₁ ^ 2),
        η₂ := p.J₂ / (p.m₂ * p.l₂ ^ 2) } := rfl

/-- Characteristic time `t_c = m₁ / c` (Section IV, before Eq. (26)), using effective link-1
mass `m₁ + m₀`. -/
def TwistcarParams.charTime (p : TwistcarParams) : ℝ :=
  p.mergedM1 / p.c

theorem TwistcarParams.charTime_def (p : TwistcarParams) :
    p.charTime = p.mergedM1 / p.c := rfl

/-- Time-periodic steering angle input parameters `(φ₀, ε, ω)` (Section II, Eq. (2)). -/
structure SteeringInput where
  /-- Mean steering angle offset `φ₀`. -/
  φ₀ : ℝ
  /-- Steering oscillation amplitude `ε`. -/
  ε : ℝ
  /-- Angular oscillation frequency `ω`. -/
  ω : ℝ

/-- Steering angle trajectory `φ(t) = φ₀ + ε cos(ω t)` (Section II, Eq. (2)). -/
def SteeringInput.angle (u : SteeringInput) (t : ℝ) : ℝ :=
  u.φ₀ + u.ε * cos (u.ω * t)

theorem SteeringInput.angle_def (u : SteeringInput) (t : ℝ) :
    u.angle t = u.φ₀ + u.ε * cos (u.ω * t) := rfl

/-- First time derivative `φ̇(t) = -ε ω sin(ω t)` of the steering angle input. -/
def SteeringInput.vel (u : SteeringInput) (t : ℝ) : ℝ :=
  -u.ε * u.ω * sin (u.ω * t)

theorem SteeringInput.vel_def (u : SteeringInput) (t : ℝ) :
    u.vel t = -u.ε * u.ω * sin (u.ω * t) := rfl

/-- Second time derivative `φ̈(t) = -ε ω² cos(ω t)` of the steering angle input. -/
def SteeringInput.acc (u : SteeringInput) (t : ℝ) : ℝ :=
  -u.ε * u.ω ^ 2 * cos (u.ω * t)

theorem SteeringInput.acc_def (u : SteeringInput) (t : ℝ) :
    u.acc t = -u.ε * u.ω ^ 2 * cos (u.ω * t) := rfl

/-- Generalized coordinates `q = [x, y, θ, φ]ᵀ ∈ ℝ⁴` (Section II, Eq. (1)). -/
abbrev GenCoord := Fin 4 → ℝ

/-- Generalized velocity `q̇ = [ẋ, ẏ, θ̇, φ̇]ᵀ ∈ ℝ⁴`. -/
abbrev GenVel := Fin 4 → ℝ

/-- Passive coordinates `q_p = [x, y, θ]ᵀ ∈ ℝ³` (Section III, Eq. (11)). -/
abbrev PassiveCoord := Fin 3 → ℝ

/-- Body-frame velocity `v_b = [v_∥, v_⊥, θ̇, φ̇]ᵀ ∈ ℝ⁴` (Section IV, Eq. (16)). -/
abbrev BodyVel := Fin 4 → ℝ

/-- Reduced unconstrained velocity `v_r = [v_∥, φ̇]ᵀ ∈ ℝ²` (Section IV, Eq. (19)). -/
abbrev ReducedVel := Fin 2 → ℝ

/-- Construct `q = [x, y, θ, φ]ᵀ`. -/
def mkGenCoord (x y θ φ : ℝ) : GenCoord :=
  ![x, y, θ, φ]

@[simp] theorem mkGenCoord_0 (x y θ φ : ℝ) : mkGenCoord x y θ φ 0 = x := by simp [mkGenCoord]
@[simp] theorem mkGenCoord_1 (x y θ φ : ℝ) : mkGenCoord x y θ φ 1 = y := by simp [mkGenCoord]
@[simp] theorem mkGenCoord_2 (x y θ φ : ℝ) : mkGenCoord x y θ φ 2 = θ := by simp [mkGenCoord]
@[simp] theorem mkGenCoord_3 (x y θ φ : ℝ) : mkGenCoord x y θ φ 3 = φ := by simp [mkGenCoord]

/-- Extract passive coordinates `q_p = [x, y, θ]ᵀ` from `q`. -/
def passivePart (q : GenCoord) : PassiveCoord :=
  ![q 0, q 1, q 2]

/-- Extract active coordinate `q_a = φ` from `q`. -/
def activePart (q : GenCoord) : ℝ :=
  q 3

@[simp] theorem passivePart_0 (q : GenCoord) : passivePart q 0 = q 0 := by simp [passivePart]
@[simp] theorem passivePart_1 (q : GenCoord) : passivePart q 1 = q 1 := by simp [passivePart]
@[simp] theorem passivePart_2 (q : GenCoord) : passivePart q 2 = q 2 := by simp [passivePart]
@[simp] theorem activePart_eq (q : GenCoord) : activePart q = q 3 := by simp [activePart]

/-- Position of point mass `m₀` on link 1: `r_{c₀} = [x + b₀ cos θ, y + b₀ sin θ]ᵀ`
(Section II, Fig. 1(a)). -/
def posCom0 (p : TwistcarParams) (q : GenCoord) : Fin 2 → ℝ :=
  ![q 0 + p.b₀ * cos (q 2), q 1 + p.b₀ * sin (q 2)]

theorem posCom0_def (p : TwistcarParams) (q : GenCoord) :
    posCom0 p q = ![q 0 + p.b₀ * cos (q 2), q 1 + p.b₀ * sin (q 2)] := rfl

/-- Position of link 1 center of mass `C₁`: `r_{c₁} = [x + b₁ cos θ, y + b₁ sin θ]ᵀ`
(Section II, Fig. 1(a)). -/
def posCom1 (p : TwistcarParams) (q : GenCoord) : Fin 2 → ℝ :=
  ![q 0 + p.b₁ * cos (q 2), q 1 + p.b₁ * sin (q 2)]

theorem posCom1_def (p : TwistcarParams) (q : GenCoord) :
    posCom1 p q = ![q 0 + p.b₁ * cos (q 2), q 1 + p.b₁ * sin (q 2)] := rfl

/-- Position of link 2 center of mass `C₂`:
`r_{c₂} = [x + l₁ cos θ + b₂ cos(θ + φ), y + l₁ sin θ + b₂ sin(θ + φ)]ᵀ` (Fig. 1(a)). -/
def posCom2 (p : TwistcarParams) (q : GenCoord) : Fin 2 → ℝ :=
  ![q 0 + p.l₁ * cos (q 2) + p.b₂ * cos (q 2 + q 3),
    q 1 + p.l₁ * sin (q 2) + p.b₂ * sin (q 2 + q 3)]

theorem posCom2_def (p : TwistcarParams) (q : GenCoord) :
    posCom2 p q =
      ![q 0 + p.l₁ * cos (q 2) + p.b₂ * cos (q 2 + q 3),
        q 1 + p.l₁ * sin (q 2) + p.b₂ * sin (q 2 + q 3)] := rfl

/-- Position of rear wheel 1 (left, offset `+d e₂'`):
`r_{w₁} = [x - d sin θ, y + d cos θ]ᵀ` (Fig. 1(a)). -/
def posWheel1 (p : TwistcarParams) (q : GenCoord) : Fin 2 → ℝ :=
  ![q 0 - p.d * sin (q 2), q 1 + p.d * cos (q 2)]

theorem posWheel1_def (p : TwistcarParams) (q : GenCoord) :
    posWheel1 p q = ![q 0 - p.d * sin (q 2), q 1 + p.d * cos (q 2)] := rfl

/-- Position of rear wheel 2 (right, offset `-d e₂'`):
`r_{w₂} = [x + d sin θ, y - d cos θ]ᵀ` (Fig. 1(a)). -/
def posWheel2 (p : TwistcarParams) (q : GenCoord) : Fin 2 → ℝ :=
  ![q 0 + p.d * sin (q 2), q 1 - p.d * cos (q 2)]

theorem posWheel2_def (p : TwistcarParams) (q : GenCoord) :
    posWheel2 p q = ![q 0 + p.d * sin (q 2), q 1 - p.d * cos (q 2)] := rfl

/-- Position of front wheel 3 at apex of link 2:
`r_{w₃} = [x + l₁ cos θ + l₂ cos(θ + φ), y + l₁ sin θ + l₂ sin(θ + φ)]ᵀ` (Fig. 1(a)). -/
def posWheel3 (p : TwistcarParams) (q : GenCoord) : Fin 2 → ℝ :=
  ![q 0 + p.l₁ * cos (q 2) + p.l₂ * cos (q 2 + q 3),
    q 1 + p.l₁ * sin (q 2) + p.l₂ * sin (q 2 + q 3)]

theorem posWheel3_def (p : TwistcarParams) (q : GenCoord) :
    posWheel3 p q =
      ![q 0 + p.l₁ * cos (q 2) + p.l₂ * cos (q 2 + q 3),
        q 1 + p.l₁ * sin (q 2) + p.l₂ * sin (q 2 + q 3)] := rfl

/-- Velocity of point mass `m₀` as a function of `(q, q̇)`. -/
def velCom0 (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : Fin 2 → ℝ :=
  ![dq 0 - p.b₀ * dq 2 * sin (q 2), dq 1 + p.b₀ * dq 2 * cos (q 2)]

theorem velCom0_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    velCom0 p q dq = ![dq 0 - p.b₀ * dq 2 * sin (q 2), dq 1 + p.b₀ * dq 2 * cos (q 2)] := rfl

/-- Velocity of link 1 CoM `C₁` as a function of `(q, q̇)`. -/
def velCom1 (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : Fin 2 → ℝ :=
  ![dq 0 - p.b₁ * dq 2 * sin (q 2), dq 1 + p.b₁ * dq 2 * cos (q 2)]

theorem velCom1_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    velCom1 p q dq = ![dq 0 - p.b₁ * dq 2 * sin (q 2), dq 1 + p.b₁ * dq 2 * cos (q 2)] := rfl

/-- Velocity of link 2 CoM `C₂` as a function of `(q, q̇)`. -/
def velCom2 (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : Fin 2 → ℝ :=
  ![dq 0 - p.l₁ * dq 2 * sin (q 2) - p.b₂ * (dq 2 + dq 3) * sin (q 2 + q 3),
    dq 1 + p.l₁ * dq 2 * cos (q 2) + p.b₂ * (dq 2 + dq 3) * cos (q 2 + q 3)]

theorem velCom2_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    velCom2 p q dq =
      ![dq 0 - p.l₁ * dq 2 * sin (q 2) - p.b₂ * (dq 2 + dq 3) * sin (q 2 + q 3),
        dq 1 + p.l₁ * dq 2 * cos (q 2) + p.b₂ * (dq 2 + dq 3) * cos (q 2 + q 3)] := rfl

/-- Nonholonomic no-skid constraint matrix `W(q) ∈ ℝ^{2 × 4}` (Section II, Eqs. (4)–(5)). -/
def constraintMatrix (p : TwistcarParams) (q : GenCoord) : Matrix (Fin 2) (Fin 4) ℝ :=
  !![-sin (q 2), cos (q 2), 0, 0;
     -sin (q 2 + q 3), cos (q 2 + q 3), p.l₂ + p.l₁ * cos (q 3), p.l₂]

theorem constraintMatrix_def (p : TwistcarParams) (q : GenCoord) :
    constraintMatrix p q =
      !![-sin (q 2), cos (q 2), 0, 0;
         -sin (q 2 + q 3), cos (q 2 + q 3), p.l₂ + p.l₁ * cos (q 3), p.l₂] := rfl

/-- Lateral skid Jacobian `J_{⊥,1}(q) = J_{⊥,2}(q) ∈ ℝ^{1 × 4}` of the rear wheels (Eq. (3)). -/
def skidJacRear (q : GenCoord) : Matrix (Fin 1) (Fin 4) ℝ :=
  !![-sin (q 2), cos (q 2), 0, 0]

theorem skidJacRear_def (q : GenCoord) :
    skidJacRear q = !![-sin (q 2), cos (q 2), 0, 0] := rfl

/-- Lateral skid Jacobian `J_{⊥,3}(q) ∈ ℝ^{1 × 4}` of the front wheel at link 2 apex. -/
def skidJacFront (p : TwistcarParams) (q : GenCoord) : Matrix (Fin 1) (Fin 4) ℝ :=
  !![-sin (q 2 + q 3), cos (q 2 + q 3), p.l₂ + p.l₁ * cos (q 3), p.l₂]

theorem skidJacFront_def (p : TwistcarParams) (q : GenCoord) :
    skidJacFront p q =
      !![-sin (q 2 + q 3), cos (q 2 + q 3), p.l₂ + p.l₁ * cos (q 3), p.l₂] := rfl

/-- Permissible roll velocity Jacobian `J₁(q) ∈ ℝ^{1 × 4}` for rear wheel 1 (Eq. (6)). -/
def rollJac1 (p : TwistcarParams) (q : GenCoord) : Matrix (Fin 1) (Fin 4) ℝ :=
  !![cos (q 2), sin (q 2), -p.d, 0]

theorem rollJac1_def (p : TwistcarParams) (q : GenCoord) :
    rollJac1 p q = !![cos (q 2), sin (q 2), -p.d, 0] := rfl

/-- Permissible roll velocity Jacobian `J₂(q) ∈ ℝ^{1 × 4}` for rear wheel 2 (Eq. (6)). -/
def rollJac2 (p : TwistcarParams) (q : GenCoord) : Matrix (Fin 1) (Fin 4) ℝ :=
  !![cos (q 2), sin (q 2), p.d, 0]

theorem rollJac2_def (p : TwistcarParams) (q : GenCoord) :
    rollJac2 p q = !![cos (q 2), sin (q 2), p.d, 0] := rfl

/-- Permissible roll velocity Jacobian `J₃(q) ∈ ℝ^{1 × 4}` for front wheel 3 (Eq. (6)). -/
def rollJac3 (p : TwistcarParams) (q : GenCoord) : Matrix (Fin 1) (Fin 4) ℝ :=
  !![cos (q 2 + q 3), sin (q 2 + q 3), p.l₁ * sin (q 3), 0]

theorem rollJac3_def (p : TwistcarParams) (q : GenCoord) :
    rollJac3 p q = !![cos (q 2 + q 3), sin (q 2 + q 3), p.l₁ * sin (q 3), 0] := rfl

/-- Scalar roll velocity `v_{∥,i} = (J_i(q) q̇)_0` for wheel `i ∈ {1, 2, 3}` (Eq. (6)). -/
def rollVel1 (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : ℝ :=
  cos (q 2) * dq 0 + sin (q 2) * dq 1 - p.d * dq 2

theorem rollVel1_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    rollVel1 p q dq = cos (q 2) * dq 0 + sin (q 2) * dq 1 - p.d * dq 2 := rfl

/-- Scalar roll velocity `v_{∥,2} = (J₂(q) q̇)_0` for rear wheel 2 (Eq. (6)). -/
def rollVel2 (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : ℝ :=
  cos (q 2) * dq 0 + sin (q 2) * dq 1 + p.d * dq 2

theorem rollVel2_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    rollVel2 p q dq = cos (q 2) * dq 0 + sin (q 2) * dq 1 + p.d * dq 2 := rfl

/-- Scalar roll velocity `v_{∥,3} = (J₃(q) q̇)_0` for front wheel 3 (Eq. (6)). -/
def rollVel3 (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : ℝ :=
  cos (q 2 + q 3) * dq 0 + sin (q 2 + q 3) * dq 1 + p.l₁ * sin (q 3) * dq 2

theorem rollVel3_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    rollVel3 p q dq =
      cos (q 2 + q 3) * dq 0 + sin (q 2 + q 3) * dq 1 + p.l₁ * sin (q 3) * dq 2 := rfl

/-- Scalar skid velocity for rear wheels 1 and 2: `-ẋ sin θ + ẏ cos θ`. -/
def skidVelRear (q : GenCoord) (dq : GenVel) : ℝ :=
  -sin (q 2) * dq 0 + cos (q 2) * dq 1

theorem skidVelRear_def (q : GenCoord) (dq : GenVel) :
    skidVelRear q dq = -sin (q 2) * dq 0 + cos (q 2) * dq 1 := rfl

/-- Scalar skid velocity for front wheel 3:
`-ẋ sin(θ + φ) + ẏ cos(θ + φ) + (l₂ + l₁ cos φ) θ̇ + l₂ φ̇`. -/
def skidVelFront (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : ℝ :=
  -sin (q 2 + q 3) * dq 0 + cos (q 2 + q 3) * dq 1 +
    (p.l₂ + p.l₁ * cos (q 3)) * dq 2 + p.l₂ * dq 3

theorem skidVelFront_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    skidVelFront p q dq =
      -sin (q 2 + q 3) * dq 0 + cos (q 2 + q 3) * dq 1 +
        (p.l₂ + p.l₁ * cos (q 3)) * dq 2 + p.l₂ * dq 3 := rfl

/-- Rayleigh rolling-resistance dissipation function `R(q, q̇) = (c / 2) ∑_{i=1}^3 v_{∥,i}²`
(Section II, Eq. (7)). -/
def rayleighDissipation (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : ℝ :=
  p.c / 2 * (rollVel1 p q dq ^ 2 + rollVel2 p q dq ^ 2 + rollVel3 p q dq ^ 2)

theorem rayleighDissipation_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    rayleighDissipation p q dq =
      p.c / 2 * (rollVel1 p q dq ^ 2 + rollVel2 p q dq ^ 2 + rollVel3 p q dq ^ 2) := rfl

/-- Symmetric rolling-dissipation matrix `C_diss(q) = c ∑_{i=1}^3 J_i(q)ᵀ J_i(q) ∈ ℝ^{4 × 4}`
(Section II, Eq. (8)). -/
def dissipationMatrix (p : TwistcarParams) (q : GenCoord) : Matrix (Fin 4) (Fin 4) ℝ :=
  p.c • ((rollJac1 p q)ᵀ * rollJac1 p q +
         (rollJac2 p q)ᵀ * rollJac2 p q +
         (rollJac3 p q)ᵀ * rollJac3 p q)

theorem dissipationMatrix_def (p : TwistcarParams) (q : GenCoord) :
    dissipationMatrix p q =
      p.c • ((rollJac1 p q)ᵀ * rollJac1 p q +
             (rollJac2 p q)ᵀ * rollJac2 p q +
             (rollJac3 p q)ᵀ * rollJac3 p q) := rfl

/-- Generalized viscous dissipation force vector `D(q, q̇) = ∂R/∂q̇ = C_diss(q) q̇` (Eq. (8)). -/
def dissipationVector (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : Fin 4 → ℝ :=
  (dissipationMatrix p q).mulVec dq

theorem dissipationVector_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    dissipationVector p q dq = (dissipationMatrix p q).mulVec dq := rfl

/-- Total kinetic energy `T(q, q̇)` of link 1, point-mass `m₀`, and link 2 (Section II, Eq. (9)). -/
def kineticEnergy (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : ℝ :=
  let v0 := velCom0 p q dq
  let v1 := velCom1 p q dq
  let v2 := velCom2 p q dq
  (p.m₀ * (v0 0 ^ 2 + v0 1 ^ 2) +
   p.m₁ * (v1 0 ^ 2 + v1 1 ^ 2) + p.J₁ * dq 2 ^ 2 +
   p.m₂ * (v2 0 ^ 2 + v2 1 ^ 2) + p.J₂ * (dq 2 + dq 3) ^ 2) / 2

theorem kineticEnergy_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    kineticEnergy p q dq =
      (p.m₀ * (velCom0 p q dq 0 ^ 2 + velCom0 p q dq 1 ^ 2) +
       p.m₁ * (velCom1 p q dq 0 ^ 2 + velCom1 p q dq 1 ^ 2) + p.J₁ * dq 2 ^ 2 +
       p.m₂ * (velCom2 p q dq 0 ^ 2 + velCom2 p q dq 1 ^ 2) + p.J₂ * (dq 2 + dq 3) ^ 2) / 2 := rfl

/-- Symmetric `4 × 4` inertia (mass) matrix `M(q) = ∂²T / ∂q̇²` (Section II, Eq. (10)). -/
def massMatrix (p : TwistcarParams) (q : GenCoord) : Matrix (Fin 4) (Fin 4) ℝ :=
  let mTot := p.m₀ + p.m₁ + p.m₂
  let h1 := p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁
  let h2 := p.m₂ * p.b₂
  let i11 := p.m₀ * p.b₀ ^ 2 + p.m₁ * p.b₁ ^ 2 + p.J₁ +
             p.m₂ * (p.l₁ ^ 2 + p.b₂ ^ 2 + 2 * p.l₁ * p.b₂ * cos (q 3)) + p.J₂
  let i12 := p.m₂ * (p.b₂ ^ 2 + p.l₁ * p.b₂ * cos (q 3)) + p.J₂
  let i22 := p.m₂ * p.b₂ ^ 2 + p.J₂
  let sθ := sin (q 2)
  let cθ := cos (q 2)
  let sθφ := sin (q 2 + q 3)
  let cθφ := cos (q 2 + q 3)
  !![mTot, 0, -h1 * sθ - h2 * sθφ, -h2 * sθφ;
     0, mTot, h1 * cθ + h2 * cθφ, h2 * cθφ;
     -h1 * sθ - h2 * sθφ, h1 * cθ + h2 * cθφ, i11, i12;
     -h2 * sθφ, h2 * cθφ, i12, i22]

theorem massMatrix_def (p : TwistcarParams) (q : GenCoord) :
    massMatrix p q =
      let mTot := p.m₀ + p.m₁ + p.m₂
      let h1 := p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁
      let h2 := p.m₂ * p.b₂
      let i11 := p.m₀ * p.b₀ ^ 2 + p.m₁ * p.b₁ ^ 2 + p.J₁ +
                 p.m₂ * (p.l₁ ^ 2 + p.b₂ ^ 2 + 2 * p.l₁ * p.b₂ * cos (q 3)) + p.J₂
      let i12 := p.m₂ * (p.b₂ ^ 2 + p.l₁ * p.b₂ * cos (q 3)) + p.J₂
      let i22 := p.m₂ * p.b₂ ^ 2 + p.J₂
      let sθ := sin (q 2)
      let cθ := cos (q 2)
      let sθφ := sin (q 2 + q 3)
      let cθφ := cos (q 2 + q 3)
      !![mTot, 0, -h1 * sθ - h2 * sθφ, -h2 * sθφ;
         0, mTot, h1 * cθ + h2 * cθφ, h2 * cθφ;
         -h1 * sθ - h2 * sθφ, h1 * cθ + h2 * cθφ, i11, i12;
         -h2 * sθφ, h2 * cθφ, i12, i22] := rfl

/-- Coriolis and centrifugal vector `B(q, q̇) = (∂²T / ∂q̇ ∂q) q̇ - ∂T / ∂q ∈ ℝ⁴`
(Section II, Eq. (10)). -/
def coriolisVector (p : TwistcarParams) (q : GenCoord) (dq : GenVel) : Fin 4 → ℝ :=
  let h1 := p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁
  let h2 := p.m₂ * p.b₂
  let c12 := p.m₂ * p.l₁ * p.b₂ * sin (q 3)
  let sθ := sin (q 2)
  let cθ := cos (q 2)
  let sθφ := sin (q 2 + q 3)
  let cθφ := cos (q 2 + q 3)
  ![-h1 * cθ * dq 2 ^ 2 - h2 * cθφ * (dq 2 + dq 3) ^ 2,
    -h1 * sθ * dq 2 ^ 2 - h2 * sθφ * (dq 2 + dq 3) ^ 2,
    -c12 * (2 * dq 2 + dq 3) * dq 3,
    c12 * dq 2 ^ 2]

theorem coriolisVector_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    coriolisVector p q dq =
      let h1 := p.m₀ * p.b₀ + p.m₁ * p.b₁ + p.m₂ * p.l₁
      let h2 := p.m₂ * p.b₂
      let c12 := p.m₂ * p.l₁ * p.b₂ * sin (q 3)
      let sθ := sin (q 2)
      let cθ := cos (q 2)
      let sθφ := sin (q 2 + q 3)
      let cθφ := cos (q 2 + q 3)
      ![-h1 * cθ * dq 2 ^ 2 - h2 * cθφ * (dq 2 + dq 3) ^ 2,
        -h1 * sθ * dq 2 ^ 2 - h2 * sθφ * (dq 2 + dq 3) ^ 2,
        -c12 * (2 * dq 2 + dq 3) * dq 3,
        c12 * dq 2 ^ 2] := rfl

/-- Generalized actuation force vector `F_q(τ) = [0, 0, 0, τ]ᵀ` (Section II, Eqs. (9)–(10)). -/
def genForce (τ : ℝ) : Fin 4 → ℝ :=
  ![0, 0, 0, τ]

theorem genForce_def (τ : ℝ) : genForce τ = ![0, 0, 0, τ] := rfl

/-- Constrained Euler–Lagrange differential-algebraic equations of motion (Section II, Eq. (10)):
`M(q) q̈ + B(q, q̇) + D(q, q̇) = F_q(τ) + W(q)ᵀ Λ`. -/
def SatisfiesConstrainedDyn (p : TwistcarParams) (q : GenCoord) (dq ddq : GenVel)
    (τ : ℝ) (Λ : Fin 2 → ℝ) : Prop :=
  (massMatrix p q).mulVec ddq + coriolisVector p q dq + dissipationVector p q dq =
    genForce τ + (constraintMatrix p q)ᵀ.mulVec Λ

theorem satisfiesConstrainedDyn_def (p : TwistcarParams) (q : GenCoord) (dq ddq : GenVel)
    (τ : ℝ) (Λ : Fin 2 → ℝ) :
    SatisfiesConstrainedDyn p q dq ddq τ Λ ↔
      (massMatrix p q).mulVec ddq + coriolisVector p q dq + dissipationVector p q dq =
        genForce τ + (constraintMatrix p q)ᵀ.mulVec Λ :=
  Iff.rfl

/-- Time-differentiated nonholonomic constraint `W(q) q̈ + Ẇ(q, q̇) q̇ = 0` (Eq. (10)). -/
def constraintMatrixDot (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    Matrix (Fin 2) (Fin 4) ℝ :=
  !![-dq 2 * cos (q 2), -dq 2 * sin (q 2), 0, 0;
     -(dq 2 + dq 3) * cos (q 2 + q 3), -(dq 2 + dq 3) * sin (q 2 + q 3),
       -p.l₁ * dq 3 * sin (q 3), 0]

theorem constraintMatrixDot_def (p : TwistcarParams) (q : GenCoord) (dq : GenVel) :
    constraintMatrixDot p q dq =
      !![-dq 2 * cos (q 2), -dq 2 * sin (q 2), 0, 0;
         -(dq 2 + dq 3) * cos (q 2 + q 3), -(dq 2 + dq 3) * sin (q 2 + q 3),
           -p.l₁ * dq 3 * sin (q 3), 0] := rfl

/-- Acceleration-level nonholonomic constraint `W(q) q̈ + Ẇ(q, q̇) q̇ = 0` (Eq. (10)). -/
def SatisfiesConstraintAcc (p : TwistcarParams) (q : GenCoord) (dq ddq : GenVel) : Prop :=
  (constraintMatrix p q).mulVec ddq + (constraintMatrixDot p q dq).mulVec dq = 0

theorem satisfiesConstraintAcc_def (p : TwistcarParams) (q : GenCoord) (dq ddq : GenVel) :
    SatisfiesConstraintAcc p q dq ddq ↔
      (constraintMatrix p q).mulVec ddq + (constraintMatrixDot p q dq).mulVec dq = 0 :=
  Iff.rfl

/-- Simulation steering input in Section III, Eq. (14): `φ₀ = 0, ε = π / 6, ω = 15`. -/
def simSteeringInput : SteeringInput where
  φ₀ := 0
  ε := Real.pi / 6
  ω := 15

theorem simSteeringInput_def :
    simSteeringInput = { φ₀ := 0, ε := Real.pi / 6, ω := 15 } := rfl

/-- Simulation parameters in Section III, Eq. (15) (slender rods, `l₂ = 0.1`, `m₀ = 0`). -/
def simParamsBaseline : TwistcarParams where
  l₁ := 3 / 10
  l₂ := 1 / 10
  b₁ := 3 / 20
  b₂ := 1 / 20
  b₀ := 1 / 20
  m₁ := 1
  m₂ := 3 / 10
  m₀ := 0
  J₁ := 1 * (3 / 10 : ℝ) ^ 2 / 12
  J₂ := (3 / 10 : ℝ) * (1 / 10 : ℝ) ^ 2 / 12
  d := 1 / 20
  c := 1 / 2

theorem simParamsBaseline_def :
    simParamsBaseline =
      { l₁ := 3 / 10, l₂ := 1 / 10, b₁ := 3 / 20, b₂ := 1 / 20, b₀ := 1 / 20,
        m₁ := 1, m₂ := 3 / 10, m₀ := 0,
        J₁ := 1 * (3 / 10 : ℝ) ^ 2 / 12, J₂ := (3 / 10 : ℝ) * (1 / 10 : ℝ) ^ 2 / 12,
        d := 1 / 20, c := 1 / 2 } := rfl

/-- Modified simulation parameters in Section III (Fig. 3) with `l₂ = 0.2` and point-mass `m₀`
at `b₀ = 0.05`. -/
def simParamsWithMass (m₀ : ℝ) : TwistcarParams where
  l₁ := 3 / 10
  l₂ := 2 / 10
  b₁ := 3 / 20
  b₂ := 1 / 10
  b₀ := 1 / 20
  m₁ := 1
  m₂ := 3 / 10
  m₀ := m₀
  J₁ := 1 * (3 / 10 : ℝ) ^ 2 / 12
  J₂ := (3 / 10 : ℝ) * (2 / 10 : ℝ) ^ 2 / 12
  d := 1 / 20
  c := 1 / 2

theorem simParamsWithMass_def (m₀ : ℝ) :
    simParamsWithMass m₀ =
      { l₁ := 3 / 10, l₂ := 2 / 10, b₁ := 3 / 20, b₂ := 1 / 10, b₀ := 1 / 20,
        m₁ := 1, m₂ := 3 / 10, m₀ := m₀,
        J₁ := 1 * (3 / 10 : ℝ) ^ 2 / 12, J₂ := (3 / 10 : ℝ) * (2 / 10 : ℝ) ^ 2 / 12,
        d := 1 / 20, c := 1 / 2 } := rfl

/-- Experimental robot configurations from Table I (Section V, lines 381–383). -/
def nominalRobotParams (c d : ℝ) : TwistcarParams where
  l₁ := 144 / 1000
  l₂ := 112 / 1000
  b₁ := 206 / 10000
  b₂ := 68 / 1000
  b₀ := 0
  m₁ := 836 / 1000
  m₂ := 290 / 1000
  m₀ := 0
  J₁ := 636 / 10000
  J₂ := 3873 / 1000000
  d := d
  c := c

theorem nominalRobotParams_def (c d : ℝ) :
    nominalRobotParams c d =
      { l₁ := 144 / 1000, l₂ := 112 / 1000, b₁ := 206 / 10000, b₂ := 68 / 1000,
        b₀ := 0, m₁ := 836 / 1000, m₂ := 290 / 1000, m₀ := 0,
        J₁ := 636 / 10000, J₂ := 3873 / 1000000, d := d, c := c } := rfl

/-- Experimental `Backward Configuration` parameters from Table I (extended link 2, no block). -/
def backwardConfigParams (c d : ℝ) : TwistcarParams where
  l₁ := 144 / 1000
  l₂ := 208 / 1000
  b₁ := 206 / 10000
  b₂ := 98 / 1000
  b₀ := 0
  m₁ := 836 / 1000
  m₂ := 383 / 1000
  m₀ := 0
  J₁ := 636 / 10000
  J₂ := 1938 / 100000
  d := d
  c := c

theorem backwardConfigParams_def (c d : ℝ) :
    backwardConfigParams c d =
      { l₁ := 144 / 1000, l₂ := 208 / 1000, b₁ := 206 / 10000, b₂ := 98 / 1000,
        b₀ := 0, m₁ := 836 / 1000, m₂ := 383 / 1000, m₀ := 0,
        J₁ := 636 / 10000, J₂ := 1938 / 100000, d := d, c := c } := rfl

/-- Experimental `Forward Configuration` parameters from Table I (mass block added to link 1). -/
def forwardConfigParams (c d : ℝ) : TwistcarParams where
  l₁ := 144 / 1000
  l₂ := 208 / 1000
  b₁ := 426 / 10000
  b₂ := 98 / 1000
  b₀ := 0
  m₁ := 1800 / 1000
  m₂ := 383 / 1000
  m₀ := 0
  J₁ := 7757 / 100000
  J₂ := 1938 / 100000
  d := d
  c := c

theorem forwardConfigParams_def (c d : ℝ) :
    forwardConfigParams c d =
      { l₁ := 144 / 1000, l₂ := 208 / 1000, b₁ := 426 / 10000, b₂ := 98 / 1000,
        b₀ := 0, m₁ := 1800 / 1000, m₂ := 383 / 1000, m₀ := 0,
        J₁ := 7757 / 100000, J₂ := 1938 / 100000, d := d, c := c } := rfl

end

end

end Papers.arxiv_2506_19112
